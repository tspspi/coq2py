(* main.ml -- the coq2py CLI driver.

   This is explicitly *not* part of the proven translator: it is file
   I/O, argument parsing, and declaration-shape dispatch glue around
   proven/extracted entry points (parse_expr_top / real_*_of_module_json
   / real_*_to_expr / translate / py_function). Per this project's trust
   boundary (docs/duality.md), peripheral plumbing like this does not
   need its own correctness proof -- only
   the Gallina pipeline it calls does.

   Two input modes, matching the two JSON shapes this project's
   pipeline actually sees (see docs/roadmap.md's deployment entry for
   why both need to exist for the remote-host workflow, not just the
   first):

   - Default: this project's own hand-rolled [Json.v] wire format for
     a bare [expr] (what every example in examples/ prints via
     [Compute print_expr ...]) -- the format this CLI has always
     accepted.
   - [--real]: a genuine [coqc Extraction Language JSON] module, the
     format a theory-evaluating agent's own freshly-proved [.v] file
     actually produces. [RealIR.v]/[RealJson.v] prove how to recognize
     four declaration shapes inside one (plain, possibly multi-arg,
     non-recursive; single-argument self-recursive; multi-argument
     self-recursive; N-way mutually-recursive) -- tried here in that
     order, first match wins, since a real module's declaration is
     exactly one of these, never more than one. *)

let read_all_stdin () =
  let buf = Buffer.create 4096 in
  (try
     while true do
       Buffer.add_channel buf stdin 4096
     done
   with End_of_file -> ());
  Buffer.contents buf

let usage () =
  Printf.eprintf
    "usage: coq2py <function-name> <param1,param2,...> < input.json\n\
    \       coq2py --real <function-name> < module.json\n\
    \       coq2py --batch --module <module.json> --out <dir> \
     [--source <file.v>] [--commit <hash>] [--date <YYYY-MM-DD>] [--check] \
     <target>...\n\
     \n\
     First form: reads a JSON-encoded expr (see coq/Json.v for the\n\
     restricted grammar; examples/Kinematics.v shows how to produce\n\
     one) on stdin, and prints the translated, generated Python\n\
     function to stdout.\n\
     \n\
     Second form (--real): reads a real coqc 'Extraction Language\n\
     JSON' module (the whole module, as coqc emits it) on stdin,\n\
     looks up <function-name> among its declarations, and prints the\n\
     translated, generated Python function to stdout. Only the\n\
     subset of Coq docs/roadmap.md documents as recognized will\n\
     succeed; anything else is reported as an error on stderr with a\n\
     nonzero exit code, never a silent wrong answer.\n";
  exit 1

(* Apply a already-proven-translatable closure [expr] to a left-to-right
   list of named parameters, [EApp]-ing one at a time -- the same
   calling convention every multi-argument closure in this project's
   own examples/ (e.g. examples/physics/Discretize.v's wave_sim_expr
   call site) already uses before handing a closure to [py_function]. *)
let apply_params (e : Coq2py_core.expr) (params : string list) : Coq2py_core.expr =
  List.fold_left (fun acc p -> Coq2py_core.EApp (acc, Coq2py_core.EVar p)) e params

(* A module parsed once. [prepare_module] does the per-module work
   (parse, type table, constant table) that every declaration-shape
   attempt below used to redo from the raw bytes, and [prepare_linked]
   the linker's extra share of it. The linked form is [lazy] because
   the four simpler shapes are tried first and usually win, and
   building it walks every member of the module. *)
type prepared = {
  pm : Coq2py_core.prepared_module;
  pl : Coq2py_core.prepared_linked Lazy.t;
}

let prepare (module_json : string) : prepared option =
  match Coq2py_core.prepare_module module_json with
  | None -> None
  | Some pm -> Some { pm; pl = lazy (Coq2py_core.prepare_linked pm) }

(* The five recognized real-declaration shapes, tried in order; each
   returns the (parameter names, fully-applied body expr) py_function
   needs, or None if this module/name doesn't match that shape. *)
let try_real_decl (p : prepared) (target : string) :
    (string list * Coq2py_core.expr) option =
  match Coq2py_core.real_decl_of_prepared p.pm target with
  | Some rd ->
      (match Coq2py_core.real_decl_to_expr rd with
       | Some e -> Some (Coq2py_core.rd_argnames rd, e)
       | None -> None)
  | None -> None

let try_real_fix_decl (p : prepared) (target : string) :
    (string list * Coq2py_core.expr) option =
  match Coq2py_core.real_fix_decl_of_prepared p.pm target with
  | Some rfd ->
      (match Coq2py_core.real_fix_decl_to_expr rfd with
       | Some e ->
           let params = [ Coq2py_core.rfd_param rfd ] in
           Some (params, apply_params e params)
       | None -> None)
  | None -> None

let try_real_fix_decl_multi (p : prepared) (target : string) :
    (string list * Coq2py_core.expr) option =
  match Coq2py_core.real_fix_decl_multi_of_prepared p.pm target with
  | Some rfdm ->
      (match Coq2py_core.real_fix_decl_multi_to_expr rfdm with
       | Some e ->
           let params = Coq2py_core.rfdm_params rfdm in
           Some (params, apply_params e params)
       | None -> None)
  | None -> None

let try_real_fix_group_decl (p : prepared) (target : string) :
    (string list * Coq2py_core.expr) option =
  match Coq2py_core.real_fix_group_decl_of_prepared p.pm target with
  | Some rfgd ->
      (match Coq2py_core.real_fix_group_decl_to_expr rfgd with
       | Some group_e ->
           (* Each group member is single-argument (RealIR.v's own
              [real_fix_group_decl] header); find [target]'s own
              parameter name among the group's (name, param) pairs --
              it need not match any other member's, and the group may
              be entered from any member, not just the first. *)
           let members = Coq2py_core.rfgd_fns rfgd in
           (match List.find_opt (fun ((n, _), _) -> n = target) members with
            | Some ((_, param), _) ->
                let projected = Coq2py_core.EFieldN (target, group_e) in
                Some ([ param ], apply_params projected [ param ])
            | None -> None)
       | None -> None)
  | None -> None

(* The linked-module shape (RealIR.v's [real_module_decl]): the target
   plus every declaration it transitively calls, as one group; a member
   may take any number of parameters. Tried last, so every declaration
   the four shapes above already recognized keeps producing exactly the
   output it always did. *)
let try_real_module_decl (p : prepared) (target : string) :
    (string list * Coq2py_core.expr) option =
  match Coq2py_core.real_module_decl_of_prepared (Lazy.force p.pl) target with
  | Some rmd ->
      (match Coq2py_core.real_module_decl_to_expr rmd with
       | Some group_e ->
           let members = Coq2py_core.rmd_fns rmd in
           (match List.find_opt (fun ((n, _), _) -> n = target) members with
            | Some ((_, params), _) ->
                let projected = Coq2py_core.EFieldN (target, group_e) in
                Some (params, apply_params projected params)
            | None -> None)
       | None -> None)
  | None -> None

let resolve (p : prepared) (target : string) :
    (string list * Coq2py_core.expr) option =
  let attempts =
    [ try_real_decl; try_real_fix_decl; try_real_fix_decl_multi;
      try_real_fix_group_decl; try_real_module_decl ]
  in
  List.fold_left
    (fun acc f -> match acc with Some _ -> acc | None -> f p target)
    None attempts

let render (target : string) (params : string list) (applied : Coq2py_core.expr) : string =
  Coq2py_core.py_function target params (Coq2py_core.translate applied)

let not_recognized (target : string) =
  Printf.eprintf
    "coq2py: %S was not found, or is not in the recognized Coq subset \
     (see docs/roadmap.md)\n"
    target

let run_real (target : string) (module_json : string) : unit =
  match prepare module_json with
  | None ->
      Printf.eprintf "coq2py: could not parse input as a coqc JSON module\n";
      exit 1
  | Some p ->
      (match resolve p target with
       | None -> not_recognized target; exit 1
       | Some (params, applied) -> print_string (render target params applied))

let run_plain (name : string) (params : string list) (input : string) : unit =
  match Coq2py_core.parse_expr_top input with
  | None ->
      Printf.eprintf "coq2py: could not parse input as a JSON-encoded expr\n";
      exit 1
  | Some (e, leftover) ->
      if String.length leftover > 0 then
        Printf.eprintf
          "coq2py: warning: %d trailing byte(s) after the parsed expr were ignored\n"
          (String.length leftover);
      let py_ast = Coq2py_core.translate e in
      print_string (Coq2py_core.py_function name params py_ast)


(* ------------------------------------------------------------------ *)
(* Batch extraction (--batch).

   One module, many targets, parsed once. This exists because a module
   that mentions Coq's classical [R] at all pulls in
   ClassicalDedekindReals and runs to megabytes, and this project's
   JSON parser is super-linear in input size -- so re-reading the
   module per formula is what actually hurts, not the translation.

   Every generated file carries a provenance header, and the output is
   a pure function of (module bytes, target, --commit, --date): there
   is no timestamp or path baked in unless the caller passes one, so
   regenerating is byte-identical by construction. [--check]
   regenerates in memory and diffs against what is already on disk,
   which is the regeneration check itself. *)

let provenance_header ~(target : string) ~(module_name : string)
    ~(module_digest : string) ~(source : string option) ~(commit : string option)
    ~(date : string option) : string =
  let line k v = Printf.sprintf "# %-18s %s\n" (k ^ ":") v in
  "# Generated by coq2py --batch. DO NOT EDIT.\n"
  ^ "#\n"
  ^ line "source definition" target
  ^ (match source with Some v -> line "source file" v | None -> "")
  ^ line "source module" module_name
  ^ line "module md5" module_digest
  ^ line "coq2py commit" (match commit with Some c -> c | None -> "unspecified")
  ^ (match date with Some d -> line "extraction date" d | None -> "")
  ^ "#\n"
  ^ "# Proven for this file: translate_preserves_semantics (coq/Translate.v)\n\
     # covers the Gallina-to-Python-AST step, and parse_print_roundtrip\n\
     # (coq/Json.v) the wire format. NOT proven, by this project's own\n\
     # design: PyPrint.v's AST-to-text rendering, the correspondence\n\
     # between its formal Python semantics and CPython, and PrimFloat\n\
     # vs hardware IEEE-754. See docs/roadmap.md.\n\
     \n"

let read_file (path : string) : string =
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic; s

let write_file (path : string) (contents : string) : unit =
  let oc = open_out_bin path in
  output_string oc contents; close_out oc

(* The consumer-setup note from the external gaps register: [--out]
   used to require the directory to already exist, failing with a raw
   [Sys_error] otherwise -- not an unsupported-definition or
   translation-semantic failure, just an unhelpful crash. Precreated
   here (recursively, Stdlib-only, no new library dependency) so the
   first run against a fresh output location just works; [--check]
   does *not* call this, since a missing directory there is itself
   the thing being reported (every file under it is "MISSING"). *)
let rec mkdir_p (dir : string) : unit =
  if dir = "" || dir = "." || dir = "/" || Sys.file_exists dir then ()
  else begin
    mkdir_p (Filename.dirname dir);
    if not (Sys.file_exists dir) then
      (try Sys.mkdir dir 0o755 with Sys_error _ -> ())
  end

let run_batch ~(module_path : string) ~(outdir : string) ~(source : string option)
    ~(commit : string option) ~(date : string option) ~(check : bool)
    (targets : string list) : unit =
  if not check then mkdir_p outdir;
  let module_json = read_file module_path in
  let module_name = Filename.basename module_path in
  let module_digest = Digest.to_hex (Digest.string module_json) in
  match prepare module_json with
  | None ->
      Printf.eprintf "coq2py: could not parse %s as a coqc JSON module\n" module_path;
      exit 1
  | Some p ->
      let failures = ref 0 in
      let differences = ref 0 in
      List.iter
        (fun target ->
          match resolve p target with
          | None -> not_recognized target; incr failures
          | Some (params, applied) ->
              let body = render target params applied in
              let contents =
                provenance_header ~target ~module_name ~module_digest ~source ~commit ~date
                ^ body
              in
              let path = Filename.concat outdir (target ^ ".py") in
              if check then
                let existing = try Some (read_file path) with _ -> None in
                match existing with
                | Some e when e = contents ->
                    Printf.printf "ok        %s\n" path
                | Some _ ->
                    Printf.printf "DIFFERS   %s\n" path; incr differences
                | None ->
                    Printf.printf "MISSING   %s\n" path; incr differences
              else begin
                write_file path contents;
                Printf.printf "wrote     %s\n" path
              end)
        targets;
      if !failures > 0 then exit 1;
      if !differences > 0 then begin
        Printf.eprintf
          "coq2py: %d generated file(s) differ from what is on disk\n" !differences;
        exit 1
      end

let () =
  match Sys.argv with
  | [| _; "--real"; target |] -> run_real target (read_all_stdin ())
  | [| _; name; params_csv |] when name <> "--batch" ->
      run_plain name (String.split_on_char ',' params_csv) (read_all_stdin ())
  | argv when Array.length argv > 1 && argv.(1) = "--batch" ->
      let module_path = ref "" and outdir = ref "" in
      let commit = ref None and date = ref None and check = ref false in
      let source = ref None in
      let targets = ref [] in
      let rec go i =
        if i < Array.length argv then
          match argv.(i) with
          | "--module" when i + 1 < Array.length argv -> module_path := argv.(i + 1); go (i + 2)
          | "--out" when i + 1 < Array.length argv -> outdir := argv.(i + 1); go (i + 2)
          | "--source" when i + 1 < Array.length argv -> source := Some argv.(i + 1); go (i + 2)
          | "--commit" when i + 1 < Array.length argv -> commit := Some argv.(i + 1); go (i + 2)
          | "--date" when i + 1 < Array.length argv -> date := Some argv.(i + 1); go (i + 2)
          | "--check" -> check := true; go (i + 1)
          | t -> targets := t :: !targets; go (i + 1)
      in
      go 2;
      if !module_path = "" || !outdir = "" || !targets = [] then usage ();
      run_batch ~module_path:!module_path ~outdir:!outdir ~source:!source
        ~commit:!commit ~date:!date ~check:!check (List.rev !targets)
  | _ -> usage ()
