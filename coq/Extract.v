(** Extract.v

    Bootstraps the proven Gallina pipeline (Lang/PyLang/Translate/Json/
    PyPrint) into an OCaml module via Coq's standard, mature extraction
    backend -- deliberately *not* a custom extraction backend of our own,
    per docs/duality.md: this reuses the same trusted mechanism
    every other Coq project already relies on, rather than adding a new,
    unproven piece of machinery to the trusted base.

    Extracted OCaml's [string] is [char list], not OCaml's native
    [string]; the driver (ocaml/driver/) converts at the boundary. That
    conversion is boundary glue, not part of the proven pipeline. *)

Require Import Lang.
Require Import PyLang.
Require Import Translate.
Require Import Json.
Require Import PyPrint.
Require Import RealIR.
Require Import RealJson.
Require Extraction.
Require Import ExtrOcamlBasic.
Require Import ExtrOcamlNativeString.
Require Import ExtrOcamlZInt.
Require Import ExtrOcamlNatInt.
Require Import ExtrOCamlInt63.
Require Import ExtrOCamlFloats.

Extraction Language OCaml.

(** Native-OCaml realizers for bool/option/list/pair, strings, and Z --
    all standard, Coq-shipped pragmas used by essentially every real-world
    Coq extraction, not anything bespoke to this project. [ExtrOcamlZInt]
    maps [Z] to OCaml's native fixed-width [int] rather than an arbitrary-
    precision bignum library (keeping the dependency footprint at zero,
    per this project's zero-dependency policy) -- the honest cost is that this demo
    does not yet match Python's arbitrary-precision integers for very
    large values, tracked in docs/roadmap.md.

    [ExtrOCamlFloats]/[ExtrOCamlInt63] are the stock realizers for
    [PrimFloat.float] (used directly by [Lang.v]/[PyLang.v]'s float
    arithmetic) and [Uint63.int] (needed transitively: [Json.v]'s float
    JSON codec goes through [Prim2SF]/[SF2Prim], whose own definitions
    bit-twiddle a float via its underlying 63-bit integer representation).
    Both map to `coq-core`'s own kernel types (kernel/float64.ml,
    kernel/uint63.ml) rather than bare OCaml primitives -- the honest cost
    is that `ocaml/driver/`'s build now needs the `coq-core.kernel`
    ocamlfind library linked (see its dune file), not just the OCaml
    standard library. This doesn't violate that zero-dependency policy,
    though: `coq-core` is already a required install on both machines
    (it's what runs `coqc`) -- this only means the already-present
    `coq-core` install needs to additionally be reachable as an OCaml
    *library* at the point `coq2py` itself is built, which per
    docs/deployment.md's own split only ever happens on the dev machine (the remote
    host receives the prebuilt binary, never rebuilds it). A hand-written
    realizer mapping [PrimFloat.float] directly to OCaml's bare [float]
    was tried first and works for the four arithmetic ops alone, but
    [Prim2SF]/[SF2Prim] pull in enough further primitives
    ([frshiftexp]/[ldshiftexp]/[normfr_mantissa]/[of_uint63] and the
    [Uint63] bit operations they're built from) that hand-realizing all of
    them would mean re-deriving Coq's own float/bit-decomposition logic by
    hand -- strictly worse than taking the already-trusted stock pragma
    and its one honest linking cost. *)

(** [Lang.v]'s [prim_exp]/[prim_ln]/[prim_pow] are new, project-
    introduced [Axiom]s (see that file's header for exactly how little
    they claim) standing in for the transcendental primitives
    [PrimFloat] itself doesn't have. An [Axiom] has no Gallina body to
    extract at all -- Coq's extraction would otherwise emit a dummy
    placeholder that aborts at runtime if ever called -- so, same as
    [Json.v]'s hand-realized parser primitives above, each needs its
    own [Extract Constant] to become an actually-callable OCaml
    function. [Float64.of_float]/[Float64.to_float] (the same
    [coq-core.kernel] module [ExtrOCamlFloats] itself realizes
    [PrimFloat.float] against, confirmed directly: [Float64.mli]
    documents [t] as "currently implemented by OCaml's [float] type")
    convert at the boundary to OCaml's own [Stdlib.exp]/[Stdlib.log]/
    [ ** ], the only point in this entire codebase where a numeric
    result is produced without anything in Coq to check it against --
    see [Lang.v]'s header and `docs/roadmap.md` for why that's exactly
    the honest, unavoidable shape of this particular trust boundary,
    not a shortcut. *)
Extract Constant prim_exp => "(fun x -> Float64.of_float (Stdlib.exp (Float64.to_float x)))".
Extract Constant prim_ln => "(fun x -> Float64.of_float (Stdlib.log (Float64.to_float x)))".
Extract Constant prim_pow => "(fun x y -> Float64.of_float (Float64.to_float x ** Float64.to_float y))".
Extract Constant prim_sin => "(fun x -> Float64.of_float (Stdlib.sin (Float64.to_float x)))".
Extract Constant prim_cos => "(fun x -> Float64.of_float (Stdlib.cos (Float64.to_float x)))".
Extract Constant prim_tan => "(fun x -> Float64.of_float (Stdlib.tan (Float64.to_float x)))".
Extract Constant prim_asin => "(fun x -> Float64.of_float (Stdlib.asin (Float64.to_float x)))".
Extract Constant prim_acos => "(fun x -> Float64.of_float (Stdlib.acos (Float64.to_float x)))".
Extract Constant prim_atan => "(fun x -> Float64.of_float (Stdlib.atan (Float64.to_float x)))".
Extract Constant prim_sinh => "(fun x -> Float64.of_float (Stdlib.sinh (Float64.to_float x)))".
Extract Constant prim_cosh => "(fun x -> Float64.of_float (Stdlib.cosh (Float64.to_float x)))".
Extract Constant prim_tanh => "(fun x -> Float64.of_float (Stdlib.tanh (Float64.to_float x)))".

(** [prim_z_to_float] (G3 in the external gaps register: a variable,
    not just literal, argument to [IZR]). [Z] extracts to OCaml's own
    native [int] under this project's [ExtrOcamlZInt] realizer (see
    this file's own header), so the conversion is exactly OCaml's own
    [float_of_int] -- no bignum/precision subtlety beyond what already
    applies to every other [Z] value this project extracts. *)
Extract Constant prim_z_to_float => "(fun z -> Float64.of_float (Stdlib.float_of_int z))".

(** [RealJson.v] (this project's new real-[coqc]-JSON ingestion parser,
    see that file's header) exposed a genuine performance problem in
    *existing* [Json.v]/[nat] extraction choices that its own small,
    hand-written test inputs never surfaced: parsing a real, 22KB
    [coqc]-extracted module took 45 seconds before the fixes below.
    Root-caused directly (not guessed), by a sequence of synthetic
    benchmarks isolating each cost in turn -- the four fixes below,
    cumulatively: 45s, then 28s, then 18s, then 15s, then *0.15s*:

    - [take_while]/[expect] ([Json.v]'s two generic "scan forward
      through a [string]" primitives, used by every parser in the
      pipeline) recurse via [String c rest]; [ExtrOcamlNativeString]
      realizes that pattern match by literally re-slicing the
      remaining native OCaml string on every character consumed,
      making one linear scan cost O(n^2).
    - Without [ExtrOcamlNatInt], [nat] extracts as its default unary
      Peano representation ([O]/[S n]), and every character classifier
      in [Json.v] ([is_digit]/[is_alnum]/[RealJson.v]'s own [is_ws])
      goes through [nat_of_ascii] plus a [Nat.leb] comparison against
      a literal bound (48, 57, 90, 122, ...) -- *constructing and
      structurally walking a ~100-long unary number for every single
      character of input*.
    - [parse_text_chars] ([Json.v]'s quoted-string body, after the
      leading quote) has the same [String c rest] recursion as
      [take_while], run once per quoted string -- plentiful in real
      extraction JSON (every object's ["what"]/["name"] key and
      value).
    - [parse_qtext] -- the actual entry point every quoted string goes
      through -- turned out to be the dominant cost of all four: its
      *own*, separate one-step [match s with String a s1 => ...]
      before ever reaching [parse_text_chars] peels the *entire
      remaining input* off as [s1] in one slow slice, every single
      time a quoted string starts, which is most of the time in real
      JSON (confirmed by a synthetic, object/string-heavy benchmark
      that stayed fast after the first three fixes and only dropped
      from 13s to under 0.1s once this one was added too).

    Each [Extract Constant] below replaces *only* the extracted OCaml
    body with an equivalent, O(n)-per-scan implementation (one
    index-walking loop, plain OCaml string slicing) -- the Coq-level
    definitions, and every proof about them ([Json.v]'s
    [take_while_app_stop], the [parse_print_roundtrip] theorem that
    depends on it, etc.), are untouched and remain exactly as proved;
    this is the same "trust extraction's realizer pragmas to compute
    the same function, the same way floats/Z/int63 already do" category
    of unverified-but-standard extraction step the rest of this file's
    comments already describe, not a new one. *)
Extract Constant take_while => "(fun p s ->
  let n = String.length s in
  let i = ref 0 in
  while !i < n && p s.[!i] do incr i done;
  (String.sub s 0 !i, String.sub s !i (n - !i)))".

Extract Constant expect => "(fun lit s ->
  let ll = String.length lit and ls = String.length s in
  if ll <= ls && String.sub s 0 ll = lit then Some (String.sub s ll (ls - ll)) else None)".

(** [parse_text_chars] (the body of every quoted-string literal,
    [Json.v]'s own [quote_char]/[backslash_char] escaping) has the same
    character-by-character [String c rest] recursion as [take_while]
    above, called once per quoted string in the input -- plentiful in
    real extraction JSON (every object's ["what"]/["name"] key and
    value). [Json.v] no longer threads a [fuel] parameter through this
    at all (it was a Coq-side termination device only, dropped once
    [parse_text_chars] was rewritten to recurse structurally on [s]
    itself -- see that file's own comment); the realizer below matches
    that signature and, as always, ignores Coq's own recursion
    structure and scans directly. *)
Extract Constant parse_text_chars => "(fun s ->
  let n = String.length s in
  let buf = Buffer.create 16 in
  let rec go i =
    if i >= n then None
    else
      let c = s.[i] in
      if c = '""' then Some (Buffer.contents buf, String.sub s (i + 1) (n - i - 1))
      else if c = '\\' then
        (if i + 1 >= n then None
         else (Buffer.add_char buf s.[i + 1]; go (i + 2)))
      else (Buffer.add_char buf c; go (i + 1))
  in go 0)".

(** [parse_qtext] -- the entry point every quoted string in the input
    actually goes through -- has its *own*, separate one-step
    [match s with String a s1 => ...] before ever reaching
    [parse_text_chars]: checking the leading quote by pattern-matching
    peels the *entire remaining input* off as [s1] in one slow slice,
    every single time a quoted string starts, which is most of the
    time in real JSON. This was the actual dominant cost all along:
    confirmed directly with a synthetic, 500-small-object benchmark
    (deliberately object/string-heavy, unlike the flat-number-array
    benchmark that stayed fast) -- 13s with every fix above already
    in place, under 0.1s with this one additionally. Realized as a
    single O(n) scan that checks the leading quote *and* walks the
    content in one pass, folding [parse_text_chars]'s own job in. *)
(** [String.length] is the last O(n^2) in the ingestion path, and the
    most surprising one, because it is not this project's code at all.
    Coq's [String.length] recurses one character at a time, and under
    [ExtrOcamlNativeString] each step slices the rest of the string --
    so measuring the length of an n-byte string copies O(n^2) bytes.
    Measured directly: 300KB takes 15 seconds. Every entry point
    derives its parser fuel from [String.length s], so a megabyte-scale
    module paid minutes before a single token was read. OCaml's own
    [String.length] is O(1). *)
Extract Constant String.length => "String.length".

(** [parse_jvalue] -- the whole recursive-descent JSON reader for a
    real [coqc] module -- realized as one index-walking pass.

    The four realizers above each fixed a *per-token* linear scan, but
    every one of them still returns the remaining input as a fresh
    [String.sub]. That is an O(n) copy per token, so reading an
    n-byte module costs O(n * tokens): measured, 10KB in 0.13s, 69KB
    in 7.3s, and a 1.1MB module (which is what any module mentioning
    classical [R] weighs, since it drags in ClassicalDedekindReals)
    in tens of minutes. No realizer of an individual primitive can
    fix that, because the cost is in the API shape -- "return the
    rest of the string" -- not in any one function.

    Realizing the recursive descent itself does fix it: the OCaml
    below carries an *index* through the whole parse and slices
    exactly once, for the leftover after the top-level value. It
    follows [RealJson.v]'s own grammar case for case, including the
    details that are not standard JSON: a backslash escapes the next
    character literally (so [\n] reads as the letter n, matching
    [parse_qtext] above and the Coq definition it realizes), trailing
    commas are accepted in objects and arrays (Coq's [parse_members]/
    [parse_elems] re-check for the closing brace after a comma), and
    numbers are integers with an optional leading minus and at least
    one digit.

    One deliberate difference: the [fuel] argument is ignored. Coq
    needs it to see that the recursion terminates; OCaml does not, and
    every caller passes [S (String.length s)], which no input can
    exhaust (each nesting level and each member consumes at least one
    character). So the realizer is more permissive than the Coq
    function only on inputs no caller can produce.

    This is the same unverified-but-standard extraction step as the
    realizers above and as [Z]/[float]/[int63] themselves: the Coq
    definition and every proof about it ([jvalue_parse_print_roundtrip])
    are untouched. It is a bigger step than the others, so it is
    checked by differential testing -- the generated Python for every
    probe module in the suite is byte-identical before and after. *)
Extract Constant parse_jvalue => "(fun _fuel s ->
  let n = String.length s in
  let is_ws c = c = ' ' || c = '\n' || c = '\r' || c = '\t' in
  let is_dig c = c >= '0' && c <= '9' in
  let rec skip i = if i < n && is_ws s.[i] then skip (i + 1) else i in
  let lit i w =
    let l = String.length w in
    i + l <= n && String.sub s i l = w
  in
  let rec qtext i =
    if i >= n || s.[i] <> '""' then raise Exit
    else
      let b = Buffer.create 16 in
      let rec go i =
        if i >= n then raise Exit
        else if s.[i] = '""' then (Buffer.contents b, i + 1)
        else if s.[i] = '\\' then
          (if i + 1 >= n then raise Exit
           else (Buffer.add_char b s.[i + 1]; go (i + 2)))
        else (Buffer.add_char b s.[i]; go (i + 1))
      in go (i + 1)
  and value i =
    let i = skip i in
    if i >= n then raise Exit
    else if s.[i] = '{' then
      let rec members i acc =
        let i = skip i in
        if i < n && s.[i] = '}' then (List.rev acc, i + 1)
        else
          let (k, i) = qtext i in
          let i = skip i in
          if i >= n || s.[i] <> ':' then raise Exit
          else
            let (v, i) = value (i + 1) in
            let i = skip i in
            if i < n && s.[i] = ',' then members (i + 1) ((k, v) :: acc)
            else if i < n && s.[i] = '}' then (List.rev ((k, v) :: acc), i + 1)
            else raise Exit
      in
      let (fs, i) = members (i + 1) [] in (JObject fs, i)
    else if s.[i] = '[' then
      let rec elems i acc =
        let i = skip i in
        if i < n && s.[i] = ']' then (List.rev acc, i + 1)
        else
          let (v, i) = value i in
          let i = skip i in
          if i < n && s.[i] = ',' then elems (i + 1) (v :: acc)
          else if i < n && s.[i] = ']' then (List.rev (v :: acc), i + 1)
          else raise Exit
      in
      let (vs, i) = elems (i + 1) [] in (JArray vs, i)
    else if s.[i] = '""' then let (t, i) = qtext i in (JString t, i)
    else if lit i ""true"" then (JBool true, i + 4)
    else if lit i ""false"" then (JBool false, i + 5)
    else if lit i ""null"" then (JNull, i + 4)
    else
      let j = if s.[i] = '-' then i + 1 else i in
      let k = ref j in
      while !k < n && is_dig s.[!k] do incr k done;
      if !k = j then raise Exit
      else (JNum (int_of_string (String.sub s i (!k - i))), !k)
  in
  try let (v, i) = value 0 in Some (v, String.sub s i (n - i))
  with _ -> None)".

Extract Constant parse_qtext => "(fun s ->
  let n = String.length s in
  if n = 0 || s.[0] <> '""' then None
  else
    let buf = Buffer.create 16 in
    let rec go i =
      if i >= n then None
      else
        let c = s.[i] in
        if c = '""' then Some (Buffer.contents buf, String.sub s (i + 1) (n - i - 1))
        else if c = '\\' then
          (if i + 1 >= n then None
           else (Buffer.add_char buf s.[i + 1]; go (i + 2)))
        else (Buffer.add_char buf c; go (i + 1))
    in go 1)".

(** The deployment-host CLI (ocaml/driver/main.ml) needs to ingest a
    *real* [coqc]-extracted module, not just this project's own
    hand-rolled [Json.v] wire format -- see docs/roadmap.md's
    deployment entry. That means every [real_*_of_module_json]/
    [real_*_to_expr] entry point [RealIR.v]/[RealJson.v] actually
    proves needs to be reachable from the extracted binary, not just
    the two ([real_decl_of_module_json]/[real_fix_decl_of_module_json])
    this list used to name: a real multi-argument self-recursive
    [Fixpoint] or a real N-way mutually-recursive [Fixpoint ... with
    ...] group are both already-recognized, already-proven fragments
    (RealIR.v's [RSelfN]/[RCallN], [ERecGroup]) that the driver
    couldn't reach at all before this, since [Extraction]'s root list
    only extracts the transitive dependencies of what's named here --
    an otherwise-proven definition simply doesn't appear in the
    generated [.ml]/[.mli] if nothing in this list depends on it. *)
Extraction "coq2py_core.ml"
  expr pyexpr
  print_expr parse_expr_top
  translate
  py_function
  real_decl_of_module_json real_fix_decl_of_module_json
  real_fix_decl_multi_of_module_json real_fix_group_decl_of_module_json
  real_module_decl_of_module_json
  prepare_module prepare_linked
  real_decl_of_prepared real_fix_decl_of_prepared
  real_fix_decl_multi_of_prepared real_fix_group_decl_of_prepared
  real_module_decl_of_prepared
  (* The record accessors ocaml/driver/main.ml reads. These have to be
     named as roots explicitly, not left to fall out of the records
     they project: Coq's extraction *unboxes* a one-constructor,
     one-field record, and whether it still emits the projection
     alongside depends on the Coq version. It does at 8.18.0 (this
     dev machine); it does not at 8.20.1, where the driver then fails
     to link against rfgd_fns/rmd_fns. Reported from a real
     downstream build. Naming all five as roots makes the generated
     interface the same on both, and the driver calls them as plain
     functions rather than reading record fields, so it no longer
     depends on which representation extraction chose. *)
  rd_argnames rfd_param rfdm_params rfgd_fns rmd_fns
  real_decl_to_expr real_fix_decl_to_expr
  real_fix_decl_multi_to_expr real_fix_group_decl_to_expr
  real_module_decl_to_expr.
