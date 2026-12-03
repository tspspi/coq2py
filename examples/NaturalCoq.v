(** NaturalCoq.v

    Closes the loop RealIR.v opens: genuine, human-style Coq
    [Definition]s -- the kind of thing chapter 2 of a book like
    *Certified Programming with Dependent Types* writes without a
    second thought -- carried all the way through to real, running
    Python, via [RealIR.v]'s [real_to_expr] and then this project's
    already-proven [Translate.v]/[Json.v]/[PyPrint.v] pipeline. Five
    examples: [clamp_nonneg] (Z/bool arithmetic and [if] -- plus,
    right after it, [clamp_nonneg_decl]: the same definition again but
    recognized as a *whole declaration*, via [RealIR.v]'s [real_decl],
    reading its parameter names off the real JSON's own [argnames]
    instead of supplying them by hand), [head_or_zero] (a real list
    pattern match), [swap_pair] (real pair construction/projection),
    [flip_point] (a real two-field [Record], recognized as a plain
    pair), [landed_natural] -- this project's own [landed_expr]
    (Kinematics.v), written the natural way with [&&] instead of
    built directly as [EAnd] -- a sixth, [any_true]: a genuinely
    self-recursive [Fixpoint], recognized via [RealIR.v]'s [RSelf]/
    [real_fix_decl], the first real recursion this file reaches (the
    first five examples are all non-recursive) -- a seventh,
    [classify]: a real 2-case sum ([Z + Z]), recognized via
    [RealIR.v]'s [RCase] -- an eighth, [swap_xz]: a real *3*-field
    [Record] (Example 4's [point] grown a field), recognized via
    [RealIR.v]'s [RRecord3]/[RProj3_1]/[RProj3_2]/[RProj3_3] -- and a
    ninth, [alt_from_true]/[alt_from_false]: a real [Fixpoint ... with
    ...] pair, genuinely *mutually* recursive (not just self-
    recursive the way [any_true] is), recognized via [RealIR.v]'s
    [RCall]/[real_fix_group_decl], landing on [Lang.v]'s already-proven
    [ERecGroup] -- and a tenth, [all_match]: a real self-recursive
    [Fixpoint] of *two* arguments (not just one, the way [any_true]
    is), recognized via [RealIR.v]'s [RSelfN]/[real_fix_decl_multi],
    curried into already-proven [ERec]/[ELam]/[EApp], no new [Lang.v]
    constructor needed at all -- and an eleventh, [sum_list]: a real
    recursive accumulator over [Z], the first example in this file
    whose own module actually triggers the "add0" problem
    ([RealJson.v]'s [resolve_intrinsic_name] header) -- [Z.add] itself
    extracts as the *disambiguated* name ["add0"], not the bare
    ["add"] every earlier Z-arithmetic example in this file happened
    to get, because [positive]'s own internal [add] claims the bare
    name first in *this* module's declaration order. A twelfth,
    [default_zero]/[wrap_positive]: a real Coq [option] both ways
    (matching [None]/[Some v], and constructing either), recognized
    via [RealIR.v]'s [RNone]/[RSome]/[ROptionMatch]. A thirteenth,
    [point5]'s [mk5]/[getz5]: a real *5*-field [Record] (Example 8's
    3-field [point3] grown further), recognized via [RealIR.v]'s
    genuinely N-ary [RRecordN]/[RProjN] -- replacing [RRecord3]'s own
    one-arity-at-a-time pattern, and along the way fixing a real gap
    the 2-field case had (`RealJson.v`'s own header on this).

    [clamp_nonneg] below is not invented for this file: it is exactly
    what was typed into a throwaway [.v] file and run through
    [coqc]/[Extraction Language JSON] during this session, to find out
    what Coq's own extraction backend really emits (see [RealIR.v]'s
    header for the two complications that experiment found). The
    captured JSON is reproduced in the comment above [clamp_nonneg_ir]
    below so the encoding can be checked by eye against the real
    output, not just trusted. *)

From Coq Require Import ZArith String List Bool Lia.
Import ListNotations.
Require Import Lang.
Require Import PyLang.
Require Import Translate.
Require Import Json.
Require Import PyPrint.
Require Import RealIR.
Require Import RealJson.
Open Scope Z_scope.
Open Scope string_scope.

(** The real, human-written Coq this example starts from: *)
Definition clamp_nonneg (a b : Z) : Z :=
  if Z.ltb a 0 then b else a.

(** What [coqc]/[Extraction Language JSON] (with no OCaml-targeting
    realizer loaded -- see RealIR.v's header) actually emitted for it,
    captured verbatim during this session:

    [[
    {
      "what": "decl:term", "name": "clamp_nonneg",
      "type": { ... Z -> Z -> Z ... },
      "value": {
        "what": "expr:lambda", "argnames": ["a", "b"],
        "body": {
          "what": "expr:case",
          "expr": {
            "what": "expr:apply",
            "func": { "what": "expr:global", "name": "ltb" },
            "args": [
              { "what": "expr:rel", "name": "a" },
              { "what": "expr:constructor", "name": "Z0", "args": [] }
            ]
          },
          "cases": [
            { "pat": {"name": "True", ...},  "body": {"what":"expr:rel","name":"b"} },
            { "pat": {"name": "False", ...}, "body": {"what":"expr:rel","name":"a"} }
          ]
        }
      }
    }
    ]]

    [clamp_nonneg_ir]'s shape below is that JSON tree, written as a
    [real_expr] term by hand (the textual-JSON-to-[real_expr] parser
    itself is the next step -- see docs/roadmap.md) -- an
    [expr:apply]/[expr:global "ltb"] over two [expr:rel]/[expr:
    constructor "Z0"] arguments becomes [RApp2 "ltb" (RRel "a") (RZLit
    0)], and the 2-case [expr:case] over [True]/[False] becomes
    [RIfBool] with the [True]-case's body first, matching the real
    JSON's case order exactly. *)
Definition clamp_nonneg_ir : real_expr :=
  RIfBool (RApp2 "ltb" (RRel "a") (RZLit 0)) (RRel "b") (RRel "a").

(** [real_eval] calls Coq's own [Z.ltb] directly (RealIR.v's header),
    so this is already a check against the real [clamp_nonneg]
    definition, not a hand reimplementation of it. *)
Example clamp_nonneg_ir_matches_real_definition :
  forall a b : Z,
    real_eval [("a", VZ a); ("b", VZ b)] clamp_nonneg_ir = Some (VZ (clamp_nonneg a b)).
Proof.
  intros a b. unfold clamp_nonneg_ir, clamp_nonneg. simpl.
  destruct (Z.ltb a 0); reflexivity.
Qed.

(** Translating into our existing, already-proven [expr] subset: *)
Definition clamp_nonneg_expr : expr :=
  match real_to_expr clamp_nonneg_ir with
  | Some e => e
  | None => EConst 0 (* unreachable: clamp_nonneg_ir is in the recognized fragment *)
  end.

Example clamp_nonneg_ir_translates :
  real_to_expr clamp_nonneg_ir = Some clamp_nonneg_expr.
Proof. reflexivity. Qed.

(** [RealIR.v]'s preservation theorem then carries the match with
    [Z.ltb]/[Z.add]/etc proved above all the way down to [eval]: *)
Example clamp_nonneg_expr_matches_real_definition :
  forall a b : Z,
    eval 10 [("a", VZ a); ("b", VZ b)] clamp_nonneg_expr = Some (VZ (clamp_nonneg a b)).
Proof.
  intros a b.
  rewrite (real_to_expr_preserves_semantics clamp_nonneg_ir clamp_nonneg_expr
             clamp_nonneg_ir_translates 10 [("a", VZ a); ("b", VZ b)] ltac:(simpl; lia)).
  apply clamp_nonneg_ir_matches_real_definition.
Qed.

Theorem clamp_nonneg_idents_valid :
  expr_idents_valid is_valid_ident clamp_nonneg_expr = true.
Proof. reflexivity. Qed.

Compute print_expr clamp_nonneg_expr.

Lemma string_app_nil_r : forall s : string, s ++ "" = s.
Proof.
  induction s as [| c s' IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Corollary clamp_nonneg_json_roundtrip :
  parse_expr_top (print_expr clamp_nonneg_expr) = Some (clamp_nonneg_expr, "").
Proof.
  unfold parse_expr_top.
  pose proof (parse_print_roundtrip clamp_nonneg_expr clamp_nonneg_idents_valid
                (String.length (print_expr clamp_nonneg_expr) + 1)
                ltac:(vm_compute; lia) "") as H.
  rewrite string_app_nil_r in H. exact H.
Qed.

Corollary clamp_nonneg_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate clamp_nonneg_expr)
      = option_map value_to_pyvalue (eval fuel rho clamp_nonneg_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

(** The real, running Python -- from a human-written [Definition],
    through Coq's own extraction JSON shape (modeled, not yet parsed
    from text), through every already-proven stage this project has:
    [translate], [Json.v]'s codec, and [PyPrint.v]. *)
Compute py_function "clamp_nonneg" ["a"; "b"] (translate clamp_nonneg_expr).

(** Run for real:

    [[
    >>> clamp_nonneg(-5, 7)
    7
    >>> clamp_nonneg(5, 7)
    5
    ]]
*)

(** Everything above recognized only [clamp_nonneg]'s *body* -- the
    real captured JSON's outer [decl:term]/[expr:lambda] wrapper and
    its [argnames: ["a", "b"]] were supplied by hand at each call site
    above ([eval [("a", ...); ("b", ...)] ...], [py_function
    "clamp_nonneg" ["a"; "b"] ...]). [RealIR.v]'s [real_decl] now
    recognizes that outer wrapper too, so the same two argument names
    the real JSON actually carries drive both sides directly: *)
Definition clamp_nonneg_decl : real_decl := mk_real_decl ["a"; "b"] clamp_nonneg_ir.

Example clamp_nonneg_decl_matches_real_definition :
  forall a b : Z,
    real_decl_eval clamp_nonneg_decl [VZ a; VZ b] = Some (VZ (clamp_nonneg a b)).
Proof.
  intros a b. unfold real_decl_eval, clamp_nonneg_decl. simpl.
  apply clamp_nonneg_ir_matches_real_definition.
Qed.

Example clamp_nonneg_decl_translates :
  real_decl_to_expr clamp_nonneg_decl = Some clamp_nonneg_expr.
Proof. reflexivity. Qed.

Corollary clamp_nonneg_decl_translation_correct :
  forall a b : Z,
    eval 10 [("a", VZ a); ("b", VZ b)] clamp_nonneg_expr
      = real_decl_eval clamp_nonneg_decl [VZ a; VZ b].
Proof.
  intros a b.
  rewrite (real_decl_to_expr_preserves_semantics clamp_nonneg_decl clamp_nonneg_expr
             clamp_nonneg_decl_translates 10 [VZ a; VZ b] [("a", VZ a); ("b", VZ b)]
             ltac:(simpl; lia) eq_refl).
  reflexivity.
Qed.

(** The same generated Python as before -- now with [py_function]'s
    parameter list read straight off [clamp_nonneg_decl.(rd_argnames)]
    instead of retyped by hand. *)
Compute py_function "clamp_nonneg" clamp_nonneg_decl.(rd_argnames) (translate clamp_nonneg_expr).

(* ----------------------------------------------------------------- *)
(** * A second example: a real list pattern match *)

(** Another genuine, human-written Coq definition, also run through
    [coqc]/[Extraction Language JSON] during this session: *)
Definition head_or_zero (l : list Z) : Z :=
  match l with
  | nil => 0
  | x :: _ => x
  end.

(** What Coq's real extraction emitted for it, captured verbatim:

    [[
    {
      "what": "decl:term", "name": "head_or_zero",
      "type": { ... list z -> z ... },
      "value": {
        "what": "expr:lambda", "argnames": ["l"],
        "body": {
          "what": "expr:case",
          "expr": { "what": "expr:rel", "name": "l" },
          "cases": [
            { "pat": {"name": "Nil", "argnames": []},
              "body": {"what":"expr:constructor","name":"Z0","args":[]} },
            { "pat": {"name": "Cons", "argnames": ["x", "_"]},
              "body": {"what":"expr:rel","name":"x"} }
          ]
        }
      }
    }
    ]]

    -- an [expr:case] over [l] with [Nil]/[Cons] patterns (in that
    order, matching [RealIR.v]'s [RListMatch]'s [nilcase]-then-
    [conscase] argument order exactly), [RListMatch]'s own [hd]/[tl]
    binder names taken directly from the real [Cons] pattern's
    [argnames]. *)
Definition head_or_zero_ir : real_expr :=
  RListMatch (RRel "l") (RZLit 0) "x" "_" (RRel "x").

Example head_or_zero_ir_matches_real_definition :
  forall l : list Z,
    real_eval [("l", VList (map VZ l))] head_or_zero_ir = Some (VZ (head_or_zero l)).
Proof. intro l. destruct l as [| x xs]; reflexivity. Qed.

Definition head_or_zero_expr : expr :=
  match real_to_expr head_or_zero_ir with
  | Some e => e
  | None => EConst 0 (* unreachable: head_or_zero_ir is in the recognized fragment *)
  end.

Example head_or_zero_ir_translates :
  real_to_expr head_or_zero_ir = Some head_or_zero_expr.
Proof. reflexivity. Qed.

Example head_or_zero_expr_matches_real_definition :
  forall l : list Z,
    eval 10 [("l", VList (map VZ l))] head_or_zero_expr = Some (VZ (head_or_zero l)).
Proof.
  intro l.
  rewrite (real_to_expr_preserves_semantics head_or_zero_ir head_or_zero_expr
             head_or_zero_ir_translates 10 [("l", VList (map VZ l))] ltac:(simpl; lia)).
  apply head_or_zero_ir_matches_real_definition.
Qed.

Theorem head_or_zero_idents_valid :
  expr_idents_valid is_valid_ident head_or_zero_expr = true.
Proof. reflexivity. Qed.

Compute print_expr head_or_zero_expr.

Corollary head_or_zero_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate head_or_zero_expr)
      = option_map value_to_pyvalue (eval fuel rho head_or_zero_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

(** Lists render as nested Python tuples, the same as every other list
    example in this project (see PyPrint.v's comment on [PListMatch]). *)
Compute py_function "head_or_zero" ["l"] (translate head_or_zero_expr).

(** Run for real:

    [[
    >>> head_or_zero((3, (4, (5, ()))))
    3
    >>> head_or_zero(())
    0
    ]]
*)

(* ----------------------------------------------------------------- *)
(** * A third example: real pair construction and projection *)

(** A third genuine, human-written Coq definition, also run through
    [coqc]/[Extraction Language JSON] during this session: *)
Definition swap_pair (p : Z * Z) : Z * Z := (snd p, fst p).

(** What Coq's real extraction emitted for it, captured verbatim:

    [[
    {
      "what": "decl:term", "name": "swap_pair",
      "type": { ... (z * z) -> (z * z) ... },
      "value": {
        "what": "expr:lambda", "argnames": ["p"],
        "body": {
          "what": "expr:constructor", "name": "Pair",
          "args": [
            { "what": "expr:apply",
              "func": {"what":"expr:global","name":"snd"},
              "args": [{"what":"expr:rel","name":"p"}] },
            { "what": "expr:apply",
              "func": {"what":"expr:global","name":"fst"},
              "args": [{"what":"expr:rel","name":"p"}] }
          ]
        }
      }
    }
    ]]

    -- pair construction is an [expr:constructor "Pair"] with 2 args
    ([RPair]'s own shape exactly), and [fst]/[snd] are plain unary
    [expr:apply]/[expr:global] calls, the same shape [negb] already
    had -- [RealIR.v]'s [RApp1] simply grew two more recognized names,
    not a new constructor. *)
Definition swap_pair_ir : real_expr :=
  RPair (RApp1 "snd" (RRel "p")) (RApp1 "fst" (RRel "p")).

Example swap_pair_ir_matches_real_definition :
  forall a b : Z,
    real_eval [("p", VPair (VZ a) (VZ b))] swap_pair_ir = Some (VPair (VZ b) (VZ a)).
Proof. reflexivity. Qed.

Definition swap_pair_expr : expr :=
  match real_to_expr swap_pair_ir with
  | Some e => e
  | None => EConst 0 (* unreachable: swap_pair_ir is in the recognized fragment *)
  end.

Example swap_pair_ir_translates :
  real_to_expr swap_pair_ir = Some swap_pair_expr.
Proof. reflexivity. Qed.

Example swap_pair_expr_matches_real_definition :
  forall a b : Z,
    eval 10 [("p", VPair (VZ a) (VZ b))] swap_pair_expr = Some (VPair (VZ b) (VZ a)).
Proof.
  intros a b.
  rewrite (real_to_expr_preserves_semantics swap_pair_ir swap_pair_expr
             swap_pair_ir_translates 10 [("p", VPair (VZ a) (VZ b))] ltac:(simpl; lia)).
  apply swap_pair_ir_matches_real_definition.
Qed.

Theorem swap_pair_idents_valid :
  expr_idents_valid is_valid_ident swap_pair_expr = true.
Proof. reflexivity. Qed.

Compute print_expr swap_pair_expr.

Corollary swap_pair_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate swap_pair_expr)
      = option_map value_to_pyvalue (eval fuel rho swap_pair_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

Compute py_function "swap_pair" ["p"] (translate swap_pair_expr).

(** Run for real:

    [[
    >>> swap_pair((3, 7))
    (7, 3)
    ]]
*)

(* ----------------------------------------------------------------- *)
(** * A fourth example: a real two-field Record *)

(** A fourth genuine, human-written Coq definition, also run through
    [coqc]/[Extraction Language JSON] during this session: *)
Record point := mkpoint { px : Z; py : Z }.

Definition flip_point (p : point) : point := mkpoint (py p) (px p).

(** What Coq's real extraction emitted for it, captured verbatim
    (abbreviated -- [point]'s own [decl:ind] declares [Mkpoint] with 2
    [z] fields, unremarkable and omitted here):

    [[
    {
      "what": "decl:term", "name": "flip_point",
      "type": { ... point -> point ... },
      "value": {
        "what": "expr:lambda", "argnames": ["p"],
        "body": {
          "what": "expr:constructor", "name": "Mkpoint",
          "args": [
            { "what": "expr:case",
              "expr": {"what":"expr:rel","name":"p"},
              "cases": [
                { "pat": {"name":"Mkpoint","argnames":["_","py"]},
                  "body": {"what":"expr:rel","name":"py"} }
              ] },
            { "what": "expr:case",
              "expr": {"what":"expr:rel","name":"p"},
              "cases": [
                { "pat": {"name":"Mkpoint","argnames":["px","_"]},
                  "body": {"what":"expr:rel","name":"px"} }
              ] }
          ]
        }
      }
    }
    ]]

    -- a [Record]'s own constructor ([Mkpoint]) builds exactly like
    [pair] (a 2-arg [expr:constructor], [RPair]'s existing shape,
    regardless of the constructor's name), while each field *access*
    ([py p]/[px p]) is a 1-case [expr:case] on that same constructor
    binding one field to a real name and the other to ["_"] -- exactly
    [RProj2]/[RProj1]'s shape (see [RealIR.v]'s header for why a
    [Record] is treated as a plain product here, not given its own
    keyed representation). *)
Definition flip_point_ir : real_expr :=
  RPair (RProj2 (RRel "p")) (RProj1 (RRel "p")).

Example flip_point_ir_matches_real_definition :
  forall a b : Z,
    real_eval [("p", VPair (VZ a) (VZ b))] flip_point_ir = Some (VPair (VZ b) (VZ a)).
Proof. reflexivity. Qed.

Definition flip_point_expr : expr :=
  match real_to_expr flip_point_ir with
  | Some e => e
  | None => EConst 0 (* unreachable: flip_point_ir is in the recognized fragment *)
  end.

Example flip_point_ir_translates :
  real_to_expr flip_point_ir = Some flip_point_expr.
Proof. reflexivity. Qed.

Example flip_point_expr_matches_real_definition :
  forall a b : Z,
    eval 10 [("p", VPair (VZ a) (VZ b))] flip_point_expr = Some (VPair (VZ b) (VZ a)).
Proof.
  intros a b.
  rewrite (real_to_expr_preserves_semantics flip_point_ir flip_point_expr
             flip_point_ir_translates 10 [("p", VPair (VZ a) (VZ b))] ltac:(simpl; lia)).
  apply flip_point_ir_matches_real_definition.
Qed.

Theorem flip_point_idents_valid :
  expr_idents_valid is_valid_ident flip_point_expr = true.
Proof. reflexivity. Qed.

Compute print_expr flip_point_expr.

Corollary flip_point_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate flip_point_expr)
      = option_map value_to_pyvalue (eval fuel rho flip_point_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

(** Coq's [Record] becomes a plain Python tuple on the generated side,
    the same as a tuple [point] would have -- the field *names* were
    only ever a source-level convenience, not part of the runtime
    value, on either side of this pipeline. *)
Compute py_function "flip_point" ["p"] (translate flip_point_expr).

(** Run for real:

    [[
    >>> flip_point((3, 7))
    (7, 3)
    ]]
*)

(* ----------------------------------------------------------------- *)
(** * A fifth example: the project's own physics, written naturally *)

(** A fifth genuine, human-written Coq definition -- this one not
    arbitrary, but the natural, source-level sibling of this project's
    own [landed_expr] (Kinematics.v Example 2: "has the projectile
    reached or passed ground level while still moving downward?"),
    written the way a human actually writes it ([&&], not [EAnd]):
    also run through [coqc]/[Extraction Language JSON] during this
    session. *)
Definition landed_natural (x v : Z) : bool :=
  andb (Z.leb x 0) (Z.ltb v 0).

(** What Coq's real extraction emitted for it, captured verbatim --
    and a genuine surprise, found by direct experiment, not assumed:
    [andb] does *not* extract as a named call the way [fst]/[negb] do.
    [andb]'s own definition is already exactly a 2-case boolean match
    ([match a with true => b | false => false end]), small enough that
    extraction inlines it on the spot, so [andb (Z.leb x 0) (Z.ltb v
    0)] shows up as an [expr:case] on [leb x 0] directly, not as an
    [expr:apply] of [expr:global "andb"]:

    [[
    {
      "what": "decl:term", "name": "landed_natural",
      "type": { ... z -> z -> bool ... },
      "value": {
        "what": "expr:lambda", "argnames": ["x", "v"],
        "body": {
          "what": "expr:case",
          "expr": {
            "what": "expr:apply",
            "func": {"what":"expr:global","name":"leb"},
            "args": [{"what":"expr:rel","name":"x"},
                     {"what":"expr:constructor","name":"Z0","args":[]}]
          },
          "cases": [
            { "pat": {"name":"True","argnames":[]},
              "body": {
                "what": "expr:apply",
                "func": {"what":"expr:global","name":"ltb"},
                "args": [{"what":"expr:rel","name":"v"},
                         {"what":"expr:constructor","name":"Z0","args":[]}]
              } },
            { "pat": {"name":"False","argnames":[]},
              "body": {"what":"expr:constructor","name":"False","args":[]} }
          ]
        }
      }
    }
    ]]

    -- so a recognizer that only looks for a named [andb]/[orb] call
    (as [RealIR.v]'s [RApp2] does) would never actually fire on [&&]/
    [||] written at the Coq source level; it only applies to a [bool]
    value already sitting in a variable. The *correctly* recognized
    shape for [andb c1 c2] is [RIfBool c1 c2 (RBoolLit false)] --
    exactly [andb]'s own definition, encoded directly: *)
Definition landed_natural_ir : real_expr :=
  RIfBool (RApp2 "leb" (RRel "x") (RZLit 0))
          (RApp2 "ltb" (RRel "v") (RZLit 0))
          (RBoolLit false).

Example landed_natural_ir_matches_real_definition :
  forall x v : Z,
    real_eval [("x", VZ x); ("v", VZ v)] landed_natural_ir
      = Some (VBool (landed_natural x v)).
Proof.
  intros x v. unfold landed_natural_ir, landed_natural. simpl.
  destruct (Z.leb x 0); destruct (Z.ltb v 0); reflexivity.
Qed.

Definition landed_natural_expr : expr :=
  match real_to_expr landed_natural_ir with
  | Some e => e
  | None => EConst 0 (* unreachable: landed_natural_ir is in the recognized fragment *)
  end.

Example landed_natural_ir_translates :
  real_to_expr landed_natural_ir = Some landed_natural_expr.
Proof. reflexivity. Qed.

Example landed_natural_expr_matches_real_definition :
  forall x v : Z,
    eval 10 [("x", VZ x); ("v", VZ v)] landed_natural_expr
      = Some (VBool (landed_natural x v)).
Proof.
  intros x v.
  rewrite (real_to_expr_preserves_semantics landed_natural_ir landed_natural_expr
             landed_natural_ir_translates 10 [("x", VZ x); ("v", VZ v)] ltac:(simpl; lia)).
  apply landed_natural_ir_matches_real_definition.
Qed.

Theorem landed_natural_idents_valid :
  expr_idents_valid is_valid_ident landed_natural_expr = true.
Proof. reflexivity. Qed.

Compute print_expr landed_natural_expr.

Corollary landed_natural_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate landed_natural_expr)
      = option_map value_to_pyvalue (eval fuel rho landed_natural_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

(** The generated Python -- an [if]/[else] rather than a Python [and],
    tracking the real extracted shape exactly rather than the surface
    [andb] call; compare Kinematics.v's own [landed_expr], which (built
    directly as an [EAnd]) renders as a plain [and] instead -- two
    different routes to the same boolean, both proven correct against
    their own source. *)
Compute py_function "landed_natural" ["x"; "v"] (translate landed_natural_expr).

(** Run for real:

    [[
    >>> landed_natural(-1, -3)
    True
    >>> landed_natural(5, -3)
    False
    >>> landed_natural(-1, 3)
    False
    ]]
*)

(* ----------------------------------------------------------------- *)
(** * A sixth example: a real self-recursive Fixpoint *)

(** A sixth, genuinely recursive definition -- "does this list of
    booleans contain a [true] anywhere?" -- also run through [coqc]/
    [Extraction Language JSON] during this session. *)
Fixpoint any_true (l : list bool) : bool :=
  match l with
  | nil => false
  | b :: rest => orb b (any_true rest)
  end.

(** What Coq's real extraction emitted for it, captured verbatim: one
    [decl:fixgroup] wrapping a single [fixgroup:item] named
    ["any_true"], whose own [value] is the familiar [expr:lambda]/
    [argnames] wrapper. [orb]'s own definition inlines on the spot the
    same way [andb]'s already does (this file's fifth example), so the
    [Cons] case is a 2-case [expr:case] on [b], not a named [orb]
    call -- and the recursive call in its [False] branch is an
    ordinary [expr:apply] of [expr:global "any_true"], the function's
    *own* name, indistinguishable by shape alone from an unrelated
    named call (see RealIR.v's header on [RSelf] for why):

    [[
    { "what": "decl:fixgroup", "fixlist": [
      { "what": "fixgroup:item", "name": "any_true",
        "type": { ... list bool -> bool ... },
        "value": {
          "what": "expr:lambda", "argnames": ["l"],
          "body": {
            "what": "expr:case",
            "expr": {"what":"expr:rel","name":"l"},
            "cases": [
              { "pat": {"what":"pat:constructor","name":"Nil","argnames":[]},
                "body": {"what":"expr:constructor","name":"False","args":[]} },
              { "pat": {"what":"pat:constructor","name":"Cons","argnames":["b","rest"]},
                "body": {
                  "what": "expr:case",
                  "expr": {"what":"expr:rel","name":"b"},
                  "cases": [
                    { "pat": {"what":"pat:constructor","name":"True","argnames":[]},
                      "body": {"what":"expr:constructor","name":"True","args":[]} },
                    { "pat": {"what":"pat:constructor","name":"False","argnames":[]},
                      "body": {
                        "what": "expr:apply",
                        "func": {"what":"expr:global","name":"any_true"},
                        "args": [{"what":"expr:rel","name":"rest"}]
                      } }
                  ]
                } }
            ]
          }
        } } ] }
    ]]

    [any_true_ir] is that [fixgroup:item]'s body, written by hand: the
    outer [expr:case] on [l] becomes [RListMatch]; the inner one on
    [b], inlined [orb], becomes [RIfBool] exactly the way [andb]'s own
    inlining already does (the fifth example's [RIfBool c1 c2
    (RBoolLit false)] pattern, mirrored here as [RIfBool c1 (RBoolLit
    true) c2]); and the recursive [expr:apply]/[expr:global
    "any_true"] becomes [RSelf] -- it calls the fixgroup's own
    declared name, not an unrelated intrinsic. *)
Definition any_true_ir : real_expr :=
  RListMatch (RRel "l") (RBoolLit false) "b" "rest"
    (RIfBool (RRel "b") (RBoolLit true) (RSelf (RRel "rest"))).

Definition any_true_decl : real_fix_decl := mk_real_fix_decl "any_true" "l" any_true_ir.

Definition any_true_expr : expr :=
  match real_fix_decl_to_expr any_true_decl with
  | Some e => e
  | None => EConst 0 (* unreachable: any_true_decl is in the recognized fragment *)
  end.

Example any_true_decl_translates :
  real_fix_decl_to_expr any_true_decl = Some any_true_expr.
Proof. reflexivity. Qed.

Theorem any_true_idents_valid :
  expr_idents_valid is_valid_ident any_true_expr = true.
Proof. reflexivity. Qed.

(** Checked against the real [any_true] the same way Kinematics.v's
    own [ERec] example (Example 7, [fall_until_landed_concrete]) is:
    a concrete run, with fuel comfortably more than this particular
    list's length needs -- not a universally-quantified theorem, for
    the reason RealIR.v's header on [real_fix_decl] explains. *)
Example any_true_expr_matches_real_definition :
  eval 10 [] (EApp any_true_expr (ECons (EBool false) (ECons (EBool false) (ECons (EBool true) ENil))))
    = Some (VBool (any_true [false; false; true])).
Proof. reflexivity. Qed.

Compute print_expr (EApp any_true_expr (ECons (EBool false) (ECons (EBool false) (ECons (EBool true) ENil)))).

Corollary any_true_json_roundtrip :
  parse_expr_top (print_expr (EApp any_true_expr (ECons (EBool false) (ECons (EBool false) (ECons (EBool true) ENil)))))
    = Some (EApp any_true_expr (ECons (EBool false) (ECons (EBool false) (ECons (EBool true) ENil))), "").
Proof.
  unfold parse_expr_top.
  pose proof (parse_print_roundtrip
                (EApp any_true_expr (ECons (EBool false) (ECons (EBool false) (ECons (EBool true) ENil))))
                any_true_idents_valid
                (String.length (print_expr (EApp any_true_expr
                  (ECons (EBool false) (ECons (EBool false) (ECons (EBool true) ENil))))) + 1)
                ltac:(vm_compute; lia) "") as H.
  rewrite string_app_nil_r in H. exact H.
Qed.

Corollary any_true_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate any_true_expr)
      = option_map value_to_pyvalue (eval fuel rho any_true_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

(** The generated Python: the same walrus-self-reference recursive
    closure [fall_until_landed]'s own generated Python already uses
    (PyPrint.v's [PRec] comment), now reached from a real, captured
    [Fixpoint] instead of a hand-built [ERec] -- applied immediately to
    a fresh parameter [l], unlike [fall_until_landed] (which still
    needs ["a"]/["dt"] closed over *before* it can be called on a
    state), so this one is callable directly, in a single step. *)
Compute py_function "any_true" ["l"] (translate (EApp any_true_expr (EVar "l"))).

(** Run for real:

    [[
    >>> any_true((False, (False, (True, ()))))
    True
    ]]
*)

(* ----------------------------------------------------------------- *)
(** * A seventh example: a real 2-case sum *)

(** A seventh, genuine definition over [Z + Z] -- Coq's own 2-case
    sum type, [Datatypes.sum] -- also run through [coqc]/[Extraction
    Language JSON] during this session. *)
Definition classify (s : Z + Z) : Z :=
  match s with
  | inl a => a
  | inr b => 0 - b
  end.

(** What Coq's real extraction emitted for it, captured verbatim: a
    2-case [expr:case] on [s], each [pat:constructor] ([Inl]/[Inr])
    carrying exactly one payload argument -- the same shape
    [RListMatch]'s own [Nil]/[Cons] match already has, and lines up
    directly with [Lang.v]'s own [EInl]/[EInr]/[ECase] (see RealIR.v's
    header on [RCase] for why [option]'s [None]/[Some] would *not*
    line up the same way):

    [[
    { "what": "decl:term", "name": "classify",
      "type": { ... z + z -> z ... },
      "value": {
        "what": "expr:lambda", "argnames": ["s"],
        "body": {
          "what": "expr:case",
          "expr": {"what":"expr:rel","name":"s"},
          "cases": [
            { "pat": {"what":"pat:constructor","name":"Inl","argnames":["a"]},
              "body": {"what":"expr:rel","name":"a"} },
            { "pat": {"what":"pat:constructor","name":"Inr","argnames":["b"]},
              "body": {
                "what": "expr:apply",
                "func": {"what":"expr:global","name":"sub"},
                "args": [{"what":"expr:constructor","name":"Z0","args":[]},
                         {"what":"expr:rel","name":"b"}]
              } }
          ]
        }
      } }
    ]]

    [classify_ir] is that JSON tree, written by hand: the [expr:case]
    becomes [RCase], and [0 - b] (plain [Z.sub], extracted cleanly as
    ["sub"] this time -- no "add"/"add0"-style disambiguation here)
    becomes [RApp2 "sub" (RZLit 0) (RRel "b")], unchanged from how
    [RApp2] already recognizes it. *)
Definition classify_ir : real_expr :=
  RCase (RRel "s") "a" (RRel "a") "b" (RApp2 "sub" (RZLit 0) (RRel "b")).

(** [real_eval] calls Coq's own [Z.sub] directly (RealIR.v's header),
    so this is already a check against the real [classify] definition
    -- [s] quoted into a [value] the same way every other example's
    arguments already are, [VInl]/[VInr] standing in for [inl]/[inr]. *)
Example classify_ir_matches_real_definition :
  forall s : Z + Z,
    real_eval [("s", match s with inl a => VInl (VZ a) | inr b => VInr (VZ b) end)] classify_ir
      = Some (VZ (classify s)).
Proof. intros [a | b]; reflexivity. Qed.

Definition classify_expr : expr :=
  match real_to_expr classify_ir with
  | Some e => e
  | None => EConst 0 (* unreachable: classify_ir is in the recognized fragment *)
  end.

Example classify_ir_translates :
  real_to_expr classify_ir = Some classify_expr.
Proof. reflexivity. Qed.

Example classify_expr_matches_real_definition :
  forall s : Z + Z,
    eval 10 [("s", match s with inl a => VInl (VZ a) | inr b => VInr (VZ b) end)] classify_expr
      = Some (VZ (classify s)).
Proof.
  intros s.
  rewrite (real_to_expr_preserves_semantics classify_ir classify_expr
             classify_ir_translates 10
             [("s", match s with inl a => VInl (VZ a) | inr b => VInr (VZ b) end)]
             ltac:(simpl; lia)).
  apply classify_ir_matches_real_definition.
Qed.

Theorem classify_idents_valid :
  expr_idents_valid is_valid_ident classify_expr = true.
Proof. reflexivity. Qed.

Compute print_expr classify_expr.

Corollary classify_json_roundtrip :
  parse_expr_top (print_expr classify_expr) = Some (classify_expr, "").
Proof.
  unfold parse_expr_top.
  pose proof (parse_print_roundtrip classify_expr classify_idents_valid
                (String.length (print_expr classify_expr) + 1)
                ltac:(vm_compute; lia) "") as H.
  rewrite string_app_nil_r in H. exact H.
Qed.

Corollary classify_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate classify_expr)
      = option_map value_to_pyvalue (eval fuel rho classify_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

(** The generated Python: [s] is a tagged 2-tuple, [("inl", v)] or
    [("inr", v)] ([PyPrint.v]'s comment on [PInl]/[PInr]/[PCase]), the
    same encoding [Kinematics.v]'s own Example 11 already uses. *)
Compute py_function "classify" ["s"] (translate classify_expr).

(** Run for real:

    [[
    >>> classify(("inl", 5))
    5
    >>> classify(("inr", 5))
    -5
    ]]
*)

(* ----------------------------------------------------------------- *)
(** * An eighth example: a real 3-field Record *)

(** An eighth genuine, human-written Coq definition -- Example 4's
    [point] grown a third field, and its own [flip_point] grown to
    swap the two outer fields while keeping the middle one fixed --
    also run through [coqc]/[Extraction Language JSON] during this
    session: *)
Record point3 := mkpoint3 { px3 : Z; py3 : Z; pz3 : Z }.

Definition swap_xz (p : point3) : point3 := mkpoint3 (pz3 p) (py3 p) (px3 p).

(** What Coq's real extraction emitted for it, captured verbatim
    (abbreviated -- [point3]'s own [decl:ind] declares [Mkpoint3] with
    3 [z] fields, unremarkable and omitted here): construction is now
    a 3-arg [expr:constructor] (Example 4's [Mkpoint] shape, just with
    one more argument), and each access is still a 1-case [expr:case]
    with [argnames] binding exactly the accessed field to a real name,
    the *other two* to ["_"]:

    [[
    {
      "what": "decl:term", "name": "swap_xz",
      "type": { ... point3 -> point3 ... },
      "value": {
        "what": "expr:lambda", "argnames": ["p"],
        "body": {
          "what": "expr:constructor", "name": "Mkpoint3",
          "args": [
            { "what": "expr:case", "expr": {"what":"expr:rel","name":"p"},
              "cases": [{"pat": {"name":"Mkpoint3","argnames":["_","_","pz3"]},
                         "body": {"what":"expr:rel","name":"pz3"}}] },
            { "what": "expr:case", "expr": {"what":"expr:rel","name":"p"},
              "cases": [{"pat": {"name":"Mkpoint3","argnames":["_","py3","_"]},
                         "body": {"what":"expr:rel","name":"py3"}}] },
            { "what": "expr:case", "expr": {"what":"expr:rel","name":"p"},
              "cases": [{"pat": {"name":"Mkpoint3","argnames":["px3","_","_"]},
                         "body": {"what":"expr:rel","name":"px3"}}] }
          ]
        }
      }
    }
    ]]

    -- [swap_xz_ir] is that JSON tree, written by hand: [Mkpoint3]'s
    3-arg construction becomes [RealIR.v]'s new [RRecord3], and each
    access becomes [RProj3_3]/[RProj3_2]/[RProj3_1] respectively (see
    [RealIR.v]'s header on why a 3-field [Record] is modeled as the
    *nested pair* [EPair e1 (EPair e2 e3)] a human would write by hand
    to work around [ERecord]'s 2-field cap, not [ERecordN]). *)
Definition swap_xz_ir : real_expr :=
  RRecord3 (RProj3_3 (RRel "p")) (RProj3_2 (RRel "p")) (RProj3_1 (RRel "p")).

Example swap_xz_ir_matches_real_definition :
  forall a b c : Z,
    real_eval [("p", VPair (VZ a) (VPair (VZ b) (VZ c)))] swap_xz_ir
      = Some (VPair (VZ c) (VPair (VZ b) (VZ a))).
Proof. reflexivity. Qed.

Definition swap_xz_expr : expr :=
  match real_to_expr swap_xz_ir with
  | Some e => e
  | None => EConst 0 (* unreachable: swap_xz_ir is in the recognized fragment *)
  end.

Example swap_xz_ir_translates :
  real_to_expr swap_xz_ir = Some swap_xz_expr.
Proof. reflexivity. Qed.

Example swap_xz_expr_matches_real_definition :
  forall a b c : Z,
    eval 10 [("p", VPair (VZ a) (VPair (VZ b) (VZ c)))] swap_xz_expr
      = Some (VPair (VZ c) (VPair (VZ b) (VZ a))).
Proof.
  intros a b c.
  rewrite (real_to_expr_preserves_semantics swap_xz_ir swap_xz_expr
             swap_xz_ir_translates 10 [("p", VPair (VZ a) (VPair (VZ b) (VZ c)))]
             ltac:(simpl; lia)).
  apply swap_xz_ir_matches_real_definition.
Qed.

Theorem swap_xz_idents_valid :
  expr_idents_valid is_valid_ident swap_xz_expr = true.
Proof. reflexivity. Qed.

Compute print_expr swap_xz_expr.

Corollary swap_xz_json_roundtrip :
  parse_expr_top (print_expr swap_xz_expr) = Some (swap_xz_expr, "").
Proof.
  unfold parse_expr_top.
  pose proof (parse_print_roundtrip swap_xz_expr swap_xz_idents_valid
                (String.length (print_expr swap_xz_expr) + 1)
                ltac:(vm_compute; lia) "") as H.
  rewrite string_app_nil_r in H. exact H.
Qed.

Corollary swap_xz_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate swap_xz_expr)
      = option_map value_to_pyvalue (eval fuel rho swap_xz_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

(** The generated Python: the same nested-tuple shape [flip_point]'s
    own 2-field version already renders, one level deeper. *)
Compute py_function "swap_xz" ["p"] (translate swap_xz_expr).

(** Run for real:

    [[
    >>> swap_xz((1, (2, 3)))
    (3, (2, 1))
    ]]
*)

(* ----------------------------------------------------------------- *)
(** * A ninth example: a real, genuinely mutually-recursive Fixpoint group *)

(** [any_true] above is self-recursive (one [Fixpoint], calling only
    itself); [alt_from_true]/[alt_from_false] -- "does this boolean
    list alternate, starting from [true]?" -- is the real thing
    [any_true]'s own header already flagged as not yet modeled: *two*
    functions, each calling the *other*, also run through [coqc]/
    [Extraction Language JSON] during this session. *)
Fixpoint alt_from_true (l : list bool) : bool :=
  match l with
  | nil => true
  | b :: rest => if b then alt_from_false rest else false
  end
with alt_from_false (l : list bool) : bool :=
  match l with
  | nil => true
  | b :: rest => if b then false else alt_from_true rest
  end.

(** What Coq's real extraction emitted for it, captured verbatim: one
    [decl:fixgroup], now with *two* [fixgroup:item]s in its [fixlist]
    (confirmed directly -- a real [decl:fixgroup]'s own ["name"]
    field is [null] for a genuine multi-member group, so there is no
    group-level name to key off, only each member's own). Each
    member's recursive call -- [alt_from_true]'s call to
    [alt_from_false], and vice versa -- is an ordinary [expr:apply] of
    [expr:global <sibling's name>], the exact same shape a self-call
    ([any_true]) or an unrelated intrinsic call would have,
    distinguishable only by knowing the *whole group's* declared
    names (confirmed directly; [RealIR.v]'s [RCall]/[RealJson.v]'s
    [decl_fixgroup_of_json] is the finding this motivated):

    [[
    { "what": "decl:fixgroup", "fixlist": [
      { "what": "fixgroup:item", "name": "alt_from_true",
        "value": { "what": "expr:lambda", "argnames": ["l"],
          "body": { "what": "expr:case",
            "expr": {"what":"expr:rel","name":"l"},
            "cases": [
              { "pat": {"name":"Nil","argnames":[]},
                "body": {"what":"expr:constructor","name":"True","args":[]} },
              { "pat": {"name":"Cons","argnames":["b","rest"]},
                "body": { "what": "expr:case",
                  "expr": {"what":"expr:rel","name":"b"},
                  "cases": [
                    { "pat": {"name":"True","argnames":[]},
                      "body": { "what": "expr:apply",
                        "func": {"what":"expr:global","name":"alt_from_false"},
                        "args": [{"what":"expr:rel","name":"rest"}] } },
                    { "pat": {"name":"False","argnames":[]},
                      "body": {"what":"expr:constructor","name":"False","args":[]} }
                  ] } } ] } } },
      { "what": "fixgroup:item", "name": "alt_from_false",
        "value": { "what": "expr:lambda", "argnames": ["l"],
          "body": { (* symmetric: True-case recurses via "alt_from_true" *) } } }
    ] }
    ]]

    [alt_from_true_ir]/[alt_from_false_ir] below are those two
    [fixgroup:item]s' bodies, written by hand: each outer [expr:case]
    on [l] becomes [RListMatch], the inner one on [b] becomes
    [RIfBool], and each recursive [expr:apply]/[expr:global
    <sibling>] becomes [RCall <sibling> ...] -- calling the *other*
    group member, not [RSelf] (neither function ever calls itself
    directly). *)
Definition alt_from_true_ir : real_expr :=
  RListMatch (RRel "l") (RBoolLit true) "b" "rest"
    (RIfBool (RRel "b") (RCall "alt_from_false" (RRel "rest")) (RBoolLit false)).

Definition alt_from_false_ir : real_expr :=
  RListMatch (RRel "l") (RBoolLit true) "b" "rest"
    (RIfBool (RRel "b") (RBoolLit false) (RCall "alt_from_true" (RRel "rest"))).

Definition alt_from_true_false_decl : real_fix_group_decl :=
  mk_real_fix_group_decl
    [("alt_from_true", "l", alt_from_true_ir);
     ("alt_from_false", "l", alt_from_false_ir)].

(** Translating into our existing, already-proven [expr] subset:
    [real_fix_group_decl_to_expr] lands on [Lang.v]'s [ERecGroup],
    already proven there -- nothing new needed below this line. *)
Definition alt_from_true_false_expr : expr :=
  match real_fix_group_decl_to_expr alt_from_true_false_decl with
  | Some e => e
  | None => EConst 0 (* unreachable: the decl above is in the recognized fragment *)
  end.

Example alt_from_true_false_decl_translates :
  real_fix_group_decl_to_expr alt_from_true_false_decl = Some alt_from_true_false_expr.
Proof. reflexivity. Qed.

Theorem alt_from_true_false_idents_valid :
  expr_idents_valid is_valid_ident alt_from_true_false_expr = true.
Proof. reflexivity. Qed.

(** An individual member is picked out of the group with [EFieldN],
    the *same* accessor a plain multi-field record already uses
    (Kinematics.v's [bounce3_expr]/[elapsed_time_expr]) -- not a new
    selector just for recursive groups. Checked against the real
    [alt_from_true]/[alt_from_false] the same concrete-instance way
    [any_true_expr_matches_real_definition] is: [[true; false; true]]
    genuinely alternates starting from [true] ([alt_from_true] on it
    is [true]); [[true; true]] does not ([false]). *)
Example alt_from_true_expr_matches_real_definition :
  eval 20 [] (EApp (EFieldN "alt_from_true" alt_from_true_false_expr)
                (ECons (EBool true) (ECons (EBool false) (ECons (EBool true) ENil))))
    = Some (VBool (alt_from_true [true; false; true])).
Proof. reflexivity. Qed.

Example alt_from_true_expr_rejects_non_alternating :
  eval 20 [] (EApp (EFieldN "alt_from_true" alt_from_true_false_expr)
                (ECons (EBool true) (ECons (EBool true) ENil)))
    = Some (VBool (alt_from_true [true; true])).
Proof. reflexivity. Qed.

(** The *other* member, reached by [EFieldN "alt_from_false"] instead
    -- genuinely exercising the cross-call, not just the member
    reached directly: [alt_from_false]'s own body calls
    [alt_from_true] on [rest], which is the group's *other* member,
    confirming [ERecGroup]'s environment reconstruction wires up every
    sibling, not just the one named at the call site. *)
Example alt_from_false_expr_matches_real_definition :
  eval 20 [] (EApp (EFieldN "alt_from_false" alt_from_true_false_expr)
                (ECons (EBool false) (ECons (EBool true) (ECons (EBool false) ENil))))
    = Some (VBool (alt_from_false [false; true; false])).
Proof. reflexivity. Qed.

Corollary alt_from_true_false_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate alt_from_true_false_expr)
      = option_map value_to_pyvalue (eval fuel rho alt_from_true_false_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

Compute py_function "alt_from_true_false" []
  (translate alt_from_true_false_expr).

Compute py_function "alt_from_true" ["l"]
  (translate (EApp (EFieldN "alt_from_true" alt_from_true_false_expr) (EVar "l"))).

(* ------------------------------------------------------------------ *)
(** * Parsed from the real JSON text, not hand-built

    Everything above builds [alt_from_true_false_decl] by hand,
    matching the captured JSON only by eye -- the same way every other
    example in this file does. [RealJson.v]'s own
    [decl_fixgroup_of_json]/[real_fix_group_decl_of_module_json] (the
    general-N-way counterpart to [decl_fixgroup_item_of_json]/
    [real_fix_decl_of_module_json], landed alongside [RCall]) was
    never exercised on a real captured N-way module in any committed
    example before this -- closed here, for real: the literal module
    bytes [coqc] emitted (small enough, 2.7KB, to need no raised
    [ulimit] the way the Coquelicot module's 350KB did -- see
    [CoquelicotDemo.v]), run through
    [real_fix_group_decl_of_module_json], producing *the same*
    [real_fix_group_decl] [alt_from_true_false_decl] above was
    hand-built to match, checked by [vm_compute], not asserted. *)
Definition alt_from_true_module_json : string :=
  "{""what"": ""module"", ""name"": ""Main"", ""need_magic"": false, ""need_dummy"": false, ""used_modules"": [], ""declarations"": [{""what"": ""decl:ind"", ""name"": ""bool"", ""argnames"": [], ""constructors"": [{""name"": ""True"", ""argtypes"": []}, {""name"": ""False"", ""argtypes"": []}]}, {""what"": ""decl:ind"", ""name"": ""list"", ""argnames"": [""A""], ""constructors"": [{""name"": ""Nil"", ""argtypes"": []}, {""name"": ""Cons"", ""argtypes"": [{""what"": ""type:var"", ""name"": ""A""}, {""what"": ""type:glob"", ""name"": ""list"", ""args"": [{""what"": ""type:var"", ""name"": ""A""}]}]}]}, {""what"": ""decl:fixgroup"", ""fixlist"": [{""what"": ""fixgroup:item"", ""name"": ""alt_from_true"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""list"", ""args"": [{""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}]}, ""right"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""l""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""l""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Nil"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""True"", ""args"": []}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Cons"", ""argnames"": [""b"", ""rest""]}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""b""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""True"", ""argnames"": []}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""alt_from_false""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""rest""}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""False"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""False"", ""args"": []}}]}}]}}}, {""what"": ""fixgroup:item"", ""name"": ""alt_from_false"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""list"", ""args"": [{""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}]}, ""right"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""l""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""l""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Nil"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""True"", ""args"": []}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Cons"", ""argnames"": [""b"", ""rest""]}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""b""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""True"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""False"", ""args"": []}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""False"", ""argnames"": []}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""alt_from_true""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""rest""}]}}]}}]}}}]}]}".

Definition alt_from_true_group_parsed : option real_fix_group_decl :=
  real_fix_group_decl_of_module_json alt_from_true_module_json "alt_from_true".

Example alt_from_true_group_parsed_matches_hand_built :
  alt_from_true_group_parsed = Some alt_from_true_false_decl.
Proof. vm_compute. reflexivity. Qed.

(** The exact same group, found starting from its *other* member's
    name instead -- confirming [find_fixgroup_by_member_name] doesn't
    just happen to work for whichever name is listed first. *)
Example alt_from_false_group_parsed_matches_hand_built :
  real_fix_group_decl_of_module_json alt_from_true_module_json "alt_from_false"
    = Some alt_from_true_false_decl.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(** * A tenth example: a real self-recursive Fixpoint of two arguments *)

(** [any_true] (Example 6) is self-recursive but of *one* argument;
    [all_match] -- "does every element of this boolean list equal
    [target]?" -- is a real self-recursive [Fixpoint] of *two*, also
    run through [coqc]/[Extraction Language JSON] during this
    session. *)
Fixpoint all_match (target : bool) (l : list bool) : bool :=
  match l with
  | nil => true
  | b :: rest =>
      if b
      then (if target then all_match target rest else false)
      else (if target then false else all_match target rest)
  end.

(** What Coq's real extraction emitted for it, captured verbatim: one
    [decl:fixgroup] wrapping a single [fixgroup:item] named
    ["all_match"], whose own [value] is the familiar [expr:lambda]
    wrapper -- now with a direct, *two*-element [argnames: ["target";
    "l"]], not curried (confirmed directly, the same "multi-arg is a
    flat list" shape [RealJson.v]'s header already confirmed for
    non-recursive declarations). The recursive call in each branch,
    [all_match target rest], is *one* [expr:apply] node with a flat,
    *two*-element [args] list (confirmed directly, this is exactly
    the probe [RealIR.v]'s own header for [RSelfN]/[RCallN] cites):

    [[
    { "what": "expr:apply",
      "func": {"what":"expr:global","name":"all_match"},
      "args": [{"what":"expr:rel","name":"target"},
               {"what":"expr:rel","name":"rest"}] }
    ]]

    [all_match_ir] below is that [fixgroup:item]'s body, written by
    hand: the outer [expr:case] on [l] becomes [RListMatch]; the two
    inner [if]s on [b]/[target] become nested [RIfBool]; and each
    recursive [expr:apply]/[expr:global "all_match"] -- with *two*
    arguments -- becomes [RSelfN [RRel "target"; RRel "rest"]], not
    [RSelf] (which only ever carries one). *)
Definition all_match_ir : real_expr :=
  RListMatch (RRel "l") (RBoolLit true) "b" "rest"
    (RIfBool (RRel "b")
       (RIfBool (RRel "target") (RSelfN [RRel "target"; RRel "rest"]) (RBoolLit false))
       (RIfBool (RRel "target") (RBoolLit false) (RSelfN [RRel "target"; RRel "rest"]))).

Definition all_match_decl : real_fix_decl_multi :=
  mk_real_fix_decl_multi "all_match" ["target"; "l"] all_match_ir.

(** Translating into our existing, already-proven [expr] subset:
    [real_fix_decl_multi_to_expr] curries into [ERec]/[ELam], already
    proven there -- nothing new needed below this line. *)
Definition all_match_expr : expr :=
  match real_fix_decl_multi_to_expr all_match_decl with
  | Some e => e
  | None => EConst 0 (* unreachable: the decl above is in the recognized fragment *)
  end.

Example all_match_decl_translates :
  real_fix_decl_multi_to_expr all_match_decl = Some all_match_expr.
Proof. reflexivity. Qed.

Theorem all_match_idents_valid :
  expr_idents_valid is_valid_ident all_match_expr = true.
Proof. reflexivity. Qed.

(** Calling a curried, two-argument recursive function is two nested
    [EApp]s, the same way a curried *non-recursive* two-argument
    function already would be. Checked against the real
    [all_match] the same concrete-instance way
    [any_true_expr_matches_real_definition] is. *)
Example all_match_expr_matches_real_definition_true :
  eval 20 [] (EApp (EApp all_match_expr (EBool true))
                (ECons (EBool true) (ECons (EBool true) ENil)))
    = Some (VBool (all_match true [true; true])).
Proof. reflexivity. Qed.

Example all_match_expr_matches_real_definition_false :
  eval 20 [] (EApp (EApp all_match_expr (EBool true))
                (ECons (EBool true) (ECons (EBool false) ENil)))
    = Some (VBool (all_match true [true; false])).
Proof. reflexivity. Qed.

Corollary all_match_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate all_match_expr)
      = option_map value_to_pyvalue (eval fuel rho all_match_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

Compute py_function "all_match" ["target"; "l"]
  (translate (EApp (EApp all_match_expr (EVar "target")) (EVar "l"))).

(* ------------------------------------------------------------------ *)
(** * Parsed from the real JSON text, not hand-built *)

(** [RealJson.v]'s [decl_fixgroup_item_multi_of_json]/
    [real_fix_decl_multi_of_module_json] (the multi-argument
    counterpart to [decl_fixgroup_item_of_json]/
    [real_fix_decl_of_module_json], landed alongside [RSelfN]) closed
    here, for real: the literal module bytes [coqc] emitted, run
    through [real_fix_decl_multi_of_module_json], producing *the
    same* [real_fix_decl_multi] [all_match_decl] above was hand-built
    to match, checked by [vm_compute], not asserted. *)
Definition all_match_module_json : string :=
  "{""what"": ""module"", ""name"": ""Main"", ""need_magic"": false, ""need_dummy"": false, ""used_modules"": [], ""declarations"": [{""what"": ""decl:ind"", ""name"": ""bool"", ""argnames"": [], ""constructors"": [{""name"": ""True"", ""argtypes"": []}, {""name"": ""False"", ""argtypes"": []}]}, {""what"": ""decl:ind"", ""name"": ""list"", ""argnames"": [""A""], ""constructors"": [{""name"": ""Nil"", ""argtypes"": []}, {""name"": ""Cons"", ""argtypes"": [{""what"": ""type:var"", ""name"": ""A""}, {""what"": ""type:glob"", ""name"": ""list"", ""args"": [{""what"": ""type:var"", ""name"": ""A""}]}]}]}, {""what"": ""decl:fixgroup"", ""fixlist"": [{""what"": ""fixgroup:item"", ""name"": ""all_match"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""list"", ""args"": [{""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}]}, ""right"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""target"", ""l""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""l""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Nil"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""True"", ""args"": []}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Cons"", ""argnames"": [""b"", ""rest""]}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""b""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""True"", ""argnames"": []}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""target""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""True"", ""argnames"": []}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""all_match""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""target""}, {""what"": ""expr:rel"", ""name"": ""rest""}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""False"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""False"", ""args"": []}}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""False"", ""argnames"": []}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""target""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""True"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""False"", ""args"": []}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""False"", ""argnames"": []}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""all_match""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""target""}, {""what"": ""expr:rel"", ""name"": ""rest""}]}}]}}]}}]}}}]}]}".

Definition all_match_parsed : option real_fix_decl_multi :=
  real_fix_decl_multi_of_module_json all_match_module_json "all_match".

Example all_match_parsed_matches_hand_built :
  all_match_parsed = Some all_match_decl.
Proof. vm_compute. reflexivity. Qed.


(* ----------------------------------------------------------------- *)
(** * An eleventh example: a real "add0" disambiguation, resolved *)

(** [sum_list] -- a plain accumulator sum over a real [list Z] -- is
    not special on its own (Example 9/10 already cover list recursion
    and multi-argument self-recursion); what makes it the worked
    instance for this gap is its *module*: run through [coqc] the
    same way every earlier example was, [Z.add] (via [acc + x])
    extracts as [expr:apply]/[expr:global "add0"] in *this* module --
    not the bare ["add"] this file's very first example ([clamp_nonneg],
    which has no competing [positive]-typed [add] in its own, smaller
    extraction unit) happened to get. Confirmed directly: the module's
    own declarations carry [{"name": "add", "type": "positive -> positive
    -> positive"}] ([positive]'s own internal helper, pulled in
    transitively by [Z]'s own representation) *and* [{"name": "add0",
    "type": "z -> z -> z"}] (the real [Z.add]) side by side. *)
Fixpoint sum_list (acc : Z) (l : list Z) : Z :=
  match l with
  | nil => acc
  | x :: rest => sum_list (acc + x) rest
  end.

(** [sum_list_ir] below, written by hand, already uses the *canonical*
    name ["add"] -- exactly what [RealJson.v]'s
    [resolve_intrinsic_name] resolves the real captured ["add0"] call
    down to before [RApp2] is ever built, so [RealIR.v]'s own,
    completely unmodified [RApp2]/["add"] dispatch recognizes it: *)
Definition sum_list_ir : real_expr :=
  RListMatch (RRel "l") (RRel "acc") "x" "rest"
    (RSelfN [RApp2 "add" (RRel "acc") (RRel "x"); RRel "rest"]).

Definition sum_list_decl : real_fix_decl_multi :=
  mk_real_fix_decl_multi "sum_list" ["acc"; "l"] sum_list_ir.

Definition sum_list_expr : expr :=
  match real_fix_decl_multi_to_expr sum_list_decl with
  | Some e => e
  | None => EConst 0 (* unreachable: the decl above is in the recognized fragment *)
  end.

Example sum_list_decl_translates :
  real_fix_decl_multi_to_expr sum_list_decl = Some sum_list_expr.
Proof. reflexivity. Qed.

Theorem sum_list_idents_valid :
  expr_idents_valid is_valid_ident sum_list_expr = true.
Proof. reflexivity. Qed.

(** Checked against the real [sum_list]: [[1; 2; 3]] summed onto an
    initial accumulator of [0] is [6], exactly -- no rounding to
    worry about, plain [Z] arithmetic. *)
Example sum_list_expr_matches_real_definition :
  eval 20 [] (EApp (EApp sum_list_expr (EConst 0))
                (ECons (EConst 1) (ECons (EConst 2) (ECons (EConst 3) ENil))))
    = Some (VZ (sum_list 0 [1; 2; 3])).
Proof. reflexivity. Qed.

Corollary sum_list_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate sum_list_expr)
      = option_map value_to_pyvalue (eval fuel rho sum_list_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

Compute py_function "sum_list" ["acc"; "l"]
  (translate (EApp (EApp sum_list_expr (EVar "acc")) (EVar "l"))).

(* ------------------------------------------------------------------ *)
(** * Parsed from the real JSON text, "add0" and all

    [sum_list_module_json] is the literal module [coqc] emitted for
    [sum_list] above, [positive]'s own colliding ["add"] and all --
    parsed through [real_fix_decl_multi_of_module_json], which now
    resolves the real, disambiguated ["add0"] call site back to
    [sum_list_ir]'s own canonical [RApp2 "add" ...] -- checked by
    [vm_compute] against the hand-built decl above, not asserted.
    Before [resolve_intrinsic_name] existed, this exact module would
    have parsed to an *unrecognized* [RApp2 "add0" ...] instead (not a
    silently wrong answer -- [RealIR.v]'s own [real_to_expr] already
    gives any name it doesn't know a honest [None] -- but a real,
    confirmed gap in *coverage*, now closed). *)
Definition sum_list_module_json : string :=
  "{""what"": ""module"", ""name"": ""Main"", ""need_magic"": false, ""need_dummy"": false, ""used_modules"": [], ""declarations"": [{""what"": ""decl:ind"", ""name"": ""list"", ""argnames"": [""A""], ""constructors"": [{""name"": ""Nil"", ""argtypes"": []}, {""name"": ""Cons"", ""argtypes"": [{""what"": ""type:var"", ""name"": ""A""}, {""what"": ""type:glob"", ""name"": ""list"", ""args"": [{""what"": ""type:var"", ""name"": ""A""}]}]}]}, {""what"": ""decl:ind"", ""name"": ""positive"", ""argnames"": [], ""constructors"": [{""name"": ""XI"", ""argtypes"": [{""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}]}, {""name"": ""XO"", ""argtypes"": [{""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}]}, {""name"": ""XH"", ""argtypes"": []}]}, {""what"": ""decl:ind"", ""name"": ""z"", ""argnames"": [], ""constructors"": [{""name"": ""Z0"", ""argtypes"": []}, {""name"": ""Zpos"", ""argtypes"": [{""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}]}, {""name"": ""Zneg"", ""argtypes"": [{""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}]}]}, {""what"": ""decl:fixgroup"", ""fixlist"": [{""what"": ""fixgroup:item"", ""name"": ""succ"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""x""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""x""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XI"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""succ""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XO"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XI"", ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XH"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:constructor"", ""name"": ""XH"", ""args"": []}]}}]}}}]}, {""what"": ""decl:fixgroup"", ""fixlist"": [{""what"": ""fixgroup:item"", ""name"": ""add"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""x"", ""y""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""x""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XI"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""y""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XI"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""add_carry""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}, {""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XO"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XI"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""add""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}, {""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XH"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""succ""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}]}}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XO"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""y""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XI"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XI"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""add""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}, {""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XO"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""add""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}, {""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XH"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XI"", ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XH"", ""argnames"": []}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""y""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XI"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""succ""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XO"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XI"", ""args"": [{""what"": ""expr:rel"", ""name"": ""q""}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XH"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:constructor"", ""name"": ""XH"", ""args"": []}]}}]}}]}}}, {""what"": ""fixgroup:item"", ""name"": ""add_carry"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""x"", ""y""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""x""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XI"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""y""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XI"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XI"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""add_carry""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}, {""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XO"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""add_carry""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}, {""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XH"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XI"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""succ""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}]}}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XO"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""y""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XI"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""add_carry""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}, {""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XO"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XI"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""add""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}, {""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XH"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""succ""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}]}}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XH"", ""argnames"": []}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""y""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XI"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XI"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""succ""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XO"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""succ""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XH"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XI"", ""args"": [{""what"": ""expr:constructor"", ""name"": ""XH"", ""args"": []}]}}]}}]}}}]}, {""what"": ""decl:fixgroup"", ""fixlist"": [{""what"": ""fixgroup:item"", ""name"": ""pred_double"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""x""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""x""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XI"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XI"", ""args"": [{""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XO"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XI"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""pred_double""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XH"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""XH"", ""args"": []}}]}}}]}, {""what"": ""decl:term"", ""name"": ""double"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""x""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""x""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Z0"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Z0"", ""args"": []}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Zpos"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Zpos"", ""args"": [{""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Zneg"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Zneg"", ""args"": [{""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}]}}]}}}, {""what"": ""decl:term"", ""name"": ""succ_double"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""x""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""x""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Z0"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Zpos"", ""args"": [{""what"": ""expr:constructor"", ""name"": ""XH"", ""args"": []}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Zpos"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Zpos"", ""args"": [{""what"": ""expr:constructor"", ""name"": ""XI"", ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Zneg"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Zneg"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""pred_double""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}]}}]}}}, {""what"": ""decl:term"", ""name"": ""pred_double0"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""x""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""x""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Z0"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Zneg"", ""args"": [{""what"": ""expr:constructor"", ""name"": ""XH"", ""args"": []}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Zpos"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Zpos"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""pred_double""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Zneg"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Zneg"", ""args"": [{""what"": ""expr:constructor"", ""name"": ""XI"", ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}]}}]}}}, {""what"": ""decl:fixgroup"", ""fixlist"": [{""what"": ""fixgroup:item"", ""name"": ""pos_sub"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""x"", ""y""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""x""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XI"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""y""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XI"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""double""}, ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""pos_sub""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}, {""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XO"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""succ_double""}, ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""pos_sub""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}, {""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XH"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Zpos"", ""args"": [{""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}]}}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XO"", ""argnames"": [""p""]}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""y""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XI"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""pred_double0""}, ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""pos_sub""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}, {""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XO"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""double""}, ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""pos_sub""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}, {""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XH"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Zpos"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""pred_double""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""p""}]}]}}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XH"", ""argnames"": []}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""y""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XI"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Zneg"", ""args"": [{""what"": ""expr:constructor"", ""name"": ""XO"", ""args"": [{""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XO"", ""argnames"": [""q""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Zneg"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""pred_double""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""q""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""XH"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Z0"", ""args"": []}}]}}]}}}]}, {""what"": ""decl:term"", ""name"": ""add0"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""x"", ""y""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""x""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Z0"", ""argnames"": []}, ""body"": {""what"": ""expr:rel"", ""name"": ""y""}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Zpos"", ""argnames"": [""x'""]}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""y""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Z0"", ""argnames"": []}, ""body"": {""what"": ""expr:rel"", ""name"": ""x""}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Zpos"", ""argnames"": [""y'""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Zpos"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""add""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""x'""}, {""what"": ""expr:rel"", ""name"": ""y'""}]}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Zneg"", ""argnames"": [""y'""]}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""pos_sub""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""x'""}, {""what"": ""expr:rel"", ""name"": ""y'""}]}}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Zneg"", ""argnames"": [""x'""]}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""y""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Z0"", ""argnames"": []}, ""body"": {""what"": ""expr:rel"", ""name"": ""x""}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Zpos"", ""argnames"": [""y'""]}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""pos_sub""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""y'""}, {""what"": ""expr:rel"", ""name"": ""x'""}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Zneg"", ""argnames"": [""y'""]}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Zneg"", ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""add""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""x'""}, {""what"": ""expr:rel"", ""name"": ""y'""}]}]}}]}}]}}}, {""what"": ""decl:fixgroup"", ""fixlist"": [{""what"": ""fixgroup:item"", ""name"": ""sum_list"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""list"", ""args"": [{""what"": ""type:glob"", ""name"": ""z"", ""args"": []}]}, ""right"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""acc"", ""l""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""l""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Nil"", ""argnames"": []}, ""body"": {""what"": ""expr:rel"", ""name"": ""acc""}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Cons"", ""argnames"": [""x"", ""rest""]}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""sum_list""}, ""args"": [{""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""add0""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""acc""}, {""what"": ""expr:rel"", ""name"": ""x""}]}, {""what"": ""expr:rel"", ""name"": ""rest""}]}}]}}}]}]}".

Definition sum_list_parsed : option real_fix_decl_multi :=
  real_fix_decl_multi_of_module_json sum_list_module_json "sum_list".

Example sum_list_parsed_matches_hand_built :
  sum_list_parsed = Some sum_list_decl.
Proof. vm_compute. reflexivity. Qed.


(* ----------------------------------------------------------------- *)
(** * A twelfth example: a real Coq [option] *)

(** [default_zero]/[wrap_positive] -- Coq's own [option], not a
    hand-rolled encoding -- also run through [coqc]/[Extraction
    Language JSON] during this session. [default_zero] exercises the
    *matching* side ([ROptionMatch]); [wrap_positive] the
    *constructing* side ([RNone]/[RSome]). *)
Definition default_zero (x : option Z) : Z :=
  match x with
  | None => 0
  | Some v => v
  end.

Definition wrap_positive (x : Z) : option Z :=
  if Z.ltb x 0 then None else Some x.

(** What Coq's real extraction emitted for [default_zero]'s match:
    confirmed directly, [Some]/[None] appear in *that* order -- Coq's
    own [option] declares [Some] before [None] in [Datatypes.v], and
    extraction normalizes case order to the inductive's declaration
    order, not the order the source [match] happened to list them in
    (this [Definition] was written [None | Some], the other way
    around). [RealJson.v]'s [real_case_of_json] checks both orders. *)
Definition default_zero_ir : real_expr :=
  ROptionMatch (RRel "x") (RZLit 0) "v" (RRel "v").

Definition default_zero_expr : expr :=
  match real_to_expr default_zero_ir with
  | Some e => e
  | None => EConst 0 (* unreachable: default_zero_ir is in the recognized fragment *)
  end.

Example default_zero_ir_translates :
  real_to_expr default_zero_ir = Some default_zero_expr.
Proof. reflexivity. Qed.

Example default_zero_ir_matches_real_definition :
  forall z : Z,
    real_eval [("x", VSome (VZ z))] default_zero_ir = Some (VZ (default_zero (Some z))).
Proof. intro z. reflexivity. Qed.

Example default_zero_ir_matches_real_definition_none :
  real_eval [("x", VNone)] default_zero_ir = Some (VZ (default_zero None)).
Proof. reflexivity. Qed.

Example default_zero_expr_matches_real_definition :
  forall z : Z,
    eval 10 [("x", VSome (VZ z))] default_zero_expr = Some (VZ (default_zero (Some z))).
Proof.
  intro z.
  rewrite (real_to_expr_preserves_semantics default_zero_ir default_zero_expr
             default_zero_ir_translates 10 [("x", VSome (VZ z))] ltac:(simpl; lia)).
  apply default_zero_ir_matches_real_definition.
Qed.

Theorem default_zero_idents_valid :
  expr_idents_valid is_valid_ident default_zero_expr = true.
Proof. reflexivity. Qed.

Compute print_expr default_zero_expr.

Corollary default_zero_json_roundtrip :
  parse_expr_top (print_expr default_zero_expr) = Some (default_zero_expr, "").
Proof.
  unfold parse_expr_top.
  pose proof (parse_print_roundtrip default_zero_expr default_zero_idents_valid
                (String.length (print_expr default_zero_expr) + 1)
                ltac:(vm_compute; lia) "") as H.
  rewrite string_app_nil_r in H. exact H.
Qed.

Corollary default_zero_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate default_zero_expr)
      = option_map value_to_pyvalue (eval fuel rho default_zero_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

Compute py_function "default_zero" ["x"] (translate default_zero_expr).

(** [wrap_positive]'s own real captured JSON: [if ltb x 0 then None
    else Some x] -- construction, not matching. *)
Definition wrap_positive_ir : real_expr :=
  RIfBool (RApp2 "ltb" (RRel "x") (RZLit 0)) RNone (RSome (RRel "x")).

Definition wrap_positive_expr : expr :=
  match real_to_expr wrap_positive_ir with
  | Some e => e
  | None => EConst 0 (* unreachable: wrap_positive_ir is in the recognized fragment *)
  end.

Example wrap_positive_ir_translates :
  real_to_expr wrap_positive_ir = Some wrap_positive_expr.
Proof. reflexivity. Qed.

Example wrap_positive_ir_matches_real_definition_neg :
  real_eval [("x", VZ (-3))] wrap_positive_ir = Some VNone.
Proof. reflexivity. Qed.

Example wrap_positive_ir_matches_real_definition_pos :
  real_eval [("x", VZ 5)] wrap_positive_ir = Some (VSome (VZ 5)).
Proof. reflexivity. Qed.

Compute py_function "wrap_positive" ["x"] (translate wrap_positive_expr).

(* ------------------------------------------------------------------ *)
(** * Parsed from the real JSON text, not hand-built *)

(** [default_zero]'s own real captured JSON (the whole small module,
    not stripped to one declaration -- unlike the Coquelicot probes,
    this one needs no raised [ulimit]: no [ClassicalDedekindReals]
    bulk, just [bool]/[option]/[comparison]/[positive]/[z]). *)
Definition default_zero_module_json : string :=
  "{""what"": ""module"", ""name"": ""Main"", ""need_magic"": false, ""need_dummy"": true, ""used_modules"": [], ""declarations"": [{""what"": ""decl:term"", ""name"": ""default_zero"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""option"", ""args"": [{""what"": ""type:glob"", ""name"": ""z"", ""args"": []}]}, ""right"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""x""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""x""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Some"", ""argnames"": [""v""]}, ""body"": {""what"": ""expr:rel"", ""name"": ""v""}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""None"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Z0"", ""args"": []}}]}}}]}".

Definition default_zero_decl_parsed : option real_decl :=
  real_decl_of_module_json default_zero_module_json "default_zero".

Example default_zero_decl_parsed_matches_hand_built :
  default_zero_decl_parsed
  = Some {| rd_argnames := ["x"]; rd_body := default_zero_ir |}.
Proof. vm_compute. reflexivity. Qed.

Definition wrap_positive_module_json : string :=
  "{""what"": ""module"", ""name"": ""Main"", ""need_magic"": false, ""need_dummy"": true, ""used_modules"": [], ""declarations"": [{""what"": ""decl:term"", ""name"": ""wrap_positive"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""option"", ""args"": [{""what"": ""type:glob"", ""name"": ""z"", ""args"": []}]}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""x""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""ltb""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""x""}, {""what"": ""expr:constructor"", ""name"": ""Z0"", ""args"": []}]}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""True"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""None"", ""args"": []}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""False"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""Some"", ""args"": [{""what"": ""expr:rel"", ""name"": ""x""}]}}]}}}]}".

Definition wrap_positive_decl_parsed : option real_decl :=
  real_decl_of_module_json wrap_positive_module_json "wrap_positive".

Example wrap_positive_decl_parsed_matches_hand_built :
  wrap_positive_decl_parsed
  = Some {| rd_argnames := ["x"]; rd_body := wrap_positive_ir |}.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(** * A thirteenth example: a real 5-field Record (genuinely N-ary) *)

(** A thirteenth genuine, human-written Coq definition -- Example 8's
    [point3] grown to 5 fields -- also run through [coqc]/[Extraction
    Language JSON] during this session: *)
Record point5 := mkpoint5 { rx5 : Z; ry5 : Z; rz5 : Z; rw5 : Z; rv5 : Z }.

Definition mk5 (a b c d e : Z) : point5 := mkpoint5 a b c d e.
Definition getz5 (p : point5) : Z := rz5 p.

(** What Coq's real extraction emitted for [mk5]/[getz5], captured
    verbatim ([point5]'s own [decl:ind] declares [Mkpoint5] with 5 [z]
    fields, unremarkable and omitted here): construction is a plain
    5-arg [expr:constructor] (Example 8's 3-arg [Mkpoint3] shape, just
    with two more arguments -- confirmed directly that the encoding
    keeps working unchanged, not just claimed), and field access
    ([rz5 p], the 3rd of 5) is still a 1-case [expr:case] whose
    [argnames] binds exactly the accessed field to a real name, every
    other one to ["_"]:

    [[
    {
      "what": "decl:term", "name": "mk5", "type": { ... 5 z's -> point5 ... },
      "value": {
        "what": "expr:lambda", "argnames": ["a", "b", "c", "d", "e"],
        "body": {
          "what": "expr:constructor", "name": "Mkpoint5",
          "args": [
            {"what":"expr:rel","name":"a"}, {"what":"expr:rel","name":"b"},
            {"what":"expr:rel","name":"c"}, {"what":"expr:rel","name":"d"},
            {"what":"expr:rel","name":"e"}
          ]
        }
      }
    }
    {
      "what": "decl:term", "name": "getz5", "type": { ... point5 -> z ... },
      "value": {
        "what": "expr:lambda", "argnames": ["p"],
        "body": {
          "what": "expr:case", "expr": {"what":"expr:rel","name":"p"},
          "cases": [
            { "pat": {"name":"Mkpoint5","argnames":["_","_","rz5","_","_"]},
              "body": {"what":"expr:rel","name":"rz5"} }
          ]
        }
      }
    }
    ]]

    -- [mk5_ir]/[getz5_ir] are those JSON trees, written by hand:
    [Mkpoint5]'s 5-arg construction becomes [RealIR.v]'s new, genuinely
    N-ary [RRecordN] (not one more fixed-arity [RRecord3]/[RRecord5]
    pair), and field access becomes [RProjN] with the field's own
    0-indexed position as [nskip] and whether it is the list's last
    entry as [last] -- here, [rz5] is the 3rd of 5 (0-indexed 2), not
    the last, so [nskip := 2], [last := false]. *)
Definition mk5_ir : real_expr :=
  RRecordN [RRel "a"; RRel "b"; RRel "c"; RRel "d"; RRel "e"].

Definition getz5_ir : real_expr :=
  RProjN 2 false (RRel "p").

Example mk5_ir_matches_real_definition :
  forall a b c d e : Z,
    real_eval [("a", VZ a); ("b", VZ b); ("c", VZ c); ("d", VZ d); ("e", VZ e)] mk5_ir
      = Some (VPair (VZ a) (VPair (VZ b) (VPair (VZ c) (VPair (VZ d) (VZ e))))).
Proof. reflexivity. Qed.

Example getz5_ir_matches_real_definition :
  forall a b c d e : Z,
    real_eval [("p", VPair (VZ a) (VPair (VZ b) (VPair (VZ c) (VPair (VZ d) (VZ e)))))] getz5_ir
      = Some (VZ c).
Proof. reflexivity. Qed.

Definition mk5_expr : expr :=
  match real_to_expr mk5_ir with
  | Some e => e
  | None => EConst 0 (* unreachable: mk5_ir is in the recognized fragment *)
  end.

Example mk5_ir_translates : real_to_expr mk5_ir = Some mk5_expr.
Proof. reflexivity. Qed.

Example mk5_expr_matches_real_definition :
  forall a b c d e : Z,
    eval 10 [("a", VZ a); ("b", VZ b); ("c", VZ c); ("d", VZ d); ("e", VZ e)] mk5_expr
      = Some (VPair (VZ a) (VPair (VZ b) (VPair (VZ c) (VPair (VZ d) (VZ e))))).
Proof.
  intros a b c d e.
  rewrite (real_to_expr_preserves_semantics mk5_ir mk5_expr
             mk5_ir_translates 10
             [("a", VZ a); ("b", VZ b); ("c", VZ c); ("d", VZ d); ("e", VZ e)]
             ltac:(simpl; lia)).
  apply mk5_ir_matches_real_definition.
Qed.

Definition getz5_expr : expr :=
  match real_to_expr getz5_ir with
  | Some e => e
  | None => EConst 0 (* unreachable: getz5_ir is in the recognized fragment *)
  end.

Example getz5_ir_translates : real_to_expr getz5_ir = Some getz5_expr.
Proof. reflexivity. Qed.

Example getz5_expr_matches_real_definition :
  forall a b c d e : Z,
    eval 10 [("p", VPair (VZ a) (VPair (VZ b) (VPair (VZ c) (VPair (VZ d) (VZ e)))))] getz5_expr
      = Some (VZ c).
Proof.
  intros a b c d e.
  rewrite (real_to_expr_preserves_semantics getz5_ir getz5_expr
             getz5_ir_translates 10
             [("p", VPair (VZ a) (VPair (VZ b) (VPair (VZ c) (VPair (VZ d) (VZ e)))))]
             ltac:(simpl; lia)).
  apply getz5_ir_matches_real_definition.
Qed.

Theorem mk5_idents_valid : expr_idents_valid is_valid_ident mk5_expr = true.
Proof. reflexivity. Qed.

Theorem getz5_idents_valid : expr_idents_valid is_valid_ident getz5_expr = true.
Proof. reflexivity. Qed.

Compute print_expr mk5_expr.
Compute print_expr getz5_expr.

Corollary mk5_json_roundtrip :
  parse_expr_top (print_expr mk5_expr) = Some (mk5_expr, "").
Proof.
  unfold parse_expr_top.
  pose proof (parse_print_roundtrip mk5_expr mk5_idents_valid
                (String.length (print_expr mk5_expr) + 1)
                ltac:(vm_compute; lia) "") as H.
  rewrite string_app_nil_r in H. exact H.
Qed.

Corollary getz5_json_roundtrip :
  parse_expr_top (print_expr getz5_expr) = Some (getz5_expr, "").
Proof.
  unfold parse_expr_top.
  pose proof (parse_print_roundtrip getz5_expr getz5_idents_valid
                (String.length (print_expr getz5_expr) + 1)
                ltac:(vm_compute; lia) "") as H.
  rewrite string_app_nil_r in H. exact H.
Qed.

Corollary mk5_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate mk5_expr)
      = option_map value_to_pyvalue (eval fuel rho mk5_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

Corollary getz5_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate getz5_expr)
      = option_map value_to_pyvalue (eval fuel rho getz5_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

(** The generated Python: the same nested-tuple shape [swap_xz]'s own
    3-field version already renders, two levels deeper. *)
Compute py_function "mk5" ["a"; "b"; "c"; "d"; "e"] (translate mk5_expr).
Compute py_function "getz5" ["p"] (translate getz5_expr).

(** Run for real:

    [[
    >>> mk5(1, 2, 3, 4, 5)
    (1, (2, (3, (4, 5))))
    >>> getz5((1, (2, (3, (4, 5)))))
    3
    ]]
*)

(* ------------------------------------------------------------------ *)
(** * Parsed from the real JSON text, not hand-built *)

(** [mk5]'s own real captured JSON (the whole small module, [point5]'s
    own [decl:ind] included this time since it is short). *)
Definition mk5_module_json : string :=
  "{""what"": ""module"", ""name"": ""Main"", ""need_magic"": false, ""need_dummy"": false, ""used_modules"": [], ""declarations"": [{""what"": ""decl:ind"", ""name"": ""positive"", ""argnames"": [], ""constructors"": [{""name"": ""XI"", ""argtypes"": [{""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}]}, {""name"": ""XO"", ""argtypes"": [{""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}]}, {""name"": ""XH"", ""argtypes"": []}]}, {""what"": ""decl:ind"", ""name"": ""z"", ""argnames"": [], ""constructors"": [{""name"": ""Z0"", ""argtypes"": []}, {""name"": ""Zpos"", ""argtypes"": [{""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}]}, {""name"": ""Zneg"", ""argtypes"": [{""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}]}]}, {""what"": ""decl:ind"", ""name"": ""point5"", ""argnames"": [], ""constructors"": [{""name"": ""Mkpoint5"", ""argtypes"": [{""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}]}]}, {""what"": ""decl:term"", ""name"": ""mk5"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""point5"", ""args"": []}}}}}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""a"", ""b"", ""c"", ""d"", ""e""], ""body"": {""what"": ""expr:constructor"", ""name"": ""Mkpoint5"", ""args"": [{""what"": ""expr:rel"", ""name"": ""a""}, {""what"": ""expr:rel"", ""name"": ""b""}, {""what"": ""expr:rel"", ""name"": ""c""}, {""what"": ""expr:rel"", ""name"": ""d""}, {""what"": ""expr:rel"", ""name"": ""e""}]}}}]}".

Definition mk5_decl_parsed : option real_decl :=
  real_decl_of_module_json mk5_module_json "mk5".

Example mk5_decl_parsed_matches_hand_built :
  mk5_decl_parsed
  = Some {| rd_argnames := ["a"; "b"; "c"; "d"; "e"]; rd_body := mk5_ir |}.
Proof. vm_compute. reflexivity. Qed.

(** [getz5]'s own real captured JSON. *)
Definition getz5_module_json : string :=
  "{""what"": ""module"", ""name"": ""Main"", ""need_magic"": false, ""need_dummy"": false, ""used_modules"": [], ""declarations"": [{""what"": ""decl:ind"", ""name"": ""positive"", ""argnames"": [], ""constructors"": [{""name"": ""XI"", ""argtypes"": [{""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}]}, {""name"": ""XO"", ""argtypes"": [{""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}]}, {""name"": ""XH"", ""argtypes"": []}]}, {""what"": ""decl:ind"", ""name"": ""z"", ""argnames"": [], ""constructors"": [{""name"": ""Z0"", ""argtypes"": []}, {""name"": ""Zpos"", ""argtypes"": [{""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}]}, {""name"": ""Zneg"", ""argtypes"": [{""what"": ""type:glob"", ""name"": ""positive"", ""args"": []}]}]}, {""what"": ""decl:ind"", ""name"": ""point5"", ""argnames"": [], ""constructors"": [{""name"": ""Mkpoint5"", ""argtypes"": [{""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}, {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}]}]}, {""what"": ""decl:term"", ""name"": ""getz5"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""point5"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""z"", ""args"": []}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""p""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""p""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Mkpoint5"", ""argnames"": [""_"", ""_"", ""rz5"", ""_"", ""_""]}, ""body"": {""what"": ""expr:rel"", ""name"": ""rz5""}}]}}}]}".

Definition getz5_decl_parsed : option real_decl :=
  real_decl_of_module_json getz5_module_json "getz5".

Example getz5_decl_parsed_matches_hand_built :
  getz5_decl_parsed
  = Some {| rd_argnames := ["p"]; rd_body := getz5_ir |}.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(** * A fourteenth example: a genuine 3-way mutually-recursive group *)

(** [decl_fixgroup_of_json]/[real_fix_group_decl_of_module_json] (the
    general N-way machinery landed alongside [RCall], confirmed
    against a real captured 2-member group above by [alt_from_true]/
    [alt_from_false]) was never exercised on a real captured group of
    *more than 2* members in any committed example -- nothing in the
    code is actually capped at 2 ([decl_fixgroup_of_json] iterates
    over the whole [fixlist], whatever its length), but "the code has
    no hardcoded cap" and "a real 3+-way group has actually been run
    through it" are different claims, and only the first one had been
    checked. Closed here, for real: a genuine 3-way cyclic group, also
    run through [coqc]/[Extraction Language JSON] during this
    session. *)
Fixpoint cycle_a (l : list bool) : bool :=
  match l with
  | nil => true
  | b :: rest => if b then cycle_b rest else false
  end
with cycle_b (l : list bool) : bool :=
  match l with
  | nil => true
  | b :: rest => if b then cycle_c rest else false
  end
with cycle_c (l : list bool) : bool :=
  match l with
  | nil => true
  | b :: rest => if b then cycle_a rest else false
  end.

(** What Coq's real extraction emitted for it, captured verbatim: one
    [decl:fixgroup] whose [fixlist] now has *three* [fixgroup:item]s
    (not two, the way [alt_from_true]/[alt_from_false]'s own group
    did), each member's recursive call -- [cycle_a]'s call to
    [cycle_b], [cycle_b]'s to [cycle_c], [cycle_c]'s back to [cycle_a]
    -- an ordinary [expr:apply] of [expr:global <the next member's
    name>], confirming the cross-call shape generalizes past 2 members
    exactly the way the design already claimed:

    [[
    { "what": "decl:fixgroup", "fixlist": [
      { "what": "fixgroup:item", "name": "cycle_a", "value": { "argnames": ["l"],
        "body": { "what": "expr:case", "expr": {"name":"l"}, "cases": [
          {"pat": {"name":"Nil","argnames":[]}, "body": {"name":"True"}},
          {"pat": {"name":"Cons","argnames":["b","rest"]},
           "body": { "what": "expr:case", "expr": {"name":"b"}, "cases": [
             {"pat": {"name":"True"}, "body": {
                "what":"expr:apply", "func":{"name":"cycle_b"},
                "args":[{"name":"rest"}]}},
             {"pat": {"name":"False"}, "body": {"name":"False"}}
           ]}}
        ]}}},
      { "what": "fixgroup:item", "name": "cycle_b", (* symmetric: calls cycle_c *) },
      { "what": "fixgroup:item", "name": "cycle_c", (* symmetric: calls cycle_a *) }
    ]}
    ]]

    -- [cycle_a_ir]/[cycle_b_ir]/[cycle_c_ir] below are those three
    [fixgroup:item]s' bodies, written by hand: each outer [expr:case]
    on [l] becomes [RListMatch], the inner one on [b] becomes
    [RIfBool], and each recursive [expr:apply]/[expr:global <next
    member>] becomes [RCall <next member> ...] -- never [RSelf],
    since (just as with the 2-member group) no member here ever calls
    itself directly. *)
Definition cycle_a_ir : real_expr :=
  RListMatch (RRel "l") (RBoolLit true) "b" "rest"
    (RIfBool (RRel "b") (RCall "cycle_b" (RRel "rest")) (RBoolLit false)).

Definition cycle_b_ir : real_expr :=
  RListMatch (RRel "l") (RBoolLit true) "b" "rest"
    (RIfBool (RRel "b") (RCall "cycle_c" (RRel "rest")) (RBoolLit false)).

Definition cycle_c_ir : real_expr :=
  RListMatch (RRel "l") (RBoolLit true) "b" "rest"
    (RIfBool (RRel "b") (RCall "cycle_a" (RRel "rest")) (RBoolLit false)).

Definition cycle3_decl : real_fix_group_decl :=
  mk_real_fix_group_decl
    [("cycle_a", "l", cycle_a_ir);
     ("cycle_b", "l", cycle_b_ir);
     ("cycle_c", "l", cycle_c_ir)].

(** Translating into our existing, already-proven [expr] subset:
    [real_fix_group_decl_to_expr] lands on [Lang.v]'s [ERecGroup], the
    same target the 2-member group already used -- nothing new needed
    below this line, and nothing about [ERecGroup]'s own proof cares
    how many members are in the group. *)
Definition cycle3_expr : expr :=
  match real_fix_group_decl_to_expr cycle3_decl with
  | Some e => e
  | None => EConst 0 (* unreachable: the decl above is in the recognized fragment *)
  end.

Example cycle3_decl_translates :
  real_fix_group_decl_to_expr cycle3_decl = Some cycle3_expr.
Proof. reflexivity. Qed.

Theorem cycle3_idents_valid :
  expr_idents_valid is_valid_ident cycle3_expr = true.
Proof. reflexivity. Qed.

(** Each of the three members is picked out of the group with
    [EFieldN], the same accessor [alt_from_true]/[alt_from_false]
    already use -- checked against the real Gallina definitions the
    same concrete-instance way: [[true; true; true]] cycles through
    all three members once each before landing on [Nil], staying
    [true]; [[true; false]] goes [cycle_a] -> [cycle_b] and stops
    [false] there. *)
Example cycle_a_expr_matches_real_definition :
  eval 20 [] (EApp (EFieldN "cycle_a" cycle3_expr)
                (ECons (EBool true) (ECons (EBool true) (ECons (EBool true) ENil))))
    = Some (VBool (cycle_a [true; true; true])).
Proof. reflexivity. Qed.

Example cycle_a_expr_rejects_a_false :
  eval 20 [] (EApp (EFieldN "cycle_a" cycle3_expr)
                (ECons (EBool true) (ECons (EBool false) ENil)))
    = Some (VBool (cycle_a [true; false])).
Proof. reflexivity. Qed.

(** The *other two* members, reached by [EFieldN "cycle_b"]/
    [EFieldN "cycle_c"] instead -- genuinely exercising both
    cross-calls, not just the one member reached directly, confirming
    [ERecGroup]'s environment reconstruction wires up *every* sibling
    for a 3-member group too, not just two. *)
Example cycle_b_expr_matches_real_definition :
  eval 20 [] (EApp (EFieldN "cycle_b" cycle3_expr)
                (ECons (EBool true) (ECons (EBool true) (ECons (EBool false) ENil))))
    = Some (VBool (cycle_b [true; true; false])).
Proof. reflexivity. Qed.

Example cycle_c_expr_matches_real_definition :
  eval 20 [] (EApp (EFieldN "cycle_c" cycle3_expr)
                (ECons (EBool true) (ECons (EBool true) (ECons (EBool true) ENil))))
    = Some (VBool (cycle_c [true; true; true])).
Proof. reflexivity. Qed.

Corollary cycle3_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate cycle3_expr)
      = option_map value_to_pyvalue (eval fuel rho cycle3_expr).
Proof. intros fuel rho. apply translate_preserves_semantics. Qed.

Compute py_function "cycle3" [] (translate cycle3_expr).

Compute py_function "cycle_a" ["l"]
  (translate (EApp (EFieldN "cycle_a" cycle3_expr) (EVar "l"))).

(* ----------------------------------------------------------------- *)
(** * Parsed from the real JSON text, not hand-built *)

(** [cycle_a]/[cycle_b]/[cycle_c]'s own real captured JSON -- the
    first real, captured *3*-member [decl:fixgroup] this file's own
    [decl_fixgroup_of_json]/[real_fix_group_decl_of_module_json] is
    run against, closing the gap the header comment above flags. *)
Definition cycle3_module_json : string :=
  "{""what"": ""module"", ""name"": ""Main"", ""need_magic"": false, ""need_dummy"": false, ""used_modules"": [], ""declarations"": [{""what"": ""decl:ind"", ""name"": ""bool"", ""argnames"": [], ""constructors"": [{""name"": ""True"", ""argtypes"": []}, {""name"": ""False"", ""argtypes"": []}]}, {""what"": ""decl:ind"", ""name"": ""list"", ""argnames"": [""A""], ""constructors"": [{""name"": ""Nil"", ""argtypes"": []}, {""name"": ""Cons"", ""argtypes"": [{""what"": ""type:var"", ""name"": ""A""}, {""what"": ""type:glob"", ""name"": ""list"", ""args"": [{""what"": ""type:var"", ""name"": ""A""}]}]}]}, {""what"": ""decl:fixgroup"", ""fixlist"": [{""what"": ""fixgroup:item"", ""name"": ""cycle_a"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""list"", ""args"": [{""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}]}, ""right"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""l""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""l""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Nil"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""True"", ""args"": []}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Cons"", ""argnames"": [""b"", ""rest""]}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""b""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""True"", ""argnames"": []}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""cycle_b""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""rest""}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""False"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""False"", ""args"": []}}]}}]}}}, {""what"": ""fixgroup:item"", ""name"": ""cycle_b"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""list"", ""args"": [{""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}]}, ""right"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""l""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""l""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Nil"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""True"", ""args"": []}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Cons"", ""argnames"": [""b"", ""rest""]}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""b""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""True"", ""argnames"": []}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""cycle_c""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""rest""}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""False"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""False"", ""args"": []}}]}}]}}}, {""what"": ""fixgroup:item"", ""name"": ""cycle_c"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""list"", ""args"": [{""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}]}, ""right"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""l""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""l""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Nil"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""True"", ""args"": []}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Cons"", ""argnames"": [""b"", ""rest""]}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""b""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""True"", ""argnames"": []}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""cycle_a""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""rest""}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""False"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""False"", ""args"": []}}]}}]}}}]}]}".

Definition cycle3_group_parsed : option real_fix_group_decl :=
  real_fix_group_decl_of_module_json cycle3_module_json "cycle_a".

Example cycle3_group_parsed_matches_hand_built :
  cycle3_group_parsed = Some cycle3_decl.
Proof. vm_compute. reflexivity. Qed.

(** The exact same group, found starting from each of its *other* two
    members' names instead -- confirming [find_fixgroup_by_member_name]
    finds the whole 3-member group regardless of which member's name
    is given, not just the first one listed. *)
Example cycle3_group_parsed_from_b :
  real_fix_group_decl_of_module_json cycle3_module_json "cycle_b"
    = Some cycle3_decl.
Proof. vm_compute. reflexivity. Qed.

Example cycle3_group_parsed_from_c :
  real_fix_group_decl_of_module_json cycle3_module_json "cycle_c"
    = Some cycle3_decl.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(** * A thirteenth example: a real two-method typeclass, linked

    Every example above is one declaration (or one mutually-recursive
    [decl:fixgroup]). This one is a whole *module* -- a real, ordinary
    [Class] with two methods, a real [Instance], and a generic
    function used through it -- recognized via [RealIR.v]'s
    [real_module_decl], the dependency-closure linker.

    What [coqc]/[Extraction Language JSON] actually does with a
    typeclass, confirmed by a fresh probe (docs/roadmap.md's phase 2
    entry): there is no typeclass left. The [Class] becomes a plain
    single-constructor [decl:ind], the [Instance] becomes an ordinary
    zero-argument [decl:term] whose body is that constructor applied
    to the two method implementations, and a method *call* becomes a
    single-case [expr:case] that destructures the dictionary and then
    applies the field it bound:

    [[
    { "what": "decl:term", "name": "and_xor",
      "value": { "what": "expr:lambda", "argnames": [],
        "body": { "what": "expr:constructor", "name": "Build_BoolOps",
          "args": [ {"what":"expr:global","name":"both"},
                    {"what":"expr:global","name":"differ"} ] } } }

    { "what": "decl:term", "name": "mix",
      "value": { "what": "expr:lambda", "argnames": ["h","x","y"],
        "body": { "what": "expr:case", "expr": {"what":"expr:rel","name":"h"},
          "cases": [ { "pat": { "name": "Build_BoolOps",
                                "argnames": ["bop1","_"] },
                       "body": { "what": "expr:apply",
                                 "func": {"what":"expr:rel","name":"bop1"},
                                 "args": [ <the same shape again, binding
                                            "bop2" at position 1>,
                                           {"what":"expr:rel","name":"y"} ] } } ] } } }
    ]]

    Three things in that tree are what this example exists to exercise.
    The dictionary is an ordinary [RRecordN] whose fields are bare
    [expr:global]s -- [RGlobalRef]. Applying a bound field is an
    application whose function position is not a global -- [RAppE].
    And binding a field in order to *use* it (rather than return it
    bare, which is all [RProjN] covers) is a destructuring let --
    [RProjLet], which unlike the other two is an ordinary value-level
    shape with a real [real_eval] case and a real bullet in
    [real_to_expr_preserves_semantics], not a [None]. *)

Definition both (a b : bool) : bool := andb a b.
Definition differ (a b : bool) : bool := xorb a b.

Class BoolOps := { bop1 : bool -> bool -> bool; bop2 : bool -> bool -> bool }.
#[local] Instance and_xor : BoolOps := { bop1 := both; bop2 := differ }.

Definition mix `{BoolOps} (x y : bool) : bool := bop1 (bop2 x y) y.
Definition mix_b (x y : bool) : bool := mix x y.

(** The linked module, written out by hand to match the captured JSON
    above -- five members, in the module's own declaration order. Two
    of them are there only because [mix_b] reaches them: [xorb], which
    Coq's own [Bool] library supplies and the extraction pulls in
    whole, and [differ], which Coq eta-reduced to a bare reference to
    [xorb] and the linker therefore re-expanded into a forwarding
    member carrying [xorb]'s own parameter names. *)
Definition mix_b_module_decl : real_module_decl :=
  mk_real_module_decl
    [("xorb", ["b1"; "b2"],
      RIfBool (RRel "b1")
        (RIfBool (RRel "b2") (RBoolLit false) (RBoolLit true))
        (RRel "b2"));
     ("both", ["a"; "b"], RIfBool (RRel "a") (RRel "b") (RBoolLit false));
     ("differ", ["b1"; "b2"], RCallN "xorb" [RRel "b1"; RRel "b2"]);
     ("mix", ["h"; "x"; "y"],
      RProjLet 0 false "bop1" (RRel "h")
        (RAppE (RRel "bop1")
           [RProjLet 1 true "bop2" (RRel "h")
              (RAppE (RRel "bop2") [RRel "x"; RRel "y"]);
            RRel "y"]));
     ("mix_b", ["x"; "y"],
      RCallN "mix"
        [RRecordN [RGlobalRef "both"; RGlobalRef "differ"];
         RRel "x"; RRel "y"])].

(** Translating into the existing, already-proven [expr] subset:
    [real_module_decl_to_expr] lands on [Lang.v]'s [ERecGroup], the
    same target an N-way [Fixpoint] group already uses -- a member of
    more than one parameter is curried through plain [ELam]s. *)
Definition mix_b_expr : expr :=
  match real_module_decl_to_expr mix_b_module_decl with
  | Some e => e
  | None => EConst 0 (* unreachable: the decl above is in the recognized fragment *)
  end.

Example mix_b_module_decl_translates :
  real_module_decl_to_expr mix_b_module_decl = Some mix_b_expr.
Proof. reflexivity. Qed.

Theorem mix_b_idents_valid :
  expr_idents_valid is_valid_ident mix_b_expr = true.
Proof. reflexivity. Qed.

(** The check that matters: the translated group, entered at [mix_b]
    with [EFieldN] the same way every other group member already is,
    agrees with the real Gallina [mix_b] on *every* input -- all four,
    stated as a [forall] and discharged by computation, not by
    spot-checking one case. [mix_b x y] is [(x xor y) && y], i.e.
    [negb x && y]: true only at [(false, true)]. *)
Example mix_b_expr_matches_real_definition :
  forall x y : bool,
    eval 40 [] (EApp (EApp (EFieldN "mix_b" mix_b_expr) (EBool x)) (EBool y))
      = Some (VBool (mix_b x y)).
Proof. intros x y. destruct x; destruct y; reflexivity. Qed.

Compute py_function "mix_b" ["x"; "y"]
  (translate (EApp (EApp (EFieldN "mix_b" mix_b_expr) (EVar "x")) (EVar "y"))).

(** And the same module again, parsed from the literal bytes [coqc]
    emitted rather than hand-built -- the same standard every other
    example in this file is held to. *)
Definition mix_b_module_json : string :=
  "{""what"": ""module"", ""name"": ""Main"", ""need_magic"": false, ""need_dummy"": false, ""used_modules"": [], ""declarations"": [{""what"": ""decl:ind"", ""name"": ""bool"", ""argnames"": [], ""constructors"": [{""name"": ""True"", ""argtypes"": []}, {""name"": ""False"", ""argtypes"": []}]}, {""what"": ""decl:term"", ""name"": ""xorb"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""b1"", ""b2""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""b1""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""True"", ""argnames"": []}, ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""b2""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""True"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""False"", ""args"": []}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""False"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""True"", ""args"": []}}]}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""False"", ""argnames"": []}, ""body"": {""what"": ""expr:rel"", ""name"": ""b2""}}]}}}, {""what"": ""decl:term"", ""name"": ""both"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""a"", ""b""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""a""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""True"", ""argnames"": []}, ""body"": {""what"": ""expr:rel"", ""name"": ""b""}}, {""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""False"", ""argnames"": []}, ""body"": {""what"": ""expr:constructor"", ""name"": ""False"", ""args"": []}}]}}}, {""what"": ""decl:term"", ""name"": ""differ"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [], ""body"": {""what"": ""expr:global"", ""name"": ""xorb""}}}, {""what"": ""decl:ind"", ""name"": ""boolOps"", ""argnames"": [], ""constructors"": [{""name"": ""Build_BoolOps"", ""argtypes"": [{""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}}}, {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}}}]}]}, {""what"": ""decl:term"", ""name"": ""and_xor"", ""type"": {""what"": ""type:glob"", ""name"": ""boolOps"", ""args"": []}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [], ""body"": {""what"": ""expr:constructor"", ""name"": ""Build_BoolOps"", ""args"": [{""what"": ""expr:global"", ""name"": ""both""}, {""what"": ""expr:global"", ""name"": ""differ""}]}}}, {""what"": ""decl:term"", ""name"": ""mix"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""boolOps"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}}}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""h"", ""x"", ""y""], ""body"": {""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""h""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Build_BoolOps"", ""argnames"": [""bop1"", ""_""]}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:rel"", ""name"": ""bop1""}, ""args"": [{""what"": ""expr:case"", ""expr"": {""what"": ""expr:rel"", ""name"": ""h""}, ""cases"": [{""what"": ""case"", ""pat"": {""what"": ""pat:constructor"", ""name"": ""Build_BoolOps"", ""argnames"": [""_"", ""bop2""]}, ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:rel"", ""name"": ""bop2""}, ""args"": [{""what"": ""expr:rel"", ""name"": ""x""}, {""what"": ""expr:rel"", ""name"": ""y""}]}}]}, {""what"": ""expr:rel"", ""name"": ""y""}]}}]}}}, {""what"": ""decl:term"", ""name"": ""mix_b"", ""type"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:arrow"", ""left"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}, ""right"": {""what"": ""type:glob"", ""name"": ""bool"", ""args"": []}}}, ""value"": {""what"": ""expr:lambda"", ""argnames"": [""x"", ""y""], ""body"": {""what"": ""expr:apply"", ""func"": {""what"": ""expr:global"", ""name"": ""mix""}, ""args"": [{""what"": ""expr:global"", ""name"": ""and_xor""}, {""what"": ""expr:rel"", ""name"": ""x""}, {""what"": ""expr:rel"", ""name"": ""y""}]}}}]}".

Example mix_b_module_parsed_matches_hand_built :
  real_module_decl_of_module_json mix_b_module_json "mix_b" = Some mix_b_module_decl.
Proof. vm_compute. reflexivity. Qed.
