(** Rationals.v

    Exact rational arithmetic and the trigonometric/hyperbolic float
    primitives, end to end through the proven pipeline.

    Both exist because an external theory project asked for them (see
    docs/roadmap.md's "Consumer-facing extraction" section): its
    division-bearing formulas -- projective chart round-trips,
    homography round-trips, thin-lens focusing -- cannot be stated
    over [Z], and its analytic layer needs [sin]/[cos] alongside the
    [sqrt]/[exp]/[ln]/[pow] that already existed.

    * Rationals, without a new value shape

    A rational is an ordinary pair of integers, [VPair (VZ n) (VZ d)]
    -- not a new [value] constructor, which is what keeps this cheap
    (a new value shape costs a mechanical edit at ~90 positional
    pattern sites across [Translate.v]/[RealIR.v], counted in
    docs/roadmap.md). [EQOp]/[EQUn] carry the operation name, so the
    whole family is two constructors rather than nine.

    Results are deliberately *not* reduced to lowest terms, exactly as
    [QArith]'s own [Qplus]/[Qmult] do not reduce. That means a check
    against the real Gallina function matches on the nose rather than
    up to [Qeq], and it is why [chart_eval] below expects [(30, 42)]
    rather than [(5, 7)]. A consumer that wants a normalized value
    hands the pair to Python's [fractions.Fraction].

    The one representation invariant is [Q]'s own, [d > 0]. The
    operations preserve it (division normalizes the sign, as [Qinv]
    does) and the comparisons are the usual cross-multiplications,
    which are valid under it.

    * Trigonometry, as one extensible primitive

    [EFPrim1] names its function rather than having a constructor
    apiece, because the family is open-ended and every member has the
    identical shape. The names are spelled exactly as Coq's extraction
    emits them *and* as Python's [math] module spells them, so neither
    side needs a translation table, and [expr_idents_valid] rejects
    any name outside the list before it can reach the printer. *)

From Coq Require Import ZArith String List.
Require Import Lang.
Require Import PyLang.
Require Import Translate.
Require Import Json.
Require Import PyPrint.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

(* ----------------------------------------------------------------- *)
(** * A rational chart round-trip: [(a + b) / (1 + a * b)] *)

Definition q_one : expr := EPair (EConst 1) (EConst 1).

Definition chart_expr : expr :=
  EQOp "qdiv"
    (EQOp "qadd" (EVar "a") (EVar "b"))
    (EQOp "qadd" q_one (EQOp "qmul" (EVar "a") (EVar "b"))).

Theorem chart_idents_valid : expr_idents_valid is_valid_ident chart_expr = true.
Proof. reflexivity. Qed.

Example chart_json_roundtrip :
  parse_expr_top (print_expr chart_expr) = Some (chart_expr, "").
Proof. vm_compute. reflexivity. Qed.

(** [1/2] and [1/3] give [5/7], unreduced as [30/42] -- the same
    numerator and denominator [QArith] itself computes. *)
Example chart_eval :
  eval 20 [("a", VPair (VZ 1) (VZ 2)); ("b", VPair (VZ 1) (VZ 3))] chart_expr
  = Some (VPair (VZ 30) (VZ 42)).
Proof. reflexivity. Qed.

(** The denominator vanishes here. [QArith] sends [Qinv 0] to [0],
    rather than leaving it undefined, so this is zero rather than
    stuck -- and the generated Python agrees, which is the point of
    matching the convention instead of inventing one. *)
Example chart_eval_zero_denominator :
  eval 20 [("a", VPair (VZ (-1)) (VZ 1)); ("b", VPair (VZ 1) (VZ 1))] chart_expr
  = Some (VPair (VZ 0) (VZ 1)).
Proof. reflexivity. Qed.

Corollary chart_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate chart_expr)
    = option_map value_to_pyvalue (eval fuel rho chart_expr).
Proof. intros. apply translate_preserves_semantics. Qed.

Compute py_function "chart" ["a"; "b"] (translate chart_expr).

(* ----------------------------------------------------------------- *)
(** * Comparison and negation *)

Definition q_le_expr : expr := EQOp "qle" (EVar "a") (EVar "b").
Definition q_neg_expr : expr := EQUn "qopp" (EVar "a").
Definition q_inv_expr : expr := EQUn "qinv" (EVar "a").

Theorem q_ops_idents_valid :
  andb (expr_idents_valid is_valid_ident q_le_expr)
    (andb (expr_idents_valid is_valid_ident q_neg_expr)
          (expr_idents_valid is_valid_ident q_inv_expr)) = true.
Proof. reflexivity. Qed.

(** [1/2 <= 1/3] is false, [1/3 <= 1/2] is true -- cross-multiplied,
    so no division and no rounding anywhere. *)
Example q_le_eval_false :
  eval 10 [("a", VPair (VZ 1) (VZ 2)); ("b", VPair (VZ 1) (VZ 3))] q_le_expr
  = Some (VBool false).
Proof. reflexivity. Qed.

Example q_le_eval_true :
  eval 10 [("a", VPair (VZ 1) (VZ 3)); ("b", VPair (VZ 1) (VZ 2))] q_le_expr
  = Some (VBool true).
Proof. reflexivity. Qed.

(** Inverting a negative rational moves the sign to the numerator,
    keeping the denominator positive. *)
Example q_inv_eval_negative :
  eval 10 [("a", VPair (VZ (-5)) (VZ 7))] q_inv_expr
  = Some (VPair (VZ (-7)) (VZ 5)).
Proof. reflexivity. Qed.

Example q_inv_eval_zero :
  eval 10 [("a", VPair (VZ 0) (VZ 3))] q_inv_expr = Some (VPair (VZ 0) (VZ 1)).
Proof. reflexivity. Qed.

(** A non-rational operand is stuck, not silently coerced. *)
Example q_le_eval_stuck_on_non_rational :
  eval 10 [("a", VZ 1); ("b", VPair (VZ 1) (VZ 3))] q_le_expr = None.
Proof. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(** * A rotation, through the trigonometric primitives *)

Definition rot_expr : expr :=
  EFSub (EFMul (EVar "x") (EFPrim1 "cos" (EVar "t")))
        (EFMul (EVar "y") (EFPrim1 "sin" (EVar "t"))).

Theorem rot_idents_valid : expr_idents_valid is_valid_ident rot_expr = true.
Proof. reflexivity. Qed.

Example rot_json_roundtrip :
  parse_expr_top (print_expr rot_expr) = Some (rot_expr, "").
Proof. vm_compute. reflexivity. Qed.

Corollary rot_translation_correct :
  forall fuel rho,
    peval fuel (env_to_pyenv rho) (translate rot_expr)
    = option_map value_to_pyvalue (eval fuel rho rot_expr).
Proof. intros. apply translate_preserves_semantics. Qed.

(** A name outside the recognized list is rejected before printing --
    the check that keeps an arbitrary string out of the generated
    [math.<name>] call. *)
Example unknown_primitive_rejected :
  expr_idents_valid is_valid_ident (EFPrim1 "arctan2" (EVar "t")) = false.
Proof. reflexivity. Qed.

Compute py_function "rot" ["x"; "y"; "t"] (translate rot_expr).
