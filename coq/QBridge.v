(** * QBridge.v -- the rational model, anchored to [QArith]'s own [Q]

    [RealIR.v]'s header makes a specific claim about how the integer
    intrinsics are trusted: they are anchored "not against a
    reimplementation of Coq's arithmetic, but against Coq's own [Z]/
    [bool] operations directly, the same trust level as the kernel
    itself" -- [real_eval] on [RApp2 "add"] literally calls [Z.add].

    The rational intrinsics cannot be written that way. [Q] is a
    record of a [Z] numerator and a *[positive]* denominator, and its
    operations are recursive binary-[positive] arithmetic; running
    that in Python is exactly what [Lang.v]'s pair-of-integers model
    exists to avoid. So [qop_apply]/[qun_apply] do restate the
    arithmetic, and without this file that restatement would be
    unchecked -- a hand-written formula asserted to mean [Qplus].

    This file closes that gap: one theorem per intrinsic, each saying
    that the model computes exactly what [QArith]'s own operation
    computes, on the nose rather than up to [Qeq]. That is a stronger
    statement than it may look, and it is only available because the
    model deliberately does not reduce fractions -- [Qplus]/[Qmult]
    do not reduce either, so numerator and denominator match
    literally.

    Nothing here is extracted; like [RealBridge.v], this is a
    proof-only file whose job is to say what the computable model
    means. [Print Assumptions] on every theorem below lists exactly
    one thing, [PrimFloat.float : Set] -- the float *type*, which
    [Lang.v]'s [value] mentions in its [VFloat] arm. No axiom about
    float behaviour, and nothing project-introduced: these are the
    rationals, and they touch no float semantics at all. *)

From Coq Require Import ZArith QArith String Lia.
Require Import Lang.

Open Scope Z_scope.
(** Opened after [Z_scope] so the intrinsic *names* below are read as
    strings; [*]/[+] have no string interpretation, so the arithmetic
    still resolves to [Z]. *)
Open Scope string_scope.

(** A rational, as the [value] the recognized fragment represents it
    by: numerator and denominator side by side, the denominator
    widened from [positive] to [Z]. This is the encoding [RealJson.v]
    produces for a [Qmake] literal and the one [PyPrint.v] renders as
    a 2-tuple. *)
Definition q_value (q : Q) : value :=
  VPair (VZ (Qnum q)) (VZ (Zpos (Qden q))).

(** Reading one back is the inverse of building one, which is what
    makes the encoding faithful rather than merely suggestive. *)
Lemma as_rat_q_value : forall q, as_rat (q_value q) = Some (Qnum q, Zpos (Qden q)).
Proof. intro q. destruct q; reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(** * The binary operations *)

Theorem qadd_is_Qplus : forall a b,
  qop_values "qadd" (q_value a) (q_value b) = Some (q_value (Qplus a b)).
Proof. intros [n1 d1] [n2 d2]. reflexivity. Qed.

Theorem qmul_is_Qmult : forall a b,
  qop_values "qmul" (q_value a) (q_value b) = Some (q_value (Qmult a b)).
Proof. intros [n1 d1] [n2 d2]. reflexivity. Qed.

(** [Qminus] is [Qplus a (Qopp b)], so this one needs [f_equal] to
    line the numerators up rather than closing by computation alone. *)
Theorem qsub_is_Qminus : forall a b,
  qop_values "qsub" (q_value a) (q_value b) = Some (q_value (Qminus a b)).
Proof.
  intros [n1 d1] [n2 d2].
  assert (H : n1 * Z.pos d2 - n2 * Z.pos d1 = n1 * Z.pos d2 + - n2 * Z.pos d1) by ring.
  unfold qop_values, q_value, Qminus, Qplus, Qopp; simpl; rewrite H; reflexivity.
Qed.

(** Division needs the sign case split [Qinv] itself makes: inverting
    a negative rational moves the sign to the numerator so the
    denominator stays positive, and inverting zero gives zero rather
    than being undefined. *)
Theorem qdiv_is_Qdiv : forall a b,
  qop_values "qdiv" (q_value a) (q_value b) = Some (q_value (Qdiv a b)).
Proof.
  intros [n1 d1] [n2 d2]. unfold qop_values, q_value, Qdiv, Qinv, Qmult.
  (* Three residual goals, one per sign of the divisor's numerator;
     they mix [Z] and [positive], which is why a single [ring] call
     cannot discharge them all. *)
  destruct n2 as [|p2|p2]; simpl; repeat f_equal; try ring; try lia.
Qed.

Theorem qle_is_Qle_bool : forall a b,
  qop_values "qle" (q_value a) (q_value b) = Some (VBool (Qle_bool a b)).
Proof. intros [n1 d1] [n2 d2]. reflexivity. Qed.

(** [Qle_bool] is defined with [Z.leb], but [Qeq_bool] is defined with
    [Zeq_bool], which goes through [Z.compare] and so is not the same
    term as [Z.eqb]. They decide the same thing; this says so. *)
Lemma Z_eqb_is_Zeq_bool : forall a b, Z.eqb a b = Zeq_bool a b.
Proof.
  intros a b. unfold Zeq_bool.
  destruct (Z.eqb_spec a b) as [->|Hne].
  - rewrite Z.compare_refl. reflexivity.
  - destruct (Z.compare a b) eqn:E; try reflexivity.
    apply Z.compare_eq in E. contradiction.
Qed.

Theorem qeq_is_Qeq_bool : forall a b,
  qop_values "qeq" (q_value a) (q_value b) = Some (VBool (Qeq_bool a b)).
Proof.
  intros [n1 d1] [n2 d2]. unfold Qeq_bool, qop_values, q_value. simpl.
  rewrite Z_eqb_is_Zeq_bool. reflexivity.
Qed.

(** [QArith] has no [Qlt_bool], so this one is anchored to the
    cross-multiplied comparison [Qlt] is *defined* as ([Qnum a * QDen b
    < Qnum b * QDen a]), stated via [Z.ltb] so it is the same decision
    procedure rather than a propositional restatement. *)
Theorem qlt_is_cross_multiplied : forall a b,
  qop_values "qlt" (q_value a) (q_value b)
  = Some (VBool (Z.ltb (Qnum a * Zpos (Qden b)) (Qnum b * Zpos (Qden a)))).
Proof. intros [n1 d1] [n2 d2]. reflexivity. Qed.

Corollary qlt_reflects_Qlt : forall a b,
  qop_values "qlt" (q_value a) (q_value b) = Some (VBool true) <-> Qlt a b.
Proof.
  intros a b. unfold Qlt. split.
  - intro H. rewrite qlt_is_cross_multiplied in H.
    injection H as H. apply Z.ltb_lt. exact H.
  - intro H. rewrite qlt_is_cross_multiplied.
    apply Z.ltb_lt in H. rewrite H. reflexivity.
Qed.

(* ----------------------------------------------------------------- *)
(** * The unary operations *)

Theorem qopp_is_Qopp : forall a,
  qun_values "qopp" (q_value a) = Some (q_value (Qopp a)).
Proof. intros [n d]. reflexivity. Qed.

Theorem qinv_is_Qinv : forall a,
  qun_values "qinv" (q_value a) = Some (q_value (Qinv a)).
Proof. intros [n d]. destruct n as [|p|p]; reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(** * What this does and does not say

    It says: on a value that really encodes a rational, every
    recognized rational intrinsic computes [QArith]'s own result,
    numerator and denominator exactly.

    It does not say anything about values that are not of that shape.
    Those are stuck ([as_rat] is [None]), which is the same honest
    partiality every other shape mismatch in this project gets, and
    is checked directly in examples/Rationals.v.

    Combined with [Translate.v]'s [translate_preserves_semantics],
    which carries [eval] to [peval] for these constructs like any
    other, the chain from a real [QArith] formula to the generated
    Python is anchored at both ends: the name is recognized as the
    operation it claims to be, and the translation preserves it. *)
