(** Lang.v

    The source language: the (deliberately small, first) subset of Gallina
    expressions that coq2py's translator accepts. This stands in for a
    restricted "CoqIR" until ingestion is wired to
    Coq's own [Extraction Language JSON] output -- see docs/roadmap.md for
    the current, honest status of that gap.

    Values are no longer bare integers: a [value] is an integer, a
    boolean, or a pair of values (recursively), reflecting the addition
    of pairs/tuples and genuine boolean-valued comparisons in place of
    the earlier "if equals zero" hack. [eval] is partial exactly where an
    operation is applied to a value of the wrong shape (e.g. [EAdd]
    applied to a boolean) -- there is no separate static type system here,
    so "ill-typed" terms simply get stuck ([None]), the same way a failed
    variable lookup already did.

    [eval] is the formal semantics we assign to this subset: what a term
    *means*, independent of any translation target. The translator's
    correctness theorem (see Translate.v) is stated against this.

    [VFloat]/[EFConst]/[EFAdd]/[EFSub]/[EFMul]/[EFDiv] add Coq's
    primitive, IEEE-754-backed [PrimFloat.float] as a fourth value shape,
    per docs/roadmap.md's "real target is physics" discussion: this is the
    numeric type the discretized-simulator work needs, chosen over a
    fixed-point encoding over [Z] because it extracts to OCaml's native
    [float] (see Extract.v) with no new dependency, the same way [Z]
    already extracts to native [int]. It is deliberately a same-shape
    value (not mixed into [VZ]/arithmetic on [Z]) -- floats and integers
    don't silently coerce into each other here any more than booleans and
    integers already don't. [EFEq]/[EFLt]/[EFLe] mirror [EEq]/[ELt]/[ELe]
    for floats, returning [VBool] the same way; there is still no
    [EIf]-usable float-to-bool coercion beyond that (a float condition
    gets stuck, same as any other wrong-shape value).

    [EFOpp] (unary float negation) calls [PrimFloat.opp] directly, the
    same way every other float operation here calls its own [PrimFloat]
    primitive directly -- deliberately *not* translated as "multiply by
    -1" or "subtract from 0" the way a recognizer without its own
    dedicated constructor might have to: those are only *almost* the
    same operation as [opp] under IEEE-754 signed zero ([0.0 - 0.0 =
    +0.0], but [opp 0.0 = -0.0] -- confirmed directly), so a real,
    dedicated [EFOpp] is what actually keeps this exact, not an
    approximation with a known edge case (`docs/roadmap.md`'s
    Coquelicot section used to carry this as an open gap for exactly
    this reason, before this constructor existed).

    [EFAbs] (absolute value) calls [PrimFloat.abs] directly, for the
    same reason [EFOpp] does: a workaround built from existing pieces
    (e.g. [EIf (EFLt e (EFConst 0)) (EFOpp e) e]) is only *almost*
    right -- IEEE-754 equality doesn't distinguish signed zero
    ([-0.0 < 0.0] is [false], since [-0.0 = 0.0]), so that [EIf] takes
    the "else" branch and returns [-0.0] unchanged, while
    [PrimFloat.abs (-0.0) = 0.0] (confirmed directly) clears the sign
    unconditionally. Coquelicot's own [Rabs] is the motivating case:
    it extracts as a plain named [rabs] global call (confirmed
    directly), the same recognizable-intrinsic shape every other
    [R]-operation here already has, even though [Rabs]'s own Gallina
    definition is a decidability case split ([Rcase_abs]/[total_order_T])
    this project has no interest in extracting literally.

    [EFSqrt] (square root) calls [PrimFloat.sqrt] directly -- here
    there is not even an *almost*-right workaround to reject the way
    [EFOpp]/[EFAbs] each had one: nothing already in this [expr] --
    built only from [+]/[-]/[*]/[/] -- can compute a square root at
    all, so a dedicated primitive is not just more exact, it is the
    only option. Confirmed directly against a real Coquelicot-adjacent
    probe (["sqrt (x * x + y * y)"]): Coq's own [Reals.R_sqrt.sqrt]
    extracts as a plain named [sqrt] global call, the same shape
    [rplus]/[rmult]/[ropp]/[rabs] already have, even though its own
    Gallina definition goes through [Rsqrt_exists] and a classical
    completeness argument this project has no interest in extracting
    literally.

    [EFMax e1 e2]/[EFMin e1 e2] (confirmed directly: [Rmax x y] and
    [Rmin x y] each extract as a plain binary [rmax]/[rmin] global
    call) are a different kind of addition than
    [EFOpp]/[EFAbs]/[EFSqrt]: [PrimFloat] has no native max/min
    primitive to call *at all*, so [EFMax]/[EFMin] are defined
    directly in Gallina, via [PrimFloat.ltb] (already trusted) --
    [if f1 < f2 then f2 else f1] for max, [if f2 < f1 then f2 else
    f1] for min. Choosing *which* operand a tie (signed zero: [0.0]
    and [-0.0] compare equal) returns is a genuine, explicit choice
this project introduces here, not a hidden assumption -- classical
    [R] has no signed zero at all, so there is no "faithful to
    Coquelicot" answer to match in the first place (the same kind of
    boundary [RealBridge.v]'s own rounding axioms already draw).
    Confirmed directly, this choice exactly matches real Python's own
    [max]/[min] builtins' tie-breaking (both return their *first*
    argument on a tie: [max(0.0, -0.0) = 0.0], [max(-0.0, 0.0) =
    -0.0]), so [PyPrint.v] can render [EFMax]/[EFMin] as plain
    [max(...)]/[min(...)] calls with no further workaround needed,
    and the only property that actually matters --
    [translate_preserves_semantics] -- holds unconditionally either
    way.

    [EFExp]/[EFLn]/[EFPow] (exp, natural log, and a binary real power)
    are a *fourth* kind of addition, distinct from each of the three
    above: [PrimFloat] has no native transcendental primitive to call
    at all (confirmed directly: [Print PrimFloat] lists [abs]/[sqrt]/
    [opp]/[eqb]/[ltb]/[leb]/[compare]/[mul]/[add]/[sub]/[div] and the
    bit-level [of_uint63]/[normfr_mantissa]/[frshiftexp]/[ldshiftexp]/
    [next_up]/[next_down] -- nothing resembling [exp]/[log]/[pow]),
    *and*, unlike [EFMax]/[EFMin], there is no way to build one from
    what's already here either: [+]/[-]/[*]/[/]/[sqrt]/[abs]/[opp]/
    comparisons cannot compute a transcendental function by any finite
    composition. So [prim_exp]/[prim_ln]/[prim_pow] below are declared
    as new [Axiom]s -- a genuinely new trust category this project
    introduces, distinct from the ones docs/duality.md already documents
    ([PrimFloat]'s own kernel-trusted primitives; the stdlib's
    [FloatAxioms.SF2Prim_Prim2SF]). Deliberately kept to the *barest*
    honest claim: each axiom only asserts a function of the right
    *type* exists ([float -> float], or [float -> float -> float] for
    [prim_pow]) -- no equation or property about what it computes is
    assumed, not even "agrees with Coq's classical [Rpower]/[exp]/[ln]
    on any particular input". That means these axioms carry no
    semantic content to prove anything *about* -- which is exactly
    what makes them safe to add: [translate_preserves_semantics]'s new
    cases below hold simply because [eval]/[peval] both call the same
    opaque [prim_exp]/[prim_ln]/[prim_pow] on the same argument, the
    same reason [EFSqrt]'s own case is trivial, *not* because anything
    is known about the result. The one-time cost this honestly defers
    elsewhere: [prim_exp]/[prim_ln]/[prim_pow] have no Gallina body, so
    [vm_compute]/[simpl] get permanently stuck on them -- a concrete
    "matches this exact float" check (the style every arithmetic-only
    example in this project already uses) is not available for any
    [expr] built from these; what *is* checked (see
    `examples/CoquelicotDemo.v`) is the translation/round-trip proof
    chain structurally, `Print Assumptions` confirming exactly these
    three new axioms (and no others) appear, and the *generated
    Python* actually running and producing numerically sensible
    results -- real [math.exp]/[math.log]/[math.pow] are computable,
    even though the axiomatized Coq side deliberately isn't. See
    [Extract.v] for where [prim_exp]/[prim_ln]/[prim_pow] are realized
    (bound to OCaml's own transcendental functions) and
    `docs/roadmap.md` for the full write-up.

    [ERepeat n x body init] is bounded iteration: evaluate [init] to a
    starting value, then apply [body] (with [x] bound to the current
    value) exactly [n] times, [n] a literal [nat] fixed at "compile
    time" -- not a runtime-computed count. Its own recursion is plain
    structural recursion on [n], needing no fuel on its own -- but seeing
    why that doesn't extend to real functions is exactly the motivation
    for the fuel parameter described next.

    [EDiv]/[EMod] are integer floor-division/modulo, matching Python's
    [//]/[%] exactly (including for negative operands -- Coq's [Z.div]/
    [Z.modulo] already use the same floor convention Python does, unlike
    OCaml's native [/]/[mod], which truncates toward zero; this is
    exactly why [ExtrOcamlZInt] declines to give them a native-[int]
    realizer, extracting their real recursive definition instead --
    slower, but correct, the same accepted tradeoff as [Z] not being
    arbitrary-precision). Division by zero is *undefined* here: [eval]
    gets stuck ([None]) on a zero divisor rather than reaching for
    [Z.div]'s own (silently total, defaults-to-0) convention, so that
    [eval]'s domain matches Python's own -- [//]/[%] raise
    [ZeroDivisionError] on a zero divisor too. See [eval_div_correct] for
    the precondition this buys: given [b <> 0], [EDiv]/[EMod] compute
    exactly [Z.div]/[Z.modulo], no more, no less.

    * Functions, closures, and why [eval] now needs fuel

    [ELam param body] builds a closure value ([VClosure]) capturing the
    *current* environment -- standard lexical scoping. [EApp func arg]
    applies one. [ERec f param body] is the recursive variant: inside
    [body], [EVar f] resolves to the closure itself (rebuilt and rebound
    on every call), which is what lets a function call itself -- there is
    deliberately no other way to write recursion in this language, so
    every recursive [expr] is visibly, syntactically recursive via
    [ERec], not accidentally so via some other combination.

    This is also why [eval] takes an explicit [fuel : nat] first
    argument, decremented by one on *every* call (the same fuel-as-
    recursion-governor pattern [Json.v]'s [parse_expr] already uses, for
    the same underlying reason). It is not an optional optimization: once
    a closure can be returned, stored, and re-applied, [EApp]'s case
    needs to evaluate a [body] that is *not* a structural subterm of the
    [expr] [eval] was originally called on (it is a subterm of wherever
    the closure was first built, possibly a value flowing through
    several other applications first) -- Coq's guardedness checker
    rejects exactly this shape of recursive call outright, as it must:
    this language can now express genuine, unbounded recursion (an
    [ERec] applied without a decreasing argument diverges, the same as in
    Python), so no *total* evaluator for it can exist without an explicit
    resource bound. Running out of fuel ([eval 0 _ _ = None], or fuel
    reaching [0] partway through) is "stuck" the same way an unbound
    variable or a wrong-shape value already is -- indistinguishable from
    any other [None], and *not* claimed to correspond to anything on the
    Python side (an infinite Python loop just doesn't return; there is no
    "ran out of fuel" exception to match against, so this is one place
    the source and target semantics only agree on *terminating* runs,
    stated as a hypothesis rather than silently assumed -- see
    [Translate.v]'s correctness theorem).

    [ENil]/[ECons]/[EListMatch] add lists -- a genuine new *inductive*
    value shape, not another scalar operator, and (together with
    [ERec]) this subset's first real "recurse over the structure of a
    value" pattern: [EListMatch scrutinee nilcase hd tl conscase]
    evaluates [scrutinee] and either runs [nilcase] (empty list) or
    binds [hd]/[tl] to the head and tail and runs [conscase] (non-empty)
    -- the same two-case shape [Coq.Lists.List.list]'s own [match] has.
    A list of the wrong shape (or a scrutinee that isn't a list at all)
    gets stuck, same as everywhere else.

    [ERecord k1 e1 k2 e2]/[EField name e] add named-field records --
    Gallina's record types, in miniature: deliberately capped at exactly
    two fields, the same way [EPair]/[VPair] are capped at two
    components rather than supporting arbitrary-arity tuples. A general
    N-field record would need [expr] to embed a *list* of fields, and
    while [eval] can process such a list just fine computationally (the
    same way it already processes a closure's captured environment or a
    list value), [Json.v]'s round-trip proof inducts directly on [expr]
    rather than on fuel, and Coq's auto-generated induction principle
    for [expr] does not hand back a usable inductive hypothesis for
    sub-expressions buried inside a list field -- fixing the arity at
    two sidesteps that entirely, with no loss of expressiveness (nest,
    the same way three-or-more-tuples already nest pairs: [ERecord "a"
    e1 "rest" (ERecord "b" e2 "c" e3)] is a genuine 3-field record).

    [ERecMut f1 param1 body1 f2 param2 body2] is [ERec]'s mutual-
    recursion cousin -- two functions that may each call *both* of
    themselves, returned together as [VPair clo1 clo2] (so the usual
    [EFst]/[EApp] or [ESnd]/[EApp] picks out and calls either one). As
    with records, this is deliberately capped at exactly two functions
    rather than an arbitrary mutually-recursive group, for the same
    underlying reason: a general group needs [expr] to embed a *list*
    of (name, param, body) triples, which [Json.v]'s structural
    induction on [expr] can't hand back a usable hypothesis for. Unlike
    [ERecord], the cap here isn't just a proof-engineering convenience
    -- it reflects a real representation choice: [VClosureMut] bundles
    *both* bodies into a single value (tagged with a [which : bool]
    saying which of the two it currently stands for), rather than two
    separate [VClosure]s each somehow pointing at the other -- Coq
    values have no cycles, so "two closures that capture each other" is
    only representable by each one carrying *all* the information
    needed to reconstruct either side, which is exactly what bundling
    both bodies together does. [EApp] reconstructs *both* siblings'
    bindings into the callee's environment on every call, the same way
    it already reconstructs [ERec]'s single self-binding.

    [EInl e]/[EInr e]/[ECase scrutinee x1 case1 x2 case2] round out the
    basic algebraic-data-type trio this subset now has: [EPair]/
    [ERecord] are *products* (a value of each component, always both),
    [EInl]/[EInr] are the dual *sum* (a value tagged as one of exactly
    two alternatives, [VInl]/[VInr] -- the same shape as Coq's own
    [sum]/[inl]/[inr]), and [ERec]/[ERecMut] give structural recursion
    over either. [ECase] is the eliminator: it evaluates [scrutinee]
    and runs [case1] with [x1] bound to the payload if it was [VInl],
    or [case2] with [x2] bound if it was [VInr] -- the same two-case
    shape [EListMatch] already has for [Nil]/[Cons], just for a sum
    type general enough to tag *any* value, not only lists. Like
    [EPair], there is deliberately no fixed arity limit to work around
    here: a sum of more than two alternatives already nests, the same
    way a 3-tuple nests two [EPair]s ([EInr (EInl e)] is "the third of
    three cases").

    [ENone]/[ESome e]/[EOptionMatch scrutinee nonecase x somecase]:
    Coq's own [option], confirmed directly (`RealIR.v`'s header has the
    probe) to extract [None]/[Some v] as 0-/1-argument constructors
    the same way [True]/[False] or [Nil]/[Cons] do -- *not* modeled as
    [EInl]/[EInr] with a dummy payload for [None], since [EInl]/[EInr]
    are specifically the *two-alternative, both-carry-a-payload* sum
    (confirmed by their own type: [EInl (e : expr)]/[EInr (e : expr)],
    no "[EInl] with nothing" case exists), not Coq's actual, separate
    [option] type -- a dedicated pair of constructors stays honest
    about which real Coq type is in play, the same reason [EFOpp]
    isn't [EFSub (EFConst 0) _]. [VNone]/[VSome] round out [value] the
    same way; [EOptionMatch] is [ECase]'s cousin, binding [x] to the
    payload only on the [Some] branch (there is nothing to bind for
    [None]).

    [EStrConst s]/[EStrConcat e1 e2]/[EStrEq e1 e2] add a fifth scalar
    value shape, [VStr], alongside [VZ]/[VBool]/[VFloat] -- genuine
    first-class strings, not just the identifiers [var] was already
    used for everywhere else in this file. [EStrConst]'s payload has
    type [var] (= [string]) for that reason -- reusing [var] rather
    than inventing a second string type -- but [expr_idents_valid]
    places *no* [is_valid_ident] restriction on it (unlike [EVar]'s
    name): any string is a valid [EStrConst] literal, including one
    containing a quote or backslash, round-tripped through [Json.v]'s
    [quote_text]/[parse_qtext] -- a real escaping codec, not the
    identifier-only [quote_string]/[parse_qstring] every *name* in
    this file (vars, record/field keys, ...) still uses, since those
    genuinely can't contain arbitrary text. *)

(** [ERecordN fields]/[EFieldN name e] generalize [ERecord]/[EField] to
    an arbitrary number of named fields -- see this file's [eval] cases
    and docs/roadmap.md for the design rationale. *)

(** [ERecGroup fns] generalizes [ERecMut] to an arbitrary number of
    mutually-recursive functions, each named, each possibly calling
    any sibling (including itself) by name. It deliberately reuses
    [ERecordN]'s own machinery rather than inventing a parallel
    position-indexed representation: [ERecGroup fns] evaluates to a
    [VRecordN] whose fields are the group's own names, each mapped to
    a [VClosureGroup] -- so an individual member is picked out of the
    group with the *same* [EFieldN] that already picks a field out of
    any other [VRecordN], not a new selector. [VClosureGroup fns cenv
    self_name] is [VClosure]'s cousin: it doesn't carry its own
    [param]/[body] directly (unlike [VClosure]/[VClosureMut], which
    is why [EApp] needs [lookup_group_fn] to find them from
    [self_name] first) -- carrying the *name* rather than, say, a
    numeric index keeps the field names [EFieldN] already requires as
    the one and only way to identify a member, with nothing to keep
    in sync. [EApp]'s own case rebuilds *every* member's binding
    (itself included) into the callee's environment before evaluating
    its body, generalizing the single/double self-binding
    [ERec]/[ERecMut]'s own [EApp] cases already reconstruct -- this
    needs a nested [fix] over [fns] the same way [ERecordN]'s own
    [eval] case needs one over its fields (see that case's comment),
    not a second top-level mutually-recursive [Fixpoint]. Validated
    first in an isolated prototype (including a genuine 3-way cross-
    call, f calling g calling h) before being applied here verbatim --
    see docs/roadmap.md. *)

(** [EArrConst]/[EArrGet]/[EArrSet] (a [VArray], backed by a plain
    [list value] the same way [VList] already is) are this project's
    first step into docs/roadmap.md's "Active goal" Phase 1 (numpy-
    shaped array semantics). Deliberately a *bounded* first slice, not
    the whole numpy formalization: [VArray] is an ordinary, immutable
    Gallina value, so [EArrSet] is McCarthy-style functional update
    (returns a *new* array with one element replaced) -- real numpy
    view-vs-copy aliasing/mutation semantics, and broadcasting over
    ranks other than exactly 1, both stay explicitly out of scope here,
    as docs/roadmap.md's own Phase 1 entry already commits to tackling
    1-D/fixed-shape first. The distinguishing feature over [VList]/
    [EListMatch] (which already models a structural, Nil/Cons-shaped
    list) is *indexed* access: [EArrGet]/[EArrSet] look up/replace by
    a position computed at runtime, via [nth_error]/[firstn]/[skipn],
    not by structural recursion down to the right Cons cell. Validated
    first in an isolated, throwaway prototype (a minimal source/target
    pair with no vars or fuel, just this construct) confirming the
    [ERecordN]-style proof technique needed for [EArrConst]'s own list-
    of-elements field carries over with **zero new axioms** -- pure
    list manipulation, not a new numeric primitive -- see
    docs/roadmap.md for the write-up, including the one proof wrinkle
    it surfaced ([simpl] one-step-unfolding [skipn (S n) l], the same
    gotcha this project's own [coq_rewrite_anonymous_fix_mismatch]
    session memory already documents for a different function, fixed
    the same way: a one-line refold lemma instead of fighting [simpl]'s
    unfolding depth a second way). *)

(** [EArrMap2 x y body a b] is Phase 1's second slice: rank-1 numpy
    *broadcasting*, as one elementwise binary map. [a] and [b] are
    evaluated once each; [broadcast2] (below) pairs their elements up
    under exactly numpy's own rank-1 rule -- two arrays of equal
    length pair positionally, a length-1 array or a non-array
    ("scalar") operand is repeated against the other side's length,
    anything else (unequal lengths, neither 1; or two scalars, which
    is not an array operation at all) gets stuck -- and [body] is then
    evaluated once per pair with [x]/[y] bound to that pair's two
    elements, the same binder-extends-[rho] shape [EListMatch]/[ECase]/
    [EOptionMatch] already use, collecting the results into a fresh
    [VArray]. Still McCarthy-style (a new array, nothing mutated), so
    the aliasing/mutation question the first slice deferred stays
    deferred; and still rank 1 only, with the broadcasting rule stated
    directly on lengths rather than on a shape list, so multi-rank
    shapes stay deferred too -- see docs/roadmap.md. *)

(** [EArrLen]/[EArrSlice]/[EArrConcat] are Phase 1's third slice:
    the shape-level operations a stencil needs around [EArrMap2] --
    [len(arr)], [arr[lo:hi]] with Python's own slice rule (a negative
    bound counts from the end, both bounds clamp to [0, len], an
    empty range is empty, never an error -- [slice_list] below, stated
    once and shared with PyLang.v), and tuple concatenation. A slice
    is a *copy* here, as every value is: numpy's slice-is-a-view
    distinction is unobservable without mutation, and this model has
    none (still the deferred question, see docs/roadmap.md). *)

(** [EArrMap x body arr] maps [body] over [arr]'s *outer* axis only,
    binding [x] to each element in turn -- the unary companion of
    [EArrMap2], with no broadcasting to speak of. Its reason to exist
    is rank > 1: a rank-N array here is a rank-1 array whose elements
    are rank-(N-1) arrays (nothing new in [value]), elementwise N-D
    operations are nested [EArrMap2]s, and the one thing that nesting
    cannot say is "do this to every row" -- slice every row, say,
    which is how [u[1:-1, 1:-1]] is written in this model. Shapes are
    statically known in a typed Coq source, so the nesting depth is
    always known when the term is written; numpy's *implicit*
    trailing-axis alignment at run time is deliberately not modelled
    as a rule -- see docs/roadmap.md. *)

From Coq Require Import ZArith String List Bool.
From Coq Require Import Floats.PrimFloat.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

(** New, project-introduced axioms for the three transcendental
    primitives [PrimFloat] itself doesn't have -- see this file's own
    header comment (the [EFExp]/[EFLn]/[EFPow] paragraph) for why
    these are axioms at all and exactly how little they claim. *)
Axiom prim_exp : float -> float.
Axiom prim_ln : float -> float.
Axiom prim_pow : float -> float -> float.

(** The trigonometric and hyperbolic family, in exactly the same
    honestly-scoped axiom category as [prim_exp]/[prim_ln]/[prim_pow]
    above: [PrimFloat] has no primitive for any of them, and this file
    claims nothing about their values beyond being functions of a
    float. They exist as *one* [expr] constructor rather than nine,
    [EFPrim1] below, because the family is open-ended and every member
    has the identical shape -- one float in, one float out -- so a
    constructor apiece would multiply six files' worth of cases by
    nine for no expressive gain. The name is checked against
    [is_prim1_name] by [expr_idents_valid], so an unrecognized name
    can never reach the printer. *)
Axiom prim_sin : float -> float.
Axiom prim_cos : float -> float.
Axiom prim_tan : float -> float.
Axiom prim_asin : float -> float.
Axiom prim_acos : float -> float.
Axiom prim_atan : float -> float.
Axiom prim_sinh : float -> float.
Axiom prim_cosh : float -> float.
Axiom prim_tanh : float -> float.

Definition var := string.

(** * Rationals

    [QArith]'s [Q] is a record of a [Z] numerator and a [positive]
    denominator, and its operations extract as ordinary recursive
    functions over Coq's binary [positive] encoding -- correct, but
    absurd to run in Python. They are therefore treated as intrinsics
    (the same move this project already makes for [Z.add] and
    friends): the extracted bodies are ignored and the *names* are
    recognized, with the semantics below standing in for them.

    A rational is represented as an ordinary [VPair (VZ n) (VZ d)] --
    no new [value] constructor, so none of the positional-pattern
    ripple a new value shape costs. It renders in Python as a plain
    2-tuple, which the consumer can hand to [fractions.Fraction].

    Results are *not* reduced to lowest terms, exactly as [QArith]'s
    own [Qplus]/[Qmult] do not reduce: they are the same unreduced
    numerator and denominator Coq computes, so a check against the
    real Gallina function matches on the nose rather than up to
    [Qeq]. The representation invariant is the one [Q] enforces in its
    type, [d > 0]; [qop_apply] preserves it (it normalizes the sign on
    division, as [Qinv] does) and the comparisons are the usual
    cross-multiplications, which are valid under it. *)
Inductive qresult : Type := QNum (n d : Z) | QBool (b : bool).

Definition is_qop_name (op : var) : bool :=
  existsb (fun s => if string_dec op s then true else false)
    ["qadd"; "qsub"; "qmul"; "qdiv"; "qle"; "qlt"; "qeq"]%list.

Definition is_qun_name (op : var) : bool :=
  existsb (fun s => if string_dec op s then true else false) ["qopp"; "qinv"]%list.

Definition qop_apply (op : var) (n1 d1 n2 d2 : Z) : option qresult :=
  if string_dec op "qadd" then Some (QNum (n1 * d2 + n2 * d1) (d1 * d2))
  else if string_dec op "qsub" then Some (QNum (n1 * d2 - n2 * d1) (d1 * d2))
  else if string_dec op "qmul" then Some (QNum (n1 * n2) (d1 * d2))
  else if string_dec op "qdiv" then
    (* [Qdiv x y] is [Qmult x (Qinv y)], and [Qinv] sends a zero
       numerator to [0#1] rather than being undefined -- so division
       by zero yields zero here too, matching QArith exactly rather
       than getting stuck. *)
    (if Z.eqb n2 0 then Some (QNum 0 d1)
     else if Z.ltb n2 0 then Some (QNum (- (n1 * d2)) (- (d1 * n2)))
     else Some (QNum (n1 * d2) (d1 * n2)))
  else if string_dec op "qle" then Some (QBool (Z.leb (n1 * d2) (n2 * d1)))
  else if string_dec op "qlt" then Some (QBool (Z.ltb (n1 * d2) (n2 * d1)))
  else if string_dec op "qeq" then Some (QBool (Z.eqb (n1 * d2) (n2 * d1)))
  else None.

Definition qun_apply (op : var) (n d : Z) : option qresult :=
  if string_dec op "qopp" then Some (QNum (- n) d)
  else if string_dec op "qinv" then
    (if Z.eqb n 0 then Some (QNum 0 1)
     else if Z.ltb n 0 then Some (QNum (- d) (- n))
     else Some (QNum d n))
  else None.

(** The names [EFPrim1] accepts. Deliberately the same spelling Coq's
    own extraction emits for these functions (confirmed by probe:
    [sin], [cos], [tan], [atan], [cosh], ... unqualified) *and* the
    same spelling Python's [math] module uses, so neither side needs a
    translation table. *)
Definition is_prim1_name (fn : var) : bool :=
  existsb (fun s => if string_dec fn s then true else false)
    ["sin"; "cos"; "tan"; "asin"; "acos"; "atan"; "sinh"; "cosh"; "tanh"]%list.

(** [prim_z_to_float]: converts an exact [Z] to the nearest-representable
    [float] -- the realization an [IZR k] call needs when [k] is a
    runtime value rather than a literal Coq could fold at JSON-parse
    time (see [RealIR.v]'s [RIZR]). Same honestly-scoped axiom
    category as [prim_exp]/[prim_ln]/[prim_pow]: [PrimFloat] has no Z
    primitive, and this claims nothing about the result beyond being
    a function of [z]. *)
Axiom prim_z_to_float : Z -> float.

(** [pow_float]: repeated multiplication, structured identically to
    the Reals library's own [pow] ([pow r 0 = 1], [pow r (S n) = r *
    pow r n]) -- a real Gallina [Fixpoint], not an axiom, since it is
    pure structural recursion over an already-finite [nat] baked into
    the term (the same "a literal count carried directly in the
    constructor, not an [expr]" shape [ERepeat]'s own [n : nat]
    argument already has). *)
Fixpoint pow_float (f : float) (n : nat) : float :=
  match n with
  | O => 1%float
  | S n' => PrimFloat.mul f (pow_float f n')
  end.

Definition prim1_apply (fn : var) (f : float) : option float :=
  if string_dec fn "sin" then Some (prim_sin f)
  else if string_dec fn "cos" then Some (prim_cos f)
  else if string_dec fn "tan" then Some (prim_tan f)
  else if string_dec fn "asin" then Some (prim_asin f)
  else if string_dec fn "acos" then Some (prim_acos f)
  else if string_dec fn "atan" then Some (prim_atan f)
  else if string_dec fn "sinh" then Some (prim_sinh f)
  else if string_dec fn "cosh" then Some (prim_cosh f)
  else if string_dec fn "tanh" then Some (prim_tanh f)
  else None.

Inductive expr : Type :=
  | EConst (z : Z)
  | EBool (b : bool)
  | EVar (x : var)
  | EAdd (e1 e2 : expr)
  | ESub (e1 e2 : expr)
  | EMul (e1 e2 : expr)
  | EEq (e1 e2 : expr)
  | ELt (e1 e2 : expr)
  | ELe (e1 e2 : expr)
  | EAnd (e1 e2 : expr)
  | EOr (e1 e2 : expr)
  | ENot (e : expr)
  | EIf (c e1 e2 : expr)
  | EPair (e1 e2 : expr)
  | EFst (e : expr)
  | ESnd (e : expr)
  | ELet (x : var) (e1 e2 : expr)
  | EFConst (f : float)
  | EFAdd (e1 e2 : expr)
  | EFSub (e1 e2 : expr)
  | EFMul (e1 e2 : expr)
  | EFDiv (e1 e2 : expr)
  | EFEq (e1 e2 : expr)
  | EFLt (e1 e2 : expr)
  | EFLe (e1 e2 : expr)
  | EFOpp (e : expr)
  | EFAbs (e : expr)
  | EFSqrt (e : expr)
  | EFMax (e1 e2 : expr)
  | EFMin (e1 e2 : expr)
  | EFExp (e : expr)
  | EFLn (e : expr)
  | EFPow (e1 e2 : expr)
  | ERepeat (n : nat) (x : var) (body init : expr)
  | EDiv (e1 e2 : expr)
  | EMod (e1 e2 : expr)
  | ELam (param : var) (body : expr)
  | ERec (f param : var) (body : expr)
  | ERecMut (f1 param1 : var) (body1 : expr) (f2 param2 : var) (body2 : expr)
  | EApp (func arg : expr)
  | ENil
  | ECons (hd tl : expr)
  | EListMatch (scrutinee nilcase : expr) (hd tl : var) (conscase : expr)
  | ERecord (k1 : var) (e1 : expr) (k2 : var) (e2 : expr)
  | EField (name : var) (e : expr)
  | EInl (e : expr)
  | EInr (e : expr)
  | ECase (scrutinee : expr) (x1 : var) (case1 : expr) (x2 : var) (case2 : expr)
  | EStrConst (s : var)
  | EStrConcat (e1 e2 : expr)
  | EStrEq (e1 e2 : expr)
  | ERecordN (fields : list (var * expr))
  | EFieldN (name : var) (e : expr)
  | ERecGroup (fns : list (var * var * expr))
  | ENone
  | ESome (e : expr)
  | EOptionMatch (scrutinee nonecase : expr) (x : var) (somecase : expr)
  | EArrConst (es : list expr)
  | EArrGet (arr idx : expr)
  | EArrSet (arr idx val : expr)
  | EArrMap2 (x y : var) (body a b : expr)
  | EArrLen (arr : expr)
  | EArrSlice (arr lo hi : expr)
  | EArrConcat (a b : expr)
  | EArrMap (x : var) (body arr : expr)
  | EFPrim1 (fn : var) (e : expr)
  | EQOp (op : var) (e1 e2 : expr)
  | EQUn (op : var) (e : expr)
  | EFOfZ (e : expr)
  | EFPowN (base : expr) (n : nat).

(** A value is now possibly a function: [VClosure self param body cenv]
    is [fun param => body] (or, if [self = Some f], the same but with
    [f] bound to the closure itself inside [body]), closed over the
    environment [cenv] it was created in. [value] can refer to [expr]
    directly (for [body]) and to itself (for [cenv], via [list (var *
    value)]) because both are already fully defined above/structurally
    nested -- no forward reference or mutual-inductive declaration
    needed. *)
Inductive value : Type :=
  | VZ (z : Z)
  | VBool (b : bool)
  | VPair (v1 v2 : value)
  | VFloat (f : float)
  | VClosure (self : option var) (param : var) (body : expr) (cenv : list (var * value))
  | VList (vs : list value)
  | VRecord (k1 : var) (v1 : value) (k2 : var) (v2 : value)
  | VClosureMut (f1 param1 : var) (body1 : expr) (f2 param2 : var) (body2 : expr)
      (cenv : list (var * value)) (which : bool)
  | VInl (v : value)
  | VInr (v : value)
  | VStr (s : var)
  | VRecordN (fields : list (var * value))
  | VClosureGroup (fns : list (var * var * expr)) (cenv : list (var * value)) (self_name : var)
  | VNone
  | VSome (v : value)
  | VArray (vs : list value).

(** Runtime environments: a simple association list from variable names to
    values. This is intentionally the same representation on both the
    source and target side (see PyLang.v) -- for this subset, "the state of
    a running Python interpreter" and "the state of evaluating a Gallina
    term" are both honestly just "a mapping from names to values". *)
(** A [value] read as a rational, and the two intrinsic applications
    lifted to values -- shared with PyLang.v's mirror so both sides
    compute the identical arithmetic. *)
Definition as_rat (v : value) : option (Z * Z) :=
  match v with
  | VPair (VZ n) (VZ d) => Some (n, d)
  | _ => None
  end.

Definition qresult_value (r : qresult) : value :=
  match r with QNum n d => VPair (VZ n) (VZ d) | QBool b => VBool b end.

Definition qop_values (op : var) (v1 v2 : value) : option value :=
  match as_rat v1, as_rat v2 with
  | Some (n1, d1), Some (n2, d2) => option_map qresult_value (qop_apply op n1 d1 n2 d2)
  | _, _ => None
  end.

Definition qun_values (op : var) (v : value) : option value :=
  match as_rat v with
  | Some (n, d) => option_map qresult_value (qun_apply op n d)
  | None => None
  end.

Definition env := list (var * value).

Fixpoint lookup (rho : env) (x : var) : option value :=
  match rho with
  | [] => None
  | (y, v) :: rest => if string_dec x y then Some v else lookup rest x
  end.

(** Find the (param, body) a group member's own name picks out of its
    group's [fns] list -- see [ERecGroup]'s own comment below. *)
Fixpoint lookup_group_fn (fns : list (var * var * expr)) (name : var) : option (var * expr) :=
  match fns with
  | [] => None
  | (f, p, b) :: rest => if string_dec f name then Some (p, b) else lookup_group_fn rest name
  end.

(** Apply [f] to [v], then to that result, [n] times in total, stopping
    early (returning [None]) the first time [f] gets stuck. Parametrized
    over an arbitrary [f] rather than folded directly into [eval]'s
    [ERepeat] case so that this is a plain structural recursion on [n]
    with no dependency on [expr]/[eval] at all -- [eval] below just
    supplies [f] as a closure over one fixed [body]/[rho]/[fuel]. *)
Fixpoint iterate (n : nat) (f : value -> option value) (v : value) : option value :=
  match n with
  | O => Some v
  | S n' =>
      match f v with
      | Some v' => iterate n' f v'
      | None => None
      end
  end.

(** [fuel] bounds recursion depth through function application (see this
    file's header for why that's unavoidable once closures exist); every
    other case just passes [fuel'] through unchanged to its immediate
    sub-evaluations, the same uniform style [Json.v]'s [parse_expr]
    already uses its own fuel parameter with. *)
(** Rank-1 broadcasting, factored out of [eval] so [Translate.v]/
    [PyRename.v] can state its correspondence facts once, as plain
    list lemmas, instead of inside the [EArrMap2] case of a fuel
    induction. [as_array] is the one place the "is this operand an
    array or a scalar" question is asked. *)
Definition as_array (v : value) : option (list value) :=
  match v with
  | VArray vs => Some vs
  | _ => None
  end.

Definition broadcast2 (va vb : value) : option (list (value * value)) :=
  match as_array va, as_array vb with
  | Some vs, Some ws =>
      if Nat.eqb (List.length vs) (List.length ws) then Some (combine vs ws)
      else match vs, ws with
           | [v], _ => Some (map (fun w => (v, w)) ws)
           | _, [w] => Some (map (fun v => (v, w)) vs)
           | _, _ => None
           end
  | Some vs, None => Some (map (fun v => (v, vb)) vs)
  | None, Some ws => Some (map (fun w => (va, w)) ws)
  | None, None => None
  end.

(** Python's slice-bound normalization, [i] against a length [n]:
    negative indices count from the end, then clamp into [0, n]. *)
Definition norm_index (i n : Z) : Z :=
  let i' := if Z.ltb i 0 then i + n else i in
  if Z.ltb i' 0 then 0 else if Z.ltb n i' then n else i'.

Definition slice_list {A : Type} (lo hi : Z) (vs : list A) : list A :=
  let n := Z.of_nat (List.length vs) in
  let lo' := norm_index lo n in
  let hi' := norm_index hi n in
  firstn (Z.to_nat (hi' - lo')) (skipn (Z.to_nat lo') vs).

Fixpoint eval (fuel : nat) (rho : env) (e : expr) : option value :=
  match fuel with
  | O => None
  | S fuel' =>
  match e with
  | EConst z => Some (VZ z)
  | EBool b => Some (VBool b)
  | EVar x => lookup rho x
  | EAdd e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VZ v1), Some (VZ v2) => Some (VZ (v1 + v2))
      | _, _ => None
      end
  | ESub e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VZ v1), Some (VZ v2) => Some (VZ (v1 - v2))
      | _, _ => None
      end
  | EMul e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VZ v1), Some (VZ v2) => Some (VZ (v1 * v2))
      | _, _ => None
      end
  | EEq e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VZ v1), Some (VZ v2) => Some (VBool (Z.eqb v1 v2))
      | _, _ => None
      end
  | ELt e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VZ v1), Some (VZ v2) => Some (VBool (Z.ltb v1 v2))
      | _, _ => None
      end
  | ELe e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VZ v1), Some (VZ v2) => Some (VBool (Z.leb v1 v2))
      | _, _ => None
      end
  | EAnd e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VBool b1), Some (VBool b2) => Some (VBool (andb b1 b2))
      | _, _ => None
      end
  | EOr e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VBool b1), Some (VBool b2) => Some (VBool (orb b1 b2))
      | _, _ => None
      end
  | ENot e1 =>
      match eval fuel' rho e1 with
      | Some (VBool b) => Some (VBool (negb b))
      | _ => None
      end
  | EIf c e1 e2 =>
      match eval fuel' rho c with
      | Some (VBool true) => eval fuel' rho e1
      | Some (VBool false) => eval fuel' rho e2
      | _ => None
      end
  | EPair e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some v1, Some v2 => Some (VPair v1 v2)
      | _, _ => None
      end
  | EFst e1 =>
      match eval fuel' rho e1 with
      | Some (VPair v1 _) => Some v1
      | _ => None
      end
  | ESnd e1 =>
      match eval fuel' rho e1 with
      | Some (VPair _ v2) => Some v2
      | _ => None
      end
  | ELet x e1 e2 =>
      match eval fuel' rho e1 with
      | Some v1 => eval fuel' ((x, v1) :: rho) e2
      | None => None
      end
  | EFConst f => Some (VFloat f)
  | EFAdd e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VFloat f1), Some (VFloat f2) => Some (VFloat (f1 + f2)%float)
      | _, _ => None
      end
  | EFSub e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VFloat f1), Some (VFloat f2) => Some (VFloat (f1 - f2)%float)
      | _, _ => None
      end
  | EFMul e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VFloat f1), Some (VFloat f2) => Some (VFloat (f1 * f2)%float)
      | _, _ => None
      end
  | EFDiv e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VFloat f1), Some (VFloat f2) => Some (VFloat (f1 / f2)%float)
      | _, _ => None
      end
  | EFEq e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VFloat f1), Some (VFloat f2) => Some (VBool (f1 =? f2)%float)
      | _, _ => None
      end
  | EFLt e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VFloat f1), Some (VFloat f2) => Some (VBool (f1 <? f2)%float)
      | _, _ => None
      end
  | EFLe e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VFloat f1), Some (VFloat f2) => Some (VBool (f1 <=? f2)%float)
      | _, _ => None
      end
  | EFOpp e1 =>
      match eval fuel' rho e1 with
      | Some (VFloat f1) => Some (VFloat (PrimFloat.opp f1))
      | _ => None
      end
  | EFAbs e1 =>
      match eval fuel' rho e1 with
      | Some (VFloat f1) => Some (VFloat (PrimFloat.abs f1))
      | _ => None
      end
  | EFSqrt e1 =>
      match eval fuel' rho e1 with
      | Some (VFloat f1) => Some (VFloat (PrimFloat.sqrt f1))
      | _ => None
      end
  | EFMax e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VFloat f1), Some (VFloat f2) =>
          Some (VFloat (if PrimFloat.ltb f1 f2 then f2 else f1))
      | _, _ => None
      end
  | EFMin e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VFloat f1), Some (VFloat f2) =>
          Some (VFloat (if PrimFloat.ltb f2 f1 then f2 else f1))
      | _, _ => None
      end
  | EFExp e1 =>
      match eval fuel' rho e1 with
      | Some (VFloat f1) => Some (VFloat (prim_exp f1))
      | _ => None
      end
  | EFLn e1 =>
      match eval fuel' rho e1 with
      | Some (VFloat f1) => Some (VFloat (prim_ln f1))
      | _ => None
      end
  | EFPow e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VFloat f1), Some (VFloat f2) => Some (VFloat (prim_pow f1 f2))
      | _, _ => None
      end
  | ERepeat n x body init =>
      match eval fuel' rho init with
      | Some v0 => iterate n (fun v => eval fuel' ((x, v) :: rho) body) v0
      | None => None
      end
  | EDiv e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VZ a), Some (VZ b) => if Z.eqb b 0 then None else Some (VZ (Z.div a b))
      | _, _ => None
      end
  | EMod e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VZ a), Some (VZ b) => if Z.eqb b 0 then None else Some (VZ (Z.modulo a b))
      | _, _ => None
      end
  | ELam param body => Some (VClosure None param body rho)
  | ERec f param body => Some (VClosure (Some f) param body rho)
  | ERecMut f1 param1 body1 f2 param2 body2 =>
      Some (VPair (VClosureMut f1 param1 body1 f2 param2 body2 rho false)
                  (VClosureMut f1 param1 body1 f2 param2 body2 rho true))
  | EApp func arg =>
      match eval fuel' rho func, eval fuel' rho arg with
      | Some (VClosure self param body cenv), Some argv =>
          let cenv' :=
            match self with
            | None => cenv
            | Some fname => (fname, VClosure self param body cenv) :: cenv
            end in
          eval fuel' ((param, argv) :: cenv') body
      | Some (VClosureMut f1 param1 body1 f2 param2 body2 cenv which), Some argv =>
          let cenv' :=
            (f1, VClosureMut f1 param1 body1 f2 param2 body2 cenv false)
            :: (f2, VClosureMut f1 param1 body1 f2 param2 body2 cenv true)
            :: cenv in
          if which
          then eval fuel' ((param2, argv) :: cenv') body2
          else eval fuel' ((param1, argv) :: cenv') body1
      | Some (VClosureGroup fns cenv self_name), Some argv =>
          match lookup_group_fn fns self_name with
          | Some (param, body) =>
              let cenv' :=
                (fix build_bindings (gs : list (var * var * expr)) : env :=
                   match gs with
                   | [] => cenv
                   | (f, p, b) :: rest => (f, VClosureGroup fns cenv f) :: build_bindings rest
                   end) fns in
              eval fuel' ((param, argv) :: cenv') body
          | None => None
          end
      | _, _ => None
      end
  | ENil => Some (VList [])
  | ECons hd tl =>
      match eval fuel' rho hd, eval fuel' rho tl with
      | Some hv, Some (VList tvs) => Some (VList (hv :: tvs))
      | _, _ => None
      end
  | EListMatch scrutinee nilcase hd tl conscase =>
      match eval fuel' rho scrutinee with
      | Some (VList []) => eval fuel' rho nilcase
      | Some (VList (hv :: tvs)) => eval fuel' ((hd, hv) :: (tl, VList tvs) :: rho) conscase
      | _ => None
      end
  | ERecord k1 e1 k2 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some v1, Some v2 => Some (VRecord k1 v1 k2 v2)
      | _, _ => None
      end
  | EField name e1 =>
      match eval fuel' rho e1 with
      | Some (VRecord k1 v1 k2 v2) =>
          if String.eqb name k1 then Some v1
          else if String.eqb name k2 then Some v2
          else None
      | _ => None
      end
  | EInl e1 =>
      match eval fuel' rho e1 with
      | Some v1 => Some (VInl v1)
      | None => None
      end
  | EInr e1 =>
      match eval fuel' rho e1 with
      | Some v1 => Some (VInr v1)
      | None => None
      end
  | ECase scrutinee x1 case1 x2 case2 =>
      match eval fuel' rho scrutinee with
      | Some (VInl v1) => eval fuel' ((x1, v1) :: rho) case1
      | Some (VInr v2) => eval fuel' ((x2, v2) :: rho) case2
      | _ => None
      end
  | EStrConst s => Some (VStr s)
  | EStrConcat e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VStr s1), Some (VStr s2) => Some (VStr (s1 ++ s2))
      | _, _ => None
      end
  | EStrEq e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some (VStr s1), Some (VStr s2) => Some (VBool (String.eqb s1 s2))
      | _, _ => None
      end
  | ERecordN fields =>
      match (fix eval_fields (fs : list (var * expr)) : option (list (var * value)) :=
               match fs with
               | [] => Some []
               | (k, fe) :: rest =>
                   match eval fuel' rho fe, eval_fields rest with
                   | Some v, Some vs => Some ((k, v) :: vs)
                   | _, _ => None
                   end
               end) fields
      with
      | Some vs => Some (VRecordN vs)
      | None => None
      end
  | EFieldN name e1 =>
      match eval fuel' rho e1 with
      | Some (VRecordN fields) =>
          (fix lookup_field (fs : list (var * value)) : option value :=
             match fs with
             | [] => None
             | (k, v) :: rest => if String.eqb k name then Some v else lookup_field rest
             end) fields
      | _ => None
      end
  | ERecGroup fns =>
      Some (VRecordN
        ((fix build_fields (gs : list (var * var * expr)) : list (var * value) :=
            match gs with
            | [] => []
            | (f, p, b) :: rest => (f, VClosureGroup fns rho f) :: build_fields rest
            end) fns))
  | ENone => Some VNone
  | ESome e1 =>
      match eval fuel' rho e1 with
      | Some v1 => Some (VSome v1)
      | None => None
      end
  | EOptionMatch scrutinee nonecase x somecase =>
      match eval fuel' rho scrutinee with
      | Some VNone => eval fuel' rho nonecase
      | Some (VSome v) => eval fuel' ((x, v) :: rho) somecase
      | _ => None
      end
  | EArrConst es =>
      match (fix eval_elts (l : list expr) : option (list value) :=
               match l with
               | [] => Some []
               | e1 :: rest =>
                   match eval fuel' rho e1, eval_elts rest with
                   | Some v, Some vs => Some (v :: vs)
                   | _, _ => None
                   end
               end) es
      with
      | Some vs => Some (VArray vs)
      | None => None
      end
  | EArrGet arr idx =>
      match eval fuel' rho arr, eval fuel' rho idx with
      | Some (VArray vs), Some (VZ i) =>
          if Z.leb 0 i then nth_error vs (Z.to_nat i) else None
      | _, _ => None
      end
  | EArrSet arr idx val =>
      match eval fuel' rho arr, eval fuel' rho idx, eval fuel' rho val with
      | Some (VArray vs), Some (VZ i), Some v =>
          if Z.leb 0 i then
            if Nat.ltb (Z.to_nat i) (List.length vs) then
              Some (VArray (firstn (Z.to_nat i) vs ++ v :: skipn (S (Z.to_nat i)) vs))
            else None
          else None
      | _, _, _ => None
      end
  | EArrMap2 x y body a b =>
      match eval fuel' rho a, eval fuel' rho b with
      | Some va, Some vb =>
          match broadcast2 va vb with
          | Some ps =>
              match (fix eval_map2 (l : list (value * value)) : option (list value) :=
                       match l with
                       | [] => Some []
                       | (v1, v2) :: rest =>
                           match eval fuel' ((x, v1) :: (y, v2) :: rho) body, eval_map2 rest with
                           | Some v, Some vs => Some (v :: vs)
                           | _, _ => None
                           end
                       end) ps
              with
              | Some vs => Some (VArray vs)
              | None => None
              end
          | None => None
          end
      | _, _ => None
      end
  | EArrLen arr =>
      match eval fuel' rho arr with
      | Some (VArray vs) => Some (VZ (Z.of_nat (List.length vs)))
      | _ => None
      end
  | EArrSlice arr lo hi =>
      match eval fuel' rho arr, eval fuel' rho lo, eval fuel' rho hi with
      | Some (VArray vs), Some (VZ zlo), Some (VZ zhi) => Some (VArray (slice_list zlo zhi vs))
      | _, _, _ => None
      end
  | EArrConcat a b =>
      match eval fuel' rho a, eval fuel' rho b with
      | Some (VArray vs), Some (VArray ws) => Some (VArray (vs ++ ws))
      | _, _ => None
      end
  | EFPrim1 fn e1 =>
      match eval fuel' rho e1 with
      | Some (VFloat f) => option_map VFloat (prim1_apply fn f)
      | _ => None
      end
  | EQOp op e1 e2 =>
      match eval fuel' rho e1, eval fuel' rho e2 with
      | Some v1, Some v2 => qop_values op v1 v2
      | _, _ => None
      end
  | EQUn op e1 =>
      match eval fuel' rho e1 with
      | Some v1 => qun_values op v1
      | None => None
      end
  | EFOfZ e1 =>
      match eval fuel' rho e1 with
      | Some (VZ z) => Some (VFloat (prim_z_to_float z))
      | _ => None
      end
  | EFPowN base n =>
      match eval fuel' rho base with
      | Some (VFloat f) => Some (VFloat (pow_float f n))
      | _ => None
      end
  | EArrMap x body arr =>
      match eval fuel' rho arr with
      | Some (VArray vs) =>
          match (fix eval_map (l : list value) : option (list value) :=
                   match l with
                   | [] => Some []
                   | v1 :: rest =>
                       match eval fuel' ((x, v1) :: rho) body, eval_map rest with
                       | Some v, Some vs => Some (v :: vs)
                       | _, _ => None
                       end
                   end) vs
          with
          | Some vs' => Some (VArray vs')
          | None => None
          end
      | _ => None
      end
  end
  end.

(** The precondition, made explicit: whenever the divisor is known
    non-zero, [EDiv]/[EMod] compute exactly [Z.div]/[Z.modulo] -- no
    hidden rounding or truncation-vs-floor surprise, matching the
    comment above. This is the Coq-side half of "extract an assumption
    into a runtime check": the *assumption* ([b <> 0]) is what this
    theorem needs to say anything at all; the *check* is [eval]'s own
    [Z.eqb b 0] test above, and (separately, assumed not proved per
    docs/duality.md) Python's own [ZeroDivisionError] on [//]/[%]. The
    hypotheses are at fuel level [fuel] (how much fuel evaluating [e1]/
    [e2] actually used) and the conclusion at [S fuel] (one more, for
    [EDiv]/[EMod]'s own step) -- matching exactly how [eval] unfolds
    once before recursing. *)
Lemma eval_div_correct :
  forall fuel rho e1 e2 a b,
    eval fuel rho e1 = Some (VZ a) -> eval fuel rho e2 = Some (VZ b) -> b <> 0 ->
    eval (S fuel) rho (EDiv e1 e2) = Some (VZ (Z.div a b)).
Proof.
  intros fuel rho e1 e2 a b He1 He2 Hb.
  simpl. rewrite He1, He2.
  apply Z.eqb_neq in Hb. rewrite Hb. reflexivity.
Qed.

Lemma eval_mod_correct :
  forall fuel rho e1 e2 a b,
    eval fuel rho e1 = Some (VZ a) -> eval fuel rho e2 = Some (VZ b) -> b <> 0 ->
    eval (S fuel) rho (EMod e1 e2) = Some (VZ (Z.modulo a b)).
Proof.
  intros fuel rho e1 e2 a b He1 He2 Hb.
  simpl. rewrite He1, He2.
  apply Z.eqb_neq in Hb. rewrite Hb. reflexivity.
Qed.

(** Identifier validity: the restricted grammar in Json.v only round-trips
    names made of ASCII letters/digits/underscore. This predicate marks
    exactly the [expr] terms whose variable names satisfy that. It is not a
    restriction on the semantics above -- [eval] is total (modulo the
    "wrong shape of value" / unbound-variable / out-of-fuel getting-stuck
    cases already described) over all [expr] values regardless of
    identifier shape. *)
Fixpoint expr_idents_valid (is_valid_ident : var -> bool) (e : expr) : bool :=
  match e with
  | EConst _ => true
  | EBool _ => true
  | EVar x => is_valid_ident x
  | EAdd e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | ESub e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EMul e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EEq e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | ELt e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | ELe e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EAnd e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EOr e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | ENot e1 => expr_idents_valid is_valid_ident e1
  | EIf c e1 e2 =>
      andb (expr_idents_valid is_valid_ident c)
           (andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2))
  | EPair e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EFst e1 => expr_idents_valid is_valid_ident e1
  | ESnd e1 => expr_idents_valid is_valid_ident e1
  | ELet x e1 e2 =>
      andb (is_valid_ident x)
           (andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2))
  | EFConst _ => true
  | EFAdd e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EFSub e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EFMul e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EFDiv e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EFEq e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EFLt e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EFLe e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EFOpp e1 => expr_idents_valid is_valid_ident e1
  | EFAbs e1 => expr_idents_valid is_valid_ident e1
  | EFSqrt e1 => expr_idents_valid is_valid_ident e1
  | EFMax e1 e2 | EFMin e1 e2 =>
      andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EFExp e1 => expr_idents_valid is_valid_ident e1
  | EFLn e1 => expr_idents_valid is_valid_ident e1
  | EFPow e1 e2 =>
      andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | ERepeat _ x body init =>
      andb (is_valid_ident x)
           (andb (expr_idents_valid is_valid_ident body) (expr_idents_valid is_valid_ident init))
  | EDiv e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EMod e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | ELam param body => andb (is_valid_ident param) (expr_idents_valid is_valid_ident body)
  | ERec f param body =>
      andb (is_valid_ident f) (andb (is_valid_ident param) (expr_idents_valid is_valid_ident body))
  | ERecMut f1 param1 body1 f2 param2 body2 =>
      andb (is_valid_ident f1)
        (andb (is_valid_ident param1)
          (andb (expr_idents_valid is_valid_ident body1)
            (andb (is_valid_ident f2)
              (andb (is_valid_ident param2) (expr_idents_valid is_valid_ident body2)))))
  | EApp func arg => andb (expr_idents_valid is_valid_ident func) (expr_idents_valid is_valid_ident arg)
  | ENil => true
  | ECons hd tl => andb (expr_idents_valid is_valid_ident hd) (expr_idents_valid is_valid_ident tl)
  | EListMatch scrutinee nilcase hd tl conscase =>
      andb (expr_idents_valid is_valid_ident scrutinee)
        (andb (expr_idents_valid is_valid_ident nilcase)
          (andb (is_valid_ident hd)
            (andb (is_valid_ident tl) (expr_idents_valid is_valid_ident conscase))))
  | ERecord k1 e1 k2 e2 =>
      andb (is_valid_ident k1)
        (andb (expr_idents_valid is_valid_ident e1)
          (andb (is_valid_ident k2) (expr_idents_valid is_valid_ident e2)))
  | EField name e1 => andb (is_valid_ident name) (expr_idents_valid is_valid_ident e1)
  | EInl e1 => expr_idents_valid is_valid_ident e1
  | EInr e1 => expr_idents_valid is_valid_ident e1
  | ECase scrutinee x1 case1 x2 case2 =>
      andb (expr_idents_valid is_valid_ident scrutinee)
        (andb (is_valid_ident x1)
          (andb (expr_idents_valid is_valid_ident case1)
            (andb (is_valid_ident x2) (expr_idents_valid is_valid_ident case2))))
  | EStrConst _ => true
  | EStrConcat e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | EStrEq e1 e2 => andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2)
  | ERecordN fields =>
      forallb (fun kf => andb (is_valid_ident (fst kf)) (expr_idents_valid is_valid_ident (snd kf))) fields
  | EFieldN name e1 => andb (is_valid_ident name) (expr_idents_valid is_valid_ident e1)
  | ERecGroup fns =>
      forallb (fun fpb => match fpb with
                 | (f, p, b) =>
                     andb (is_valid_ident f) (andb (is_valid_ident p) (expr_idents_valid is_valid_ident b))
                 end) fns
  | ENone => true
  | ESome e1 => expr_idents_valid is_valid_ident e1
  | EOptionMatch scrutinee nonecase x somecase =>
      andb (expr_idents_valid is_valid_ident scrutinee)
        (andb (expr_idents_valid is_valid_ident nonecase)
          (andb (is_valid_ident x) (expr_idents_valid is_valid_ident somecase)))
  | EArrConst es => forallb (expr_idents_valid is_valid_ident) es
  | EArrGet arr idx => andb (expr_idents_valid is_valid_ident arr) (expr_idents_valid is_valid_ident idx)
  | EArrSet arr idx val =>
      andb (expr_idents_valid is_valid_ident arr)
        (andb (expr_idents_valid is_valid_ident idx) (expr_idents_valid is_valid_ident val))
  | EArrMap2 x y body a b =>
      andb (is_valid_ident x)
        (andb (is_valid_ident y)
          (andb (expr_idents_valid is_valid_ident body)
            (andb (expr_idents_valid is_valid_ident a) (expr_idents_valid is_valid_ident b))))
  | EArrLen arr => expr_idents_valid is_valid_ident arr
  | EArrSlice arr lo hi =>
      andb (expr_idents_valid is_valid_ident arr)
        (andb (expr_idents_valid is_valid_ident lo) (expr_idents_valid is_valid_ident hi))
  | EArrConcat a b => andb (expr_idents_valid is_valid_ident a) (expr_idents_valid is_valid_ident b)
  | EArrMap x body arr =>
      andb (is_valid_ident x)
        (andb (expr_idents_valid is_valid_ident body) (expr_idents_valid is_valid_ident arr))
  | EFPrim1 fn e1 => andb (is_prim1_name fn) (expr_idents_valid is_valid_ident e1)
  | EQOp op e1 e2 =>
      andb (is_qop_name op)
        (andb (expr_idents_valid is_valid_ident e1) (expr_idents_valid is_valid_ident e2))
  | EQUn op e1 => andb (is_qun_name op) (expr_idents_valid is_valid_ident e1)
  | EFOfZ e1 => expr_idents_valid is_valid_ident e1
  | EFPowN base _ => expr_idents_valid is_valid_ident base
  end.
