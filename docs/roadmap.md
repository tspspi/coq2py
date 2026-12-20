# Roadmap / known gaps

An honest accounting of where this project currently stands relative to
its goals, referenced from several source files
so the gaps are visible right next to the code they apply to rather than
only here.

## Active goal (long-running, spans many sessions)

**Domain note, stated here because it's load-bearing for anyone resuming
this file cold**: everything in this repository is Coq/Rocq proof
engineering, compiler-correctness work, and classical mathematical
physics (linear algebra, vector calculus, PDEs, numerical analysis). There
is no biological, chemical, radiological, nuclear, or weapons content
anywhere in this codebase. Project vocabulary that can misparse out of
context: "axiom" is a Coq keyword for an assumed proposition/function, not
anything else; "wave equation"/`Discretize.v` are classical
electromagnetism/numerical-PDE terms (not epidemiology); "landed" is this
project's own slang for "a feature or proof is merged and compiling";
`exp`/`ln`/`pow` are the math functions (the `PrimFloat` section above
explains why they needed a new axiom category: no native transcendental
primitive).

Three phases, tackled in order, each landed as its own sequence of small,
fully-proving commits with this file updated alongside (the project's
existing convention):

1. **Numpy-shaped array semantics**: formalize fixed-rank/fixed-dtype
   arrays, broadcasting, and view-vs-copy aliasing as a real `expr`/
   `pyexpr` construct — not the hand-written, unproven numpy runtime glue
   `runtime/wave1d.py` uses today. This is the single largest deferred
   item in this file (see "The real target is physics, not integers" and
   the electromagnetism entry below) — comparable in scope to the core
   language work, expect it to need its own sub-phases (start 1-D/fixed-
   shape, validate the induction/fuel approach in an isolated prototype
   the way `ERecordN` was first proven in a throwaway file before
   touching `Lang.v`/`Translate.v`/`Json.v` for real).

   **First slice landed**: `EArrConst (es : list expr)`/`EArrGet (arr
   idx : expr)`/`EArrSet (arr idx val : expr)` (a `VArray (vs : list
   value)`/`PVArr`, McCarthy-style functional get/set — `EArrSet`
   returns a *new* array, never in-place mutation, exactly as scoped
   below) are real, proven constructs now, across every layer this
   file's own "What this does *not* yet de-risk" paragraph predicted:
   `Lang.v` (`eval`/`expr_idents_valid`), `PyLang.v`/`Translate.v`
   (`translate`, `translate_preserves_semantics`), `Json.v`
   (`print_expr`/`parse_expr`, plus a new `elts_fuel`/
   `print_parse_eltsN_roundtrip` pair, directly templated off
   `ERecordN`'s own `fields_fuel`/`print_parse_fieldsN_roundtrip` with
   the `var`-keyed half of that template dropped, exactly as
   predicted), `PyRename.v` (`rename_pyexpr`/`pyexpr_size`/
   `pyexpr_recgroup_ok`, a new `vcorr_array` constructor mirroring
   `vcorr_list`'s own `Forall2 value_corr vs vs'` shape, a new
   `pyval_optarr_corr` one-sided relation mirroring `pyval_optlist_corr`
   with the key dropped, and four new small `Forall2 value_corr`
   preservation lemmas for `nth_error`/`firstn`/`skipn`/`++` that
   `Translate.v`'s own exact-equality `option_map_nth_error`/
   `map_firstn_skipn_ins` facts didn't need, since tracking a *renaming*
   needs the relational form instead), and `PyPrint.v` (rendered as a
   Python tuple literal — `EArrSet`'s functional update becomes a fresh
   tuple built from slices, `arr[:idx] + (val,) + arr[idx+1:]`, so
   nothing here ever needs Python's mutable `list`). `Print Assumptions`
   confirms **zero new axioms** on `Json.parse_print_roundtrip`,
   `Translate.translate_preserves_semantics`, and
   `PyRename.rename_pyexpr_correct` alike (only the pre-existing
   `PrimFloat`/`PrimInt63` primitives and `FloatAxioms.SF2Prim_Prim2SF`)
   — confirmed directly, not assumed, same as every prior feature here.
   Checked running as real Python too (not just type-checked): a tuple
   built from three constants, set at index 1, correctly returns
   `(10, 99, 30)` under actual `python3`.

   One new proof-debugging technique this feature needed, beyond what
   `coq_rewrite_anonymous_fix_mismatch` already documents: `Json.v`'s
   own roundtrip proof has to show the parser's empty-array check
   (`expect "]}"` against the text immediately following the opening
   bracket) can never fire once there is at least one element, but
   `simpl` cannot see past a still-abstract first element `e1` to know
   its printed text starts with `"{"` rather than `"]"`. The fix:
   `print_expr_head_brace` (proved once, by casing on every `expr`
   constructor, that `print_expr e` always starts with `"{"`), applied
   via `rewrite Heq1 in Hpf |- *` — rewritten into *both* the goal and
   the independently-constructed `Hpf` fact *before* calling `simpl` on
   either, so both sides reach the same `simpl`-normal-form afterward;
   rewriting only one side (then trying to rewrite back out again)
   looked like it should work but silently diverges once `simpl`
   re-associates the surrounding `++` chain, leaving the two sides
   permanently mismatched.

   **Second slice landed: rank-1 broadcasting.** `EArrMap2 (x y : var)
   (body a b : expr)` is one elementwise binary map with numpy's own
   rank-1 broadcasting rule, stated once as a plain Gallina function
   `broadcast2` (`Lang.v`, over `as_array`'s single array-vs-scalar
   question): two arrays of equal length pair positionally; a length-1
   array or a non-array operand is repeated against the other side's
   length; anything else — unequal lengths neither of which is 1, or
   two scalars (not an array operation at all) — gets stuck. `body` is
   then evaluated once per pair with `x`/`y` bound, the same
   binder-extends-`rho` shape `EListMatch`/`EOptionMatch` already have,
   and the results collected into a fresh `VArray` (still McCarthy-
   style: nothing mutated). No new `value`/`pyvalue` constructor, so
   none of the ~90-site positional-pattern ripple quantified below was
   paid this time — the cost was entirely the usual one-new-case work
   in every exhaustive `expr`/`pyexpr` match: `Lang.v`, `PyLang.v`
   (`pbroadcast2`), `Translate.v` (`broadcast2_translate_correct`, a
   four-way case split on `as_array` once `as_array_translate` is seen
   to hold by `reflexivity` per constructor, plus
   `eval_map2_translate_correct`, `eval_elts_translate_correct`'s
   template with the per-element `eval` under the extended
   environment), `Json.v` (`"arrmap2"` tag; the round-trip bullet is
   `EOptionMatch`'s with two `parse_qstring_print` steps), `PyRename.v`
   (binders seeded exactly like `PListMatch`'s `hd`/`tl`;
   `pbroadcast2_corr` is the relational twin, a `Forall2 pair_corr`
   over the paired lists via `pas_array_corr` — `value_corr`'s own
   constructors already pair `PVArr` only with `PVArr`, which is what
   makes the array-vs-scalar decision renaming-invariant for free —
   and the main-theorem bullet is `PArrConst`'s per-element `Haux`
   with `PListMatch`'s two-binder `env_corr` extension inside it; it
   compiled on the first pass once mirrored that way), and `PyPrint.v`
   (an outer `lambda _bc_a, _bc_b:` binding each operand once, then
   `tuple(map(lambda x, y: body, ...))` over the two broadcast
   iterables spelled out inline — the case's own comment records why
   `map`+`lambda` rather than a comprehension (a walrus may not rebind
   a comprehension target, and may not appear in its iterable at all),
   why the two reserved names cannot collide with anything `body` can
   see, and the one honest limitation: a pair/list/record/option
   operand broadcast *as a scalar* is well-defined in `peval` but
   indistinguishable from an array under this printer's tuple
   encoding). `Print Assumptions` on all three headline theorems:
   **zero new axioms**, confirmed directly. Checked end to end too, not
   just type-checked: `vm_compute` on scalar, equal-length, length-1,
   non-broadcastable (stuck, as specified) and nested-with-`let` cases;
   the printed JSON parses back to the identical term; the printed
   Python gives the same four tuples under real `python3`; and the
   extracted CLI, fed an `arrmap2` term with two free variables,
   emits a `def` that returns `(20, 30, 40)` for `((1, 2, 3), 10)`.
   Still open for this phase, unchanged: multi-rank shapes (the
   broadcasting rule above is on lengths, not a shape list) and real
   view-vs-copy aliasing/mutation.

   **Third slice landed: slicing, length, concatenation — and the
   whole-grid stencil as one array term.** `EArrLen (arr : expr)`,
   `EArrSlice (arr lo hi : expr)` and `EArrConcat (a b : expr)`, with
   `EArrSlice` given Python's own slice rule once as a polymorphic
   `Lang.slice_list` (`norm_index`: a negative bound counts from the
   end, both bounds clamp into `[0, len]`, an inverted range is empty,
   never an error) that `PyLang.v` shares verbatim, so `PyPrint.v`
   renders it as a literal `arr[lo:hi]` rather than emulating anything.
   No binders, no new value constructor: every layer was an
   `EArrGet`/`EArrSet`-shaped mirror (`Translate.v`: `map_slice_list`
   from the stdlib's `firstn_map`/`skipn_map`, `map_app`; `PyRename.v`:
   `Forall2_value_corr_slice` from the existing `firstn`/`skipn`
   lemmas, `Forall2_value_corr_app`), and `Json.v`/`PyRename.v`/
   `PyPrint.v` compiled on the first pass; `Print Assumptions` on all
   three headline theorems unchanged, **zero new axioms**. One
   tactic-level note worth keeping: a chain of `destruct ... as
   [v|]; [destruct v | reflexivity]` steps cannot be joined with `;`
   (the second `[ | ]` then faces 32 goals, not 2); write each operand
   as its own `destruct ...; try reflexivity; destruct v; try
   reflexivity` line instead. The payoff, in `examples/physics/
   Discretize.v`: `one_pass_vec_expr` writes the wave simulator's whole-
   grid time step the way `runtime/wave1d.py` writes it for numpy —
   four slices, the scalar `r` broadcast against them, single binary
   elementwise maps chained through `ELet` in `leapfrog_update_expr`'s
   exact operation order, the two boundary zeros concatenated back on.
   `one_pass_vec_symbolic_7point` has the *same* right-hand side,
   element for element, as the list version's symbolic check;
   `wave_sim_vec_3steps_7point` reproduces the same 3-step pair; the
   JSON round-trips (`one_pass_vec_json_roundtrip`); and `make
   wave_sim_vec` (new target, new `runtime/wave1d_vec.py`) runs the
   extracted step over the full 400-point/1600-step simulation and
   finds the final grid **bit-identical** to the numpy per-point path
   (max |diff| = 0) — expected, since both do the same IEEE-754
   operations in the same order, which is exactly what the symbolic
   check states. What `runtime/wave1d.py` still contributes unproven
   has therefore shrunk to the time loop's swap, the initial condition
   and the plotting; the slicing, boundary handling and stencil now
   live inside the proven fragment. Still open for this phase:
   multi-rank shapes and view-vs-copy aliasing/mutation (a slice here is
   a copy, which is unobservable without mutation, and this model has
   none — so the aliasing question is genuinely the remaining one, not
   something this slice quietly answered).

   **Fourth slice landed: `EArrMap`, and rank 2 by nesting — closing
   phase 1 as scoped.** `EArrMap (x : var) (body arr : expr)` maps over
   an array's *outer* axis only (the unary companion of `EArrMap2`,
   no broadcasting; same one-binder renaming seed as `POptionMatch`,
   same per-element `Haux` shape as `PArrMap2`'s bullet; every layer
   compiled on the first pass, `Print Assumptions` unchanged, **zero
   new axioms**). With it, rank > 1 needs nothing new in `value`: a
   rank-N array is a rank-1 array of rank-(N-1) arrays, an elementwise
   N-D operation with broadcasting is N nested `EArrMap2`s (the outer
   pairs rows or broadcasts a scalar against every row, the inner
   pairs elements), slicing along axis 0 is `EArrSlice`, and slicing
   along axis 1 is `EArrMap` applying `EArrSlice` to every row — the
   one thing nesting alone could not say. `examples/physics/
   Discretize.v`'s `laplace5_step_expr` is the demonstration: the 2-D
   5-point update `u + r * ((n + s) + (w + e) - 4c)` on the interior
   with a zero border, written from exactly those pieces (`rows_slice`/
   `vmap2` are two-line `expr` combinators there);
   `laplace5_symbolic_3x3` unfolds every slice, per-row map, both
   broadcasting levels and the border reassembly to the closed-form
   expression in nine abstract entries; the JSON round-trips; and
   `make stencil2d_check` (new target, `runtime/stencil2d_check.py`)
   runs the extracted function on a random 6×7 grid and finds it
   **bit-identical** to the numpy one-liner.

   *Multi-rank shapes, the judgement*: rank is explicit nesting whose
   depth is a fact about the Coq source's types, known when the term is
   written. numpy's *implicit* trailing-axis alignment at run time
   (`(n,m) + (m,)` deciding at run time to broadcast along axis 0) is
   deliberately not modelled as a rule: in a statically-shaped source
   it is always writable as explicit nesting (wrap the vector in a
   length-1 outer array and let rank-1 broadcasting repeat it), and a
   run-time rank-dispatch inside `eval` would need an inner fuel on
   value depth plus a self-applying recursive `lambda` in the printed
   Python, for no expressiveness gained. Ragged nested arrays are
   definable but meaningless, exactly as numpy refuses them.

   *View-vs-copy aliasing and in-place mutation, the judgement*: this
   model is the **immutable fragment** of numpy — `EArrSet` is the
   functional update (`x.at[i].set(v)` in JAX's vocabulary), a slice is
   a copy, and numpy's view-vs-copy distinction is unobservable because
   nothing is ever mutated. Adding in-place semantics means a store-
   passing `eval` (`fuel -> store -> env -> expr -> option (value *
   store)`), which rewrites the statement of every theorem in the
   pipeline (`translate_preserves_semantics`, `parse_print_roundtrip`
   is untouched but `rename_pyexpr_correct` and its whole
   `value_corr`/`env_corr` relation are not), and no current target
   needs it: both physics simulators, the whole-grid wave step and the
   2-D stencil, are naturally functional (`prev, curr = curr, next`),
   and the runtime checks show the immutable programs agree with the
   numpy originals bit for bit. **Phase 1 is therefore closed as
   scoped** — numpy-shaped arrays, broadcasting (rank 1 as a rule,
   rank N by nesting), slicing, concatenation, outer-axis map, all
   proven with zero new axioms — with in-place mutation recorded as a
   deliberate non-goal of this model rather than a pending item.
   Re-open it only on a concrete need for aliasing semantics, with the
   store-passing cost above as the honest price. Next: phase 2.

   **Sub-step done** (isolated prototype, not committed to `coq/` — a
   throwaway file, same convention as `ERecordN`'s own first validation):
   a minimal standalone source/target pair (`EArrConst (es : list expr)`/
   `EArrGet (arr idx : expr)`/`EArrSet (arr idx val : expr)`, a
   `VArray (vs : list value)` backed by McCarthy-style functional
   get/set — deliberately *not* real aliasing/mutation, which stays
   explicitly out of scope per the paragraph above) confirms the
   strong-induction-on-`expr_size`/`well_founded_induction lt_wf`
   technique `ERecordN`/`RRecordN` already established scales cleanly to
   an indexed (not just structural Nil/Cons) list-backed construct, and
   that `translate`'s preservation proof for it needs **zero new
   axioms** (confirmed: `Print Assumptions` reports "Closed under the
   global context") — unsurprising since `EArrGet`/`EArrSet` are pure
   list manipulation (`nth_error`/`firstn`/`skipn`), not a new numeric
   primitive. One proof wrinkle worth recording: `simpl`/`cbn` one-step-
   unfolds `skipn (S n) l` into a bare `match l with ... end` (the exact
   "simpl over-unfolds a recursive call" gotcha
   `coq_rewrite_anonymous_fix_mismatch` already documents for a
   different function) — fixed with a one-line refold lemma
   (`match l with [] => [] | _::l' => skipn n l' end = skipn (S n) l`,
   by `destruct l; reflexivity`) rather than fighting `simpl`'s
   unfolding depth a second way.

   **What this does *not* yet de-risk, confirmed by inspection before
   starting the real multi-file landing** (so the next session doesn't
   rediscover this the hard way): every past `expr`/`pyexpr`-growing
   feature "touched every layer" for a structural reason, not a
   stylistic one — `expr` is matched exhaustively in `Lang.v` (`eval`,
   `expr_idents_valid`), `Translate.v` (`translate`), and `Json.v`
   (`print_expr`, plus `parse_expr`'s own grammar and the
   `parse_print_roundtrip` theorem that is historically the single
   hardest proof per past feature, per this file's own history); growing
   `pyexpr`/`pyvalue` additionally ripples into `PyPrint.v` (`py_expr`),
   and — the real cost center for *this* feature specifically —
   `PyRename.v`, which is not small (`rename_pyexpr`, `pyexpr_size`,
   `pyexpr_recgroup_ok`, and a multi-thousand-line
   `rename_pyexpr_correct` theorem with its own `value_corr`/
   `pyval_opt_corr` family). `ENone`/`ESome`'s own landing is the
   closest precedent: growing `value`/`pyvalue` by two constructors
   there needed fixing "~90 existing value-destructuring proof
   patterns across `Translate.v`/`RealIR.v`" (see this file's `option`
   entry below) — a new array value shape should expect a comparable
   ripple through `PyRename.v`'s own value-shaped hypotheses, on top of
   its own new rendering/renaming/size cases. None of this blocks
   starting; it sizes the next real commit honestly so it isn't
   attempted as a quick addition and abandoned half-done partway
   through a file that must stay fully proving.

   **Quantified, not just described** (counted directly via `grep`,
   confirming the "~90 pattern" figure from the `option` entry below was
   roughly right and is a recurring cost, not a one-off): any new
   `value` constructor requires inserting one more alternative, in the
   exact right position, into *every* `destruct (eval ...) as
   [[z1|b1|...]|]`-style full positional pattern over `value`'s 15
   current constructors (mechanical, but position-sensitive — most hits
   are in an arithmetic/comparison operator case where a wrong-shape
   operand already gets stuck, so the fix is almost always "add one
   more alternative that falls into the same already-`reflexivity`-closed
   stuck case," not new proof logic) — **38 occurrences in `Translate.v`
   alone**, **51 more in `RealIR.v`**, so **~90 sites, confirmed by
   count, not estimated**, before `pyvalue` is even touched. The good
   news, also confirmed directly rather than assumed: `PyRename.v`'s own
   `rename_pyexpr_correct` does *not* have this problem the same way —
   its `value_corr`/`env_corr` are *inductive relations*, not literal
   `destruct`s over a concrete `pyvalue`, so a new `vcorr_array`
   constructor (mirroring `vcorr_list`'s own `Forall2 value_corr vs vs'`
   shape for a list-backed value) is a clean, additive case, not a
   ripple through dozens of existing proof sites. So the realistic
   split for the next session: budget real mechanical-edit time for
   ~90+ `Translate.v`/`RealIR.v` sites (bounded, position-sensitive, but
   not individually hard), and ordinary one-new-case proof work for
   `PyRename.v`'s `value_corr` family and `Json.v`'s round-trip theorem
   (likely needing its own `elts_fuel`/`print_parse_eltsN_roundtrip`
   pair, directly templated off `ERecordN`'s own
   `fields_fuel`/`print_parse_fieldsN_roundtrip`, with the `var`-keyed
   half of that template simply dropped since array elements carry no
   name).
2. **RealIR.v ingestion-side gaps**: extend the real-`coqc`-JSON
   recognizer to modules/typeclasses, then coinductives — the same
   incremental, confirm-directly-against-a-fresh-probe methodology every
   prior `RealIR.v` feature (`RCase`, `RRecordN`, `RCallN`, the Coquelicot
   fragment) already used.

   **First slice landed: three fresh probes, one linker.** Three
   genuine, human-written probes were run through `coqc` 8.18.0's
   `Extraction Language JSON` (a `Module Geom ... End Geom` with an
   inner `double`/`quad` and an outside caller `Geom.quad`; a
   single-method `Class Scale`/`Instance scaleZ` pair used through a
   generic `twice`; a `CoInductive stream`/`CoFixpoint from` pair read
   by a `third`), and what they emit settles all three items:
   - *Modules are flat.* The `Module` vanishes entirely: `Geom.double`
     becomes a top-level `double0` (the same digit-suffix
     disambiguation `resolve_intrinsic_name` already handles, here
     against the stdlib's own `double`), and `Geom.quad y` is a plain
     `expr:global "quad"` call. There is no module syntax to recognize.
   - *Typeclasses are dictionary passing.* `Class Scale` is a
     `decl:ind` with one constructor; the single-method `Instance
     scaleZ` is literally its method (`expr:global "mul0"`, a bare
     global as a value); the method `scale0` is the identity projection
     applied to *three* arguments (`scale0 h 2 x`, over-application);
     `twice_z x = twice scaleZ x` passes the instance as a value.
   - *Coinductives are erased.* `CoInductive stream` is an ordinary
     `decl:ind`, `CoFixpoint from` an ordinary `decl:fixgroup` whose
     body `SCons n (from (n+1))` calls itself unguarded with no laziness
     marker anywhere (OCaml extraction would insert `lazy`; the JSON
     backend does not). From the JSON alone the inductive/coinductive
     distinction is unrecoverable.

   So the one genuinely missing piece behind the first two was never
   module syntax: it was **a declaration calling another top-level
   declaration of the same module** (`quad` → `double0`), which the
   recognizer only allowed among the members of one `decl:fixgroup`.
   Landed as `RealIR.real_module_decl` + `RealJson.real_module_decl_of_
   module_json`: the target plus its transitive callees (dependency
   closure over every `expr:global` name reachable through member
   bodies, restricted to members, in declaration order) linked as one
   `ERecGroup` — the already-proven Lang.v target `real_fix_group_decl`
   uses — with members of any arity curried exactly as
   `real_fix_decl_multi_to_expr` curries. Declarations whose names
   resolve to intrinsics are never members (the module's own extracted
   stdlib copies of `add`/`mul`/... stay intrinsic calls). An
   eta-reduced zero-argument declaration whose body is a bare global
   (`use_quad := quad`, and the single-method instance `scaleZ :=
   mul0`) is linked as an *alias*: a forwarding member of its target's
   arity, to another member by `RCallN`, to an intrinsic by
   `RApp1`/`RApp2` with the arity read off the intrinsic's declared
   type — which also retires this file's old "eta-reduced definitions
   are not recognized" limitation for the linked path. Two new
   `real_expr` shapes carry dictionary passing: `RGlobalRef name` (a
   member used as a value) and `RAppE f args` (an application whose
   function position is any expression — a dictionary parameter or a
   projection out of one), both `None` under `real_eval`/`real_to_expr`
   exactly like `RCall`/`RCallN`, translated only by `real_to_expr_ctx`
   into `EVar`/curried `EApp`, so `real_to_expr_preserves_semantics` is
   untouched (two `discriminate` bullets; `Print Assumptions` on it,
   `real_decl_to_expr_preserves_semantics`, and
   `jvalue_parse_print_roundtrip` unchanged). The CLI tries this shape
   *last*, so every declaration the four earlier shapes recognized
   produces byte-identical output. Confirmed on the probes through the
   real binary: `quad`, `use_quad`, `twice`, `twice_z` all extract and
   run under `python3` (`quad(3) = 12`, `use_quad(3) = 12`, `twice_z(5)
   = 10`, `twice` applied to a curried multiply and `7` gives `14`,
   i.e. the dictionary argument really is first-class).

   *Coinductives, the judgement*: `third` now extracts too (its
   callees `shd`/`stl`/`from` link fine), and the result is exactly
   the honest failure the JSON predicts — `from`'s unguarded self-call
   cannot terminate under Python's strict evaluation, and `eval`'s own
   fuel runs out the same way. Faithful support would need an
   out-of-band list of which inductives are coinductive (the JSON has
   erased it) plus a thunking transformation (constructor arguments of
   those types as `ELam "_"` closures, forced on match) in both
   `RealIR.v` and the printer. No current target needs corecursion, so
   this is recorded as out of scope for a strict target rather than
   attempted. (The same probe also exercises a pre-existing, separately
   documented printer limitation: group member names are kept verbatim
   as Python walrus targets, and `from` is a Python keyword — a
   `SyntaxError`, not a silent miscompile; the standalone, non-linked
   path already renames a *def* named `from` to `from_`.)

   **Second slice landed: constants, multi-method classes, and the
   in-Coq instance check — closing phase 2 as scoped.** Two more fresh
   probes drove it, and the first one corrected a guess this file had
   recorded: a multi-method class does *not* reach its dictionary by
   `RAppE` of an `RProjN`. A real two-method `Class`'s method body
   extracts as a single-case `pat:constructor` match that **binds** one
   field and then uses it, which `RProjN` cannot represent at all — its
   own recognizer requires the body to be the bound name *bare*. The
   missing shape was therefore a destructuring let, `RProjLet nskip
   last x scrutinee body`, landing on the already-proven `ELet` over
   the same `expr_skip_snd` projection chain. Unlike `RGlobalRef`/
   `RAppE` it is an ordinary value-level construct, so it is *not*
   `None`-by-default: `real_eval` evaluates it and
   `real_to_expr_preserves_semantics` gained a real proof bullet, not a
   vacuous one.

   Three further pieces, all confirmed against the probes rather than
   argued:
   - **Zero-argument constants.** A real `Definition c : Z := 7.`
     extracts as a `decl:term` with an empty `argnames`, and cannot be
     a group member (`ERecGroup` binds every member to a parameter).
     So a constant is *inlined*: every `expr:global` naming one is
     replaced by its own body in the raw JSON before parsing,
     recursively, since a constant may be defined from another. A
     constant is a closed term, so this preserves meaning by
     construction; the cost is one copy per use, which is why it is
     deliberately not extended to functions. Applied to the linked path
     and to all four earlier module entry points, so a constant
     referencing a constant now works as a target too.
   - **Intrinsics as first-class values.** A multi-method `Instance`
     extracts as its constructor applied to bare method references, so
     a built-in can appear in *value* position rather than as a call.
     `MMEta` eta-expands such a name to a forwarding member of its
     declared arity — the same trick `MMAlias` already used, sourced
     from a value reference instead of an eta-reduced declaration.
   - **Anonymous lambdas.** Writing the instance the most natural way
     (`bop1 := andb`) yields no global to point at, because `andb`
     inlines on the spot; the dictionary is built from literal
     `expr:lambda` nodes. `RLam` covers those. It is `None` under both
     `real_eval` and `real_to_expr` for a concrete representational
     reason, not convenience: `real_eval` returns a `value`, and
     `VClosure` carries an `expr` body rather than a `real_expr` one,
     so there is no value this shape could evaluate to — and giving
     `real_to_expr` an `ELam` while `real_eval` stayed `None` would
     make the preservation theorem *false*. `real_to_expr_ctx`
     translates it, as with every other call-category shape.

   `Print Assumptions` on all six headline theorems is unchanged, and
   every declaration the earlier shapes recognized still produces
   byte-identical output. Confirmed through the real binary and
   `python3`: a constant chain (`apply_scale(4) = 36`, `offset() = 8`),
   a two-method class via named methods (`combine_z(3,5) = 20`), the
   generic function applied to a *caller-supplied* dictionary (so the
   dictionary really is first-class), and the same class written the
   direct way with inlined library methods.

   The in-Coq instance check is landed too, in
   `examples/NaturalCoq.v`: a real `Class`/`Instance`/generic-function
   trio, its five-member linked module hand-written to match the
   captured JSON, translated, checked `expr_idents_valid`, proved equal
   to the real Gallina function on **every** input as a `forall` rather
   than a spot check, and the hand-built module proved equal to what
   `real_module_decl_of_module_json` produces from the literal bytes
   `coqc` emitted.

   **Phase 2 is therefore closed as scoped**, with coinductives
   recorded above as out of scope for a strict target (the JSON has
   erased the inductive/coinductive distinction, so faithful support
   needs an out-of-band list plus a thunking transformation, and
   nothing targeted needs corecursion). What remains genuinely open is
   not a gap in these three items but their natural next step: the
   recognizer covers the shapes Coq's extraction actually emits for
   modules and classes, not the open-ended set of shapes it *could*
   emit, which this project has consistently declined to chase. Next:
   phase 3.
3. **The general compositional `R`-vs-float correspondence theorem**:
   Flocq-scale relative-error propagation through nested arithmetic.
   Attempt only once phases 1-2 are stable; this file currently scopes it
   as deliberately deferred, not a bounded next step, so expect it to need
   its own sub-plan rather than a single addition.

**Stretch goal, not part of the three-phase ordering above** (explicitly
not the next thing to pick up, just recorded so it isn't lost): a proven
`expr -> expr` (or `pyexpr -> pyexpr`) optimization/simplification pass —
constant folding, dead-`let` elimination, and similar rewrites — sitting
between `translate` and the printer, with its own
`optimize_preserves_semantics` theorem, the same proof shape every other
stage of this pipeline already uses. Start with one trivially-sound
rewrite (constant-folding `EAdd`/`EMul` of two literals, say) rather than
a general optimizer, the same "smallest real slice first" discipline
phase 1's own array work above followed.

Standing methodology for all three (unchanged from every prior session):
confirm every claim directly via a fresh `coqc`/`vm_compute` probe, never
by analogy alone; before implementing a new feature, check whether an
already-landed feature has the same proof shape and mirror its exact
proof text rather than re-deriving the technique (see this file's own
history, and `coq_rewrite_anonymous_fix_mismatch`/
`coq2py_mirror_template_strategy` in the assistant's session memory for
the debugging/mirroring techniques this has already needed); keep `Print
Assumptions` honest about any new axiom, and state its scope explicitly
when one is unavoidable.

## In progress: ingesting real `coqc` JSON output

`Json.v`'s grammar is a restricted JSON-flavoured encoding this project
defines and proves a parser for -- it is **not yet fully** reconciled
against what Coq's own `Extraction Language JSON` backend actually emits
for a real, human-written `.v` file, though a first, proven step now
exists (`coq/RealIR.v`). Everything below was checked empirically (Coq
8.18.0, the dev-machine version) rather than left as
an open guess.

- With this project's own OCaml-native realizers loaded (`ExtrOcamlZInt`
  etc, needed so `Z`/`float` extract to OCaml's native types rather than
  Peano-style trees), the JSON output leaks raw OCaml source snippets as
  constructor names (a constructor literally named `"(fun p->1+2*p)"`)
  and pulls in unrelated transitive standard-library declarations
  (`Stdlib.Int.succ`, ...) -- confirmed directly. `Extract Constant`/
  `Extract Inductive` realizer pragmas do **not** give a clean,
  target-independent JSON IR; they just make the *OCaml-flavoured* mess
  visible inside it.
- Without those realizers, a genuinely human-written definition --
  ```coq
  Definition clamp_nonneg (a b : Z) : Z := if Z.ltb a 0 then b else a.
  ```
  -- extracts to clean, generic MiniML-shaped JSON: a `decl:term` whose
  `value` is an `expr:lambda` with `argnames: ["a"; "b"]` (a direct,
  *multi-argument* list, not curried) and an `expr:case` body dispatching
  on an `expr:apply` of `expr:global "ltb"` (the `Z.` module prefix is
  dropped in the emitted name) to an `expr:rel "a"` and an
  `expr:constructor "Z0"` (the literal `0`), with two `pat:constructor`
  cases on `True`/`False`. This is the real target. The catch: every
  individual arithmetic/comparison *operation* still extracts its own
  full recursive definition over `Z`/`positive`'s binary encoding (two
  one-line `Z`-valued definitions together ran to 67KB) unless the
  consuming code specifically recognizes well-known operation names
  (`"add"`, `"ltb"`, `"andb"`, ...) as intrinsics and simply ignores their
  extracted bodies -- exactly the same move a real compiler makes for
  built-ins. These names are **not even stable across a single
  extraction unit**, confirmed directly: `Z.ltb` extracted cleanly as
  `"ltb"` in one test, but in a second test requiring nothing but
  `ZArith`, `Z.add` (via plain `+`) extracted as `"add0"`, not `"add"`
  -- `positive`'s own internal `add` helper claims the bare name first
  (dependency order, not anything about `Z.add` itself), bumping `Z.add`
  to a disambiguated suffix. A name-based intrinsic recognizer that
  hardcodes `"add"` would silently fail to recognize `Z.add` the moment
  anything else in the same extracted module also defines (or itself
  transitively needs) an `add`.

  **Done**: `RealJson.v`'s `resolve_intrinsic_name` fixes this, not by
  controlling the extraction unit or interpreting the colliding
  declaration's full body, but by using the one thing that reliably
  distinguishes the two colliding declarations: their *type*.
  `Pos.add : positive -> positive -> positive` and `Z.add : Z -> Z ->
  Z` are never the same type, confirmed directly (the module's own
  declaration table carries both, side by side, with exactly these
  ground types) -- so `resolve_intrinsic_name` strips a call's name of
  any trailing digit suffix, and accepts the stripped candidate as a
  known intrinsic only if *this module's own* declaration for the
  exact (unstripped) name has that intrinsic's expected ground type
  (`module_decl_types` builds the name/type table once per module from
  every `decl:term`/`fixgroup:item`'s own `"type"` field, already
  present in the captured JSON and previously never read at all). The
  canonical, unsuffixed name is substituted in *before* `RApp1`/`RApp2`
  is built, so `RealIR.v`'s own `real_eval`/`real_to_expr` -- which only
  ever compare against the bare, canonical names -- needed zero
  changes to benefit. Covers the confirmed-collision-prone base names
  (`add`/`sub`/`mul`/`ltb`/`leb`/`eqb`/`andb`/`orb`/`negb`, and the
  Coquelicot float fragment's `ropp`/`rabs`/`sqrt`/`rplus`/`rmult`/
  `rminus`/`rdiv`) -- deliberately not `fst`/`snd` (polymorphic over
  the pair's own element types, no single ground type to check against,
  and never observed to collide). `examples/NaturalCoq.v`'s `sum_list`
  is the worked instance: a real module where `Z.add` genuinely
  extracts as `"add0"` (confirmed directly, `positive`'s own `add`
  claims the bare name in *this* module's declaration order), parsed
  through `real_fix_decl_multi_of_module_json`, correctly resolving to
  the canonical `RApp2 "add" ...` RealIR.v's unmodified dispatch
  already recognizes -- `sum_list 0 [1;2;3] = 6`, checked against the
  real Gallina definition and confirmed running correctly under actual
  Python. `Print Assumptions` shows no new axioms (this is a parse-time
  text transformation, not a new semantic primitive). Full test suite
  passes with zero other edits, confirming the fallback (no module-
  level collision found) is exactly today's behavior.
- `coq/RealIR.v` is that recognizer, as a first proven step: `real_expr`
  models exactly this fragment (variables, `Z`/`bool` literals, named
  unary/binary intrinsic calls, a 2-case boolean `if`), `real_eval`'s
  reference semantics calls Coq's own `Z.add`/`Z.ltb`/etc *directly*
  (not a reimplementation -- the trust boundary here is exactly "Coq's
  standard library means what it says", the same category as the kernel
  itself), and `real_to_expr : real_expr -> option expr` translates into
  this project's existing, already-proven `expr` subset, with
  `real_to_expr_preserves_semantics` proving the translation matches
  `real_eval` exactly (no new axioms -- confirmed via `Print
  Assumptions`). The recognized fragment now also covers lists (`RNil`/
  `RCons`/`RListMatch`, into `ENil`/`ECons`/`EListMatch`) -- `list`'s own
  constructor names (`Nil`/`Cons`) are stable across extraction the way
  `Z.add` is not (constructors aren't subject to the same
  dependency-order disambiguation named helper functions are), confirmed
  directly against a real extracted list pattern match.
  Pairs are in too (`RPair`, into `EPair`, with `RApp1` growing two more
  recognized names, `"fst"`/`"snd"`) -- confirmed directly against a real
  extracted pair construction/projection: pair construction is an
  `expr:constructor "Pair"` with 2 args (`RPair`'s own shape exactly),
  and `fst`/`snd` are plain unary calls, the same shape `negb` already
  had, so no new `real_expr` constructor was needed for them.
  2-field `Record`s are in too (`RProj1`/`RProj2`, into `EFst`/`ESnd`) --
  confirmed directly against a real extracted `Record point := mkpoint {
  px : Z; py : Z }.`: construction extracts identically to `pair`
  (another 2-arg `expr:constructor`, whatever it's named -- `RPair`
  already covers it unchanged), but field *access* (`py p`) does *not*
  extract as a named call the way `fst`/`snd` do; it is a 1-case
  `expr:case` match on that same constructor, binding one field to a
  real name and the other to `"_"`. Since a Coq `Record` really is just
  sugar for a single-constructor inductive -- isomorphic to a plain
  product at the value level, with field *names* living only in the
  generated projection functions, never in the runtime representation
  -- `RProj1`/`RProj2` model that 1-case match shape directly and
  translate into the same `EFst`/`ESnd` tuples already use, rather than
  inventing a second, keyed representation for what is, underneath, the
  value shape `RPair` already covers.
  `examples/NaturalCoq.v` closes the loop concretely for four real,
  captured examples -- `clamp_nonneg` (`Z`/`bool`/`if`), `head_or_zero`
  (a real list pattern match), `swap_pair` (real pair construction/
  projection), and `flip_point` (a real two-field `Record`, recognized
  as a plain pair): each one's real captured JSON output is reproduced
  verbatim in a comment, hand-encoded as a `real_expr` term, proved to
  match the real definition for every input, translated, and run all
  the way through this project's existing `Translate.v`/`Json.v`/
  `PyPrint.v` pipeline to real, executing Python.
- A second confirmed naming surprise, this time about `andb`/`orb`
  specifically rather than name *disambiguation*: they don't reliably
  extract as a named call *at all*. `andb`'s own definition is already
  exactly a 2-case boolean match (`match a with true => b | false =>
  false end`), small enough that extraction inlines it on the spot --
  `andb (Z.leb x 0) (Z.ltb v 0)` (the natural, `&&`-based way to write
  this project's own `landed_expr` check, confirmed directly) shows up
  as an `expr:case` on `leb x 0` directly, never as an `expr:apply` of
  `expr:global "andb"`. `RealIR.v`'s `RApp2` still recognizes a bare
  named `"andb"`/`"orb"` call for whatever *does* reach one that way
  (a `bool` value already sitting in a variable, say), but the
  recognized encoding of surface-level `&&`/`||` is `RIfBool c1 c2
  (RBoolLit false)`/`RIfBool c1 (RBoolLit true) c2` -- `andb`/`orb`'s
  own definitions, encoded directly -- not an `RApp2 "andb"`/`"orb"`
  call. `examples/NaturalCoq.v`'s fifth example, `landed_natural`, is
  exactly this: the natural, `&&`-based sibling of Kinematics.v's own
  `landed_expr`, its real captured extraction JSON reproduced
  verbatim, encoded as `RIfBool`, and run all the way to real Python.
- The `expr:lambda`/`argnames` wrapper around a whole `Definition` --
  not just its body -- is recognized now too, via `RealIR.v`'s
  `real_decl`: a thin wrapper carrying `argnames` alongside the
  already-recognized body, since Coq's own extraction presents a
  multi-arg function as *one* `expr:lambda` node with a direct list,
  not curried (confirmed directly, see `RealIR.v`'s header) -- so no
  new `real_expr` translation case was needed, only a record pairing
  the names with the body and a preservation theorem that is a direct
  corollary of `real_to_expr_preserves_semantics`.
  `examples/NaturalCoq.v`'s `clamp_nonneg_decl` reuses the first
  example's real captured JSON (including its real `argnames: ["a",
  "b"]`) to show the whole declaration recognized, with
  `py_function`'s parameter list now read off `rd_argnames` instead
  of retyped by hand at the call site.
- A real, self-recursive `Fixpoint` of one argument is recognized now
  too (`ERec`'s ingestion-side cousin), via `RealIR.v`'s `RSelf`/
  `real_fix_decl`: a self-call extracts as an ordinary named call to
  the fixgroup's *own* declared name (confirmed directly), so `RSelf`
  only needs to know that name at translation time, not a new
  evaluation rule -- `real_eval`/`real_to_expr` both still give it
  `None` unconditionally, and `real_to_expr_ctx` (a case-for-case
  near-duplicate, not a generalization) is what actually threads the
  enclosing name through. Checked the same concrete-instance way
  *every* `ERec` example in this project already is (Kinematics.v's
  `fall_until_landed_expr`), not a new universally-quantified theorem
  -- a recursive term's step count depends on its argument, not its
  static size, the same reason that theorem doesn't exist for
  non-recursive `ERec` either. `examples/NaturalCoq.v`'s `any_true`
  (its real captured JSON, encoded by hand, translated, and run as
  real Python) is the worked instance.
- General *mutually*-recursive fixgroups (`Fixpoint ... with ...`, two
  or more members) are recognized too, via `RealIR.v`'s `RCall`/
  `real_fix_group_decl`: a real `decl:fixgroup`'s `fixlist` simply has
  more than one `fixgroup:item` (confirmed directly against a real
  `alt_from_true`/`alt_from_false` pair), and a call to *any* member --
  self included -- is the exact same `expr:apply`/`expr:global <name>`
  shape a self-call or an unrelated intrinsic call already has,
  distinguishable only by knowing the *whole group's* declared names,
  not just one. `RSelf` itself is deliberately untouched (still the
  single-function, one-name case it always was, so every existing
  proof about it keeps working unchanged) -- `RCall` is a new,
  additive sibling, recording *which* member was called since it is no
  longer always "this same function". `real_to_expr_ctx` (and
  `RealJson.v`'s `real_expr_of_json`/`real_app_of_json`) gained one
  new threaded parameter, `siblings : list var`, defaulting to `[]`
  at every existing call site -- a membership check against `[]` is
  always `false`, so the single-function path is byte-for-byte
  unchanged, confirmed by the full test suite passing with zero other
  edits. `real_fix_group_decl_to_expr` lands on `Lang.v`'s already-
  proven `ERecGroup` (no new target constructor, no new evaluation
  rule to prove). Like `real_fix_decl`, deliberately no generic
  preservation theorem (recursion depth is argument-dependent, the
  same reason that theorem doesn't exist for the single-function case
  either) -- `examples/NaturalCoq.v`'s `alt_from_true`/`alt_from_false`
  (a genuine 2-way cross-call: each member's body calls the *other*,
  not itself) is the worked instance, checked three ways: against the
  real Gallina definition (concrete-instance `eval`, both directions
  of the cross-call), round-tripped through `Json.v`'s printer/parser,
  and parsed from the real captured JSON *text* (not just hand-built,
  the same way `quad`/`combo`/`absdiff` are in `CoquelicotDemo.v`) via
  a new `RealJson.v` entry point, `real_fix_group_decl_of_module_json`
  -- found starting from either member's own name, confirming
  `find_fixgroup_by_member_name` doesn't just happen to work for
  whichever name is listed first in a real `decl:fixgroup`'s own
  `["name"]: null` field. `Print Assumptions` on both
  `real_to_expr_preserves_semantics` and
  `real_decl_to_expr_preserves_semantics` shows no new axioms.
- **Done** (recursive functions of more than one argument, the cap
  `real_fix_decl` always had): confirmed directly against a fresh
  probe (`sum_upto (acc n : Z) (fuel : nat) : Z := match fuel with O
  => acc | S fuel' => sum_upto (acc + n) (n - 1) fuel' end`) that a
  real multi-argument recursive self-call extracts as *one*
  `expr:apply` node with a flat, direct `args` list (3 elements) --
  not curried -- the exact same "multi-arg is a direct list, not
  curried" shape `RealJson.v`'s header already confirmed for ordinary
  (non-recursive) `expr:lambda` declarations, now confirmed for the
  *call* side of a recursive one too. That meant the cap could be
  lifted with *zero* new `Lang.v`/`PyLang.v`/`Translate.v`/`Json.v`/
  `PyPrint.v`/`PyRename.v` constructors: a multi-argument `Fixpoint f
  (a1 ... an : T) : T' := body` curries into already-proven pieces --
  `ERec f a1 (ELam a2 (... (ELam an body') ...))` for the declaration,
  `EApp (EApp (... (EApp (EVar f) arg1') arg2' ...) argn')` for every
  recursive call -- the same way a multi-argument *non-recursive*
  `Definition` could always be curried through nested `ELam`/`EApp`,
  just never needed to be since `real_decl`'s direct `argnames`
  already handles that case without currying. The only new code is at
  the `RealIR.v`/`RealJson.v` *recognition* layer: `RSelfN`/`RCallN`
  (`RealIR.v`), additive new siblings carrying a whole argument list,
  alongside the fully untouched `RSelf`/`RCall` (same "don't touch
  what already works" move `RCall` itself made relative to `RSelf`);
  `real_fix_decl_multi` (`rfdm_params : list var`, curried by
  `real_fix_decl_multi_to_expr`), alongside the fully untouched
  `real_fix_decl`; and `RealJson.v`'s matching parse-side
  `decl_fixgroup_item_multi_of_json`/`real_fix_decl_multi_of_module_json`.
  `examples/NaturalCoq.v`'s `all_match` (two arguments: `target` and
  `l`) is the worked instance: checked against the real Gallina
  definition (both a matching and a non-matching list), round-tripped,
  parsed from the real captured JSON text, and printed to real,
  checked Python (curried: `all_match(v0, v1)` calling a function of
  one argument returning a function of the next, confirmed to run
  correctly under actual Python too). `Print Assumptions` on
  `real_to_expr_preserves_semantics` shows no new axioms -- this
  addition needed no new primitive, only composition of already-
  proven pieces.
- A real 2-case sum (`Datatypes.sum`, Coq's own `inl`/`inr`) is
  recognized too, via `RealIR.v`'s `RCase`: a 2-case `expr:case` with
  each `pat:constructor` carrying exactly one payload argument
  (confirmed directly) -- the same shape `RListMatch`'s own `Nil`/
  `Cons` match already has, and lines up directly with `Lang.v`'s own
  `EInl`/`EInr`/`ECase` (both payload-carrying), unlike `Record` field
  access, which needed `RProj1`/`RProj2`'s own encoding trick.
  `option`'s `None`/`Some` is *not* covered the same way: `None`
  carries no payload, so it doesn't fit this shape without a second,
  separate encoding. `examples/NaturalCoq.v`'s `classify` (over
  `Z + Z`) is the worked instance, run all the way to real Python.
- A real *3*-field `Record` is recognized too, via `RealIR.v`'s
  `RRecord3`/`RProj3_1`/`RProj3_2`/`RProj3_3`: construction is still a
  single `expr:constructor`, now with 3 args instead of 2, and each
  field access is still a 1-case `expr:case` with `argnames` binding
  the one accessed field to a real name and the *other two* to `"_"`
  (confirmed directly). Field names live only in the extracted
  projection functions, never in the runtime representation (true
  already for the 2-field case), so there is no name to key an
  `ERecordN` by here -- these model a 3-field `Record` the same way
  the 2-field case already does, as the nested pair
  `EPair e1 (EPair e2 e3)` a human would write by hand to work around
  `ERecord`'s own 2-field cap, not the genuinely-N-ary `ERecordN`.
  The first case in this file whose translation nests two `EPair`
  dispatches deep (`EFst (ESnd _)`/`ESnd (ESnd _)`, for the 2nd/3rd
  field), needing one extra fuel unit and a second `destruct fuel`
  step in the proof, unlike every single-level case before it.
  `examples/NaturalCoq.v`'s `swap_xz` (Example 4's two-field `point`
  grown a field) is the worked instance, run all the way to real
  Python.

**Done** (landed in `coq/RealJson.v`): parsing the actual JSON *text*
`Extraction Language JSON` emits -- not just building `real_expr` terms
directly as Gallina values the way `examples/Kinematics.v` builds
`expr` terms by hand. `RealJson.v` is a generic `jvalue` parser (reusing
`Json.v`'s string/number lexing; tolerant of the whitespace real `coqc`
output has that `Json.v`'s own bespoke grammar deliberately lacks) plus
an interpreter into `real_expr`/`real_decl`/`real_fix_decl`, confirmed
end to end against five fresh `coqc` probes (`clamp_nonneg`, `classify`,
`swap_xz`, `any_true`, `alt_from_true`/`alt_from_false`) -- each mechanically parsed from real extraction
JSON produces, through the rest of the already-proven pipeline,
byte-identical Python to the hand-built version already in
`examples/NaturalCoq.v`. This also landed the nested `Z0`/`Zpos`/
`Zneg`/`XH`/`XO`/`XI` numeral reconstruction (folding real `expr:constructor`
numeral encodings back into `RZLit`'s plain `Z`), so that item below is
done too, not just the parser shell around it.

**Done** (`jvalue_parse_print_roundtrip`): `RealJson.v` now has its own
proper print/parse round-trip theorem for the *generic* `jvalue` layer,
mirroring `Json.v`'s own `parse_print_roundtrip` -- `print_jvalue`
(added purely for this proof; nothing upstream ever prints a `jvalue`
in practice) followed by `parse_jvalue` always recovers the original
value, for any fuel at least `jvalue_fuel v` and any trailing `rest`
not mistakable for more digits of a trailing `JNum` (`safe_rest`, the
same proviso `Json.v`'s own `parse_number_print` already needs, for the
same reason -- a text-based number grammar is inherently ambiguous
against an adjacent digit without some terminator). Proved by strong
induction on `jvalue_fuel`, the same `well_founded_induction lt_wf`
pattern `Json.v`'s own theorem uses, with the array/object list-level
cases built from two dedicated lemmas each (`print_parse_jarray_singleton`/
`print_parse_jarray_roundtrip`, `print_parse_jobject_singleton`/
`print_parse_jobject_roundtrip`) via the same "named Fixpoint mirroring
an anonymous one, bridged by a `reflexivity`-proved equality lemma"
technique already established for `PyLang.v`'s anonymous `fix`es, plus
a `jvalue_list_fuel`/`jvalue_fields_fuel` pair of dedicated fuel
measures (`Json.v`'s own `fields_fuel`/`fns_fuel` pattern) rather than
inlining a `length + fold_right` formula that `lia` couldn't see
through cleanly inside the induction. `Print Assumptions` confirms
**zero axioms** -- a fully constructive proof, not resting on anything
beyond what `Json.v` itself already proved (`parse_qtext_print`,
`parse_number_print`, `string_append_assoc`, ...). One genuine, prior
off-by-one surfaced and got fixed along the way: `jvalue_fuel`'s
`JArray`/`JObject` cases needed *two* extra fuel units over their naive
`S (length + fold_right max ...)` form, not one -- one for
`parse_jvalue`'s own `"{"`/`"["` dispatch step, one more for
`parse_jarray_elems`/`parse_jobject_fields`'s own first loop
iteration (even an empty list still needs one fuel unit to check for
the closing bracket) -- caught by the proof itself refusing to close
at the tight boundary, not spotted by inspection first.

Deliberately scoped to *only* this generic `jvalue` layer -- not the
`real_expr_of_json`/`real_decl_of_json` interpretation layer built on
top of it, which remains checked empirically (the instances above),
not by proof, same as before. This split is principled, not an
oversight: the generic layer's grammar is closed and stable (objects/
arrays/strings/numbers/bools/null, unaffected by future `real_expr`
feature additions), while the interpretation layer's own target is
"whatever shapes `coqc`'s extraction can ever produce" -- an
open-ended, moving target this project has already declined to chase
elsewhere for a related reason (see the extraction-name-instability
discussion earlier in this section, `resolve_intrinsic_name`). It's
the exact same boundary `Json.v` itself draws between its own proven
`expr`/`parse_expr` round-trip and the hand-verified-not-mechanically-
proven claim that real `coqc`-extracted terms actually print through
`PyPrint.v` the way the worked examples show.

What `RealIR.v`/`RealJson.v` deliberately does *not* yet do, in
roughly the order they'd be needed next:

- ~~Broaden the recognized intrinsic set further: genuinely *N-ary*
  `Record`s/mutual-recursion groups specifically~~ -- **done**, see
  this section's own entry below (`RRecordN`/`RProjN`, plus a real
  3-member `decl:fixgroup` confirming the mutual-recursion side of
  this was never actually capped).
- ~~Make intrinsic recognition robust to the `"add"`/`"add0"`-style name
  disambiguation~~ -- **done**, see this section's own entry above
  (`resolve_intrinsic_name`, type-based, not by controlling the
  extraction unit).

**Done** (`option`): confirmed directly against a real extracted
`Definition default_zero (x : option Z) : Z := match x with None => 0
| Some v => v end.` and `Definition wrap_positive (x : Z) : option Z
:= if Z.ltb x 0 then None else Some x.`: `None`/`Some v` extract as
0-/1-argument `expr:constructor`s (the same shape `True`/`False` or
`Nil`/`Cons` already have), and a match on them is a 2-case
`expr:case` -- confirmed to appear in *either* order (`Some` first in
`default_zero`'s own captured JSON, matching `option`'s own
declaration order in Coq's stdlib -- `Some` before `None` -- even
though the source `match` was written the other way around), so
`real_case_of_json` checks both. `option`'s `None` carrying *no*
payload is why it was never covered by `EInl`/`EInr`/`RCase` (both
sides there always carry one) -- `Lang.v` gained a real, dedicated
`ENone`/`ESome`/`EOptionMatch` (not `EInl`/`EInr` with a dummy payload
for `None`, the same "dedicated constructor over an encoding trick"
move `EFOpp` made), threaded through every layer: `PyLang.v`
(`PNone`/`PSome`/`POptionMatch`), `Translate.v` (including fixing the
~90 existing value-destructuring proof patterns across `Translate.v`/
`RealIR.v` that needed `VNone`/`VSome` accounted for once `value`
grew two constructors), `Json.v` (`"none"`/`"some"`/`"optionmatch"`
tags, parser, round-trip proof), `PyPrint.v` (rendered the same
tagged-tuple way `PInl`/`PInr` already are: `("none",)`/`("some",
v)`), `PyRename.v` (`rename_pyexpr_correct`'s case, plus two new
`value_corr` constructors), `RealIR.v` (`RNone`/`RSome`/
`ROptionMatch`, `real_eval`/`real_to_expr`/`real_to_expr_ctx`, and
`real_to_expr_preserves_semantics`'s proof). `Print Assumptions` shows
no new axioms. `examples/NaturalCoq.v`'s `default_zero`/
`wrap_positive` are the worked instances: checked against the real
Gallina definitions (`Some`/`None` both directions), round-tripped,
parsed from the real captured JSON text, and printed to real, checked
Python (`def default_zero(v0): return (0 if (v0)[0] == "none" else
((v1 := (v0)[1]), v1)[-1])`, `def wrap_positive(v0): return (("none",)
if (v0 < 0) else ("some", v0))`), confirmed to run correctly under
actual Python too.

**Done** (genuinely N-ary records in the *real* recognizer): `RRecordN
(es : list real_expr)`/`RProjN (nskip : nat) (last : bool) (scrutinee
: real_expr)` generalize `RRecord3`/`RProj3_1`/`RProj3_2`/`RProj3_3`
(and the 2-field `RPair`/`RProj1`/`RProj2`) to *any* field count,
confirmed directly still working unchanged at 5 fields (a real
`Record point5 := mkpoint5 { ... 5 Z fields ... }.`): construction is
still a plain N-arg `expr:constructor` (just more args), and field
access is still a 1-case `expr:case` with an N-name `argnames` list,
all but one `"_"`. `RProjN`'s own `nskip`/`last` are exactly `RProj3_1`/
`RProj3_2`/`RProj3_3`/`RProj1`/`RProj2`'s own shapes generalized (one
`ESnd` skip per field position before the target, one final `EFst`
unless it's the list's last field) -- confirmed by recomputing each of
those four by hand against the general formula before trusting it.
Translating this needed no new `Lang.v`/`PyLang.v`/`Translate.v`/
`Json.v`/`PyPrint.v`/`PyRename.v` constructor at all: `RRecordN`/
`RProjN` translate into the same `EPair`/`EFst`/`ESnd` nested-pair
chain `RRecord3` already built, just over a list instead of 3 fixed
fields -- a `RealIR.v`-only change. The one genuine proof wrinkle:
`induction re`'s auto-generated induction hypothesis has nothing at
all to say about a nested `list real_expr` field's own elements
(confirmed directly by inspecting the open goal -- no `Forall`-shaped
hypothesis, just the list itself), the same obstacle the `Lang.v`-level
`ERecordN`/`ERecGroup` work (next section) already solved once via an
*outer* strong induction on a fuel/depth measure -- but wrapping
`real_to_expr_preserves_semantics` in that same `Hstrong`/
`well_founded_induction lt_wf` shell broke all ~30 of its *other*,
already-proven bullets at once (confirmed directly: introducing the
depth bound before `induction re` made `induction re` revert it back
into every bullet's own `IHre`, changing its type), so this proof
reaches for a different, less invasive tool instead: `fix SELF 1`,
Coq's tactic-mode self-reference (the equivalent of writing this
theorem as a `Fixpoint`), opened once at the very top and otherwise
inert -- every pre-existing bullet keeps using its own untouched
`induction re`-supplied IH exactly as before, and only `RRecordN`'s
new bullet reaches for `SELF` on each list element in turn (via a
fresh, local induction over the list), relying on `fix`'s own
guardedness check being more permissive than a plain `Fixpoint`'s
anonymous nested `fix` for this exact "element reached through a
separate nested list induction" shape (confirmed directly: the same
shape that blocked `real_eval`/`real_to_expr`/`real_expr_depth`'s own
`RRecordN` cases, which *do* need the mutual-helper/guard workarounds
the next section's own bullet points describe, is accepted without
complaint for a `fix`-tactic self-reference). `Print Assumptions`
confirms no new axioms. Along the way, fixed a real, pre-existing gap
in the 2-field case too: the old recognizer only matched a 2-arg
constructor literally named `"Pair"`, so a genuine 2-field `Record`
(whose constructor is named after its own declaration, e.g.
`"Mkpoint"`, not `"Pair"` -- confirmed directly) was silently
unrecognized; the new, uniformly-any-arity-and-name `RRecordN`
fallback closes that too. `examples/NaturalCoq.v`'s `mk5`/`getz5` (a
real 5-field `Record`, the 3rd-of-5 field) are the worked instance,
checked both ways: against the real Gallina definitions, round-tripped,
*and* parsed from the real captured JSON text (not just hand-built IR
matched by eye), printed to real, checked Python (`def mk5(v0, v1, v2,
v3, v4): return (v0, (v1, (v2, (v3, v4))))`, `def getz5(v0): return
(((v0)[1])[1])[0]`), confirmed to run correctly under actual Python.

**Done** (confirming the mutual-recursion side was never actually
capped): `RealJson.v`'s `decl_fixgroup_of_json`/
`real_fix_group_decl_of_module_json` (landed alongside `RCall`) never
had an arity cap in the code -- it iterates over a `decl:fixgroup`'s
whole `fixlist`, whatever its length -- but had only ever been
exercised, in any committed example, against a real captured *2*-member
group (`alt_from_true`/`alt_from_false`). "The code has no hardcoded
cap" and "a real 3+-way group has actually been run through it" are
different claims; only the first had been checked. Closed here, for
real: a genuine 3-way *cyclic* mutually-recursive group (`cycle_a`
calls `cycle_b` calls `cycle_c` calls `cycle_a`), run through `coqc`/
`Extraction Language JSON` during this session, confirmed to produce a
real captured `decl:fixgroup` with *three* `fixgroup:item`s, each
member's own cross-call the same ordinary `expr:apply`/`expr:global
<next member>` shape the 2-member group already had -- parsed by
`real_fix_group_decl_of_module_json` into exactly the hand-built
`real_fix_group_decl` `examples/NaturalCoq.v`'s `cycle3_decl` already
builds, found correctly starting from *any* of the three members' own
names (not just the first one listed), and run end to end through
`ERecGroup`/`translate`/real Python, confirmed on concrete lists both
through the member reached directly and through a cross-call to a
*different* member. No code changes were needed for this one -- the
gap was in what had been checked, not in what had been built.

## The N-field-record/mutual-recursion arity caps are liftable -- landed

The 2-field-record and 2-function-mutual-recursion caps elsewhere in
this file exist because Coq's *auto-generated* induction principle for
`expr` gives no usable hypothesis for an `expr` buried inside a `list
expr`-shaped field -- confirmed directly, first in an isolated
throwaway file, then applied to this project's real `Json.v` (see
below): a toy `ERecordN (fields : list expr)` with genuinely-N-ary
fields, proved via *strong induction on a size/fuel measure* instead
of structural induction on `expr`, closed with **no axioms or
admits**. The key move: generalize the goal to `forall n e, expr_fuel
e <= n -> ...`, induct on `n` via `well_founded_induction lt_wf`
rather than on `e`, and for the record case, derive a
`Forall`-shaped fact over `fields` by `Forall_forall` + `In` +
`lia` (every field's own `expr_fuel` is, by construction, strictly
less than the record's) -- each field's instance of the goal then
comes from the *same* blanket strong-induction hypothesis, not from
any constructor-specific name Coq would have had to invent. This is
exactly the same trick `Translate.v`'s own proof already uses (induct
on *fuel*, not on `e`) to get past `EApp`'s non-structural recursion
into a closure -- just applied to `Json.v`'s induction instead of
`Translate.v`'s.

**Done** (the refactor): `Json.v`'s real `parse_print_roundtrip` theorem
has been converted. That proof used to induct structurally on `e`
(`induction e as [...]`) across every constructor; it's now proved via
the `Hstrong` helper, strong induction on `expr_fuel e`
(`well_founded_induction lt_wf`), with every former `rewrite (IHk Hv
fuel' Hf)`-style call converted to the new blanket hypothesis's
calling convention (`rewrite ((IHn (expr_fuel ek) Hltk ek (le_n _)) Hv
fuel' Hf)`, `Hltk` freshly asserted from the (now `n`-indexed) fuel
bound by `lia`) -- a large, mostly mechanical change (done via a
one-off conversion script, then hand-verified), but a pure refactor:
no case's own reasoning changed, only how its induction hypothesis is
obtained. `Print Assumptions` confirms no new axioms, and the full
test suite passes unchanged.

**Done** (the feature): genuinely N-ary records, `ERecordN (fields :
list (var * expr))`/`EFieldN name e` (`VRecordN`), landed on top of the
refactor above, across `Lang.v`, `PyLang.v`, `Translate.v` and `Json.v`.
Two further obstacles beyond the induction one had to be cleared first,
both confirmed in an isolated throwaway file before touching the real
modules:

- `eval`/`peval`'s own `ERecordN` case can't be a top-level mutually
  recursive `Fixpoint eval ... with eval_fields ...` (Coq's guardedness
  checker rejects it, "cannot guess decreasing argument of fix" -- the
  same failure the 2-field cap's own history already hit once). The
  fix: an *anonymous* `fix` nested inside `eval`'s own body, scoped to
  just that one case, rather than a second top-level `Fixpoint`.
- `Translate.v`'s preservation proof and `Json.v`'s roundtrip proof each
  need one reusable helper lemma over the field list (`eval_fields_
  translate_correct`, `print_parse_fieldsN_roundtrip`), proved once by
  plain `induction` on the list and applied at the call site -- not
  re-derived inline per field.

`Print Assumptions` confirms no new axioms on either `translate_
preserves_semantics` or `parse_print_roundtrip`, and the full test
suite (`examples`/`test`/`physics`/`wave_sim`) passes unchanged.

**Done** (general mutually-recursive groups): `ERecGroup (fns : list
(var * var * expr))` lifts `ERecMut`'s 2-function cap the same way
`ERecordN` lifted `ERecord`'s 2-field one -- validated first in an
isolated prototype (including a genuine 3-way cross-call, f calling g
calling h), then landed across `Lang.v`, `PyLang.v`, `Translate.v` and
`Json.v`. It deliberately *reuses* `ERecordN`'s own machinery rather
than inventing a parallel position-indexed representation:
`ERecGroup fns` evaluates to a `VRecordN` whose fields are the
group's own names, each mapped to a `VClosureGroup fns cenv
self_name` -- so a member is picked out with the *same* `EFieldN`
that already picks a field out of any other `VRecordN`, and `EApp`'s
own case rebuilds every member's binding (itself included) with a
nested `fix` over `fns`, the same technique `ERecordN`'s own `eval`
case already needed, applied twice more (once in `eval`/`peval`'s
`EApp` case, once in `ERecGroup`'s own construction). `Translate.v`
needed three reusable helper lemmas this time (one more than
`ERecordN`'s two: a lookup-commutes-with-translation fact, plus one
each for the two nested `fix`es -- construction and rebinding), proved
once by `induction` on the member list; `Json.v`'s roundtrip proof is
`print_parse_fieldsN_roundtrip`'s own template with one extra
per-member identifier (`param`, alongside `name`) parsed. `Print
Assumptions` confirms no new axioms either side, and the full test
suite passes unchanged. `examples/Kinematics.v`'s `bounce3_expr`
(Example 10's bounce, with a third member, `"report"`, added to the
same group) is the worked instance, run as real, checked Python.

## Not proved: the pretty-printer

`PyPrint.v`'s `py_expr`/`py_function` are deliberately unproved, per
the distinction between "part of the translator" (needs proof) and
peripheral plumbing (doesn't). They're structure-preserving text
formatting, not a semantics-affecting transformation, so a bug there can
produce ugly or non-compiling Python but can't silently produce Python
that computes something different from what was proved — the walrus-
operator encoding of `PLet` is correct but not idiomatic, which is the
right kind of bug to be able to have at this layer.

That said, several *narrow, syntactic* properties of what this
unproved printer actually emits are still fully proved, each closed
under the global context (only the pre-existing `PrimFloat.float`
axiom, no new ones):
- `safe_py_name_not_keyword`: the generated function's own name
  (never alpha-renamed) is never one of Python's reserved words
  (`keyword.kwlist`, soft keywords like `match`/`case` deliberately
  excluded -- confirmed directly that `def match(): return 1` is
  valid Python).
- `fresh_name_not_keyword`/`fresh_name_is_py_identifier`: every
  *other* identifier `py_function` emits -- every `PyRename.fresh_name`-
  generated parameter or bound variable, shape `"v" ++ digits` -- is
  provably non-keyword (no Python keyword starts with `'v'`) and a
  syntactically valid Python identifier.
- `py_escape_text_is_escape_text`/`py_qstring_is_quote_string` (plus
  their `_parses_back` corollaries): `py_escape_text`/`py_qstring` are
  not just "similar to" `Json.v`'s own `escape_text`/`quote_string` --
  they *are* the same functions, so Python string/identifier literals
  for `EStrConst`/record field keys inherit `Json.v`'s already-proven
  round-trip theorems for free, no new round-trip proof needed.
- `rename_function_params_NoDup`: the parameter list `py_function`
  actually prints into `def f(p1, ..., pn):` is always pairwise
  distinct, for *any* input parameter list -- including one that had
  duplicate or keyword-colliding names before renaming -- ruling out a
  real Python `SyntaxError: duplicate argument 'x' in function
  definition` that a bug in the renaming pass could otherwise produce.
  Proved by naming `rename_function`'s previously-anonymous parameter-
  seeding `fix` (`mk_param_env`, no behavior change) so it has
  something to state a lemma about: `mk_param_env_snd_eq_seq` shows
  the renamed parameters are exactly `fresh_name` applied to
  consecutive seeds, then `fresh_name_injective` (PyRename.v, already
  proved for the CPython scoping fix) plus the standard library's
  `seq_NoDup` finish it.

None of this is the semantics-preservation theorem this project's trust
boundary explicitly declines to attempt for this file -- it's the
largest *bounded* slice of "verification where possible" that doesn't
require one.

Also checked, as a second CPython-specific evaluation-order question
alongside the walrus/closure-capture one the header above already
fixes: `PAnd`/`POr` print as Python's own `and`/`or`, which
short-circuit, while `peval`'s own `PAnd`/`POr` are strict (both
operands evaluated unconditionally, both required to succeed). Unlike
the walrus case, this is confirmed *not* to be a second instance of
the same "printing silently changes the result" bug class: whenever
`peval` proves `PAnd`/`POr` evaluates to `Some (VBool b)`, both
operands are already known to evaluate to definite booleans, and
`andb`/`orb`'s value agrees with what short-circuit evaluation would
have produced from the same two values -- short-circuiting only
changes whether Python's runtime *bothers* to evaluate the
already-proven-safe right operand, never what boolean it would
compute if it did. So there is no reachable case where this pipeline
proves an expression evaluates to `v` and real Python, running the
printed `and`/`or` text, computes a *different* `v`. See `PyPrint.v`'s
header for the full argument.

## Narrow source and target subsets

`expr`/`pyexpr` currently cover: integer, boolean, and float constants,
variables, integer and float `+`/`-`/`*` (plus float `/`, and integer
floor-`/`/`%` via `EDiv`/`EMod` — undefined, not merely assumed, on a
zero divisor; see `examples/Kinematics.v`'s `time_to_stop_expr`, where
that precondition turns out to need no separate runtime check at all,
since Python's own `//`/`%` already raise on one), general comparisons
(`=`/`<`/`<=`, over both integers and floats, via `EEq`/`ELt`/`ELe` and
`EFEq`/`EFLt`/`EFLe` respectively) and boolean connectives
(`and`/`or`/`not`), a general `if` (on a genuine boolean condition, not
the earlier "equals zero" hack), pairs/tuples (construction and
projection), a single non-recursive `let`, bounded iteration
(`ERepeat n x body init`, `n` a literal, compile-time `nat` — see
`euler_multi_step_expr` for a worked instance chaining a whole
trajectory this way, no external loop needed), and now real, first-class
functions and recursion: `ELam`/`EApp` (closures and application) and
`ERec` (a named self-referential closure, the only way to write
recursion here — see `examples/Kinematics.v`'s `fall_until_landed_expr`
for a worked instance whose step count genuinely depends on the data,
unlike `ERepeat`'s fixed count). Values are now a real five-way sum
(`VZ`/`VBool`/`VPair`/`VFloat`/`VClosure`), not bare integers —
operations applied to a value of the wrong shape get stuck (`None`), the
same way an unbound variable already did; there is no separate static
type system layered on top.

Adding functions forced one real architectural change, not just another
constructor: `eval`/`peval` now take an explicit `fuel : nat` (see
Lang.v's header). This isn't a style choice — once a closure can be
returned, stored, and reapplied, evaluating its body is no longer a
structural subterm of whatever `expr` `eval` was first called on, so
Coq's guardedness checker rejects the natural recursive definition
outright (confirmed directly: the obvious fuel-free interpreter fails
to compile with "cannot guess decreasing argument of fix", even for a
*non*-recursive closure). This is the same reason general-purpose
languages can't have a total type-checked interpreter written in a
total language at all — not a limitation specific to this project.
Running out of fuel is one more way to get stuck, alongside the
wrong-shape-value and unbound-variable cases that already existed;
`translate_preserves_semantics` holds for the *same* shared fuel on
both sides and needs no new axioms (`Print Assumptions` still reports
only the same `PrimFloat` primitives as before).

Lists are now in too: `ENil`/`ECons`/`EListMatch` (a `VList`, and the
first "recurse over a value's own structure" pattern this subset has —
see `examples/Kinematics.v`'s `total_distance_expr`, a Riemann sum over
a list of velocity samples of whatever length it happens to have).
Generated Python renders a list as nested tuples (`()` for `Nil`,
`(hd, tl)` for `Cons` — the same shape as pairs already use, not
Python's native mutable `list`; see `PyPrint.v`'s comment on
PListMatch`).

Records are now in too. The original form is still capped at exactly
two named fields: `ERecord k1 e1 k2 e2`/`EField name e` (a `VRecord`;
nesting handles more than two fields — `ERecord "a" e1 "rest" (ERecord
"b" e2 "c" e3)` for three — the same way `EPair`/`VPair` are already
capped at two components). That cap was never arbitrary — see the
induction obstacle explained above — but it is no longer the only
option: `ERecordN (fields : list (var * expr))`/`EFieldN name e` (a
`VRecordN`) now covers genuinely-N-ary records directly, once the
strong-induction/nested-`fix` fix above cleared the way. Generated
Python renders either record form as a `dict` literal keyed by the
field names (`{"x": ..., "v": ...}`), looked up by name (`state["x"]`)
rather than by position — see `examples/Kinematics.v`'s
`euler_step_record_expr`, Example 1's step again with named instead of
positional output.

Mutual recursion is now in too. The original form is still capped at
exactly two functions: `ERecMut f1 param1 body1 f2 param2 body2` (a
`VClosureMut`), `ERec`'s cousin for a pair of functions that may each
call *either* of themselves, not just `ERec`'s single self-call. Coq
values can't be cyclic, so "two closures that capture each other" is
only representable by bundling *both* bodies into one value (tagged
with a `which : bool` saying which of the two it currently stands
for) — `EApp` reconstructs *both* siblings' bindings into the
callee's environment on every call, generalizing the single
self-binding `ERec`'s `EApp` case already reconstructs. `ERecMut`
evaluates to `VPair clo1 clo2`, so the usual `EFst`/`ESnd` picks out
and calls either one. See `examples/Kinematics.v`'s `bounce_expr`,
Example 10: an elastic bounce where `"fall"` (running Euler steps)
hands off to `"rise"` (reflecting the velocity) — a genuine cross-call
between two functions defined together, generated as two chained
walrus assignments in Python (the same self-reference trick `PRec`
already uses, extended to two names). That cap is no longer the only
option either: `ERecGroup (fns : list (var * var * expr))` (a
`VClosureGroup`) covers an arbitrary number of mutually-recursive
functions directly, tagging each member by *name* (reusing
`ERecordN`'s own `VRecordN`/`EFieldN` machinery) rather than `which`'s
boolean — the representation limit above was specific to the
fixed-two-closures encoding, not mutual recursion itself. See
`examples/Kinematics.v`'s `bounce3_expr`, Example 15: Example 10's own
bounce with a third member, `"report"`, added to the same group — a
genuine three-way chain (`"fall"` calls `"rise"` calls `"report"`).

The last basic algebraic-data-type piece is in too: `EInl e`/`EInr e`/
`ECase scrutinee x1 case1 x2 case2` (`VInl`/`VInr`), a 2-alternative
*sum* type dual to `EPair`/`ERecord`'s *products* — a value tagged as
one of exactly two cases, eliminated the same two-case way
`EListMatch` already eliminates `Nil`/`Cons`. No arity cap is needed
here the way records/mutual-recursion needed one: a sum of more than
two alternatives already nests (`EInr (EInl e)` is "the third of three
cases"), so this one constructor-pair handles every finite sum, not
just a 2-case special case. `examples/Kinematics.v`'s Example 11 uses
it to turn Example 6's division precondition into a genuine value
(`EInl time` / `EInr v`, "stopped" vs. "never stops") instead of
`eval` simply getting stuck — directly the "extract an assumption
into a value, not just a runtime check" idea the records/division
examples were already gesturing at. Generated Python renders a sum
value as a tagged 2-tuple (`("inl", v)`/`("inr", v)`) and `ECase` as a
tag check with the same walrus-binding trick `EListMatch` already
uses.

A fifth scalar value shape is in too: `EStrConst s`/`EStrConcat e1
e2`/`EStrEq e1 e2` (`VStr`), genuine first-class strings alongside
`VZ`/`VBool`/`VFloat` — not just the identifiers `var` was already
used for everywhere else in this file. `EStrConst`'s payload was first
restricted exactly like an identifier (checked by `is_valid_ident`,
the same predicate `EVar`'s name already is), reusing `Json.v`'s
`quote_string`/`parse_qstring` identifier codec as-is — but that
restriction is lifted now: `expr_idents_valid` no longer checks
`EStrConst`'s payload at all, and `Json.v`'s `quote_text`/`parse_qtext`
is a real escaping codec (any string, including one containing a
literal quote or backslash, round-trips), proved the same way as
every other case, no new axioms. Deliberately not a *full* JSON
string codec: control characters (newline, tab, ...) pass through
unescaped rather than gaining their own escape sequences, since
unlike a quote or backslash they are not metacharacters in this
grammar and escaping them would be unneeded complexity, not
correctness. `PyPrint.v`'s `py_escape_text` mirrors the same two-
character escaping for Python's own double-quoted string syntax.
`examples/Kinematics.v`'s Example 12 first used this for an
identifier-shaped label (`"landed"`/`"falling"`); Example 14 reuses
the same condition for an ordinary human phrase with a space and an
embedded quote mark, which Example 12's restricted form could never
have represented. Generated Python renders a string value as a real,
escaped Python string literal, and `EStrConcat`/`EStrEq` as `+`/`==`
— nothing exotic, since Python's own strings already are what this
models.

Not yet covered, in roughly the order they'd likely be needed:

- Numpy-shaped arrays specifically (fixed-rank, fixed-dtype, with
  broadcasting and view-vs-copy aliasing rules) — a cons-list isn't
  that; it's the general-recursion building block arrays would need
  bounds/shape reasoning on top of, not a substitute for it.
- Modules and typeclasses.
- Coinductives.

## `Z` extracts to native `int`, not arbitrary precision

`Extract.v` uses the stock `ExtrOcamlZInt` realizer, mapping Coq's `Z` to
OCaml's fixed-width native `int` — chosen deliberately to keep the
dependency footprint at zero (no bignum library), per this project's
zero-dependency policy. The honest cost: this does not yet match Python's
arbitrary-precision integers for values outside native-int range. Revisit
if/when a project depending on this actually needs it.

## `PrimFloat.float` is wired in, extracting to native `float`

`Lang.v`/`PyLang.v` now have a fourth value shape, `VFloat`/`PVFloat`,
backed by Coq's primitive, IEEE-754 `PrimFloat.float`, with `EFConst` and
`+`/`-`/`*`/`/` (`EFAdd`/`EFSub`/`EFMul`/`EFDiv`); `Translate.v`'s
preservation proof and `Json.v`'s JSON codec both cover it
unconditionally, the same as every other constructor (see
`examples/Kinematics.v`'s `euler_step_float_expr` for a worked instance
and `docs/examples.md`'s Example 3 for captured output). This was the
"`R` has no computational content" gap the Electromagnetism section used
to describe as an open design decision between `PrimFloat` and a
fixed-point `Z` encoding — resolved in favor of `PrimFloat`, since it
extracts to OCaml's native `float` via the stock `ExtrOCamlFloats`
realizer with no new *data-format* dependency (`Extract.v`'s comment
covers the one real cost: `Json.v`'s float codec goes through
`Prim2SF`/`SF2Prim`, which pull in enough further `PrimFloat`/`Uint63`
primitives that `ocaml/driver/`'s build now links `coq-core.kernel` —
already installed wherever `coqc` is, per that same policy, so
this is "reachable as an OCaml library," not "a new install").

The JSON wire encoding is exact, not decimal: a float is serialized as
its `Prim2SF`/`SF2Prim` decomposition (sign, and either zero/infinity/nan
or an integer `(mantissa, exponent)` pair with value `(-1)^sign *
mantissa * 2^exponent`), round-tripped via `SF2Prim_Prim2SF` (a Coq
standard-library axiom — same trust category as the kernel itself, not
something this project introduces). `PyPrint.v`'s generated-Python
rendering of a literal float reuses the same decomposition, printed as
`mantissa * (2.0 ** exponent)`, for the same reason: exact, with no
decimal shortest-round-trip algorithm to get right (or get subtly wrong)
in an unverified pretty-printer.

What's still not covered: comparisons/conditionals over floats (tracked
above), and the "does `PrimFloat.float` arithmetic actually match
IEEE-754 the way the real CPython/numpy `float` does" question is the
same category of assumed-not-proved trust boundary as "does `peval`
describe real CPython" (see [duality.md](duality.md)) — not a new one
this addition introduces, since `PrimFloat` is itself specified to be
IEEE-754 binary64.

## The real target is physics, not integers

This project's actual motivation is expressing physics in Coq and
extracting proven-correct numpy/PyTorch-backed simulators. Getting there needs, at
minimum:

- A formalization of (a subset of) real-number arithmetic (`R` in Coq) and
  a stated, explicit, axiomatic correspondence to IEEE-754 floats — this
  is its own nontrivial trust boundary, structurally the same kind of gap
  as "does `peval` describe real CPython" (see
  [duality.md](duality.md)), and should be drawn just as explicitly rather
  than silently assumed.
- A target AST and formal semantics for a numpy-shaped subset: array
  values, shapes, broadcasting, and the view-vs-copy aliasing rules numpy
  actually has. This is a substantially bigger formalization effort than
  everything in this repository so far — comparable in scope to the core
  language work, not an incremental add-on — and is deliberately scoped
  as a separate, later phase rather than folded into the first subset.
- Only after those exist does a "PyTorch backend" become a sensible
  question (same array semantics, plus autodiff — a further, separate
  formalization question about what the generated code's gradients mean).

## Coquelicot support -- the `R`-vs-float bridge is landed; the recognizer isn't yet

A real request: extend `RealIR.v`/`RealJson.v`'s recognized fragment to
cover code built on [Coquelicot](http://coquelicot.saclay.inria.fr/)
(derivatives, limits, series, integrals over Coq's classical `R`). This
is *not* a small addition to the existing ingestion recognizer the way
`RCase`/`RRecord3` were — it was blocked on a "formalization of `R` and
its correspondence to IEEE-754 floats" prerequisite, for a structural
reason confirmed directly (not just argued) this session, by actually
installing Coquelicot (`opam install coq-coquelicot`, which needed the
`coq-released` repo added; it also needs `Require Coq.extraction.Extraction.`
stated explicitly before `Extraction Language JSON.` once Coquelicot is
loaded, since loading it otherwise leaves the extraction plugin's
vernacular grammar extension unavailable — a new, empirically-confirmed
wrinkle, not a hypothetical one) and extracting a genuine, Coquelicot-
proven function:

```coq
Definition quad (x : R) : R := x * x + 1.
Lemma quad_is_derive : forall x, is_derive quad x (2 * x).
Proof. intro x. unfold quad. auto_derive; auto. ring. Qed.
```

- Coq's `R` is axiomatic (Dedekind-cut/Cauchy-style, not a computable
  representation); extracting `quad` confirms this directly — the JSON
  output is 350KB, dominated by `ClassicalDedekindReals`'s own internal
  cut representation (`rabst`/`rrepr`/`rquot1`/`rquot2`/...) and an
  axiom-to-realize (`sig_forall_dec`), versus a few bytes for the
  equivalent `Z` function.
- But — also confirmed directly, and good news — `quad`'s own extracted
  *body* is clean: `rplus (rmult x x) (iZR (Zpos XH))`, i.e. a plain
  named-global-call shape, exactly the `RApp2`-style intrinsic pattern
  `RealIR.v` already recognizes for `Z.add`/`Z.ltb`. `R`'s own
  operations extracting to call sites this recognizable — not buried
  inside the cut machinery — was the open empirical question; it's
  answered. The same "ignore a well-known intrinsic's own extracted
  body, recognize only the call" move `RealIR.v` already makes for `Z`
  carries over to `R` unchanged.
- Coquelicot's own calculus lemmas (continuity, differentiability,
  `is_derive`, limits, integrals) are `Prop`-sorted *statements about*
  such functions, not themselves computational — under this project's
  own erasure model (`docs/duality.md`), a proof using them contributes
  nothing to extracted code either way (confirmed above: `quad_is_derive`
  does not appear anywhere in `quad`'s own extracted JSON), which is
  correct and expected, not a gap to close.
- So the actually computational part of a Coquelicot-based `Definition`
  is whatever real-valued *function* it names (built from `R`'s
  operations) — and translating that needs the `R`-vs-float
  correspondence below.

**Done**: `coq/RealBridge.v` is that correspondence, as a first,
explicit step, in the same spirit as the `PrimFloat`-to-`VFloat`
relationship: `R_of_float : PrimFloat.float -> R`, a genuine
`Definition` (not an axiom) interpreting a finite float's own
`Prim2SF` decomposition (`(-1)^sign * mantissa * 2^exponent`, `Json.v`'s
own convention, reused verbatim) as the real number it exactly denotes
— exact arithmetic, nothing to assume for that direction. Negation and
absolute value (sign-bit flip/clear in IEEE-754) correspond to `R`'s own
`Ropp`/`Rabs` *exactly*, proved outright (`R_of_float_opp`/
`R_of_float_abs`, no new axiom — `Print Assumptions` shows only
`PrimFloat`'s own existing primitives and `R`'s inherent classical axioms,
which any use of `Reals` already carries). For `+`/`*`, real rounding is
unavoidably involved; proving the standard relative-error bound from
`SpecFloat`'s own rounding definitions is exactly what Flocq exists to
do, and re-deriving Flocq-scale numerical-analysis machinery here would
be a new, nontrivial dependency this project's policy (see the `Z`/
`PrimFloat` sections above) deliberately avoids repeating — so
`R_of_float_add_rounded`/`R_of_float_mul_rounded` state the textbook
IEEE-754 binary64 round-to-nearest relative-error model (`fl(x+y) =
(x+y)(1+delta)`, `|delta| <= 2^-53`) as two explicit, honestly-scoped
`Axiom`s, in the same trust-boundary category `docs/duality.md` already
uses for "does `PrimFloat.float` arithmetic actually match IEEE-754" and
for `SF2Prim_Prim2SF` itself — assumed and named, not silently elided.

**Done** (a first, narrow extension): `RealIR.v`'s `real_expr` gained
`RFLit`/`RApp2`'s new `"rplus"`/`"rmult"` cases, recognizing exactly
the `quad` shape above and translating into the existing `EFConst`/
`EFAdd`/`EFMul` (`PrimFloat`, already in `Lang.v`); `real_to_expr_
preserves_semantics` is extended for both, fully proved, no new axioms
(`Print Assumptions` shows only the pre-existing `PrimFloat` primitives
— the same set every other `PrimFloat`-backed theorem in this project
already carries). Deliberately **not** the same trust move `RZLit`
makes for `Z`: Coq's `Rplus`/`Rmult` have no computational content at
all (confirmed above), so there's no "Coq's own stdlib function,
called directly" option here — this fragment's `real_eval` models
`"rplus"`/`"rmult"` *directly* as `PrimFloat` arithmetic instead (the
same trust category as every other `PrimFloat`-backed operation
already in this project, not a new kind of assumption), with the
correspondence to the *original*, classical-`R` source semantics
tracked separately, and only approximately, by the `R_of_float`
bridge above — composing the two into one *general, compositional*
"translating a Coquelicot-authored function preserves its
mathematical meaning up to a stated rounding bound" theorem is
deliberately not attempted: doing that for arbitrarily nested
arithmetic needs real error-propagation tracking (how do two already-
approximate sub-results' errors combine under a further `+`/`*`?),
which is exactly the Flocq-scale work the bridge's own section above
already declines to re-derive — not a new boundary. `examples/
CoquelicotDemo.v`'s `quad_ir`/`quad_expr` is the worked instance,
checked end to end: the captured JSON above, hand-encoded, translated,
and run as real Python (`def quad(v0): return ((v0 * v0) + (...2.0**-52
decomposition of 1.0...))`), with a concrete-instance correspondence
check (`quad(3) = 10`, exact — no rounding error to propagate for this
one input) standing in for the general theorem the paragraph above
explains is not yet in scope.

**Done** (rounding out the four basic operations): `"rminus"`/`"rdiv"`
translate into the existing `EFSub`/`EFDiv`, the same way `"rplus"`/
`"rmult"` do — `real_to_expr_preserves_semantics` extended again, no
new axioms.

**Done** (`"ropp"`, including the signed-zero edge case): a real,
dedicated `EFOpp` landed in `Lang.v` (and its mirror, `PFOpp`, in
`PyLang.v`), calling `PrimFloat.opp` directly — deliberately *not*
translating unary negation as `EFSub (EFConst 0) e` the way a
recognizer without its own constructor would have to, since that
would compute `PrimFloat.sub 0 f` where the exact value needed is
`PrimFloat.opp f`, and those two genuinely differ for `f = 0` under
IEEE-754 signed zero (`0.0 - 0.0 = +0.0`, but `opp 0.0 = -0.0`,
confirmed directly). A dedicated constructor sidesteps the edge case
entirely rather than special-casing around it. This touched every
layer the other float operations already touch —
`Lang.v`/`PyLang.v`/`Translate.v`/`Json.v`/`PyPrint.v`/`PyRename.v`
(including `rename_pyexpr_correct`'s own, freshly-completed
correctness theorem, which needed one more case, following the exact
pattern its other unary cases already use) — fully proved throughout,
no new axioms beyond the pre-existing `PrimFloat` ones (`PrimFloat.opp`
joins the set `PrimFloat.add`/`PrimFloat.sub`/etc. were already in).
`RealIR.v`'s `RApp1` now recognizes `"ropp"` too, translating into
`EFOpp`, confirmed directly (`eval` negates `3.0` to `-3.0` and `0.0`
to `-0.0`, exactly matching `PrimFloat.opp`, not the `EFSub`
workaround's wrong answer for the zero case).

**Done** (ingested from the real JSON *text*, not just hand-built):
`RealJson.v` gained one small addition -- a Coquelicot-adjacent `R`
literal extracts as `expr:apply`/`expr:global "iZR"` applied to a
nested `Z` numeral (confirmed directly, in the real captured JSON),
which the file's already-generic `expr:apply`/`expr:global` dispatch
would otherwise turn into an *unrecognized* `RApp1 "iZR" (RZLit 1)`
(`"iZR"` was never a name `RealIR.v` knows, only `RFLit` is). A new
`float_of_Z` turns the parsed `Z` numeral directly into that `RFLit`
instead. `examples/CoquelicotDemo.v`'s `quad_decl_json` is the real
captured JSON bytes for `quad`'s own `decl:term` (not retyped by
hand beyond JSON's own `"` escaping), run through
`real_decl_of_module_json`, checked by `vm_compute` to produce
*exactly* the same `real_decl` the hand-built `quad_ir` above was
checked against -- and from there translated, evaluated, and printed
to the same Python as the hand-built version, closing the loop this
section's very first entry opened. This is also the first time
`RealJson.v`'s own parser is actually exercised in a *committed*
example at all, for any fragment (confirmed by checking: nothing in
`examples/`/`test/` previously called `real_decl_of_module_json`,
despite the four `Z`/`bool`-fragment instances this file's own header
already claims were "confirmed" -- apparently only ever checked in
now-discarded scratch files during an earlier session, not landed).

A real limitation surfaced doing this, now root-caused rather than
just worked around: parsing the *whole* captured module (~350KB,
dominated by `ClassicalDedekindReals`'s own cut representation -- see
above) made `vm_compute` segfault on the dev machine. Confirmed
directly to actually be a shell stack-size limit, not a bug in the
parsing logic or a fundamental `vm_compute` defect: the default
`ulimit -s` here is 12.5MB; raising it to 128MB (`ulimit -s 131072`)
is enough that the *same* `coqc` invocation, on the *same* 350KB
string, no longer segfaults at all (it was still running, correctly,
past the 60-second mark it was given before that check was cut off
for time) -- so the underlying cause is `vm_compute` representing a
string that large as deeply nested `String` constructors, consuming
stack proportional to the string's length, not a `vm_compute` bug or
a flaw in this file's own recognizer. Separately confirmed: once given
enough stack (512MB tried), the full module *does* finish, correctly
(`Some {| rd_argnames := ["x"]; rd_body := ... |}`, the same answer as
the per-declaration JSON below), but takes about 90 seconds of CPU --
consistent with this file's own header's already-documented O(n^2)
string-scanning behavior at this scale, scaled up from the 22KB/45s
figure already on record there. `examples/CoquelicotDemo.v` still uses
the per-declaration JSON object, both because this recognizer was
never going to look at the surrounding 349KB of cut-representation
bulk anyway, and because baking a `ulimit`/90-second dependency into
a routine `coqc` build would be a real cost for every future build,
not a one-off probe -- the right fix for the *general* case is
`Extract.v`'s own realizer-level string-handling speedup (already
proven effective for the extracted OCaml path), not a bigger stack --
**done**, see this section's own later entry below (90s down to 1.28s
under `vm_compute`, `ulimit` still needed but now for an orthogonal,
unrelated reason: elaborating a 350KB string *literal*, not this
project's own parsing code).

**Done** (`"rminus"`/`"rdiv"`/`"ropp"` confirmed against real JSON
text too, not just `"rplus"`/`"rmult"`): a second real probe --
`combo (x y : R) := (x - y) / (- y)`, actually run through `coqc` with
`coq-coquelicot` installed, not assumed by analogy -- confirms its
extracted JSON is exactly `rdiv (rminus x y) (ropp y)`, the
`RApp2`/`RApp1` shapes `RealIR.v`/`RealJson.v` already recognize, no
further parser changes needed. `examples/CoquelicotDemo.v`'s
`combo_decl_json` is that real captured JSON (one declaration, for
the same `vm_compute`-stack reason as `quad`'s), parsed, translated,
evaluated (`(10 - 4) / (-4) = -1.5` exactly), and printed to real,
checked Python (`def combo(v0, v1): return ((v0 - v1) / (-v1))`).

**Done** (`"rabs"`, including the same signed-zero edge case `"ropp"`
had): a fresh probe, `absdiff (x y : R) := Rabs (x - y)`, actually run
through `coqc` with `coq-coquelicot` installed, confirms `Rabs`
extracts as a plain unary `expr:apply`/`expr:global "rabs"` call --
despite `Rabs`'s own Gallina definition being a decidability case
split (`Rcase_abs`/`total_order_T`), not anything resembling a single
primitive -- so the extraction-shape bet already made for `"ropp"`
holds here too, confirmed rather than assumed by analogy. Translating
`"rabs"` as an `EIf`-based workaround (`EIf (EFLt e (EFConst 0))
(EFOpp e) e`, built from already-existing constructors) would be
*wrong* at `e = -0.0`: `-0.0 < 0.0` is `false` under IEEE-754, so the
`else` branch returns `-0.0` unchanged, while `PrimFloat.abs (-0.0) =
0.0` -- confirmed directly, including in real Python
(`math.copysign(1, abs(-0.0)) == 1.0`). So a real, dedicated `EFAbs`
landed in `Lang.v` (and its mirror, `PFAbs`, in `PyLang.v`), calling
`PrimFloat.abs` directly, the same move `EFOpp` already made for
`"ropp"` -- threaded through every layer (`Translate.v`, `Json.v`'s
`"fabs"` tag plus parser/round-trip proof, `PyPrint.v`'s `abs(...)`
rendering, `PyRename.v`'s `rename_pyexpr_correct` case, `RealIR.v`'s
`RApp1` dispatch and its own preservation proof). `Print Assumptions`
across every touched theorem shows only `PrimFloat.abs` joining the
pre-existing `PrimFloat` axiom set -- no new kind of trust boundary.
`examples/CoquelicotDemo.v`'s `absdiff_decl_json` is the real captured
JSON (`rabs (rminus x y)`), parsed, translated, evaluated (`|4 - 10| =
6` exactly), and printed to real, checked Python (`def absdiff(v0,
v1): return abs((v0 - v1))`, confirmed to run correctly under actual
Python too).

**Done** (`"sqrt"`, Coq's own `Reals.R_sqrt.sqrt`): a fresh probe,
`hyp_len (x y : R) := sqrt (x * x + y * y)`, confirms `sqrt` extracts
as a plain unary `expr:apply`/`expr:global "sqrt"` call, the same
shape `"ropp"`/`"rabs"` already have, even though its own Gallina
definition goes through `Rsqrt_exists` and a classical completeness
argument. Unlike `"ropp"`/`"rabs"`, there was not even an
*almost*-right workaround to reject: nothing already in `expr` --
built only from `+`/`-`/`*`/`/` -- can compute a square root at all,
so a dedicated `EFSqrt` (calling `PrimFloat.sqrt` directly) is the
only way to support this operation, not an exactness refinement.
Threaded through every layer the same way `EFOpp`/`EFAbs` were
(`Lang.v`/`PyLang.v`, `Translate.v`, `Json.v`'s `"fsqrt"` tag plus
parser/round-trip proof, `PyRename.v`'s `rename_pyexpr_correct` case,
`RealIR.v`'s `RApp1` dispatch and its own preservation proof), with
one new printing wrinkle specific to this operation: Python's
`math.sqrt` needs `math` imported, and `py_function` emits a bare
`def` with no header to put an import in (`PyPrint.v`'s printer has
no notion of a statement, only expressions), so `PyPrint.v` renders
`EFSqrt` as the self-contained expression `__import__("math").sqrt(...)`
instead -- confirmed directly to compute the exact same bits as
`math.sqrt`, sign of zero included (the importless alternative,
`x ** 0.5`, was confirmed *wrong* at `x = -0.0`: it gives `+0.0`, not
`-0.0`, in real Python, while `PrimFloat.sqrt (-0.0) = -0.0` matches
IEEE-754's sign-preserving sqrt-of-zero rule). `Print Assumptions`
across every touched theorem shows only `PrimFloat.sqrt` joining the
pre-existing `PrimFloat` axiom set. `examples/CoquelicotDemo.v`'s
`hyp_len_decl_json` is the real captured JSON (`sqrt (rplus (rmult x
x) (rmult y y))`), parsed, translated, evaluated (`hyp_len 3 4 = 5`
exactly -- a real Pythagorean triple, no rounding), and printed to
real, checked Python (`def hyp_len(v0, v1): return
__import__("math").sqrt(((v0 * v0) + (v1 * v1)))`, confirmed to run
correctly under actual Python too).

**Done** (`"rinv"`, `"rmax"`/`"rmin"`): three more probes -- `inv_sum
(x y : R) := / (x + y)`, `bigger_plus_one (x y : R) := Rmax x y + 1`,
`smaller_plus_one (x y : R) := Rmin x y + 1` -- confirm `/ e` extracts
as a plain unary `rinv` call, and `Rmax`/`Rmin` as plain binary
`rmax`/`rmin` calls (not eta-reduced to a bare `expr:global`, which a
point-free `Definition bigger (x y : R) : R := Rmax x y.` is confirmed
to trigger -- wrapping the call in `+ 1` avoids it). Each needed a
different kind of addition: `"rinv"` needed *no* new `Lang.v`
constructor at all -- `PrimFloat.div` is already correctly-rounded, so
`1.0 / x` computes the correctly-rounded reciprocal exactly, so
`"rinv"` just translates to the already-proven `EFDiv (EFConst 1) e`.
`"rmax"`/`"rmin"` needed a real `EFMax`/`EFMin`, but not calling one
more `PrimFloat` primitive -- `PrimFloat` has no native max/min at
all, so they're defined directly in Gallina via `PrimFloat.ltb`
(already trusted): `if f1 < f2 then f2 else f1` for max, `if f2 < f1
then f2 else f1` for min. Which operand a signed-zero tie returns is a
genuine, explicit choice made here (classical `R` has no signed zero
at all, so there's no "faithful to Coquelicot" answer to match in the
first place -- the same kind of boundary `RealBridge.v`'s own
rounding axioms already draw) -- confirmed directly to match real
Python's own `max`/`min` builtins' tie-breaking exactly (`max(0.0,
-0.0) = 0.0`, `max(-0.0, 0.0) = -0.0`, both returning their *first*
argument on a tie), so `PyPrint.v` renders them as plain `max(...)`/
`min(...)` calls. `Print Assumptions` shows no new axioms (`rinv`
reuses `div`; `rmax`/`rmin` reuse `ltb`, both already in the set).
`examples/CoquelicotDemo.v`'s `inv_sum`/`bigger_plus_one`/
`smaller_plus_one` are the worked instances: checked against concrete
values (`1/(3+1) = 0.25`, `max(3,5)+1 = 6`, `min(3,5)+1 = 4`),
parsed from the real captured JSON text, and printed to real, checked
Python, confirmed to run correctly under actual Python too.

**Not viable the same way** (confirmed, not assumed): `exp`/`ln`/
`pow` were considered next, but `PrimFloat` has *no* native
transcendental-function primitive at all (confirmed directly:
`Print PrimFloat` lists only `abs`/`sqrt`/`opp`/`eqb`/`ltb`/`leb`/
`compare`/`mul`/`add`/`sub`/`div` -- no `exp`/`ln`/`pow`), unlike
`sqrt` (a primitive) or `rmax`/`rmin` (definable from an existing
primitive, `ltb`). Supporting them would need a *new category* of
trust boundary -- an `Axiom` asserting some IEEE-754-correct
`exp`/`ln`/`pow` exists and that Python's `math.exp`/`math.log`/`**`
match it, the same shape `RealBridge.v`'s own two rounding axioms
already are, but for a reference semantics this project cannot
compute in Gallina at all (unlike `rmax`/`rmin`, which compute a real
answer via `ltb`) -- not a bounded addition on the same footing as
the others above, and not attempted here.

**Done** (`R` literals beyond small-integer `iZR`): checked directly,
not assumed, which literal shapes actually needed new work. A
negative (`-2`) and a large (`1000000`) integer literal both already
parsed correctly through the *existing* `iZR`/`float_of_Z`/
`positive_of_json` machinery with zero changes -- confirmed directly
(`RFLit (-0x1p+1)` and `RFLit 0x1.e848p+19` respectively), since
`positive_of_json`'s nested `XI`/`XO`/`XH` reconstruction was never
actually limited to "small" numbers, and `Zneg` was already a
recognized case alongside `Zpos`/`Z0` -- the roadmap's own earlier
"small-integer" phrasing undersold what already worked. Likewise
`1/2` (`Rdiv (IZR 1) (IZR 2)`) already parses correctly as `RApp2
"rdiv" (RFLit 1) (RFLit 2)` with no changes, since `rdiv`/`iZR` were
each already recognized independently. The one genuine gap: a
*decimal* literal (`3.14`) does **not** extract as `iZR` at all --
confirmed directly (a fresh probe, `decimal_lit (x : R) := x + 3.14`)
-- it extracts as `q2R (Qmake num den)`, `QArith`'s own rational-to-
real coercion applied to a `Q` built the same `Zpos`/`Zneg`/`Z0`/
`XI`/`XO`/`XH` way an ordinary integer literal already is. `num/den`
is in general not exactly representable in binary64 (`3.14 =
314/100`, and `100` is not a power of two) -- but that is the same
single rounding step any decimal-to-float literal already needs
(confirmed directly: Python's own literal `3.14` is already the
nearest binary64 double, not the exact rational), so `RealJson.v`'s
new `rational_of_json` computes `PrimFloat.div (float_of_Z num)
(float_of_Z (Zpos den))` once at parse time -- the correctly-rounded
quotient through the one already-trusted primitive that performs it,
not a new approximation. `Print Assumptions` shows no new axioms.
`examples/CoquelicotDemo.v`'s `decimal_lit_decl_json` is the real
captured JSON, parsed to `RFLit 0x1.91eb851eb851fp+1`, confirmed
bit-for-bit identical to Python's own `3.14` literal
(`float.fromhex("0x1.91eb851eb851fp+1") == 3.14`), and printed to
real, checked Python, confirmed to run correctly under actual Python
too.

**Done** (extending the string-handling speedup to the `vm_compute` path
too, not just the extracted-OCaml one `Extract.v`'s own `Extract
Constant` pragmas already covered): root-caused directly, not
guessed. `Json.v`'s `parse_qtext` (the entry point every quoted string
in the input goes through) used to call `String.length` on the
*entire remaining input* every time a quoted string started, purely
to hand `parse_text_chars` a fuel bound it never structurally needed --
harmless for the OCaml path (`Extract.v`'s realizer ignores fuel and
scans directly) but a genuine O(n^2) cost in pure Gallina/`vm_compute`,
since most of a real `coqc`-extracted module's bytes *are* quoted
strings (every `"what"`/`"name"` key and value). `parse_text_chars` is
rewritten to recurse structurally on the string itself with no `fuel`
parameter at all -- its backslash-escape case recurses two characters
deep via nested destructuring (`rest2` obtained by matching `rest`,
itself obtained by matching the original string), the same
iterated-subterm shape Coq's guard checker already accepts for
`Nat.div2`-style `S (S n')` recursion, so no well-founded-recursion
machinery was needed. `parse_qtext` is `Opaque` past its own proof
block and every downstream file (`PyPrint.v`, `RealJson.v`) only ever
rewrites with `parse_qtext_print`'s *statement*, never its
implementation, so the fix (and its reproof, actually slightly
*shorter* than before since the fuel side-conditions disappear) stayed
entirely local to `Json.v` -- confirmed by rebuilding the whole
project (`coq`, `examples`, `physics`, `test`, `wave_sim`) with no
other file touched besides `Extract.v`'s matching realizer-arity
update. Measured, not estimated: a real ~350KB module (the same
Coquelicot-derived capture this section's `quad`/`combo`/`absdiff`
probes above are each one declaration of) was re-extracted fresh via
`coqc`/`coq-coquelicot`, and a standalone microbenchmark walking the
*identical* string and calling old-vs-new `parse_qtext` on every one
of its 12,409 quoted strings (same count, same result, both versions)
went from 65.6s to 0.4s under `vm_compute` -- a ~165x speedup, and
`real_decl_of_module_json` on the *actual* full module (not a
microbenchmark) now completes in 1.28s under `Time Eval vm_compute`,
down from the ~90s this section documented above. A raised `ulimit -s`
is still needed to even reach that point, though -- confirmed this is
an *orthogonal*, unrelated cost: `coqc`'s own front-end elaborating a
350KB string *literal* into the kernel's nested `String` term (before
`vm_compute` ever runs) is already O(stack depth proportional to
string length) by construction, independent of which parser function
is later applied to it. That's a cost of writing a 350KB string as a
literal in a `.v` file at all, not of this project's own parsing code
-- out of scope for this fix, and not expected to matter for the
remote-deployment path (the deployment entry below), where the agent's
own `.v` files are the proof source, not a `.v` file containing a
pre-serialized giant JSON string constant.

Still not done: anything
nested deeper where the error-propagation question above would
actually start to matter; and
the general compositional correspondence theorem itself, if ever
prioritized -- which the paragraph above already scopes as Flocq-scale
work, not a bounded next step.
`coq-coquelicot`/`coq-mathcomp-ssreflect` are installed in this dev
environment (via `coq-released`) so further real captures are possible,
but neither is a build dependency of `coq2py` itself — they only
produce example *source* `.v` files to extract from, the same
"devtime-only" role `coqc` itself already plays for every other
`RealJson.v` capture.

**Done** (`exp`/`ln`/a binary real power — a new, honestly-scoped axiom
category, not a bounded addition to the existing `rplus`/`rmult`/...
style): `PrimFloat` has no native transcendental primitive at all
(confirmed directly: `Print PrimFloat` lists `abs`/`sqrt`/`opp`/`eqb`/
`ltb`/`leb`/`compare`/`mul`/`add`/`sub`/`div` and the bit-level
`of_uint63`/`normfr_mantissa`/`frshiftexp`/`ldshiftexp`/`next_up`/
`next_down` — nothing resembling `exp`/`log`/`pow`), and unlike
`rmax`/`rmin` there is no finite composition of what's already in
`expr` that computes one either. `Lang.v` gains three new, genuinely
project-introduced `Axiom`s — `prim_exp`/`prim_ln : float -> float`,
`prim_pow : float -> float -> float` — kept to the barest honest claim
(a function of the right type exists; no equation or property about
what it computes is assumed, not even "agrees with classical
`Rpower`/`exp`/`ln` on any input"). That bare-existence scope is what
makes `EFExp`/`EFLn`/`EFPow`'s `translate_preserves_semantics` cases
trivial — `eval`/`peval` call the same opaque axiom on the same
argument, the same reason `EFSqrt`'s own case already was, not because
anything is known about the result. The one cost this honestly defers
elsewhere: with no Gallina body, `prim_exp`/`prim_ln`/`prim_pow` leave
`vm_compute`/`simpl` permanently stuck on them, so the "matches this
exact float" check every arithmetic-only example in this project uses
isn't available for anything built from these — what's checked instead
(`examples/CoquelicotDemo.v`) is a fully symbolic `reflexivity` showing
`real_eval`/`eval` reduce *exactly* down to the opaque call and no
further (the same technique `examples/physics/Discretize.v`'s
`one_pass_symbolic_7point` already uses), the full translation/
round-trip proof chain, `Print Assumptions` confirming exactly these
three new axioms appear (alongside `PrimFloat`'s own pre-existing
kernel primitives, nothing from `Json.v`'s unrelated float-codec
axioms), and the *generated Python* actually running and producing the
numerically expected answer for a concrete, hand-checked input — real
`math.exp`/`math.log`/`math.pow` are computable, even though the
axiomatized Coq side deliberately isn't.

No new `RealIR.v` constructor was needed: confirmed directly (three
fresh probes, actually run through `coqc` with `coq-coquelicot`
installed, each wrapping the transcendental inside a non-trivial
expression to dodge an eta-reduction edge case confirmed separately —
a *bare* wrapper like `myexp (x : R) := exp x` extracts as `argnames
[]` with body just the bare global `exp`, since Coq's extraction
eta-contracts the trivial identity application), `exp`/`ln` extract as
plain unary `expr:apply`/`expr:global` calls (the same shape `RApp1`
already recognizes for `ropp`/`rabs`/`sqrt`) and `Rpower` extracts as a
plain binary call named `rpower` (the same shape `RApp2` already
recognizes for `rmax`/`rmin`) — so this closed with three new names in
the existing, generic `RApp1`/`RApp2` dispatch, not a new recognizer
shape. `PyPrint.v` renders `EFPow` as `math.pow(...)`, deliberately not
Python's own `**` operator: confirmed directly that `**` silently
returns a *complex* number for a negative base and non-integer exponent
(`(-1.0) ** 0.5` in real Python), while `math.pow` raises `ValueError`
instead — a loud failure being the honest choice for a domain
`EFPow`'s own `float`-only semantics never anticipates leaving.
`Extract.v` realizes the three new axioms via `coq-core.kernel`'s own
`Float64.of_float`/`Float64.to_float` (the same conversion
`ExtrOCamlFloats` itself already realizes `PrimFloat.float` against)
bridging to OCaml's `Stdlib.exp`/`Stdlib.log`/`( ** )` — the one place
in this whole codebase where a numeric result is produced with nothing
in Coq to check it against, an honest, unavoidable shape for this
particular trust boundary, not a shortcut.

## Electromagnetism example: symmetry, Maxwell's equations, the wave equation

`examples/physics/` is a larger worked example built on reusable modules:

- `Minkowski.v` — the Minkowski metric and the Lorentz group as linear
  algebra, with a concrete boost matrix verified to preserve the metric.
- `Calculus.v` — a symbolic multivariable calculus layer (fields closed
  under differentiation with respect to each spacetime coordinate,
  commuting mixed partials proved rather than assumed) and the vector
  calculus identities (div/curl/grad/Laplacian, the double-curl identity)
  built on it.
- `Maxwell.v` — Maxwell's equations in vacuum as a hypothesis set, and
  the electromagnetic wave equation for E and B derived from them.

- `Discretize.v` — the discretized numerical scheme for the wave
  equation, a genuine (not assumed) consistency proof for it, the
  extractable `expr` term for its per-point update rule, and (via
  `make wave_sim` and `runtime/wave1d.py`) an actual running Python/numpy
  simulator built from the extracted code, with a matplotlib plot. See
  `docs/examples.md`'s wave-simulator walkthrough for a full worked
  account with captured output, and below for exactly what is and isn't
  covered.

`Calculus.v` and `Maxwell.v` use `R`, Coq's classical,
axiomatically-constructed real numbers, which — unlike `Z` — have no
computational content and cannot be extracted to a concrete numeric type
at all (`R`'s equality isn't decidable; this is inherent to how it's
built, not a missing extraction pragma); the discretized grid simulator
needs its own, separately computable numeric representation, which is
`Coq.Floats.PrimFloat` (`VFloat`/`EFConst`/`EFAdd`/`EFSub`/`EFMul`/`EFDiv`
— see the `PrimFloat.float` section above), not a fixed-point scheme over
`Z`.

`Discretize.v`'s `leapfrog_exact_for_cubic_profile` is a genuine
numerical-analysis theorem, not the "assumed, standard" hand-wave this
entry used to settle for: given that the continuous wave equation holds
at a point and the true solution agrees with its own third-order Taylor
expansion there (both in space and in time — exactly what "the solution
is smooth" buys locally), the discrete leapfrog update recovers the
*exact* next-time-step value, with literally zero error — not just
asymptotically small. It's proved by `field` over `R`, the same style as
`Calculus.v`'s `pderiv_comm`, not a limit/remainder argument (which would
need Taylor's-theorem machinery this project's dependency policy avoids
pulling in). The honest scope of what this does *not* claim: it says
nothing about points where the true solution's local Taylor expansion has
a nonzero 4th-order term (that's where real `O(dx^2+dt^2)` truncation
error actually comes from) — this theorem proves the error's *leading
term* is what remains after cubic-order matching, not that the leading
term is small.

`runtime/wave1d.py` remains a hand-written, explicitly unproven external
runtime — in the same trust category as `ocaml/driver/main.ml`'s CLI glue
or `PyPrint.v`'s pretty-printer — that allocates the numpy grid, applies
Dirichlet boundary conditions, and drives the time-stepping loop, calling
the *literal* extracted `leapfrog_update` function (imported, not
re-transcribed) once per step, over whole-array numpy slices (its body is
plain `+`/`-`/`*`/`**`, so passing numpy arrays instead of scalars just
works via Python's operator overloading — no separate "vectorized"
rewrite was needed). This remains a real, if narrower, way to reach
"extracted Python actually running a simulator" at numpy speed, and is
*not* being replaced by what follows below.

**Done** (the whole-grid loop, as a second, proven, list-based
simulator): `examples/physics/Discretize.v`'s own final section closes
the "arrays/loops aren't in `expr`/`pyexpr` yet" gap this entry used to
end on — not via a new array type, but by noticing `Lang.v` already had
everything needed: `VList`/`ENil`/`ECons`/`EListMatch` (a real,
structural list, not an encoding), `ERec`/`ELam`/`EApp` (self-recursive
closures, curried for the two-list case the way `RealIR.v`'s own
`RSelfN` comment already established multi-argument recursion works),
`EPair`/`EFst`/`ESnd`, `ELet`, and `ERepeat` (bounded iteration) — so
`compute_interior_expr`/`one_pass_expr`/`wave_sim_expr` are a *pure
composition* of already-proven pieces, needing zero new `Lang.v`/
`PyLang.v`/`Translate.v`/`Json.v`/`PyPrint.v`/`PyRename.v` constructors,
the same "nothing new to re-prove below this line" shape `RealIR.v`'s
`real_fix_group_decl_to_expr` (landing on `ERecGroup`) already has.
`compute_interior_expr` walks the current and previous time steps' grids
in lockstep, rebinding each 3-point stencil (plus the matching previous
value) to the exact names `leapfrog_update_expr` already expects via
`ELet` — reusing that already-proven update formula verbatim, not
re-deriving it — and stops (fixing the boundary to `0`) once fewer than
3 elements remain; `one_pass_expr` is one whole-grid step; `wave_sim_expr
nt` chains `nt` such steps via `ERepeat`, threading `(prev, curr)` as its
own loop state — the exact `u_prev, u_curr = u_curr, u_next` swap
`runtime/wave1d.py` already does, now *inside* the proven fragment too.

What's actually proved about it, stated precisely (the same "concrete
run, not a universally-quantified theorem" standard every other
`ERec`-based recursive example in this project already uses, for the
same reason — `RealIR.v`'s header on `real_fix_decl`: a self-recursive
function's own recursion depth is its argument's size, not a static
property of the term): `one_pass_symbolic_7point` is *fully symbolic* in
every grid value (not one hand-picked numeric instance) for a fixed
7-point grid, confirmed by `reflexivity` alone to reduce to the exact
closed-form update formula at every interior point, for *any* values —
confirming the whole stencil-over-two-lists machinery, not just the
already-proven per-point formula in isolation. `wave_sim_3steps_7point`
is a genuine multi-step run of the whole simulator (not just one pass) —
a unit pulse on a 7-point grid, 3 time steps, Courant number `r = 1` —
cross-checked against an independent, from-scratch Python computation of
the same scheme (not derived from this expression) before trusting it.
`Print Assumptions` on both shows no new axioms beyond the pre-existing
`PrimFloat` primitives. The generated Python (a list-of-nested-tuples
simulator, the same representation every other list in this project
already renders as) was run for real too, confirmed to produce the exact
pair `wave_sim_3steps_7point` computes in Coq.

Honestly scoped, what this is *not*: not a replacement for
`runtime/wave1d.py`'s numpy-array-based fast path (a second, slower,
proven way to run the simulator, not a substitute for the first), and
not an arbitrary-grid-length inductive theorem (the fixed-size,
symbolic-values standard above, consistently with every other recursive
`expr` example already in this project) — formalizing numpy's own array
semantics specifically (mutable, fixed-size, vectorized) remains the
substantially larger undertaking this entry originally deferred, if ever
prioritized; what's closed here is "arrays/loops as *some* proven `expr`
construct", not "numpy's own semantics as a proven `expr` construct".

## Deployment target: the remote host

Per docs/deployment.md, the remote deployment host is meant to run `coqc` (already
installed there) against proofs a theory-evaluating agent writes at
runtime, feeding the resulting JSON IR to an already-built
`coq2py` binary copied over from the dev machine — not to rebuild
`coq2py` itself.

**Done**: the packaging/invocation protocol itself — what exactly ships
to that host, how the agent invokes it, how results come back — is now
built and documented in full in `docs/deployment.md`; this entry just
summarizes what that closed and what it deliberately didn't try to.

A real, previously-unnoticed functional gap surfaced doing this, not
just a documentation gap: `coq/Extract.v`'s own `Extraction "coq2py_core.ml"
...` root list only ever named `real_decl_of_module_json`/
`real_fix_decl_of_module_json` among the four `real_*_of_module_json`
entry points `RealIR.v`/`RealJson.v` actually prove — Coq's `Extraction`
only pulls in the transitive dependencies of what's named as a root, so
`real_fix_decl_multi_of_module_json` (a real *multi*-argument
self-recursive `Fixpoint`, `RSelfN`/`RCallN`'s own entry point) and
`real_fix_group_decl_of_module_json` (a real N-way mutually-recursive
group) were proven in Coq but **never reached the compiled binary at
all**, confirmed directly by grepping the generated `.mli` before this
fix (absent) and after (present). A theory-evaluating agent writing
either shape of proof would have hit a wall at the OCaml layer even
though the underlying Coq recognizer already handled it — this is now
fixed by adding both (plus their `_to_expr` counterparts) to the
`Extraction` root list.

The CLI itself (`ocaml/driver/main.ml`) previously only read this
project's own hand-rolled `Json.v` wire format for a bare `expr` —
never Coq's actual `Extraction Language JSON` module output, which is
the only thing a real agent's `coqc` run would ever produce. A new
`coq2py --real <function-name>` mode reads a whole real module on
stdin and tries, in declaration order, all four recognized shapes
(plain/possibly-multi-arg non-recursive, single-argument
self-recursive, multi-argument self-recursive, N-way mutually-recursive
group), applying the right number of parameters via `EApp` (and, for a
group, projecting the named member via `EFieldN` first) before handing
the result to `translate`/`py_function` — the same calling convention
every hand-built multi-argument example in this repository already
uses at its own call site, not a new one invented for this. Confirmed
end to end, not just compiled: all four shapes were run through the
actual staged binary against **genuinely `coqc`-extracted** JSON (not
this project's own fixtures) — a fresh ~350KB real Coquelicot capture
for the plain-declaration case (`quad`), a fresh throwaway single-arg
self-recursive probe (`any_true`), and the project's own committed
`all_match`/`sum_list` (multi-arg self-recursive) and `cycle_a`/
`cycle_b`/`cycle_c` (N-way group, entered from all three members)
module captures — every one byte-for-byte identical to that example's
own already-proven, hand-checked generated Python.

Also confirmed, not assumed: the built binary's only runtime
dependencies (`ldd`) are the OS's own `libc`/`libm`/`libthr` — nothing
from `coq-core` or OCaml's own runtime, meaning the `coq-core.kernel`
link dependency `Extract.v`'s header already documents is exactly the
link-time-only cost it claims to be. A new `gmake package` target
builds (at dune's `release` profile, stripped) and stages the single
deployable binary into `dist/`; copying just that file to an empty
directory with no build tooling present and running it there
(simulating the actual remote-host copy) worked identically to running
it from the build tree.

Still not done, deliberately out of scope for this entry: anything
about *which* Coq programs are recognized at all (modules/typeclasses/
coinductives, numpy-shaped arrays — this section's sibling entry
below), and the open question of how the agent's own harness decides
*which* declaration name(s) in its proof to extract (left to that
harness, same as any other CLI tool's caller deciding its own
arguments) — not something `coq2py` itself needs an opinion on.

## Consumer-facing extraction: batch driver, provenance, regeneration check

An external theory project asked for the pieces it needs to use this
tool as a build step rather than by hand (`~/20261204/COQ2PY_GAPS.md`,
its items C1/C2/C4). The ergonomics half, C4, is landed.

`coq2py --batch --module <m.json> --out <dir> [--commit H] [--date D]
[--check] <target>...` extracts many declarations from one module.
`docs/batch-extraction.md` is the consumer-facing guide.

Two things made this worth doing properly rather than scripting around
the single-target CLI:

- **Parsing dominates, and it is super-linear.** Measured on this
  machine: a 10KB module takes 0.13s, a 69KB module 7.3s. Any module
  that mentions classical `R` pulls in `ClassicalDedekindReals` and runs
  to megabytes (two one-line `R` functions extract to 1.1MB), so the
  parse is the whole cost. The driver also used to re-parse the module
  *once per declaration shape it tried*, up to five times per target.
  `prepare_module`/`prepare_linked` (RealJson.v) hoist the per-module
  work -- parse, type table, constant table, and the linker's raw member
  list -- out of the per-target path, and the five `*_of_prepared`
  entry points take the result. The old `*_of_module_json` names are
  kept as exact wrappers, so every existing example and proof is
  untouched. Measured effect on a single target: 7.3s to 1.6s, and 5.1s
  to 0.9s. Output verified byte-identical on six probe declarations.
  The linked form is built lazily in the driver, since the four simpler
  shapes are tried first and usually win.
- **Reproducibility has to be designed in, not asserted.** The
  acceptance criteria wanted both an extraction date in each header and
  byte-identical regeneration, which conflict if the date is read from
  the clock. Resolved by making output a pure function of (module bytes,
  target, `--commit`, `--date`): nothing is read from the environment,
  so regenerating with the same inputs is byte-identical by
  construction, and `--check` diffs against what is on disk and exits
  nonzero on any difference or missing file. Each header also records an
  MD5 of the module bytes, which identifies the input exactly without
  needing the module kept alongside.

## Consumer-facing extraction: rationals and the transcendental family

The other two items the external gaps document asked for (its C1 and
C2), landed on top of the batch driver above.

**Rationals (C1).** `QArith`'s operations extract as recursive binary-
`positive` arithmetic -- correct, but absurd to run in Python -- so
they are treated as intrinsics, the same move this project already
makes for `Z.add`: the extracted bodies are ignored and the *names*
are recognized. Confirmed by probe, `coqc` emits them unqualified as
`qplus`, `qminus`, `qmult`, `qdiv`, `qopp`, `qinv`, `qle_bool`, with
type `q`, and a literal as `Qmake` applied to a `Z` and a `positive`.

A rational is an ordinary `VPair (VZ n) (VZ d)`. That is the whole
reason this was cheap: no new `value` constructor, so none of the
~90-site positional-pattern ripple a new value shape costs. Two new
`expr` constructors carry the operation name (`EQOp` binary, `EQUn`
unary) rather than one per operation. Results are **not** reduced,
exactly as `Qplus`/`Qmult` do not reduce, so a check against the real
Gallina function matches on the nose rather than up to `Qeq`; and
division by zero yields zero, because `Qinv 0` is `0` in QArith rather
than undefined. Both conventions are matched deliberately, and both
are verified against Python `Fraction` on the real extracted module:
`chart`, `near` and `recip` from a genuine `QArith` probe agree
exactly on positive, negative and zero-denominator inputs.

`coq/QBridge.v` closes the part of C1 that is easy to miss: it asked
for "the same per-intrinsic semantics proofs the Z set has", and the
integer intrinsics are anchored by *calling* Coq's own `Z.add`/`Z.mul`,
which the rationals cannot do (their operations are recursive
binary-`positive` arithmetic, which is the whole reason they are
intrinsics). So the restatement needs checking rather than asserting:
one theorem per operation, each saying the model computes exactly what
`QArith`'s own `Qplus`/`Qmult`/`Qminus`/`Qdiv`/`Qopp`/`Qinv`/`Qle_bool`/
`Qeq_bool` computes, numerator and denominator on the nose rather than
up to `Qeq`. Two wrinkles worth recording: `Qminus` is `Qplus a (Qopp
b)`, so its numerators agree by `ring` rather than by computation; and
`Qeq_bool` is defined with `Zeq_bool` (via `Z.compare`) while
`Qle_bool` uses `Z.leb`, so the equality case needs a small bridge
lemma where the comparison case needs none. `Print Assumptions` on
every theorem there lists only `PrimFloat.float : Set`, the float type
`value` mentions, and no axiom about float behaviour.

**The transcendental family (C2).** The gaps document said
`exp`/`ln`/`sqrt` had no primitive; that was already wrong (`sqrt` is
a `PrimFloat` primitive and `exp`/`ln`/`pow` landed earlier under a
declared axiom category). What was genuinely missing is trigonometry.
`EFPrim1` now carries `sin`, `cos`, `tan`, `asin`, `acos`, `atan`,
`sinh`, `cosh`, `tanh` as *one* constructor naming its function,
because the family is open-ended and every member has the identical
shape. The names are spelled exactly as Coq's extraction emits them
and as Python's `math` module spells them, so neither side needs a
translation table, and `expr_idents_valid` rejects anything outside
the list before it can reach the printer. Nine new axioms, in the same
honestly-scoped category as `exp`/`ln`/`pow`: `Print Assumptions`
lists them and nothing else new.

**A latent gap found while doing it, and fixed.** `real_to_expr_ctx`
-- the translator used for every *recursive*, fixgroup-member or
module-linked declaration -- had only `negb`/`fst`/`snd` and the
integer/boolean operations. Every float operation was missing from it.
So an `R`-valued formula that called another `R`-valued formula failed
to translate, which is exactly the composition case a physics project
hits first. Confirmed by probe before fixing (`quadform a b := sq a +
sq b` over `R` was rejected), and confirmed working after (it extracts
and computes correctly under `python3`). The two translators now carry
the same intrinsic chains.

**What remains, honestly.** Parsing a megabyte-scale `R` module is
still slow: the batch driver amortizes it across targets, but a 1.1MB
module takes tens of minutes for the first parse. The cause is
measured, not guessed -- every parser realizer returns a *copied*
remainder, so cost is quadratic in token count. The fix is to realize
the generic `jvalue` parser as a single index-walking pass, which is
the same category of move `take_while`/`expect`/`parse_qtext` already
got, one level up. Recorded here rather than attempted so far.

## Downstream build feedback, and what it caught

A theory project ran the pilot against this repo and logged two things
back. Both were real, and one of them could not have been found here.

**HEAD did not build against Coq 8.20.1.** `driver/main.ml` links
against `Coq2py_core.rfgd_fns` and `rmd_fns`, which were missing from
the generated interface. Extraction unboxes a one-constructor,
one-field record, and whether it still emits the projection alongside
is version-dependent: 8.18.0 (this dev machine) does, 8.20.1 does not,
so the breakage was invisible locally. The multi-field records extract
as OCaml records, and the driver read those as fields, which was a
second way of depending on whichever representation extraction chose.
Fixed by naming all five accessors as extraction roots and having the
driver call them as plain functions. Not verified against 8.20.1
directly, which is not installed here.

**Destructuring `let` bound only one name.** Five of their twenty-one
definitions were rejected, diagnosed downstream as "wide tuple
literals / destructuring-lets of arity >= 3". Probing the exact shapes
refined that: a wide tuple *literal* in result position already
worked, and the real limit was narrower and worse -- `RProjLet` came
from the multi-method-class work, where a method projection binds
exactly one field, so *any* multi-binder pattern failed, including a
two-wide `let '(p, q) := st in ...`. Several bound fields now become
nested `RProjLet`s over the same scrutinee, which is what the `let`
means. The scrutinee is re-evaluated once per bound field: free in
every observed case, since it is a variable, and harmless in general
because evaluation here is pure and deterministic. An all-underscore
pattern is still rejected, deliberately -- dropping the match outright
would succeed where the original is stuck on a wrong-shaped scrutinee.

The general lesson is worth keeping: a recognizer feature built for one
construct carried that construct's incidental assumptions into every
other construct that reuses it, and only a different consumer found it.

They also logged several encoding facts they had to work out by
inspection, none of which were written down on this side. Those are now
in `docs/batch-extraction.md`'s "Things that cost someone else a day",
each re-verified here against a fresh probe rather than copied across:
a declaration's first letter is lowercased in the JSON while a
*constructor*'s is uppercased (so Coq's own `pair` arrives as `Pair`),
and a record returns right-nested `(a, (b, c))` where a tuple of the
same width returns left-nested `((a, b), c)` -- which produces wrong
unpacking code rather than an error, so it is the expensive one. Also
recorded there: a trivial wrapper eta-contracts and arrives as a bare
reference, and two Coq installations on one PATH will read each other's
`.vo` files and fail on a version mismatch.

## Ingestion performance: two more O(n^2) spots, both outside the parser

The entry above recorded megabyte-scale `R` modules as still slow and
named the suspected cause. Measured properly, there were two, and the
one that dominated was not this project's code at all.

**`String.length`.** Coq's own `String.length` recurses one character
at a time, and under `ExtrOcamlNativeString` each step slices off the
rest of the string -- so measuring an n-byte string copies O(n^2)
bytes. Measured directly in isolation: 300KB takes 15 seconds. Every
entry point derives its parser fuel from `String.length s`, so a
megabyte module spent minutes before reading a single token. Realized
to OCaml's own O(1) `String.length`.

**The parser's own remainder copies.** The four existing realizers
each fixed a per-token linear scan, but every one of them still
returned the remaining input as a fresh `String.sub`. That is an O(n)
copy per token, which no realizer of an individual primitive can fix,
because the cost is in the API shape -- "return the rest of the
string" -- not in any one function. `parse_jvalue`, the whole
recursive descent, is now realized as a single index-walking pass that
slices exactly once, for the leftover after the top-level value. It
follows `RealJson.v`'s grammar case for case, including the parts that
are not standard JSON: a backslash escapes the next character
literally, trailing commas are accepted in objects and arrays, and
numbers are integers with an optional leading minus and at least one
digit. The `fuel` argument is ignored, which is the one deliberate
difference: it exists so Coq can see the recursion terminates, and
every caller passes `S (String.length s)`, which no input can exhaust.

Both are the same unverified-but-standard extraction step as the
realizers already there and as `Z`/`float`/`int63` themselves: the Coq
definitions and every proof about them, `jvalue_parse_print_roundtrip`
included, are untouched. The parser realizer is a bigger step than the
others, so it is checked by differential testing: the generated Python
for twelve targets across seven real extracted modules is byte-identical
before and after, and stayed so through both changes.

Measured effect, same machine, same modules:

| Module | Before | After |
|---|---|---|
| 10 KB | 0.13 s | 0.01 s |
| 69 KB | 7.3 s | 0.01 s |
| 113 KB | 3.7 s | 0.01 s |
| 1.1 MB (two targets) | 1416 s | under 1 s |

That removes the last practical obstacle to extracting `R`-valued
formulas: a module that drags in `ClassicalDedekindReals` is now read
in well under a second rather than tens of minutes. The raised stack
limit is still required for megabyte modules, since the recursive
descent is not tail-recursive.

## Second downstream gap register (2026-12-17): ordinary `let`, variable `IZR`, nat-exponent `pow`, decidable guards, and a genuine duplication bug

A second theory project, built on top of the batch-extraction workflow
above, logged eight gaps (`G1`-`G8`) from real extraction attempts
against its own formulas. Three were residual-trust-boundary
observations the project itself correctly diagnosed as not recognizer
bugs (`G7`/`G8`: Coq's `asin`/`acos`/`sqrt` are *total* extensions —
`sqrt(-1) = 0` under `vm_compute` — while Python's `math` module raises
on the same input; this is the documented CPython/float boundary, not a
defect in `translate_preserves_semantics`). Five were genuine recognizer
gaps or a genuine duplication bug, all confirmed by a fresh probe before
fixing and all re-verified numerically after:

- **G1, an ordinary local `let`.** The recognizer handled exactly six
  JSON node shapes (`apply`/`case`/`constructor`/`global`/`lambda`/
  `rel`) and had no `expr:let` case at all, confirmed by grep before
  touching anything. `RLet (x : var) (e1 e2 : real_expr)` lands
  directly on `Lang.v`'s own, already-proven `ELet` — no core-language
  change needed, since `ELet` already existed end to end. Unlike
  `RGlobalRef`/`RAppE`/`RLam` (call-shaped, `None` by construction),
  `RLet` is a genuine, non-vacuous binder, mirroring `RProjLet`'s own
  "last field" bullet with the skip/`EFst` step dropped.
- **G3, a variable (not literal) argument to `IZR`.** `z_of_json`'s
  existing literal fast path (constant-folding `IZR 5` straight to an
  `RFLit`) only ever succeeds on a literal; a variable `IZR k` was
  simply rejected. `RIZR (e : real_expr)` is the fallback, landing on
  a new `EFOfZ` built from a new axiom, `prim_z_to_float : Z -> float`
  (same honestly-scoped category as `prim_exp`/`prim_pow`, realized to
  OCaml's own `float_of_int` since `Z` is already native `int` under
  this project's realizer). One real subtlety found only by testing an
  eta-reduced declaration end to end (`Definition izr_var k := IZR k`,
  which Coq's own extraction contracts to a bare `expr:global "iZR"`):
  the module linker's own alias-arity machinery reconstructs a plain
  `RApp1 "iZR" (RRel "a")` term directly, bypassing the JSON-level
  literal-vs-fallback dispatch entirely, so "iZR" also had to be wired
  into `real_eval`/`real_to_expr`/`real_to_expr_ctx`'s *generic* RApp1
  dispatch (a new `VZ`-shaped match arm in `real_eval`, since every
  prior RApp1 target was `VBool`/`VPair`/`VFloat`), not just the
  JSON-parsing special case. Caught before shipping, not after: the
  first version of this fix declared `prim_z_to_float` as an axiom
  with no `Extract Constant` realizer at all, which would have crashed
  at runtime the moment anything called it — found by checking
  `Extract.v` directly rather than assuming the axiom alone was enough.
- **G6, a natural-exponent real power.** `(x : R) ^ 2` extracts as
  `pow0 x (S (S O))` — Reals' own `pow`, nat-indexed, the exponent
  built from nested `S`/`O` constructors, confirmed by probe. `x * x`
  (the `rmult` path) already worked; only the `pow0` spelling was
  missing. `EFPowN (base : expr) (n : nat)` computes by a real Gallina
  `Fixpoint` structured identically to `Reals`' own `pow` (`pow r (S n)
  = r * pow r n`) — no axiom, since it is pure structural recursion
  over an already-finite `nat` baked into the term (the same shape
  `ERepeat`'s own count already has). `nat_of_json` decodes the
  `S`/`O` tree, mirroring `positive_of_json`'s existing style exactly.
- **G5, decidable real comparisons (`Req_EM_T`/`Rlt_dec`).** These
  extract as `req_dec_T`/`rlt_dec` applied to two operands, matched
  via the `sumbool` they return (`Left`/`Right`, 0-ary constructors,
  payload an erased proof term — the same shape `True`/`False`
  already is), confirmed by probe. `Left`/`Right` is recognized as a
  second spelling of the identical 2-way boolean dispatch `RIfBool`
  already is — no new `real_expr` or proof needed for the match
  itself. The comparisons `req`/`rlt` reuse `Lang.v`'s already-proven
  `EFEq`/`EFLt` directly (both already existed; only the recognizer
  name mapping was missing). One real bug found only by testing, not
  by reasoning about it in advance: `resolve_intrinsic_name` (the
  existing "add0"→"add" disambiguation mechanism) does *not* rename
  "req_dec_T"→"req" — it was never asked to, since that mechanism is
  for numeral-suffix collisions, not for renaming unrelated names — so
  the first version of this fix silently never fired (`fn` stayed
  "req_dec_T" all the way through, never matching the new "req"
  branches). Fixed by renaming at the JSON-parsing boundary instead,
  the same move `qop_of_name` already makes for the rational operators,
  one layer earlier.
- **G2, a genuine duplication bug — and one of its two sources was
  this project's own code.** The register's own evidence (`4.8s` for
  a 22-element list that should be a trivial O(n) sum) pointed at a
  destructuring `let` over a recursive call. Reproduced directly: the
  prior session's `RProjLet`-chain desugaring for a multi-field
  destructuring `let` rebuilt a *separate copy* of the scrutinee's own
  translated `expr` subtree once per bound field, so `eval` itself —
  not merely the printer — re-ran the whole recursive call once per
  field, compounding per level of recursion (confirmed: 22 levels at
  4.8s, consistent with the O(2^n) the duplication predicts). Fixed by
  binding the scrutinee once via the newly-landed `RLet`, then
  projecting every field from a cheap `RRel` lookup instead of
  re-embedding the scrutinee per field. The temp name is reused from
  the pattern's *own* first bound field name (not a synthesized one),
  processed last via a `binds ++ [bind1]` reorder, so there is no
  capture question to prove free of: every name Coq's own elaborator
  bound that isn't one of this pattern's own fields is untouched, and
  the field whose name doubles as the temp is rebound to its own,
  correctly-projected value as the very last step before the body
  runs. `RLet`/`RProjLet` are both already proven in `RealIR.v`, so
  this is a different, better *tree built from them* at parse time,
  needing no new proof at all — confirmed: `RealJson.v` compiled on
  the first attempt after this change. The single-bound-field case
  (already handled correctly before, no duplication possible with only
  one field) is left exactly as it was, both for simplicity and
  because `examples/NaturalCoq.v`'s own `mix_b` instance check is
  built against that exact shape.

  A second, independent source of the *same* symptom was found while
  chasing this one, predating all of this session's work:
  `PyPrint.v`'s own rendering of `PListMatch`/`PCase`/`POptionMatch`
  re-embeds `py_expr scrutinee` two or three times in the *printed
  text* — so even a single-occurrence `expr`-level match, with no
  destructuring `let` involved at all, ran its own scrutinee two or
  three times at the *Python* level once printed, the exact mechanism
  the register's own "earlier projection diagnosis" names directly
  (`cc_transform_rows`, an option match over a recursive tail). Since
  `PyPrint.v` is the project's own explicitly-unproven layer
  (`docs/duality.md`), fixing this needed no new Gallina proof at all,
  only a differential check that the *value* computed is unchanged:
  each of the three now binds its scrutinee once, to a reserved name
  (`_lm_s`/`_cm_s`/`_om_s`, safe for the same reason `PArrMap2`'s own
  `_bc_a`/`_bc_b` already are — `py_expr` only ever runs on a tree
  `PyRename.v`'s own pass has already alpha-renamed every real
  identifier away from), and every other use reads that cheap name
  instead. Confirmed directly, not merely argued: a recursive
  option-match sum over 500 elements, which previously would have hit
  the same `O(2^n)` wall, now runs in under half a millisecond and
  only stops scaling at Python's own (separate, pre-existing, already
  out of scope per the register's own `flat disk recursion` entry)
  default recursion limit around 2000-3000 elements — a stack-depth
  boundary, not an exponential one.

  All twelve previously-landed probe targets stayed byte-identical
  through both fixes (neither touches a construct any of them
  exercises); the twelve project examples that *do* exercise
  list/option/case match now print different (shorter, single-
  evaluation) Python text, confirmed still correct by actually running
  it, which is the standard this project holds printer changes to
  rather than a byte-identity one (`PyPrint.v` carries no round-trip
  theorem to preserve).

- **A trivial driver bug, also reported.** `--out` on a directory that
  did not yet exist crashed with a raw, uncaught `Sys_error` rather
  than a helpful message. `mkdir_p`, Stdlib-only (no new library
  dependency), now precreates the output directory before a normal
  `--batch` run; `--check` does not call it, since a missing directory
  there is itself the thing `--check` is supposed to report.

`Print Assumptions` on all six headline theorems: exactly one new
entry, `prim_z_to_float : Z -> float`, in the same declared category as
every other float-conversion axiom; nothing else changed. Full
regression (`test`/`examples`/`physics`/`wave_sim_vec`/
`stencil2d_check`) green throughout, including after the printer
change, which this file's own standing methodology does not let slide
on "it still type-checks" — every fix above was checked by actually
running the generated Python, not merely by the Coq side accepting it.

**G4, explicitly scoped out, with the actual reason named rather than
asserted.** A user-declared custom N-constructor variant (e.g.
`identity | shift (k : Z) | scale (k : Z)`) is representable as a
tagged pair (`VPair (VZ tag) payload`, exactly the encoding the
rational pair already uses) with no new `value` shape and a match
built entirely from already-proven `expr` constructs (`EFst`/`ESnd`/
`ELet`/comparisons) — the actual hard part is not the value
representation, it is that `real_expr_of_json`'s whole mutual-
recursion family only ever carries `types` (a name→type assoc) past
its boundary, never the full `decl:ind` list a constructor's own
*declaration-order tag index* requires, and threading that through
every one of the family's ~15 call sites is a structural change on
the same scale as the module-linker's own `pm`/`pl` threading, not a
contained one. Recorded here as genuinely deferred, not quietly
dropped: the encoding choice is already designed and written down
above, so landing it later is "thread one more parameter", not
"design a new feature".

### Natural-power extraction name collisions

Reals.pow does not always extract as pow0. A Coquelicot-adjacent module
containing Nat.pow and Pos.pow extracts the real operation as pow1; a
hard-coded pow0 test therefore rejects otherwise supported real squares.
The reader now strips extraction digit suffixes and checks the exact
R -> nat -> R declaration signature before decoding a closed S/O exponent.
Nat.pow, Pos.pow, real-exponent powers, unknown declarations and variable
natural exponents do not enter this branch. Existing RPowN semantics and
the translation proof are unchanged. See runtime/check_power_names.py for
end-to-end official-JSON and incompatible-type regression checks.

### Decidable real less-or-equal

Coq's Rle_dec extracts as rle_dec, which was missing from the real comparison
recognizer even though EFLe and its float/Python semantics already existed.
The reader now maps that decision to rle; both real translation paths use EFLe,
and the real evaluation correspondence proof includes the same comparison.
No IR constructor or axiom is added. runtime/check_real_comparisons.py checks
official JSON, unchanged batch regeneration and equality/negative/zero cases
alongside the existing real less-than/equality and integer less-or-equal paths.
Linked bodies also need these decisions classified as intrinsics; otherwise
the module linker tries to translate their standard-library proof-decision
implementations, which need not lie in the recognized fragment. Typed
R -> R -> sumbool declaration checks now normalize all three decision names,
including extraction suffixes, for linking and first-class aliases as well as
direct call sites. Linked helper/alias regressions exercise that route.

### Constructor-numeral native integer bound

The64-bit OCaml executable currently realizes Coq positive/Z with native int.
Constructor-encoded literals whose absolute value exceeds2^62-1 previously
wrapped while the reader built XI/XO nodes, producing wrong signs or zero
denominators. The reader now bounds the child BEFORE doubling and rejects an
oversized numeral. The successful shift's bound is proved in Coq. This is a
scoped rejection policy for constructor literals, not arbitrary-size integer
arithmetic or an audit of every JSON numeric path. runtime/check_literal_bounds.py
checks both accepted boundary signs, oversized real numerators/denominators and
exact real binary-power encodings whose integer mantissas stay within range.

### Closed real powers in linked bodies

The typed R -> nat -> R power recognizer also classifies the stdlib power
body as intrinsic during dependency closure. Direct powers already emitted,
but a helper containing one previously caused the linker to pull in the
unsupported recursive stdlib implementation. Closed exponents still use the
existing real-power IR. Variable exponents and wrong/missing declaration
types remain rejected. runtime/check_power_closure.py exercises the actual
helper path and those rejection boundaries using official Coq JSON.
