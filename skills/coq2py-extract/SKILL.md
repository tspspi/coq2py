---
name: coq2py-extract
description: Use when extracting Python from Coq definitions with coq2py — writing definitions that the recognizer accepts, running the batch driver, pinning provenance, wiring the byte-identical regeneration check, and decoding the values that come back. Triggers on coq2py, "extract Coq to Python", "Extraction Language JSON", translate_preserves_semantics, or a definition reported as "not in the recognized Coq subset".
---

# Extracting Python from Coq with coq2py

coq2py turns a Coq `Definition` into a Python function through a
machine-checked translation. What that buys you is narrow and worth
stating before anything else: `translate_preserves_semantics` covers
the step from the Coq-subset term to the Python AST, and
`parse_print_roundtrip` covers the wire format. The rendering of that
AST to text, the correspondence between the formal Python semantics
and CPython, and floats versus hardware IEEE-754 are **not** proven,
by design. So the extracted function is a checked translation of your
definition, not a certificate that running it is correct.

That residual boundary is why the last step of the workflow below is
not optional: keep your hand-written formula and have your own tests
compare it against the extracted one.

## Get the binary

```
gmake package          # -> dist/coq2py  (stripped, no runtime deps)
```

During development `cd ocaml && dune exec driver/main.exe -- <args>`
works too. Everything below writes `coq2py` for whichever you use.

## The workflow

1. **Write the formulas as standalone `Definition`s.** A theorem that
   quantifies over `Section` variables proves something about an
   expression; extraction emits declarations, so there has to be a
   `Definition` to emit. If your proof is about a section identity,
   add a companion `Definition` plus a `Qed`-checked lemma tying it to
   the identity, so nothing is lost.

2. **Emit the module as JSON.**

   ```coq
   Require Coq.extraction.Extraction.
   Extraction Language JSON.
   Extraction "mymodule.json" formula_one formula_two formula_three.
   ```

   Do **not** load `ExtrOcamlZInt` or the other OCaml-targeting
   realizers. They make the emitted JSON leak OCaml source text as
   constructor names. coq2py is built against realizer-free output.

3. **Run the batch driver once over the whole module.**

   ```
   coq2py --batch --module mymodule.json --out generated/ \
          --source theory/Formulas.v \
          --commit "$(git -C /path/to/coq2py rev-parse HEAD)" \
          --date 2026-12-04 \
          formula_one formula_two formula_three
   ```

   One invocation, every target. Each output file gets a provenance
   header naming the definition, the source file and module, an MD5 of
   the module bytes, the coq2py commit and the date.

4. **Wire the regeneration check into CI.** Same command plus
   `--check`: it regenerates in memory, diffs against disk, and exits
   nonzero on any difference or missing file. Output is a pure
   function of the module bytes, target name, `--source`, `--commit`
   and `--date`, so this is a real byte-identity test rather than an
   assertion.

5. **Cross-check permanently.** In the consuming module's tests,
   compare the hand-written formula against the extracted one on data
   you already trust. Exact equality for integer and rational paths; a
   documented tolerance for float paths. This is the mitigation for
   the unproven part of the boundary, so it stays forever, not just
   during the pilot.

## Writing definitions the recognizer accepts

Supported: integers and booleans with their arithmetic and
comparisons; pairs, records and field access; lists and list matching;
`option`; sums; strings; bounded iteration; `Fixpoint`, including
multi-argument and N-way mutual recursion; arrays with indexing,
slicing, length, concatenation, map and rank-1 broadcasting;
rationals; and real-valued expressions mapped onto floats, including
`sqrt`, `exp`, `ln`, power and the trigonometric and hyperbolic
functions.

Modules and typeclasses need nothing special. Coq's extraction
flattens modules and compiles classes to dictionary passing, and the
recognizer links a target together with every declaration it
transitively calls.

Destructuring `let` of any width works, including on an argument and
including rebuilding a wide result.

Keep definitions first-order. A definition whose body is exactly
another function applied to its arguments (`Definition f x := g x`)
eta-contracts during extraction and arrives as a bare reference to
`g`. It still extracts, but if you wanted `f` to be a function with
its own body, give it one.

## Decoding what comes back

Pass the **lowercased** name to the CLI. A declaration's first letter
is lowercased in the JSON, so `RecordOut` is `recordOut`. Constructor
names go the opposite way and are uppercased, so Coq's own `pair`
appears as `Pair`; that matters only if you read the JSON by hand.

| Coq | Python |
|---|---|
| `Z`, `bool` | `int`, `bool` |
| pair, record, N-field record | tuple |
| `list` | nested pairs, `()` for nil |
| `option` | `("none",)` / `("some", v)` |
| array | tuple |
| rational (`Q`) | 2-tuple `(numerator, denominator)` |

**The expensive trap:** records and tuples nest in opposite
directions, and getting it wrong produces silently wrong unpacking
rather than an error.

| Coq | Python |
|---|---|
| `Record T := Mk { a; b; c }` | `(a, (b, c))` right-nested |
| `A * B * C` | `((a, b), c)` left-nested |

Coq's `A * B * C` already means `(A * B) * C`, while a record
constructor is genuinely three-ary. Unpack against the shape you
declared.

Rationals arrive **unreduced**, because `Qplus` and `Qmult` do not
reduce either. That is deliberate: it makes the extracted result match
the Gallina function on the nose rather than up to `Qeq`. Wrap with
`fractions.Fraction(*result)` if you want a normalized value. Division
by zero yields zero, matching QArith's `Qinv 0 = 0` rather than
raising. `coq/QBridge.v` proves each rational operation computes
exactly what QArith's own does.

## When a definition is rejected

Rejection is always explicit: the driver names the target and exits
nonzero. It never silently mistranslates, so a clean run means every
name you asked for was understood.

Work through it in this order.

1. **Check the name.** Lowercased first letter, as above.
2. **Check it is a `Definition`**, not a section-variable identity.
3. **Check no OCaml realizers were loaded** when the JSON was emitted.
4. **Reduce it.** Cut the body down until it extracts, then add back
   until it fails. That names the unsupported construct precisely,
   which is worth far more in a bug report than the original failure.

If it is genuinely outside the subset, report the minimal failing
definition upstream rather than reshaping around it. A limit found by
a consumer has twice turned out to be narrower and more general than
the first diagnosis suggested.

## Large modules

Any module that mentions Coq's classical `R` drags in
`ClassicalDedekindReals` and runs to megabytes; two one-line `R`
functions produce a 1.1 MB module. That is parsed in well under a
second, but the recursive descent is not tail-recursive, so raise the
stack first:

```
ulimit -s 131072
```

Use `--batch` rather than one invocation per formula. The module is
parsed once per run, not once per target.

## Where the detail lives

- `docs/batch-extraction.md` — the full consumer guide, including the
  gotchas section this skill condenses.
- `docs/roadmap.md` — what is recognized, what is deliberately not,
  and why.
- `GOAL.md` — scope, architecture and the trust boundary in full.
- `AGENTS.md` — tool-reliability rules for editing this repo itself.
  Read that one before modifying coq2py, not before using it.
