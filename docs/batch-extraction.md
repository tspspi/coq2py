# Batch extraction: using coq2py from another project

This is the consumer-facing guide. It describes how a separate project
(a "theory project" with its own `.v` files) gets proven-translated
Python out of coq2py, with provenance and a regeneration check.

If you want to know what coq2py proves and what it does not, read the
trust-boundary section below and [duality.md](duality.md). If you want
to know which Coq constructs are recognized, read
[roadmap.md](roadmap.md).

## The shape of the workflow

1. In your own repo, write the formulas you want extracted as ordinary
   Gallina `Definition`s (not `Section` variable identities — a
   `Definition` is what extraction emits a declaration for).
2. Add one `.v` file that extracts them as a module:

   ```coq
   Require Coq.extraction.Extraction.
   Extraction Language JSON.
   Extraction "mymodule.json" formula_one formula_two formula_three.
   ```

   Do **not** load the OCaml-targeting realizers (`ExtrOcamlZInt` and
   friends). They make the emitted JSON leak OCaml source text as
   constructor names. coq2py is built against the realizer-free output.
3. Run `coqc` on that file to produce `mymodule.json`.
4. Run coq2py's batch driver over it once, naming every formula you
   want:

   ```
   coq2py --batch --module mymodule.json --out generated/ \
          --source theory/Formulas.v \
          --commit "$(git -C /path/to/coq2py rev-parse HEAD)" \
          --date 2026-12-04 \
          formula_one formula_two formula_three
   ```

   `--source` is a label recorded in each header. Extraction JSON does
   not carry the path of the `.v` it came from, so pass it if you want
   it there.

5. Commit `generated/*.py`, and wire the check below into CI.

## Things that cost someone else a day

Every item here was hit by a real project running this pipeline for the
first time, and every one is verified against a fresh probe rather than
repeated as folklore. Read this section before your first run.

**Names are case-converted, and the two directions are opposite.** A
declaration's first letter is lowercased: `RecordOut` appears in the
JSON as `recordOut`, `Triple` as `triple`, `Z` as `z`. Pass the
lowercased name to the CLI, not the name as you wrote it in Coq. A
*constructor*'s first letter goes the other way and is uppercased, so
Coq's own `pair` appears as `Pair`. That only matters if you are
reading the JSON by hand, but it is confusing if you are not expecting
it. Both follow OCaml's convention, which is what the extraction
backend is really targeting.

**Records and tuples nest in opposite directions.** This one silently
produces wrong unpacking code rather than an error. A three-field
record returns right-nested, a three-wide tuple left-nested:

| Coq | Python |
|---|---|
| `Record T := Mk { a; b; c }` | `(a, (b, c))` |
| `A * B * C` | `((a, b), c)` |

The reason is that Coq's `A * B * C` already means `(A * B) * C`, while
a record constructor is genuinely three-ary and is translated
right-nested. Write your unpacking against the shape you actually
declared.

**A trivial wrapper disappears.** `Definition f x := g x` eta-contracts
during extraction and arrives as a bare reference to `g`, not as a
function of its own. It still extracts, because an eta-reduced
declaration is recognized and re-expanded, but if you wanted `f` to be
a distinct function with its own body, give it one.

**Destructuring `let` of any width is fine.** `let '(a, b, c) := t in
...` works, including on an argument and including rebuilding a wide
result. If you saw this rejected before 2026-12-04, retry it: the
recognizer used to bind only a single field.

**Two Coq installations will fight.** If you have both a system and an
opam Coq, *append* the opam path rather than prepending it. Prepending
puts a different `coqc` first, which then tries to read `.vo` files
built by the other one and fails on a version mismatch. The driver also
links `coq-core.kernel`, so `OCAMLPATH` has to point at wherever your
`ocamlfind` keeps it.

**A rejected definition is named, never guessed at.** Anything outside
the recognized subset exits nonzero and prints the target name. It is
never silently mistranslated, so a clean run means every name you asked
for was understood.

## Why batch, and not one invocation per formula

Each invocation parses the whole module, and a module that mentions
Coq's classical `R` at all drags in `ClassicalDedekindReals` and runs to
megabytes: two one-line `R` functions extract to a 1.1 MB module.
`--batch` parses once and answers every target from that one parse.

Parsing used to be super-linear and dominated everything; that is fixed,
and a 1.1 MB module now reads in well under a second. See
[roadmap.md](roadmap.md)'s ingestion-performance section for what the two
quadratics were and how they were checked.

A large module still needs a raised stack, because the parser's
recursive descent is not tail-recursive. At the default limit the driver
can exit on a stack overflow. Raise it before the run.

```
ulimit -s 131072
```

## Provenance and the regeneration check

Every generated file begins with a header naming the source definition,
the source file and module, an MD5 of the module bytes, the coq2py
commit you passed, and the extraction date you passed.

Output is a pure function of the module bytes, the target name,
`--source`, `--commit` and `--date`. Nothing else is baked in: no timestamps, no
absolute paths. So regenerating with the same inputs is byte-identical
by construction, and `--check` is the test for it:

```
coq2py --batch --module mymodule.json --out generated/ \
       --commit <same hash> --date <same date> --check \
       formula_one formula_two formula_three
```

It prints one line per file and exits nonzero if any file is missing or
differs. Omit `--date` if you would rather not pin a date; the header
then records the date as unspecified and the output stays deterministic.

## What the generated Python looks like

A generated function takes its parameters positionally, in the order the
source `Definition` declares them, and returns a value built from the
same shapes the source used.

| Coq shape | Python shape |
|---|---|
| `Z`, `bool` | `int`, `bool` |
| pair, record, N-field record | tuple |
| `list` | nested pairs, `()` for nil |
| `option` | `("none",)` / `("some", v)` |
| array | tuple |
| rational (`Q`) | 2-tuple `(numerator, denominator)` |

For rationals, wrap the result in `fractions.Fraction(*result)` on your
side if you want a reduced value. The proven layer keeps numerator and
denominator separate and unreduced, which is exact but not normalized.

## What is proven and what is not

Proven, with zero project-introduced axioms on the headline theorems:

- `translate_preserves_semantics` (`coq/Translate.v`) — the
  Gallina-subset term and its translated Python AST evaluate to the
  same value, for every term, environment and fuel.
- `parse_print_roundtrip` (`coq/Json.v`) — the wire format parses back
  to exactly what was printed.
- `rename_pyexpr_correct` (`coq/PyRename.v`) — alpha-renaming before
  printing does not change what the AST computes.

Not proven, by design, and stated in every generated file's header:

- `PyPrint.v`'s rendering of the Python AST to text.
- The correspondence between this project's formal Python semantics and
  CPython.
- `PrimFloat` versus hardware IEEE-754, and the two rounding axioms the
  float path rests on.

The recommended mitigation is differential testing: keep your
hand-written formula, and have your own test suite compare it against
the extracted function on data you already trust. Exact equality for
integer and rational paths; a documented tolerance for float paths.

## Recognized subset, in one list

Integers and booleans with their arithmetic and comparisons; pairs,
records and field access; lists and list matching; `option`; sums;
strings; bounded iteration; single and mutually recursive `Fixpoint`s;
arrays with indexing, slicing, length, concatenation, elementwise map
and rank-1 broadcasting; rationals; and real-valued expressions mapped
onto floats, including square root, exponential, logarithm, power and
the trigonometric functions.

Modules and typeclasses need no special handling: Coq's extraction
flattens modules and compiles classes to dictionary passing, and the
recognizer links a target together with every declaration it
transitively calls.

Anything outside the subset is reported as an error naming the target.
It is never silently mistranslated.
