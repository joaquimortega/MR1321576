# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) is a trustworthy judge for Lean proofs
(`lake comparator`). For every theorem listed in `config.json` it checks that:
1. it is stated in `TPSolution` exactly as in `TPChallenge`, and every declaration used in the
   statements (here: the definitions of `TransversalPeriods/Defs.lean`) coincides;
2. it uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`;
3. it is accepted by the Lean kernel.

## Files

| File | Role |
|---|---|
| `../TPChallenge.lean` | **The self-contained file with the main results.** It imports only `Mathlib`, contains every definition used in the statements (a verbatim copy of `TransversalPeriods/Defs.lean`), and states the main theorems with `sorry`. Generated, do not edit. |
| `statements.lean` | The main statements: docstring, name, binders and statement copied verbatim from the project by `../scripts/extract_statements.py`, proof `by sorry`. |
| `../scripts/make_challenge.py` | Generates `TPChallenge.lean` and `config.json` from `Defs.lean` and `statements.lean`, after checking that every docstring + statement occurs verbatim in exactly one file of `TransversalPeriods/`. |
| `../TPSolution.lean` | `import TransversalPeriods`: the project proves the theorems with the same names (namespace `TP`). |
| `config.json` | The comparator configuration. |
| `last_run.log` | The log of the last run. |

The Lefschetz–Hopf formula appears in the statements as an explicit hypothesis (`LefschetzHopf`), inside
the definition `ForcesPeriod` for Corollaries C and E. It is not an axiom, so comparator does not list it:
read the statements.

## How to run

From the repository root (Lean `v4.36.0`, Mathlib `v4.36.0`):

```sh
python3 scripts/extract_statements.py      # comparator/statements.lean
python3 scripts/make_challenge.py          # TPChallenge.lean and comparator/config.json
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json
```

`lake comparator` builds and exports `TPChallenge` and `TPSolution` inside a `bwrap` sandbox
(bubblewrap must be installed) and runs the Lean kernel on the export. Here `.lake/packages` is a
symlink to a shared prebuilt package directory outside the project, which would dangle inside the
sandbox; `scripts/bwrap-pkgs` is a wrapper for `bwrap` that adds a read-only bind of the symlink
target. Without such a symlink, plain `lake comparator --config comparator/config.json` suffices.

**Result (2026-12-22, final tree after the quality pass): all 22 theorems accepted.** `last_run.log` ends with:

```
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```
