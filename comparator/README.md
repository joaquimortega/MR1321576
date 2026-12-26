# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) is a trustworthy judge for Lean proofs
(`lake comparator`). For every theorem listed in `config.json` it checks that:
1. it is stated in `TPSolution` exactly as in `TPChallenge`, and every declaration used in the
   statements (the definitions of `TransversalPeriods/Defs.lean`, and those next to the theorems) coincides;
2. it uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`;
3. it is accepted by the Lean kernel.

## Files

| File | Role |
|---|---|
| `../TPChallenge.lean` | **The self-contained file with the main results.** It imports only `Mathlib`, contains every definition used in the statements (copied verbatim from `TransversalPeriods/`), and states the main theorems with `sorry`. Generated, do not edit. |
| `challenge.json` | The list of the main theorems. |
| `../scripts/make_challenge.py` | Generates `TPChallenge.lean` and `config.json` from `challenge.json` and the sources. |
| `../TPSolution.lean` | `import TransversalPeriods`: the project proves the theorems with the same names (namespace `TP`). |
| `config.json` | The comparator configuration. |
| `last_run.log` | The log of the last run. |

The statements have no hypothesis from the literature. The Lefschetz–Hopf formula, `TP.lefschetzHopf`, is one of the theorems.

## How to run

From the repository root (Lean `v4.37.0-rc2`):

```sh
python3 scripts/make_challenge.py comparator/challenge.json   # TPChallenge.lean and comparator/config.json
lake comparator --config comparator/config.json
```

`lake comparator` builds and exports `TPChallenge` and `TPSolution` inside a `bwrap` sandbox (bubblewrap must be installed) and runs the
Lean kernel on the export. On the machine of the authors, `.lake/packages` has links to a shared package store, and `scripts/run_comparator.sh`
is used: it binds the store in the sandbox, sets a memory cap and writes `last_run.log`.

**Result (2026-12-26): all 34 theorems accepted.** `last_run.log` ends with:

```
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```
