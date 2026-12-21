# Formalization of Guillamon – Jarque – Llibre – Ortega – Torregrosa, *Periods for transversal maps via Lefschetz numbers for periodic points* (1995)

A Lean 4 / Mathlib formalization of

> A. Guillamon, X. Jarque, J. Llibre, J. Ortega, J. Torregrosa, *Periods for transversal maps via
> Lefschetz numbers for periodic points*, Trans. Amer. Math. Soc. **347** (1995), 4779–4806, MR1321576.

Page references are to the journal. A corrected version of the paper, with the errata found during the
formalization and as few changes as possible, is in [`fixed/paper.pdf`](fixed/paper.pdf).

## What the paper proves

Let `f : M → M` be a *transversal* map of a compact manifold: `C¹`, `f(M) ⊆ Int M`, and
`det(1 - d(f^m)(x)) ≠ 0` at every fixed point of `f^m`, `m ≥ 1`. The *Lefschetz number of period `m`* is
`l(f^m) = ∑_{r ∣ m} μ(m/r) L(f^r)`.

- **Theorem A.** If `l(f^m) ≠ 0`, then `m` is a period of `f` when `m` is odd, and `m/2` or `m` is a period
  when `m` is even.

Now let `H_0(M;ℚ) ≈ ℚ`, `H_1(M;ℚ) ≈ ℚ²` and the other rational homology vanish. Then `l(f^m)` is a
polynomial `P_m(t,d)` in the trace and the determinant of `f_{*1}`. Let `Z_m` be the set of its integer zeros,
`T = {t = 0}` and `V = {(3k, 3k²)}`.

- **Theorem B, Corollary C.** The zeros of `l(f^m)` when the eigenvalues of `f_{*1}` are real, for every `m`.
- **Theorem D, Corollary E.** The sets `Z_m` for `m` a prime power, without assumption on the eigenvalues.

## Results

| Paper | Lean (namespace `TP`) | Assumes Lefschetz–Hopf |
|---|---|---|
| Theorem A | `theoremA` | yes |
| `t, d ∈ ℤ` (p. 4782) | `trace_det_integers` | yes |
| Theorem B | `theoremB` | no |
| Corollary C | `corollaryC` | yes |
| `l(f^m) = 0 ↔ (t,d) ∈ Z_m` | `lefschetzPeriod_eq_zero_iff` | no |
| Theorem D(a) (corrected), and the printed form is false | `theoremD_a`, `theoremD_a_printed_false` | no |
| Theorem D(b)–(f) | `theoremD_b`, …, `theoremD_f` | no |
| Corollary E | `corollaryE` | yes |
| The conjecture of p. 4784 is false; its corrected form for `m = 2^n` | `conjecture_printed_false`, `conjecture_two_pow` | no |
| Inversion formula; Dold's congruence `m ∣ l(f^m)` | `lefschetzNumber_eq_sum`; `dold_dvd` | no; yes |
| Relation (2); rational form of `Z_f` | `hasProd_zetaSeries`; `lefschetzZeta_mul_prod` | no |
| Proposition 2.1 (Franks) | `hasProd_lefschetzZeta` | yes |
| Circle maps (corrected) | `circle_eq_zero_iff` | no |
| Thue's theorem (quoted in the paper) | `thue` | no |

**The one assumption.** The Lefschetz–Hopf formula `L(f^m) = ∑_{f^m x = x} sign det(1 - d(f^m)(x))` is an
explicit hypothesis (`LefschetzHopf`), not an axiom, of the results marked "yes"; for Corollaries C and E it is
inside the definition of `ForcesPeriod`. Mathlib has no fixed point theory. Everything else that the paper
quotes and that is used here is proved: Thue's theorem, the squares among Lucas numbers (Cohn), the
quartic equations behind `Z_4`, and the cases of [Mo, p. 265] that are needed.

**Stronger than printed.** `Z_{2^n}` is determined for every `n ≥ 3` (nine points; the paper proves finiteness).
Theorem D(f) has the converses. Theorem B needs neither the manifold structure nor transversality.

**Not formalized.** The Appendix, the list of surfaces on p. 4781, the realization of circle maps with a given
set of periods, and Lemma 4.6 in full generality. That every pair `(t,d)` is realized by a transversal map is
true, but not proved in Lean.

## Errata

[`NOTEBOOK.md`](NOTEBOOK.md) records every error, gap, misprint, clarification and simplification found
(entries N-01–N-34). The main ones:

- **Theorem D(a), third part:** `V ⊂ Z_m` holds for odd multiples of 9 and for no even `m` (`P_18(3,3) = 39312`) (N-01).
- **The conjecture of p. 4784** fails for `m = 9` and for every even `m > 6`; the printed `Z_6` omits `(0,1)` and `(-1,1)` (N-02).
- Lemma 4.1(b) fails for `m = 1` (N-03); the sets of periods of circle maps of degree -1, -2 (N-04); the
  projective plane needs 2 holes, not 3 (N-05).
- Gaps in proofs, all repaired: N-06 to N-12, N-25 to N-29, N-33, N-34.

## Status

- No `sorry`, `axiom`, `native_decide`, `set_option` or `nolint`; the 22 main theorems depend only on `propext`,
  `Classical.choice`, `Quot.sound`.
- `lake build` gives 0 warnings with the Mathlib standard linter set; `#lint` gives 0 errors in 366 declarations.
- The main theorems are checked by [comparator](https://github.com/leanprover/comparator) against the
  self-contained `TPChallenge.lean` (log: `comparator/last_run.log`).
- Quality pass with the Tau Ceti filters: `blueprint/QUALITY_PASS.md`. As in the companion projects, only
  `Defs.lean` is a `module`.

## Building and checking

```sh
lake exe cache get                      # Mathlib oleans (Lean v4.36.0 / Mathlib v4.36.0)
lake build TransversalPeriods
python3 scripts/check_statements.py scaffold-reviewed .   # needs the tag scaffold-reviewed
python3 scripts/make_challenge.py       # regenerates TPChallenge.lean and comparator/config.json
lake comparator --config comparator/config.json           # see comparator/README.md
```

## Layout

| Path | Content |
|---|---|
| `TransversalPeriods/Defs.lean` | All definitions used in the main statements (copied verbatim into `TPChallenge.lean`). |
| `TransversalPeriods/*.lean` | Modules M01–M11; `Main.lean` has the theorems of the introduction. |
| `blueprint/` | One document per module: detailed proof, Lean statements, dependencies. |
| `reviews/` | Independent referee reports on the blueprint and the statements. |
| `comparator/`, `TPChallenge.lean`, `TPSolution.lean` | Self-contained file with the main results, and its check. |
| `fixed/paper.pdf` | Corrected paper. |
| `NOTEBOOK.md` | Errata and remarks. |
| `formalization.yaml` | Metadata ([schema v0.4](https://github.com/mathlib-initiative/formalization.yaml)). |
