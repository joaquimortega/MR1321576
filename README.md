# Formalization of Guillamon – Jarque – Llibre – Ortega – Torregrosa, *Periods for transversal maps via Lefschetz numbers for periodic points* (1995)

A Lean 4 formalization, on top of Mathlib and Tau Ceti, of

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

| Paper | Lean (namespace `TP`) |
|---|---|
| Lefschetz–Hopf formula (quoted in the paper) | `lefschetzHopf`, `IsTransversal.lefschetzHopf` |
| Theorem A | `theoremA` |
| `t, d ∈ ℤ` (p. 4782) | `trace_det_integers` |
| Theorem B | `theoremB` |
| Corollary C | `corollaryC` |
| `l(f^m) = 0 ↔ (t,d) ∈ Z_m` | `lefschetzPeriod_eq_zero_iff` |
| Theorem D(a) (corrected), and the printed form is false | `theoremD_a`, `theoremD_a_printed_false` |
| Theorem D(b)–(f) | `theoremD_b`, …, `theoremD_f` |
| Corollary E | `corollaryE` |
| The conjecture of p. 4784 is false; its corrected form for `m = 2^n` | `conjecture_printed_false`, `conjecture_two_pow` |
| Inversion formula; Dold's congruence `m ∣ l(f^m)` | `lefschetzNumber_eq_sum`; `dold_dvd` |
| Relation (2); rational form of `Z_f` | `hasProd_zetaSeries`; `lefschetzZeta_mul_prod` |
| Proposition 2.1 (Franks) | `hasProd_lefschetzZeta` |
| Circle maps (corrected) | `circle_eq_zero_iff` |
| Thue's theorem (quoted in the paper) | `thue` |

**No assumption is left.** The Lefschetz–Hopf formula `L(g) = ∑_{g x = x} sign det(1 - dg(x))`, which the paper
quotes, is a theorem here (`lefschetzHopf`): `M` is a compact Hausdorff finite dimensional manifold, possibly with boundary and corners, and `g` a
continuous map with its fixed points in the interior of `M`, differentiable there with `det(1 - dg(x)) ≠ 0`. The
fixed point index of [Tau Ceti](https://github.com/TauCetiProject/TauCeti) is used; a few results that its pinned version does
not have yet are vendored ([`VENDORED.md`](VENDORED.md)). Everything else that the paper quotes and that is used here is
proved too: Thue's theorem, the squares among Lucas numbers (Cohn), the quartic equations behind `Z_4`, and the
cases of [Mo, p. 265] that are needed.

**Stronger than printed.** `Z_{2^n}` is determined for every `n ≥ 3` (nine points; the paper proves finiteness).
Theorem D(f) has the converses. Theorem B needs neither the manifold structure nor transversality.

**Not formalized.** The Appendix, the list of surfaces on p. 4781, the realization of circle maps with a given
set of periods, and Lemma 4.6 in full generality. That every pair `(t,d)` is realized by a transversal map is
expected (N-30), but not proved in Lean.

## Errata

[`NOTEBOOK.md`](NOTEBOOK.md) records every error, gap, misprint, clarification and simplification found
(entries N-01–N-35). The main ones:

- **Theorem D(a), third part:** `V ⊂ Z_m` holds for odd multiples of 9 and for no even `m` (`P_18(3,3) = 39312`) (N-01).
- **The conjecture of p. 4784** fails for `m = 9` and for every even `m > 6`; the printed `Z_6` omits `(0,1)` and `(-1,1)` (N-02).
- Lemma 4.1(b) fails for `m = 1` (N-03); the sets of periods of circle maps of degree -1, -2 (N-04); the
  projective plane needs 2 holes, not 3 (N-05).
- Gaps in proofs, all repaired: N-06 to N-12, N-25 to N-29, N-33, N-34.

## Status

- No `sorry`, `axiom`, `native_decide`, `set_option` or `nolint`; the 25 main theorems depend only on `propext`,
  `Classical.choice`, `Quot.sound`.
- `lake build` gives 0 warnings with the Mathlib standard linter set; `#lint` gives 0 errors in 400 declarations.
- The main theorems are checked by [comparator](https://github.com/leanprover/comparator) against the
  self-contained `TPChallenge.lean` (log: `comparator/last_run.log`).
- Quality pass with the Tau Ceti filters: `blueprint/QUALITY_PASS.md`. All the files
  are Lean `module`s.

## Building and checking

```sh
lake exe cache get                      # Mathlib oleans (Lean v4.37.0-rc2)
lake build TransversalPeriods
python3 scripts/make_challenge.py comparator/challenge.json   # regenerates TPChallenge.lean and comparator/config.json
lake comparator --config comparator/config.json           # see comparator/README.md
```

## Layout

| Path | Content |
|---|---|
| `TransversalPeriods/Defs.lean` | All definitions used in the main statements (copied verbatim into `TPChallenge.lean`). |
| `TransversalPeriods/*.lean` | Modules M01–M11; `Main.lean` has the theorems of the introduction. |
| `TransversalPeriods/LefschetzHopf/*.lean` | Module M12: the Lefschetz–Hopf formula. |
| `VENDORED.md` | The part taken from a newer version of Tau Ceti. |
| `blueprint/` | One document per module: detailed proof, Lean statements, dependencies. |
| `reviews/` | Independent referee reports on the blueprint and the statements. |
| `comparator/`, `TPChallenge.lean`, `TPSolution.lean` | Self-contained file with the main results, and its check. |
| `fixed/paper.pdf` | Corrected paper. |
| `NOTEBOOK.md` | Errata and remarks. |
| `formalization.yaml` | Metadata ([schema v0.4](https://github.com/mathlib-initiative/formalization.yaml)). |
