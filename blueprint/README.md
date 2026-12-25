# Blueprint

Formalization of Guillamon–Jarque–Llibre–Ortega–Torregrosa, *Periods for transversal maps via Lefschetz numbers for periodic
points*, Trans. AMS 347 (1995). Lean `v4.37.0-rc2`, with Mathlib, Tau Ceti and AnalysisToolkit `v0.4.0`. The scanned journal PDF `literature/1995TAMS.pdf` is authoritative.
The TeX `literature/lef5.tex` is an earlier version (no Appendix, some different numbers). **The scan lacks p. 4798**
(PDF page 21 repeats p. 4788), so for that page the TeX is the only source.

## 1. Modules

| Doc | Lean file(s) | Content | Depends on |
|---|---|---|---|
| — | `Defs.lean` | all statement-level definitions (imports only Mathlib) | — |
| M01 | `QPoly` | `Q_m`: Lemmas 3.1–3.6, Prop. 3.4 | Defs |
| M02 | `Tau` | `τ_r`, `P_m`, Lemmas 4.1, 4.3, Cor. 4.4, Theorem D(a), (f) | M01 |
| M03 | `RealCase` | arithmetic form of Theorem B; circle maps | M01, M02 |
| M04 | `PowersOfTwo` | `Z_2`, `Z_4`, `Z_{2^n}` | M02, M03 |
| M05 | `ThueApprox`, `Thue` | Thue's theorem | Defs |
| M06 | `Lucas` | Cohn's theorem, `Z_5` | M02 |
| M07 | `OddPrimePowers` | Lemma 4.5, Prop. 4.2, 4.7(b), Theorem D(c)–(e) | M02, M03, M05, M06 |
| M08 | `HomologyOne` | `l(f^m) = P_m(t,d)`, integrality | M02 |
| M09 | `TheoremA` | Theorem A, Dold's congruence | M02, M12 |
| M10 | `Zeta` | Prop. 2.1, (2), rational zeta function | M08, M09 |
| M12 | `LefschetzHopf/` | the Lefschetz–Hopf formula; ENRs; finite homology | Defs |
| M11 | `Main` | Theorems A, B, D, Corollaries C, E, refutations | all |

## 2. Design decisions

1. **Nothing from the literature is assumed.** The Lefschetz–Hopf trace formula, which the paper uses through Franks' Prop. 2.1, was a hypothesis of the first
   version; it is now proved (M12), from the fixed point index of Tau Ceti. Thue, Cohn, Ljunggren's cases and Niven's theorem are proved or avoided.
2. **Homology** is Mathlib's singular homology with `ℚ` coefficients. `L(f)` is a `finsum` over all degrees.
3. **Integrality** of `t, d` ("corresponding to some `2×2` integral matrix") is derived (`trace_det_integers`), not assumed.
4. **Corollaries** are stated with `ForcesPeriod t d A`, which quantifies over all manifolds and maps, so that "except for a finite number of
   pairs `(t,d)`" is uniform in the map.
5. **`P_m`** is defined over any commutative ring. This gives both the function on `ℤ²` and the polynomial (Lemma 4.1).
6. **Corrections** (NOTEBOOK): Theorem D(a) part 3 needs `m` odd; Lemma 4.1(b) needs `m ≠ 1`; the conjecture on p. 4784 is false.
7. **Out of scope**: the Appendix (homology of a knotted handlebody complement; an example), the list of surfaces on p. 4781, and
   Lemma 4.6 in full generality (quoted from Mordell; the two cases used are proved: `sq_le_one_of_mul_pred_eq_two_fourth`,
   `finite_sq_sub_one_eq_three_cube`).

## 3. Pinned statements

The statements of the scaffold (tag `scaffold-reviewed`) were frozen. The only later change is that the hypothesis `LefschetzHopf` was removed (M12).
The main results are those of `Main.lean`, `Zeta.lean` (`hasProd_lefschetzZeta`, `hasProd_zetaSeries`, `lefschetzZeta_mul_prod`), `TheoremA.lean`
(`dold_dvd`, `finite_fixedPoints_iterate`) and `Thue.lean` (`thue`).
