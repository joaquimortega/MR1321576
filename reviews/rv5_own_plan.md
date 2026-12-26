# Review 5: `blueprint/OWN_PLAN.md` (M13–M18)

Independent referee, 26 Dec 2026. Reviewed: the text of `OWN_PLAN.md`. `STATE.md` already changes two things (1b for every `W` homeomorphic to `figureEight`; one gauge `E(z,s) = πz + s(z-πz)` for items 1 and 2); that variant was tested too (see "Verified").
Paths: `TC/` = `TauCeti/`, `ML/` = `…/mathlib/Mathlib/`.

**Verdict: no ERROR. The mathematics is right, every formula was recomputed, all the results are true as stated.** Four statements should be strengthened or worded more carefully (W1–W4), five steps have something missing (G1–G5, all easy to repair), and the sizes of M15, M16, M18 are too small. Three parts have a cheaper route (R1–R3).

## WEAK STATEMENT
**W1 (2a, order of the quantifiers).** "For every `A` there are: a structure on `P`, `f`, a basis `b`" lets the structure and the basis depend on `A`. With `∃ b` after `A` the theorem says only that `f_{*1}` is *conjugate over ℚ* to `A`, which is weaker than "every integer matrix is the action on `H_1`". The proof gives more.
State: `∃` structure, `∃ b`, `∀ A, ∃ f, …`. Better: define `b` (classes of the two circles `c_±`) so that it is visibly the integral basis, or add that the `b_i` are the images of a basis of `H_1(P;ℤ)` (TC `handlebodyFirstHomologyBasis`, `LowDimTopology/Handlebody/FirstHomology.lean:274`, is the model).

**W2 (3, can be vacuous as written; "holes" are not said to give a manifold).** The statement is "for all disjoint open embeddings `e_i : ℝ² → S`" and "for all balls `e₁ e₂`" of the connected sum. Nothing says that such families exist. Add a companion: in a nonempty space charted on `ℝ²` there are, for every `k`, `k` open embeddings of `ℝ²` with disjoint images (`k` small balls in one chart; about 60 lines); then the five surfaces exist.
The definition of "with holes" itself is good (closed unit discs inside larger discs, so tame, and no loss of generality). But the paper says "compact *manifolds* of dimension 2 with homology (1)", and the plan proves only the homology of the space. Say so in the docstring. (a) is the only one tied to a manifold with boundary, through `P` in M15.
"Exactly five" is left out: agreed. Tau Ceti says itself that the classification is not available (`TC/KnotTheory/Cobordism/Basic.lean:61`, `TC/KnotTheory/SeifertSurface/Basic.lean:56`). README/NOTEBOOK must say that only "these five have the homology" is proved.

**W3 (4, the justification of the sets).** The statement is what p. 4781 says ("there are transversal maps … such that any `D` verifies `Per(f) = L_D`"), with the *printed* sets. By N-04 the printed `L_D` is not `{m : l(g^m) ≠ 0}` for `D = -1, -2`. The words "which are minimal sets of periods" are proved nowhere in the plan, and Theorem A does not give them (for even `m` it gives only `{m/2,m} ∩ Per ≠ ∅`).
The docstring must say: existence only, printed sets, minimality is quoted from [ALM]. Do not write "optimal" or "minimal" in the name or the README.

**W4 (1c, what is said about V and X).** The definition of `V` is right: `V` = image of the interior of the standard closed handlebody of genus 2 under an embedding of the *closed* handlebody. "Connected sum of two open solid tori" can only mean the boundary connected sum of Figure 1.1, "one of them knotted" is a condition on `h`, and all `h` are covered.
Weaker than the paper: the paper says that `X` is a compact 3-*manifold*; the plan proves "compact, with homology (1)". The plan admits this; the docstring and README must too, because the example is there to have a manifold to which Theorem A applies. Also add the (short) remark or lemma that some `h` exists (`ℂ × ℝ ≅ S³ \ {pt}`), otherwise 1c alone does not exhibit any `X`.
Lean detail: `h` is defined on the subtype, so `V = h '' {x | (x : ℂ × ℝ) ∈ interior (handlebody 2)}`, not `interior` in the subtype (that would be everything).

**2b, 2c: adequate.** `ForcesPeriod t d ∅` is false exactly when some `M`, `f` satisfy all its hypotheses, so `not_forcesPeriod_empty` *is* the non-vacuity, for every `(t,d)`. Condition: 2b must produce exactly the data that `ForcesPeriod` quantifies over: types in `Type`, `E` finite dimensional, `IsManifold I 1 M`, `CompactSpace`, `T2Space`, `HasHomologyOne`, `f : C(M,M)`, trace and determinant equal to casts `ℤ → ℚ`. The second half of 2c is equivalent to the first.

## GAP
**G1 (M13/M14, the cover is not a cover of the whole space).** `bijective_singularHomologyMap_inclusion_prod_neg` (`TC/AlgebraicTopology/Singular/MayerVietoris/Reduced.lean:354`) needs `U ∪ V = univ`. In 1a, `U₁ ∪ U₂ = S³ \ {p}`. Only the injectivity lemma has a version for a general union (`eq_zero_of_comp_reducedSingularHomologyFunctor_map_inclusion`, `Reduced.lean:242`), and the homology of `U_i` from `JordanBrouwer` is for subsets of `S³`.
Repair: state (MV1) for open `A`, `B` of a space `Y` with `A ∪ B = E`, `E` acyclic, and do the transport to `↥E` once, as TC does in the proof of that lemma. In (MV0) the second component of the TC map carries a minus sign; it does not change the bijectivity but it is in the term.

**G2 (M15 (i), two different types).** The structure of `scalarRegularSublevelChartedSpace` (`TC/Geometry/Manifold/RegularValue/Scalar/Sublevel/Basic.lean:488`) lives on `{x | Φ x ≤ 0}`, not on `planarSurface 2`; the two sets are equal, not definitionally. Either take `M := {z | Φ z ≤ 0}` in the statement and add `M = planarSurface 2` as a lemma (cheaper, recommended), or transport the charted space, the interior, the inclusion and its derivative.

**G3 (M16 (S1)–(S3), finite dimension).** The count needs `H_1(X\x)` finite dimensional, and (S2) and (S3) use (S1) again on the result, so finite dimension must be in the *conclusion* of (S1) and (S3). It follows from the same exact sequence. With `finrank` the count is false or meaningless without it.

**G4 (M16, the torus and the model space).** The plan does not say which type `T²` is. `Circle × Circle` is charted on a product model, not on `ℝ²`; TC computes the homology for `ι → TopCat.sphere 1` and `∀ i, AddCircle (p i)` (`TC/AlgebraicTopology/Singular/Torus/Basic.lean:175`, `Torus/AddCircle.lean:94`). Repair: state (S1)–(S3) for `[ChartedSpace E X]`, `finrank ℝ E = 2`, as TC's `isZero_singularHomology_of_noncompactSpace` does, and fix the type of the torus and its homeomorphism.
For (c) and (d) the charted space of the connected sum is needed: `ConnectedSum.chartedSpace` (`TC/Geometry/Manifold/ConnectedSum/Smooth.lean:110`), `t2Space` (`…/Basic.lean:671`).

**G5 (M14 (ii), continuity of `F`).** `E(z,s)` is continuous at `z = 0` only for `s` in bounded sets, and `s = 1-τ+τ/g` is unbounded near `W₀`. Add the sentence: off `W₀` `g > 0`, and near `(0,u)`, `u ≠ 0`, `g ≥ |u|/2`, so `s` is locally bounded. Also `|E - z| ≤ (s-1)|z|` is needed in the two *discs* as well as outside; it holds because `1-r ≤ |z|`. In Lean `z/|z|` breaks `fun_prop` at `0`: glue on the three closed regions minus `{0}` and treat `0` by the estimate.
"One exactly on the frontier" needs a proof too: `g < 1 ⟹` interior point, `g = 1 ⟹` not interior (TC's versions are private, about 60 lines in `TC/LowDimTopology/Handlebody/FundamentalGroup.lean:525-610`).

## Cheaper routes
**R1 (M18, case B): use `MvPolynomial.IsHomogeneous.finite_setOf_eval_eq`** (`TC/NumberTheory/DiophantineApproximation/Roth/BinaryForm.lean:258`: no squared linear factor over `ℂ`) instead of `finite_setOf_eval_eq_of_three_le_card_roots` (`:290`). Then the root at infinity and the substitution `Y ↦ Y+cX` are not needed.
Squarefree: if `(aX+bY)² ∣ G = αL₁^s - βL₂^s` then `∂_X G`, `∂_Y G` vanish at `p = (b,-a)`; `L₁`, `L₂` are independent, so `L₁(p) = L₂(p) = 0`, so `p = 0`. (The plan's substitution is correct and needed on its own route: if `μ ∈ ℚ` then `B(X,1)` has degree `s-1`, that is 2 roots for `s = 3`; for `s` even and `μ ∈ ℚ` also `B(0,1) = 0`, so exchanging the variables does not help.)

**R2 (M18, case A): no Selmer group over `ℚ`.** `Int.exists_dvd_and_eq_mul_pow_of_mul_eq_pow` (`TC/Data/Nat/Factorization/PowMul.lean:81`; example in `TC/NumberTheory/SuperellipticEquation/WorkedExamples.lean`). Multiply by `k^{s-1}`: `(k^{s-1}(y+c))·(y-c) = (kD)^s`, and a common prime divides `2ck`. So `k^{s-1}(y+c) = a u^s`, and with the factors exchanged `k^{s-1}(y-c) = b v^s`, `a`, `b` in a finite set of nonzero integers. Hence `a u^s - b v^s = 2c k^{s-1}`, and `finite_setOf_mul_pow_add_mul_pow_eq` (`BinaryForm.lean:305`) applies. No denominators.

**R3 (M16, dimension counts):** `finsum_finrank_singularHomology_mayerVietoris` (`TC/AlgebraicTopology/Singular/MayerVietoris/Finrank.lean:48`) gives the alternating sum of all dimensions once they are finite (G3) and the vanishing degrees are known. The injectivity argument of (S3) (`H_2(M#N) = 0`) is needed only for (c); in (d) only `dim H_1 - dim H_2` of `ℝP²#ℝP²` enters, by (S1), and that is the Euler count.
For the holes: `TauCeti.exists_inter_deformation_of_charts` (`TC/Topology/Homotopy/DeformationRetract.lean`) glues radial deformations in charts with disjoint sources; it is what (S2) needs.

**R4 (M15 (iv)–(v)).** `planarSurfaceHomotopyEquiv` is private (`Handlebody/FundamentalGroup.lean:253`), so the retraction has to be redone. The gauge of `STATE.md` gives it at once: `F_τ(z) = E(z, 1-τ+τ/m(z))` for `m(z) > 1`, identity on `P = {m ≤ 1}`. Use one gauge for M14 and M15.
Degrees by lifts: `ContinuousMap.circleDegree`, `Circle.joined_iff_circleDegree_eq`, `circleDegree_zpow` (`TC/AlgebraicTopology/UniversalCover/Circle/FreeLoop/Basic.lean:62-89`) give "homotopic to `ζ ↦ ζⁿ`". The plan says "TC: homotopic to `ζ ↦ ζⁿ`" without a name; this is the name.

**R5 (M17, derivatives).** Do not compute in the charts of `Circle`. The inclusion `ι : Circle → ℂ` has injective derivative; at a fixed point `ι ∘ g^m = G ∘ ι` gives `dι(dg^m v) = G'(z)·dι v` with `G'(z)` real (`D^m`, since `z^{D^m-1} = 1`; for `D = -1` conjugation changes the sign of `dι v`, `z = ±1`). So `dg^m = ` that scalar.

**No cheaper route for 1c.** `exists_deformation_frontier_handlebody` (`Handlebody/FundamentalGroup.lean:793`) looks like (i)–(ii), but its neighbourhood is existential and its core is a thick set (`boundaryWeight = 0`, height `0`), not the two circles, so 1a does not apply to it. The explicit formula of the plan is the right way; the proof in that file is a good model.

## REMARKS
1. (M14 (i)) Typo: the outer region is "`|z-1| ≥ 1` **and** `|z+1| ≥ 1`", not "`|z±1| ≥ 1`" with one sign.
2. (M14) `JordanBrouwer` is stated for `h : sphere (0 : E) 1 → sphere (0 : F) 1`; `Circle` is not that type syntactically. With `E = ℂ`, `finrank ℝ F = 4 = 1 + 2 + 1` the degrees are as in the plan.
3. (M15 (iii)) `F` is `C¹` only near `P` (the formula jumps on `Re z = ±1`, `|Im z| < 1/4`, inside the holes): do not define `F : ℂ → ℂ` and claim `ContDiff`.
4. (M15) `TP.P` is already the polynomial `P_m`; use another name for the surface.
5. (M17) `D = 1`: rotation; transversality holds because there is no periodic point. Say it in the docstring.
6. (Erratum) "X can be retracted to Y": already in N-13 (`NOTEBOOK.md:78`), correct. N-30, N-32 and "Not formalized" in N-05 must change at the end.
7. (Optional) p. 4781 also says that products with acyclic manifolds have the homology (1). For a contractible factor it is one line with homotopy invariance. Not in the job; mention it as left out.
8. The plan should be updated to the decisions of `STATE.md` before the statements are reviewed.

## Names checked (all exist; universes, coefficients and dimensions fit)
| Plan | Place |
|---|---|
| `bijective_singularHomologyMap_inclusion_prod_neg`, `eq_zero_of_comp_…_of_union_eq_univ` | `MayerVietoris/Reduced.lean:354`, `:202`; reduced hypotheses in degrees `n+1`, `n+2`; see G1 |
| Jordan–Brouwer | `AlgebraicTopology/Singular/JordanBrouwer.lean:187` (vanishing), `:205` (`≅` coefficients, degree `i` with `finrank F = i + finrank E + 1`) |
| `S³ \ {p}` acyclic | `Singular/Sphere.lean:202` |
| invariance of domain | `Singular/InvarianceOfDomain.lean:205` |
| `planarSurface`, `handlebody` | `LowDimTopology/Handlebody/Basic.lean:67`, `:148`; for `g = 2`: radius 3, centres `±1`, radius `1/2` ✓ |
| sublevel | `Sublevel/Basic.lean`: `:488`, `isManifold :668`, `contMDiff_subtypeVal :678`, `…_iff :690`, `:703`, `isInvertible_mfderiv :715`, `interior :748`; needs `I.Boundaryless`, `finrank = n+1` ✓ |
| `degree_toHomologicalOrientation_zpow_circle` | `Cohomology/Shriek/Circle.lean:68` |
| `singularHomologyMap_eq_degree_smul_id` | `Singular/LocalHomology/FlatCoefficients.lean:64` (coefficients flat over `ℤ`: `ℚ` ✓; compact connected, `Type`) |
| `isZero_singularHomology_of_noncompactSpace` | `Singular/LocalHomology/Noncompact.lean:327` (no countability assumption ✓) |
| `ConnectedSum` | `Geometry/Manifold/ConnectedSum/Basic.lean`; open pieces `isOpenEmbedding_inl/inr`, `range_inl_union_range_inr` ✓ |
| `ℝP²` over `ℚ` | `Cellular/RealProjective/Homology.lean:329` ✓ `(0,0)`; charts `Geometry/Manifold/Instances/RealProjectiveSpace.lean:35` |
| `finite_selmerGroup_of_numberField` | `RingTheory/DedekindDomain/SInteger/SelmerGroup/NumberField.lean:44`; membership `mk_mem_selmerGroup_iff` in `ML/RingTheory/DedekindDomain/SelmerGroup.lean` ✓ |

Not built in the store when I looked: `ConnectedSum/Smooth`, `RealProjective/Homology`, `Torus/FirstHomology`, `Data/Nat/Factorization/PowMul` (R2).

## Sizes (my estimates; not measured)
| Item | Plan | Estimate | Where the difficulty is |
|---|---|---|---|
| M13 | 150 | 200–250 | subtypes (G1), reduced versus unreduced degree 0 |
| M14 | 500 | 650–800 | continuity of `E`, frontier `= {g = 1}`, gluing through `h⁻¹` |
| M15 | 700 | 1100–1400 | `mfderiv` of iterates and conjugation by `dι`; `C¹` of a piecewise map; retraction of `ℂ\{±1}`; chain degree → `H_1(·;ℚ)` → `toMatrix` for `TP.homologyMap` |
| M16 | 700 | 900–1200 | nested subtypes in (S2); identifying `U ∩ V` in the quotient `ConnectedSum`; existence of the balls (W2) |
| M17 | 400 | 400–500 | derivative (R5); realistic |
| M18 | 350 | 500–700 with R1, R2 | valuations on `𝓞 K`, building the integer form `B` as an `MvPolynomial` |

All items are far below the limit of 3000 lines. With a limited week, M17 and M18 are independent of the rest and the cheapest per result; M16 is the first candidate to be cut (the order, however, is the owner's).

## Verified, and how
*Read:* pp. 4780, 4781, 4804, 4805 (images), Lemma 4.6 in `lef5.tex:1353`, `Defs.lean`, N-04, N-05, N-13, N-30, N-32, the TC sources above.

*Numerically* (python3; scripts in `(scratch) `):
- M14 (`m14.py`, `F_and_mobius.py`): 400,000 points: `0 ≤ m ≤ 1` on `P`, `m = 1` on `∂P`, `E` stays in `P` and in its region, `|m(E) - s m| < 1e-15`; `F` stays in the handlebody, `g(F_τ) = s g`, `g(F_1) = 1`. Continuity (`m14b.py`): the largest jump for steps `1e-5, 1e-7, 1e-9, 1e-11` was `1e-2, 2e-4, 4e-5, 6e-6`: it tends to `0`, slower than linearly near `z = 0`. So `E` is continuous, not Lipschitz, there.
- Gauge of `STATE.md` (`gauge.py`), on `ℂ \ {1,-1}`, `s ≥ 0`: `π` lands on the two circles, `m(E) = s m`, `π(E) = π`, `P = {m ≤ 1}`. ✓
- M15 (`m15.py`): for 60 random matrices with entries in `[-4,4]` the winding numbers of `u_i f c_j` are exactly `a_ij` (signs included). `|Im w(x)|` when `w(f(x)) ≠ 0` was never below `36` (bound of the plan `11.3`). For five matrices, `Σ sign det(1 - df^m) = 1 - trace A^m` for `m = 1, 2`, an independent check of the signs of the degrees against Lefschetz–Hopf.
- M17 (`m17.py`): the exact periods up to 10 for `2 ≤ |D| ≤ 6`: all, except `2` for `D = -2`. `D = -1`: no other periodic points for `n ≤ 8`, derivatives `-1/3`, `-3`.
- M18 (`m18.py`): the degree drop of `B(X,1)` for rational `μ`, repaired by the substitution; no multiple roots.

*By hand only:* the gluing in M14 (iii); in M15 `d(f^m)`, `det(1-L) = 1 - Im W`, the cyclic product, the constants (`|cos ψ| > 0.96`, `min(σ,1-σ) ≤ s'/2`), the homotopies by segments, the conjugation by `dι`; all exact sequences and counts of M16 (`2, 2, 2, 2, 2`, and `3` for the printed surface); `D ∈ {1,0}` in M17; in M18 the reduction, `s ∣ v_𝔭(y+θ)`, the choice of `N`, `2a(Nξ) ∈ ℤ+ℤθ`, the coefficient of `θ`, and that the finite set of `(u,v)` gives finitely many `(t,D)`.
Nothing was compiled.

---

# Item 1, Lean statements

26 Dec 2026. Reviewed: `Topology/OpenCover.lean`, `Planar/Gauge.lean`, `Appendix/Wedge.lean`, `Appendix/Handlebody.lean` (statements and docstrings; proofs are `sorry`). Read only, nothing compiled.

**Verdict: all the statements are true exactly as written, and the two public theorems say what the Appendix says (more generally: every embedding). No ERROR, no GAP. One docstring to correct (S1), four small remarks.**

**S1 (docstring of `hasHomologyOne_compl_handlebody`, WEAK/IMPRECISE).** "That `X` is a manifold with boundary (true for smooth `h` …)". `handlebody 2 = P × [-1,1]` has edges (`∂P × {±1}`), so for smooth `h` `X` has re-entrant edges: it is a *topological* manifold with boundary, but not a `C¹` manifold with boundary in the sense of the paper before the edges are rounded.
Write "a topological manifold with boundary (true for smooth `h`, …)". Also "any of the two tori can be knotted" → "either torus, or both, can be knotted".

**Remarks**
1. `bijective_homology_inter_prod`: the docstring says `H_1`; the statement is for `H_{n+1}`, every `n`. Correct the docstring.
2. `hasHomologyOne_inter`: `hne` is redundant (`A`, `B` are nonempty because `H_1 ≠ 0`; if they were disjoint, the acyclic, hence path connected, `A ∪ B` would be a union of two disjoint nonempty open sets). Harmless in a lemma. Removing it moves the nonemptiness argument here from `hasHomologyOne_compl_of_circles`.
3. `stretch`: the docstring ("with gauge `s * gauge z`") holds only under the hypotheses of `gauge_stretch`; say so.
4. `figProj`, `gauge`, `stretch` have no `@[expose]`, so other files can use only the lemmas. This is enough for M14 (ii) and for the retraction `ℂ∖{±1} → P` in M15. `figureEight` is exposed, as it must be, since it is in a public statement. For the comparator, the challenge file needs `figureEight`, `Sphere3`, `TauCeti.planarSurface` and `TauCeti.handlebody`.

**Checked, one by one**
- `HasCircleHomology`: the empty space is excluded by `finrank_one`. `isZero` at `k = 0` is TC's `reducedSingularHomologyFunctor … 0 = ker ε`, so together they give path connected. In degree 1 reduced and ordinary homology are the same functor.
- `hasHomologyOne_inter`: degree 0: `H̃_0(A∩B)` injects into `0`, and with `hne` `finrank H_0 = 1` (without nonemptiness TC's reduced `H_0` of the empty space is also `0`, so this is where it is used); degree 1: `1 + 1`; `k ≥ 2`: `0`. `bijective_homology_inter_prod` is also true if some of the sets are empty; the sign of the TC lemma is removed correctly.
- `of_homotopyEquiv`: true.
- `figProj`, `gauge`, junk values: `z = 1`, `-1` (division by `0`) are outside `puncturedPlane`; `z = 0` falls in the *first* branch (`‖0-1‖ = 1 ≤ 1`), so `‖z‖ = 0` never occurs in the third; `3 - 2|re z|/‖z‖ ≥ 1`. The two closed discs meet only in `0`, where both formulas give `figProj = 0`, `gauge = 0`. On `‖z∓1‖ = 1` the third formula agrees (`‖z‖² = 2|re z|`). So the order of the `if`s does not matter and both functions are continuous.
- `stretch_one`, `stretch_zero`: identities for all `z`, also `±1`.
- `gauge_nonneg`, `gauge_eq_zero_iff`, `figProj_mem`, `figProj_of_mem`: true (outside both discs `‖z‖² > 2|re z|` strictly).
- `stretch_mem`, `gauge_stretch`: in a disc `‖stretch z s - c‖ = 1 - s(1-‖z-c‖) = 1 - s·gauge z/2`, positive exactly when `s·gauge z < 2`, and `≥ ‖z-c‖ > 0` when `s ≤ 1`; so the hypothesis `s ≤ 1 ∨ s * gauge z < 2` is right and sharp in the discs (outside it is not needed). `s = 0` included. The case `stretch z s = 0` gives `0 = 0`.
- `mem_planarSurface_two_iff`: radius `2+1`, centres `2k+1-2 = ∓1`, holes of radius `1/2`: true; `gauge (±1) = 2`, so the first condition on the right is even redundant.
- `hasCircleHomology_compl_range`, `hasHomologyOne_compl_of_circles`: true (`finrank ℝ⁴ = 1 + 2 + 1`).
- `hasHomologyOne_compl_figureEight`: for every `W ⊆ S³` homeomorphic to the figure eight (compactness is automatic). This is `H_q(S³∖W)` of p. 4805, without the hypothesis that one circle is knotted.
- `hasHomologyOne_compl_handlebody`: the interior is taken in `ℂ × ℝ`, as it should be; continuous + injective on a compact space = embedding. This is `H_q(X)` of p. 4805. `exists_embedding_handlebody` is true and removes the vacuity.

Numerically (`lean_gauge.py`, literal transcription of the definitions, 600,000 points, `s` up to `1.999/gauge z`): all of the gauge lemmas hold up to rounding.

---

# Item 2, Lean statements

26 Dec 2026. Reviewed: `Topology/CircleDegree.lean`, `Realization/{Planar,Map,Action,Main}.lean` (statements and docstrings, proofs are `sorry`). Read only, nothing compiled.

**Verdict: all the statements are true exactly as written, helpers included. No ERROR, no GAP. W1 (order of the quantifiers) is corrected. Two docstrings to adjust, four remarks.**

**Docstrings of `exists_isTransversal_toMatrix`**
- D1. "with *its* structure … (*the one* for which …)": the theorem says that *a* structure with these properties exists. Uniqueness is true (the inclusion is a local diffeomorphism up to the boundary) but it is neither stated nor proved. Write "with a structure of `C^∞` manifold with boundary for which …, the same for all `A`".
- D2. "the basis given by the circles": in Lean `b i = holeCircleMap i g` for *some* `g`, which is automatically `≠ 0` but need not be an integral generator. Nothing is lost: another `g` multiplies both basis vectors by the same number and the matrix does not change. So this is the matrix in the integral basis. Say it in one sentence, otherwise a reader may think that it is only a rational statement.

**Answers**
1. *`Realization/Map.lean`.* `turnsRight_eq_one_or`, `planarMap_mem_figureEight`, `norm_…` hold for every `z ∈ ℂ` (`Im z ≤ 0 ⟹ step(4 Im z) = 0`; `Im z ≥ 0 ⟹ step(4 Im z + 1) = 1`, and `turn n 1 = 1`). `step` is `C¹` at `0` and `1` (both one-sided derivatives are `0`).
   *Lines `Re z = ±1`:* a point of `holedDisc` there has `|Im z| ≥ 1/2`; for `|Im z| > 1/4` both steps are `0` or `1`, so `planarMap A = 0` near the point. *Boundary of `holedDisc`:* `planarMap` is defined by the same formula outside, so `ContDiffAt` (a full neighbourhood in `ℂ`) is true there too. It is false only on `Re z = ±1`, `|Im z| < 1/4`, which is inside the holes.
   *`slope`:* `fderiv` has the junk value `0` only at such points. In `im_slope_eq_zero_or` it is evaluated at `z ∈ holedDisc` and at `planarMap A z ∈ figureEight ⊆ holedDisc`, so junk never enters. Bound of the paper proof: `(9/10)·4π > 11`.
2. *`exists_isManifold_holedDisc`.* True, and each clause is a TC theorem for `I = 𝓘(ℝ, ℂ)`, `n = 1`, `m = ∞` (`TC/Geometry/Manifold/RegularValue/Scalar/Sublevel/Basic.lean`): `isManifold :668`, inclusion `:678`, `isInvertible_mfderiv :715` ("at every point, also on the level": right at the boundary, where `mfderiv` is `fderivWithin` on the half plane, which has unique derivatives), `interior :748`.
   The last clause is `contMDiffOn_subtypeVal_comp_…_iff :703` with `t = univ`, `J = 𝓡∂ 2`, `X = holedDisc`, `k = 1 ≤ ∞`, direction `→`. To input: `0` is a regular value of `holedDiscFn`.
   Set equality: prove it for a set variable `S` with `h : {z | holedDiscFn z ≤ 0} = S`, `subst h`, and apply it to `setOf_holedDiscFn_le`. No transport of structures is needed.
3. *`isTransversal_of_eq_planarMap`.* The hypotheses are enough. `C¹`: `hlift`, `hι`, `contDiffAt_planarMap`. Interior: `hint`, `planarMap_mem_figureEight`, `figureEight_subset_…_lt`. Derivative: `ι ∘ f^m = (planarMap A)^m ∘ ι` on all of `holedDisc`, by induction from `hf`; all the points `x_k` are in `holedDisc`, so the chain rule applies; at `f^m x = x`, `mfderiv f^m x` is conjugate to `fderiv (planarMap A)^m x` by the invertible `mfderiv ι x`, and `LinearMap.det_conj` gives the determinant. It is not needed for this that `x` is interior. `hι` with exponent `1` would be enough.
4. *`exists_isTransversal_toMatrix`.* One structure, one `g`, one basis, then `∀ A, ∃ f`: this is what is claimed. Not vacuous (`b` exists by `exists_basis_holeCircle`). `toMatrix b b φ i j` is the `i`-th coordinate of `φ (b j)`, so the images are the *columns*. About the hole at `1` (row `0`) `f - 1 ≃ -turnsRight`, with `A 0 0` turns on the circle `j = 0` and `A 0 1` on `j = 1`; about `-1` (row `1`) `turnsLeft`, `A 1 0`, `A 1 1`. Right, not transposed. (`check.py` tests exactly `W[i,j] = A[i,j]`.)
5. *`ForcesPeriod.nonempty`.* True for all `t`, `d`, `A`. Everything is in `Type`: `E = EuclideanSpace ℝ (Fin 2)`, `H = EuclideanHalfSpace 2`, `M = holedDisc` (compact and Hausdorff as a closed bounded subset of `ℂ`), `IsManifold … 1` from `∞`. For `A = ∅` it is exactly that the hypotheses of `ForcesPeriod` can be satisfied. In `exists_isTransversal_trace_det` the casts `ℤ → ℚ` are the same as in `Defs.lean`.
6. *`homologyMap_circle`.* `circleDegree` = (θ(1) - θ(0))/2π for a lift of `t ↦ f(e^{2πit})` (`TC/Topology/Circle/FreeLoop.lean:95`, `Topology/Circle/Degree.lean:186`), so `ζ ↦ ζⁿ` has degree `n`. For a self-map the same generator is used in source and target, so the sign does not depend on the orientation. True, also for `n = 0`.
   `finrank_homology_circle`, `exists_basis_holeCircle`, `hasHomologyOne_holedDisc`: true.

**Remarks**
1. `planarMap`: the docstring "acts on `H_1` as the matrix `A`" holds for its restriction to `holedDisc`; on `ℂ` it is not continuous. One word is enough.
2. `ForcesPeriod.nonempty`: add to the docstring that for `A = ∅` this says that there is a transversal map with every pair `(t, d)`.
3. `holedDiscFn` and the clause on the interior are not in the public theorem; this is fine, as `IsTransversal` uses the manifold interior.
4. For the comparator: `holedDisc`, `holeCircle` (with `holeCircle_mem`), `holeCircleMap` and `Homology` are the only project definitions in the public statement.

**What `check.py` did not cover, checked here** (`item2.py` in `(scratch) `, literal transcription; `check.py` was also run again, same results as reported)
- Finite differences in *both* directions at 160,000 points of the circles `|z| = 3`, `|z∓1| = 1/2`, of the lines `Re z = ±1` (and at `±1e-6` from them), and at the junctions `Im z = 0, ±1/4`: `∂_x = 0` and `∂_y = slope` up to `2.4e-3`, which is the expected `O(h)` error at a jump of the second derivative for entries up to 8.
- Signs and transversality against Lefschetz–Hopf: for `(0,-1;1,1)`, `(0,1;1,0)`, `-I`, `(1,1;-1,0)`, `(0,2;-1,0)` (non-real eigenvalues, negative determinant, nonsymmetric) and `m = 1, 2, 3`, the sum of `sign det(1 - df^m)` over the fixed points found is `1 - trace A^m` in the 15 cases.

---

# Item 3, Lean statements

26 Dec 2026. Reviewed: `Surfaces/{Puncture,Holes,Sum,Main}.lean` (statements and docstrings, proofs are `sorry`). Read only, nothing compiled; checked by hand and by reading the Tau Ceti and Mathlib sources, no numerical experiment.

**Verdict: all the statements are true exactly as written, helpers included. No ERROR, no GAP. One correction of my own plan review (R3, second part), four small remarks.**

**Correction of R3.** I wrote that `exists_inter_deformation_of_charts` "is what (S2) needs". That is wrong: it does not apply as it is (question 3). Use `Topology.IsOpenEmbedding.exists_deformation_of_preimage`, same file, line 363.

**1. Truth of the statements**
- *Truncated subtraction: never happens.* For `X` connected, Hausdorff, of dimension 2, and `x ∈ X`: `0 = H_2(X\x) → H_2(X) → H_1(punctured disc) = ℚ` is exact, so `b₂ ≤ 1`. Hence `b₁ + 1 - b₂`, `b₁ + t.card - b₂` (`t` nonempty), `b₁ + k - b₂` (`0 < k`) and `a + b + 1 - c` are true subtractions. A proof with `omega` needs `b₂ ≤ 1` (or the additive form `b₁' + b₂ = b₁ + 1`) as an intermediate fact.
- *`X` not compact:* then `b₂ = 0` and the formulas hold. Example: `ℝ² # ℝ²` is an open annulus, `0 + 0 + 1 - 0 = 1`.
- *`connSum`:* `H_1(U)`, `H_1(V)` have dimensions `a+1-c`, `b+1`, and `H_1(U∩V) = ℚ` injects into `H_1(V)` as `H_2(Y) = 0`; so `(a+1-c) + (b+1) - 1`.
- *`HasBetti.hasHomologyOne`:* degree 0 from connected and charted, so path connected; degree 2 from `finite_two` and `finrank = 0`; `k ≥ 3` from `isZero_singularHomology_of_lt`. `finite_two` is really needed here.
- *`connectedSpace_compl_singleton`:* T2, connected and charted come from the `variable` line. The complement is nonempty as `x` is not isolated.
- *`exists_disjointDiscs`:* `k` small disjoint balls inside one chart; T2 is not needed; `k = 0` is trivial.
- *`hasHomologyOne_withHoles`, `withHoles`:* the centres `e i 0` are distinct because the images are disjoint, so the set of centres has `k` elements.
- *`isSurface_connSum`* has no hypothesis on the dimension of `E`, and needs none.

**2. `GlueRel`, `ConnSum`.** Same gluing as Tau Ceti: `inversion 0 1 v = (1/‖v‖)² • v = (‖v‖²)⁻¹ • v`, and the direction (`X` left, `v` in `e₁`, inverted in `e₂`) is the same as in `ConnectedSum.inl_eq_inr_iff`. The two disjoint unions have the same points and topologies and the relations correspond, so the quotients are homeomorphic for *arbitrary* maps `e₁`, `e₂`. T1 is needed only to be able to state the Tau Ceti side.

**3. `DisjointDiscs.nonempty_homotopyEquiv`.** True with T2 only, `X` neither compact nor charted, `k = 0` included (both sides are `X`). `withHoles e` contains the unit circles, as it must: the retraction is `e_i v ↦ e_i(max(1, 1/‖v‖) v)`.
- `exists_inter_deformation_of_charts` cannot be used as it is. It wants a retraction of the *whole* model space onto `Q i`, and a compact `C i` containing the paths of all the points that move. With model `ℝ²` there is no retraction onto `{‖v‖ ≥ 1}`; with model `ℝ² \ 0` the points that move, `0 < ‖v‖ < 1`, are in no compact subset.
- `exists_deformation_of_preimage` fits: `j : Fin k × Plane → X`, `j (i,v) = e i v`, an open embedding by `DisjointDiscs`; `S` = complement of the centres, `T = withHoles e`, `s = {v ≠ 0}`, `t = {‖v‖ ≥ 1}`, `V` = complement of `⋃ i, e i '' closedBall 0 1`. `V` is open (a finite union of compact sets in a T2 space), it contains `S \ range j`, and `S ∩ V ⊆ T`. `H` is the segment from `max(1, 1/‖v‖) v` to `v`. The result is a retraction with `HomotopyRel`, from which the `HomotopyEquiv` follows.

**4. `hasHomologyOne_surfaces`.** All five parts are correct, and for all discs, as the docstring says:
- `S²`, 3 holes: `0 + 3 - 1 = 2`; `T²`, 1 hole: `2 + 1 - 1 = 2`;
- `ℝP² # ℝP²` has `(1, 0)`, so the triple sum has `1 + 0 + 1 - 0 = 2`, and one hole gives `1 + 1 - 0 = 2`;
- `ℝP²`, 2 holes: `0 + 2 - 0 = 2`.

Not vacuous. `exists_disjointDiscs_surfaces` with `k = 3, 1, 2` covers (a), (b), (e). With `k = 1` its third part gives `e₁`, `e₂`, `e₄`, and its last part, for every such `e₁`, `e₂`, gives a disc in `ConnSum e₁ e₂`: this is `e₃` for the triple sum and `e` for (d).

**5. `finrank_homology_rp2_three_holes`.** `0 + 3 - 0 = 3`. As `3 ≠ 0` the space is finite dimensional, and `3 ≠ 2` contradicts `HasHomologyOne`. It refutes the printed item.

**6. Models.** Right: `S²` in `EuclideanSpace ℝ (Fin 3)`, `Circle × Circle`, `ℙ ℝ (Fin 3 → ℝ)` with the topology of Mathlib (`Mathlib/Topology/Algebra/Projectivization.lean:47`), which is the one used in the homology theorems of Tau Ceti (`N = 2`).

**Remarks**
- r1. Docstring of `exists_disjointDiscs_surfaces`: say that `k = 1` gives the discs of the connected sums, including `e₃` in `ConnSum e₁ e₂`.
- r2. The docstring of `finrank_homology_rp2_three_holes` says "does not have the homology (1)". Optional: add `∧ ¬ HasHomologyOne (withHoles e)`, one line, and the statement says it literally.
- r3. Compactness is not stated anywhere (the paper's surfaces are compact). The docstring is honest, only homology is claimed. If wanted, `CompactSpace (withHoles e)` is cheap (closed in a compact space); for the triple sum it needs one more argument.
- r4. For the comparator: `Plane`, `DisjointDiscs`, `withHoles`, `GlueRel`, `ConnSum` with its topology instance, `Sphere2`, `Torus2`, `RP2`, `HasHomologyOne` and `Homology` are the definitions in the public statements.

**For the proofs**
- `hasBetti_rp2`: `finrank = 0` alone does not give `Module.Finite`. `H_1 ≃ ℚ ⧸ ℚ∙2` by `singularHomologyProjectivizationLinearEquivOfOdd`, which is finite as a quotient; `H_2` is zero by `isZero_singularHomology_projectivization_of_even`. Both in `TC/AlgebraicTopology/Cellular/RealProjective/Homology.lean`.
- `ℝP²` is Hausdorff and connected: I found no `T2Space` or `ConnectedSpace` instance on `ℙ ℝ _`, but Tau Ceti has `RealProjectiveSpace.instT2Space` and `instPathConnectedSpace` (`TC/AlgebraicTopology/UniversalCover/RealProjective/Basic.lean`), to be moved by `homeomorphProjectivization` (`…/RealProjective/Projectivization.lean:102`).
- `T²` is charted on a `ModelProd`; to have a normed space `E` of dimension 2 an `inferInstanceAs` to the product will probably be needed (not compiled).

---

# Item 4, Lean statements

26 Dec 2026. Reviewed: `CircleMaps/{Power,Small,Main}.lean` (statements and docstrings, proofs are `sorry`), `Defs.lean`, and p. 4781 of the scanned offprint. Read only, nothing built.

**Verdict: all the statements are true exactly as written, helpers included. No ERROR, no GAP. One docstring attributes to the paper something that it does not say (D1), one is imprecise (D2); three remarks.**

**Docstrings**
- D1. `exists_circle_map`: "that these sets are the smallest possible for the degree `D` is quoted in the paper from the literature". The paper does not say this. It says that `L_D = {m : l(g^m) ≠ 0}` is the printed list, that "the results obtained from Theorem A are optimal", and that "there are transversal maps on the circle such that any `D ∈ ℤ` verifies `Per(f) = L_D`, see again [ALM]". So what is quoted from [ALM] is the *existence*, which is exactly what is proved here. Proposal: "The paper quotes this existence from [ALM]. That every map of degree `D` has at least these periods is also known, but it is neither stated in the paper nor proved here." The same sentence is in the plan (M17, Statement 4).
- D2. `circlePeriods`: "The set of periods that the paper gives … for the maps of degree `D`" reads as if every map of degree `D` had these periods. Write: "The set `L_D` printed on p. 4781 of the paper".

**1. Truth of the statements**
- `isTransversal_circle`: question 2.
- `isTransversal_circlePow`: with `G z = z^D`, `G^[m] z = z^(D^m)`; at a fixed point the derivative is `D^m · z^(D^m-1) = D^m ≠ 1`. For `D < 0`, `G` is holomorphic near the circle.
- `homologyMap_circlePow`: true for all `D`, also `0`, `±1`.
- `periods_circlePow`: `m = 1` by `z = 1`. For `m ≥ 2` a root of unity of order `N = |D^m - 1|` works, unless `N ∣ D^k - 1` for some `0 < k < m`; this needs `|D|^m - 1 ≤ |D|^k + 1`, impossible for `|D| ≥ 3`, and for `|D| = 2`, `m ≥ 3`; `D = 2`, `m = 2`: `3 ∤ 1`. For `D = -2`, `m = 2`: `z⁴ = z` gives `z³ = 1`, so `z^(-2) = z`, and `2` is not a period.
- `exists_circle_map_one`: `exp(im) ≠ 1` for `m ≥ 1`; transversality is empty, no fixed points of the iterates. `exists_circle_map_zero`: derivative 0, `det(1 - 0) = 1`; a periodic point is the constant, so the periods are `{1}`; `g_{*1} = 0` through a point.
- `exists_circle_map_neg_one`: question 3.
- `exists_circle_map` follows from the others: `circlePeriods D` is `∅`, `{1}`, `{1}` for `D = 1, 0, -1`, and the set of `periods_circlePow` for `|D| ≥ 2`.

**2. `isTransversal_circle`.** The hypotheses give the three clauses.
- `contMDiff`: `ι ∘ g = G ∘ ι` on the circle, with `G` of class `C¹` over `ℂ`, so over `ℝ`, at its points; then `ContMDiff.codRestrict_sphere`.
- `range_subset`: no boundary.
- `det_ne_zero`: `deriv G^[m] z` is a true derivative. By `hG` the whole orbit `z, G z, …` of a point of the circle stays on the circle, and `G` is differentiable at each of its points; the chain rule gives `HasDerivAt G^[m] (∏ G'(z_j)) z`. The values of `G` elsewhere do not matter.
- `ι ∘ g^m = G^[m] ∘ ι` on the whole circle, so `(G^[m])'(z) · dι(v) = dι(d(g^m) v) = λ · dι(v)`. As `dι` is injective (`mfderiv_coe_sphere_injective`) and `v ≠ 0`, `(G^[m])'(z) = λ` as complex numbers; in particular it is real. So `deriv G^[m] z ≠ 1` is *equivalent* to `λ ≠ 1`, that is to `det(1 - d(g^m)(z)) = 1 - λ ≠ 0`. No hypothesis is lost.

**3. Degree -1.** Same map as in the plan: `h(z) = (z+1/2)/(1+z/2) = (1+2z)/(2+z)` has modulus 1 on the circle, so `conj h = 1/h = (2+z)/(1+2z)`. The pole `-1/2` is not on the circle. `g(z) = z ⟺ z² = 1`; `g'(z) = -3/(1+2z)²`, so `g'(1) = -1/3`, `g'(-1) = -3`. With `w = (z-1)/(z+1)`, `g` is `w ↦ -w/3`, so `g^m` fixes only `w = 0, ∞`, that is `z = ±1`, for every `m ≥ 1`; the derivatives there are `(-1/3)^m`, `(-3)^m`, never 1. Degree: one pole and no zero inside, so `-1`. Check with Lefschetz–Hopf: `L(g) = 1 - (-1) = 2`, two fixed points of sign `+1`.

**4. The list.** `circlePeriods` is the printed list for every `D` (read on the scan; this passage is not in `lef5.tex`): `∅` for `1`; `{1}` for `-1, 0`; `ℕ \ {2}` for `-2`; `ℕ` otherwise, with `ℕ` the positive integers. The last sentence of the docstring is right: by `circle_eq_zero_iff` the sets `{m | l(g^m) ≠ 0}` are `{1, 2}` for `D = -1` and all `m ≥ 1` for `D = -2`, and they agree with the list for the other `D`.

**5. Degree.** Yes. `H_1(S¹; ℚ)` has dimension 1 (`finrank_homology_circle`), so `D` is determined by `homologyMap g 1 = (D : ℚ) • id`; and by `homologyMap_circle` this is the same as `g.circleDegree = D`. It is also the form that the paper uses (`L(g^m) = 1 - D^m`).

**Remarks**
- r1. Optional: one sentence in the docstring of `exists_circle_map`, "as `H_1(S¹; ℚ)` has dimension 1, this determines `D`".
- r2. The three statements in `Small.lean` only say that some `g` exists; their docstrings describe the witness (rotation, constant, Möbius map). They are helpers, so this is enough.
- r3. For the comparator the only new definition is `circlePeriods`; the others are in `Defs.lean`.

**For the proofs (degree -1).** To avoid `w = ∞`: `|g z - 1| = |z-1| / |1+2z|`, `|g z + 1| = 3|z+1| / |1+2z|`. By induction there is `c > 0` with `|g^m z - 1| = c|z-1|`, `|g^m z + 1| = 3^m c|z+1|`. If `g^m z = z` and `z ≠ ±1`, then `c = 1` and `3^m c = 1`, a contradiction. The derivatives at `±1` come from `HasDerivAt.iterate`.

**Numerical check** (`(scratch) item4.py`, 40 digits): `conj h = g`, `|g| = 1` and `w ↦ -w/3` at 997 points of the circle up to `1e-36`; the derivatives of `g^m` at `±1` for `m ≤ 6`; for `D ∈ {-4,-3,-2,2,3,5}`, `m ≤ 4`, at 153 fixed points, the real derivative in the angle is the complex derivative and is `D^m`; the periods for `2 ≤ |D| ≤ 9`, `m ≤ 12` agree with `circlePeriods`.

---

# Item 5, Lean statements

26 Dec 2026. Reviewed: `Mordell/{Square,Selmer,QuadraticForm,Main}.lean` (statements and docstrings, proofs are `sorry`), and Lemma 4.6 on the scan (p. 4801) and in `lef5.tex`. Read only, nothing compiled: the names below were read in the sources, the route was not tested in Lean.

**Verdict: all the statements are true exactly as written, helpers included, and they imply the main theorem. No ERROR, no GAP. Four remarks and one recommendation: take `K = QuadraticAlgebra ℚ a 0`.**

**1. Truth of the statements**
- `finite_sq_sub_sq_eq`: true. The solutions `y = ±c`, `D = 0` are included and are finitely many.
- `exists_finset_eq_mul_pow`: true.
  - `y² ≠ a` gives `y ± θ ≠ 0`, `k ≠ 0` and `D ≠ 0` (as `s ≠ 0`). `θ ≠ 0` as `a ≠ 0`, and `θ` is integral. `θ ∈ ℚ` changes nothing. For `s = 1` the Selmer group is trivial and the statement too.
  - `ha` is needed: with `a = 0`, `k = 1`, `s = 2` every `y` is a solution (`D = y`), and `y` is not a square up to finitely many factors.
  - One `N` for all `μ`: choose `N` with `N μ⁻¹` integral for all the `μ` of the finite set. Then `N^s μ⁻¹ = N^(s-1) (N μ⁻¹)` is integral, `(Nξ)^s = N^s μ⁻¹ (y+θ)` is integral, so `Nξ` is integral.
- `finite_mul_add_eq_mul_pow`: true for every `μ ≠ 0`, also rational.
  - Let `L ≥ 1` be an integer with `Lμ = e + fθ`, `e, f ∈ ℤ`; `2aξ = u + vθ` with `u, v ∈ ℤ`. Write `(e+fθ)(X+θY)^s = A + θB` with `A, B ∈ ℤ[X,Y]` homogeneous of degree `s`. Then `B(u,v) = L m (2a)^s ≠ 0` and `A(u,v) = L m (2a)^s y`.
  - `2θB = ν(X+θY)^s - ν'(X-θY)^s` over `ℂ`, `ν = e+fθ`, `ν' = e-fθ`, `νν' = e² - af² ≠ 0` because `a` is not a square. So `B` has no squared linear factor. If `μ` is rational, `ν = ν'`: nothing changes. The coefficients of `B` are integers, no further denominators.
  - `m ≠ 0`, `s ≥ 3`, `ha` and the integrality of `ξ` are used.
- `finite_sq_sub_eq`, `finite_quadratic_eq_mul_pow`: true (question 2).

**2. The helpers imply the theorem.** `y = 2αt+β`, `Δ = β²-4αγ`, `k = 4αδ ≠ 0`: `y² - Δ = k D^s`, and `(t,D) ↦ (y,D)` is injective. If `Δ = c²`, then `c ≠ 0`: `finite_sq_sub_sq_eq`. If `Δ` is not a square: `finite_sq_sub_eq`, where `y² ≠ a` is automatic; `exists_finset_eq_mul_pow` gives `M`, `N`, and `finite_mul_add_eq_mul_pow` with `m = N^s` gives finitely many `y` for each `μ ∈ M`; then `|D| ≤ |k D^s| = |y² - a|`.

*Interface.* `finrank ℚ K = 2` with `θ² = a` is right (`θ ∉ ℚ`, so `K = ℚ(θ)`). **Recommended field, for `a` of any sign: `K = QuadraticAlgebra ℚ (a : ℚ) 0`, `θ = ω`.** With `haveI : Fact (¬ IsSquare a) := ⟨ha⟩` all the instances should be found by themselves:
- `Fact (¬ IsSquare (a : ℚ))`: `Rat.instFactNotIsSquareIntCast` (`TC/NumberTheory/NumberField/QuadraticAlgebra.lean`); then `Fact (∀ r, r^2 ≠ a + 0*r)` and `Field`: `ML/Algebra/QuadraticAlgebra/Basic.lean:660`, `:644`;
- `NumberField`: `QuadraticAlgebra.instNumberField` (`TC/NumberTheory/NumberField/QuadraticAlgebra.lean:36`);
- `ω² = a`: `omega_pow_two_eq_add` (`Basic.lean:88`); `finrank_eq_two` (`Defs.lean:402`).

Elements are pairs `⟨re, im⟩`, so "compare the coefficients of `θ`" is `congrArg im`, with no basis and no linear independence. **I would restate `finite_mul_add_eq_mul_pow` for this `K` before freezing it**: it is used only there. If the general statement is kept, transport by `QuadraticAlgebra.lift ⟨θ, _⟩` (`Basic.lean:131`), which is bijective because it is injective and both sides have dimension 2 (about 20 lines).

**3. Lemma 4.6.** Exactly the statement of the paper (p. 4801): `α, β, γ, δ ∈ ℤ`, `αδ ≠ 0`, `β² - 4αγ ≠ 0`, `s ≥ 3`, finitely many integer solutions `(t, D)`. No hypothesis is added or lost.

**4. Routes**

*Shared lemma.* If `Y ⊂ ℤ` is finite, `k ≠ 0`, `s ≠ 0`, then `{p | p.1 ∈ Y ∧ p.1^2 - a = k * p.2^s}` is finite: it is in `⋃ y ∈ Y, {y} × [-|y²-a|, |y²-a|]`. So in both cases only the `y` have to be bounded.

*Square.* Follow `TC/NumberTheory/SuperellipticEquation/WorkedExamples.lean` (`finite_setOf_pow_three_eq_two_mul_mul_sub_three`), it is the same proof.
1. `(k^(s-1)(y+c))·(y-c) = (kD)^s = (k^(s-1)(y-c))·(y+c)`; `S = (2*c*k).natAbs.primeFactors`. A prime that divides both factors divides `k` or `2c`. This is also true when a factor is 0, so `y = ±c` needs no separate case.
2. `Int.exists_dvd_and_eq_mul_pow_of_mul_eq_pow` (`TC/Data/Nat/Factorization/PowMul.lean:81`) twice: `k^(s-1)(y+c) = a₁u^s`, `k^(s-1)(y-c) = b₁v^s`, with `a₁`, `b₁` divisors of `W = (∏ p ∈ S, p)^(s-1) ≠ 0`.
3. `a₁u^s + (-b₁)v^s = 2c k^(s-1) ≠ 0`: `TauCeti.finite_setOf_mul_pow_add_mul_pow_eq` (`TC/NumberTheory/DiophantineApproximation/Roth/BinaryForm.lean:305`). `y ↦ k^(s-1)(y+c)` is injective, so `Set.Finite.preimage`.

*Selmer.* `R = 𝓞 K`, `P = y+θ`, `Q = y-θ`; `NeZero s` from `hs`.
1. `θ` integral: `IsIntegral.of_pow` (`ML/RingTheory/IntegralClosure/IsIntegral/Basic.lean:131`). An integral `x ∈ K` is `algebraMap (𝓞 K) K ⟨x, hx⟩`, so `v.valuation K x ≤ 1` by `valuation_le_one` (`ML/RingTheory/DedekindDomain/AdicValuation/Valuation.lean:343`).
2. `S = {v | v.valuation K (2*θ*k) ≠ 1}`, finite by `HeightOneSpectrum.finite_setOfPred_valuation_ne_one` (`TC/RingTheory/DedekindDomain/SelmerGroup.lean:68`). This single set avoids ideals and factorizations.
3. For `v ∉ S`: `v(2θ) ≤ 1`, `v(k) ≤ 1` with product 1, so both are 1. `2θ = P - Q` and `Valuation.map_sub` (`ML/RingTheory/Valuation/Basic.lean:281`) give `1 ≤ max (v P) (v Q)`, so `v P = 1` or `v Q = 1`. If `v P = 1`, then `v P = v(1)^s`. If `v Q = 1`, then `v P = v(PQ) = v(k) v(D)^s = v(D)^s`. In both cases `HeightOneSpectrum.dvd_toAdd_valuationOfNeZero` (same TC file, `:57`; `u = P`, `z = 1` or `z = D` as units) gives `s ∣ toAdd (valuationOfNeZero P)`.
4. `mk_mem_selmerGroup_iff` (`ML/RingTheory/DedekindDomain/SelmerGroup.lean:169`) with `toAdd_valuationOfNeZero_eq_log` (`:106`): the class of `P` is in `K⟮S,s⟯`.
5. `IsDedekindDomain.finite_selmerGroup_of_numberField` (`TC/RingTheory/DedekindDomain/SInteger/SelmerGroup/NumberField.lean:44`). `M` = image of the group under `g ↦ ((g.1.out : Kˣ) : K)`; the elements are units, so `0 ∉ M`. `QuotientGroup.out_eq'` and `QuotientGroup.eq` (`ML/GroupTheory/Coset/Defs.lean:206`, `:200`): `μ⁻¹ * P` is in the range of `powMonoidHom s`, that is `P = μ ξ^s`.
6. `N`: `Algebra.IsAlgebraic.exists_integral_multiples` over `ℤ` (`ML/RingTheory/Algebraic/Integral.lean:176`; or `ML/RingTheory/DedekindDomain/IntegralClosure.lean:114`), applied to the *inverses* of the elements of `M`; `N = natAbs` of the integer. Then `IsIntegral.of_pow` for `Nξ`.

*QuadraticForm.* The form does not need the field `K`, nor an embedding `K → ℂ`.
1. Lemma I: `¬ IsSquare a → e^2 = a*f^2 → e = 0 ∧ f = 0` in `ℤ` (if `f ≠ 0`, `(a:ℚ) = (e/f)^2`; `Rat.isSquare_intCast_iff`, `ML/Data/Rat/Lemmas.lean:169`).
2. Define the pair by recursion, with integer coefficients from the start: `(A₀, B₀) = (C e, C f)`, `A_{n+1} = X₀ A_n + C a * X₁ B_n`, `B_{n+1} = X₁ A_n + X₀ B_n` in `MvPolynomial (Fin 2) ℤ`. Homogeneous of degree `n` by induction: `isHomogeneous_C`, `isHomogeneous_X`, `IsHomogeneous.mul`, `.add`, `.C_mul` (`ML/RingTheory/MvPolynomial/Homogeneous.lean:154, 172, 226, 219, 241`); beware of `1 + n` and `n + 1`.
3. One identity for every commutative ring `R`, `t ∈ R` with `t² = a`, `x₀, x₁ ∈ R`: `(e + f t)(x₀ + t x₁)^n = A_n(x₀,x₁) + t B_n(x₀,x₁)`, by induction and `linear_combination`. It is used twice: `R = K`, `t = ω`, `x = (u, v)`; and `R = MvPolynomial (Fin 2) ℂ`, `t = ± C θ`, `x = (X₀, X₁)`, where `θ ∈ ℂ`, `θ² = a` (`IsAlgClosed.exists_pow_nat_eq`, `ML/FieldTheory/IsAlgClosed/Basic.lean:81`) and the evaluation is `map (Int.castRingHom ℂ)`.
4. No squared linear factor. The second use gives `2 C θ * B = C ν ℓ₁^s - C ν' ℓ₂^s =: F`, `ℓ₁ = X₀ + C θ X₁`, `ℓ₂ = X₀ - C θ X₁`, `ν, ν' ≠ 0` by Lemma I. If `L² ∣ B`, `L = C α X₀ + C β X₁`, then `L² ∣ F`, so `pderiv 0 F` and `pderiv 1 F` vanish at `p = (β, -α)`, where `L(p) = 0` (`pderiv_mul`, `pderiv_pow`, `pderiv_C_mul`, `ML/Algebra/MvPolynomial/PDeriv.lean:108, 112, 116`). They are `s(ν ℓ₁^(s-1) - ν' ℓ₂^(s-1))` and `sθ(ν ℓ₁^(s-1) + ν' ℓ₂^(s-1))`. So `ℓ₁(p) = ℓ₂(p) = 0`, that is `β - θα = β + θα = 0`, so `α = β = 0`. No roots, no degree drop of `B(X,1)`.
5. `2aξ = u + vω`: `trace ξ = 2 re ξ` and `trace (ω ξ) = 2a im ξ` are integers, by `QuadraticAlgebra.trace_mem_range_of_isIntegral` (`ML/Algebra/QuadraticAlgebra/Integral.lean:67`) and `isIntegral_omega` (`:57`), `trace_def` (`Basic.lean:403`), `re_mul`, `im_mul` (`Defs.lean:202, 205`). So `u = a·trace ξ`, `v = trace (ωξ)`. `L` = product of the denominators of `re μ` and `im μ`.
6. `im` of the identity: `B(u,v) = L m (2a)^s ≠ 0`; `MvPolynomial.IsHomogeneous.finite_setOf_eval_eq` (`BinaryForm.lean:258`) gives finitely many `(u,v)`. `re` of the identity: `A(u,v) = L m (2a)^s y`. So `y` is in the preimage, under an injective map, of a finite set. `ξ` is not needed any more.

Sizes: Square 80–110 lines, Selmer 130–180, QuadraticForm 200–280, Main 70–100.

**Remarks**
- r1. Hypotheses that are not needed: `hk` in `exists_finset_eq_mul_pow` (`k = 0` contradicts `y² ≠ a`) and `hμ` in `finite_mul_add_eq_mul_pow` (`μ = 0` gives `y = -θ`, impossible). Harmless, but the linter for unused variables will complain if a proof does not use them.
- r2. The general `K` in `exists_finset_eq_mul_pow` costs nothing; leave it.
- r3. When the item is finished, N-32 (and N-24) in `NOTEBOOK.md` have to be changed: they say that Lemma 4.6 in full generality is left out.
- r4. Optional, in the docstring of the main theorem: the proof is ineffective (Thue's theorem is obtained from Roth's theorem in Tau Ceti).

**Numerical check** (`(scratch) item5.py`, exact arithmetic): the recursion, the identity for `±θ`, homogeneity and squarefreeness of `B` for 144 forms (`a ∈ {-7,-4,-3,-1,2,3,5,8,12}`, `s = 3..6`, `f = 0` included); `u, v ∈ ℤ`, `B(u,v) = L m (2a)^s` and `A(u,v) = L m (2a)^s y` for 2978 random data `(a, s, m, y, ξ)`, also with half-integral `ξ`; in the case `a = c²`, `s ∣ v_p(y+c)` for all the primes `p ∤ 2ck` in 114 solutions. No failure.
