# Notebook: mistakes, gaps, clarifications and simplifications

Source: A. Guillamon, X. Jarque, J. Llibre, J. Ortega, J. Torregrosa, *Periods for transversal maps via Lefschetz numbers for periodic points*,
Trans. Amer. Math. Soc. 347 (1995), 4779–4806. Page numbers are those of the journal.
**Type**: E = error in a statement, P = gap or error in a proof, T = typo, C = clarification, S = simplification.

## Errors in statements

**N-01 (E, p. 4783, Theorem D(a); p. 4799, Lemma 4.5(c)).** "If `m` is a multiple of 9, then `V ⊂ Z_m`" is false for even `m`: `(3,3) ∈ V` but `P_18(3,3) = 39312`. The source of the error is (10)
on p. 4801: `λ₁^{3j} + λ₂^{3j} = 2(√3q)^{3j} cos(πj/2)` vanishes only for *odd* `j`. Correct: `V ⊂ Z_m` for `m` an **odd** multiple of 9. For even `m` it always fails.
Theorems B, D(b)–(f) and Corollaries C, E are not affected (they use `V` only for `m = 3^n`). Lean: `V_subset_Z`, `theoremD_a_printed_false`.

**N-02 (E, p. 4784, the conjecture).** The conjectured value of `Z_m` for `m > 6` is false in three ways.
(i) `(0,1) ∈ Z_m` for every even `m > 4` (eigenvalues `±i`), and `(0,1)` is missing from the list for even `m`.
(ii) For even `m` with `9 ∣ m` the set `V` must be removed (N-01).
(iii) `(±1, 2) ∈ Z_9`: `τ_3(1,2) = -5` and `(-5)² - 1 = 3·2³`. So `Z_9 ∖ (T ∪ V)` is larger than conjectured, against the remark that the finite exceptional set is
"empty". The printed value of `Z_6` omits `(0,1)` and `(-1,1)`; the latter contradicts Theorem D(f) of the paper itself.
A computation for `m ≤ 30`, `|t| ≤ 30`, `-60 ≤ d ≤ 300` is consistent with the corrected conjecture: for `m > 6`, `m ≠ 9`, `Z_m = {(±1,1), (±1,0), (0,0), (0,±1), (±2,1)}` for `m` even;
`T ∪ {(±1,1),(±1,0),(±2,1)}`, together with `V` if `9 ∣ m`, for `m` odd. For `m = 2^n` this is proved (`Z_two_pow`). Lean: `conjecture_printed_false`, `conjecture_two_pow`.

**N-03 (E, p. 4796, Lemma 4.1(b)).** "`t ∣ l(f^m)` iff `m` is odd" fails for `m = 1`: `l(f) = 1 - t`. The proof uses (8), which holds only for `m > 1`. Correct: iff `m` is odd and `m > 1`.
Lean: `X_dvd_P_iff`.

**N-04 (E, p. 4781, the sets `L_D` for circle maps).** With `L(g^m) = 1 - D^m`: for `D = -1`, `l(g²) = L(g²) - L(g) = 0 - 2 ≠ 0`, so `{m : l(g^m) ≠ 0} = {1, 2}`, not `{1}`;
for `D = -2`, `l(g²) = -3 - 3 = -6 ≠ 0`, so the set is `ℕ`, not `ℕ ∖ {2}`. The printed sets are the minimal sets of periods in degree `D`, which for these two degrees differ from
`{m : l(g^m) ≠ 0}`. (Theorem A is still optimal: for even `m` it gives only `{m/2, m} ∩ Per ≠ ∅`.) Lean: `circle_eq_zero_iff`.
The paper adds that for every `D` there is a transversal map of degree `D` with `Per(f) = L_D`, and quotes [ALM]. With the printed sets this is right, also for `D = -1, -2`; Lean: `exists_circle_map`, with the maps `z ↦ z^D` (`|D| ≥ 2`), a rotation, a constant, and `z ↦ (2+z)/(1+2z)` for `D = -1`. That every map of degree `D` has at least these periods is not proved.

**N-05 (E, p. 4781, the list of surfaces).** "The real projective plane with 3 holes" has `H_1 ≈ ℚ³` (Euler characteristic `1 - 3 = -2`). It should be **2 holes** (`χ = -1`, as for the other four
surfaces). Lean: `hasHomologyOne_surfaces` (the corrected list, for all choices of the discs), `finrank_homology_rp2_three_holes` (the printed surface has `dim H_1 = 3`), `exists_disjointDiscs_surfaces` (the discs exist). Only the homology is proved, not that the spaces with holes are manifolds with boundary. That these are the only surfaces with the homology (1) needs the classification of compact surfaces, which is not in Mathlib; not proved.

## Gaps and errors in proofs

**N-06 (P, p. 4796, (8), and p. 4803, proof of D(f)).** (8) `l(f^m) = -∑ μ(m/r) τ_r` holds only for `m > 1` (as stated on p. 4786 for the same formula); for `m = 1` there is an additional term `1`. So in the proof of D(f), case (i), "`l(f^m) = 1` if `m = 1`" is wrong: for `(t,d) = (-1,1)`,
`l(f) = 1 - t = 2`. In case (ii) `m = 1` does not occur, as `9 ∣ m`. The conclusion is not affected.

**N-07 (P, p. 4803–4804, proof of D(f), `(1,1)`).** Left to the reader ("more cases"). The uniform argument: `τ_r(1,1) = 1 - 2[2∣r] - 3[3∣r] + 6[6∣r]`, and `∑_{r∣m} μ(m/r)[e∣r] = [m=e]`. It also gives the converse:
`(1,1) ∉ Z_m` for `m = 2, 3, 6` and `(-1,1) ∉ Z_m` for `m = 1, 3`.

**N-08 (P, p. 4790, Lemma 3.6(c)).** The reduction to `Q_{p₁⋯p_n}(1.6) ≥ 2^n` fails when `m = 2^k`, `k ≥ 2`: `Q_2(1.6) = 0.96 < 2`. The cases `p₁ > 3` and `p₁ = 3` are treated, `p₁ = 2` is not. Direct proof:
`Q_{2^k}(1.6) = Q_2(1.6^{2^{k-1}}) ≥ Q_2(2.56) = 3.99 > 2`.

**N-09 (P, p. 4799, Corollary 4.4).** The proof uses Theorem B for `T² - 4D > 0` and omits `T² = 4D`; for odd `m` the zero set in Theorem B is infinite (`t = 0`), so "a finite number of elements" needs the extra remark that `D`
is fixed. Simpler: for fixed `D`, `x = τ_k(T, D)` is a monic polynomial equation in `T` of degree `k`.

**N-10 (P, p. 4800, proof of Lemma 4.5).** (i) `cos α₁ + cos α₂ = ± 2 cos((π+2lπ)/(2p^{n-1}))`: the factor 2 is missing in the display (it is present in the next one). (ii) The list of admissible values of `(1+2l)/p^{n-1}` is meant
modulo 2, and `cos(…) ∈ ℚ` requires `s ≠ 0`. (iii) "For `d < 0`, one gets the same condition" is wrong: that condition would admit `(±3q, -3q²)` for `p = 3`, but `τ_3(3,-3) = 54 ≠ 0`. For `d < 0` the angles are `2kπ/N` and
`(π+2kπ+2lπ)/N`, `N = p^{n-1}` odd, and reality forces `t = 0`; or: the eigenvalues are real and Theorem B applies. The conclusion of the lemma is right. See N-20 for a proof without angles.

**N-11 (P, p. 4793, case `2 ∣ m`, `4 ∤ m`, region `R_2`).** Only Prop. 3.4(a) is cited; Prop. 3.4(c) is needed when `λ₁` or `λ₂` is `< -1`.

**N-12 (C, p. 4803, proof of D(e)).** "It is sure that `d > 1`": the points with `d ≤ 1` are excluded by Theorem B when `d ≤ 0`, or `d = 1` and `|t| ≥ 2`, and for `d = 1`, `|t| = 1` they are in the list. "The complex modulus of `d₀^{1/p^{n-1}}` is in `(1,2)`" then excludes integer `D`.

**N-25 (P, pp. 4797–4798, proof of Prop. 4.2(c)).** The finiteness of the solutions of `H(t,d) = 2^{p-1}` is quoted from [Mo, p. 278] "if `p ≥ 5`". For `p = 5` the form has degree `(p-1)/2 = 2` in `(t², d)` and Thue's
theorem does not apply: `x² - 5xy + 5y² = 1` has infinitely many solutions (`(1,1), (4,1), (4,3), (11,3), …`). For `p = 5` finiteness follows only from the explicit solution (Cohn), given afterwards. For `p ≥ 7` the argument is right.

**N-26 (P, p. 4798, same proof; TeX only).** `h(z)` is written as a monic polynomial. Its leading coefficient is `∑_s C(p, 2s) = 2^{p-1}`: all the terms `k = s` contribute, not only `s = 0`. Eisenstein's criterion still applies, as `p ∤ 2^{p-1}`.

**N-27 (P, p. 4801, proof of Lemma 4.5).** "`P_{3^n}(3q,3q²) = 0` for all `q ∈ ℤ` and `n ∈ ℕ`" fails for `n = 1`: `P_3(3q,3q²) = 3q`. (10) covers the term `λ₁^{3^{n-1}} + λ₂^{3^{n-1}}` only for `n ≥ 2`, which is the range of Lemma 4.5(a).

**N-28 (P, p. 4802, end of the proof of Prop. 4.8).** System (13⁻) has no solution: `a₃² = 1`, `v = ±1` give `a₃² + 2v ∈ {3, -1}`, not squares. The printed "it implies `(X,Y) = (4,3)`" is impossible in case (ii), where `Y = t²`. Systems (12⁺) and (13⁺) have the trivial solutions `(ū,b₂,a₂) = (1,0,1)`, `(a₃,v,b₃) = (1,0,1)`, which correspond to
`t² = 0, 1`, treated before: "nontrivial" is missing. The conclusion is the same.

**N-29 (P, pp. 4792–4793, proof of Theorem B(c), case `4 ∣ m`).** The proof replaces `(λ₁, λ₂)` by `(|λ₁|, -|λ₂|)` and then lists the *integer* points `(t,d)` of the region `R_1`. But this symmetry does not preserve the integrality of `t`:
`(t,d) = (3,1)` goes to `t' = √5`. So the integer points of `R_1` do not account for all integer pairs. Repair: list the integer points of the whole region `|λ₁| ≤ 1.6`, `|λ₂| ≤ 1`, exactly as in the case `4 ∤ m`: `(±1,0), (±2,1), (0,0), (0,-1)`.
Lean: `mem_of_small_roots`. The conclusion is right.

**N-33 (P, p. 4803, proof of Theorem D(d)).** The finiteness of `Z_{p^n} \ T` is deduced from Corollary 4.4 (finite fibres of `g_{p^n}`) alone. But `Z_p ∩ T` is infinite and each of its points has a fibre, so one also needs `g_{p^n}^{-1}(T) ∩ ℤ² = T`,
that is Lemma 4.5(b). Lean: `finite_Z_prime_pow` uses `preimage_T`.

**N-34 (P, p. 4803, proof of D(f), case (ii)).** "If `3² ∣ m`, `r` is always a multiple of 3": false for `r = 1`. It holds for the divisors `r` with `μ(m/r) ≠ 0`, the only ones that contribute.

## Typos

**N-13 (T).** p. 4783: "Theorem D will be proved in Section 3": Section 4. p. 4801, Prop. 4.7(b): `(t, t(t²-1)/3)`, `t ≡ 0,1 (mod 3)` should be `(t, (t²-1)/3)`, `t ≡ 1,2 (mod 3)` (compare its proof). p. 4788, (6): the argument should be `x^{p₁}`: `P(x) = ∑ A_j(x) Q^{(j)}(x^{p₁})` (harmless at `x = 1`). p. 4793, Figure 3.5: the line `d = 1.6(t-1.6)` carries also the spurious label `d = t-1`.
p. 4780: "`μ(m) = 0` if `k² ∣ m` for some `k ∈ ℕ`": `k > 1`. p. 4782: "eigenvalues of `f`": of `f_{*1}`. p. 4791: "if and only `t = 0`": "if" is missing.
Language: p. 4781 "have also the homology", "many other"; p. 4783 "Let also be"; p. 4788 "states,the"; p. 4798 (TeX) "difficult too much"; p. 4800 "coordinates be integer"; p. 4801 "statement (a) and (b) are"; p. 4806 "LLibre"; references: "of a cycles", "continuous map mapping" ([S]), "Metematikerkongressen", "Kochi.".
p. 4794: a comma is missing in "as in the above case for `2∣m`, `4∤m` and `m ≠ 2` we obtain".
p. 4799, after Cor. 4.4: no `Z_p`, `p` prime, contains `V`, which appears first in `Z_9`. p. 4804, Appendix: "`X` can be retracted to `Y`": `X ⊂ Y`, and `Y` retracts to `X`.
p. 4788: "As the next theorem states": lemma; "with with". p. 4780: "tranversal". p. 4802: "one integer solution, which is `(ū, b₂) = (1,1)`": the unknowns of (13⁻) are `(a₃, v)`.
p. 4801: "`l(f^{3^n}) = (λ₁^{3^n}+λ₂^{3^n}) - (λ₁^{3^{n-1}}+λ₂^{3^{n-1}})`" has the wrong sign. p. 4804, case (iii): "`m = 3` and `l(f^m) = 3`": the value is `-3`. p. 4804: for `(1,1)` the values of `τ_r` depend on `r` modulo 6, not 3.

**N-14 (C).** The offprint in `literature/` lacks p. 4798 (its place is taken by a second copy of p. 4788). That page (end of the proof of Prop. 4.2, Lemma 4.3) was read in the TeX file.

## Clarifications

**N-15 (C, pp. 4782–4783).** "Corresponding to some `2×2` integral matrix": `t, d ∈ ℤ` follows from the Lefschetz–Hopf formula: `τ_1, τ_2, τ_4 ∈ ℤ` imply `t, d ∈ ℤ`. Lean: `trace_det_integers`.

**N-16 (C).** Theorem B needs neither the manifold structure nor transversality: it holds for every continuous self-map, of a space with the homology (1), for which `f_{*1}` has integral trace and determinant.

**N-17 (C, p. 4798, Lemma 4.3(b)).** The roots in the formula for `z` may be chosen independently; then `w` is the product of the two chosen roots, one of the `p^{n-1}`-th roots of `y`.

## Simplifications

**N-18 (S, Prop. 4.8).** `Z_4` has an elementary proof: `P_4(t,d) = P_2(x, d²)`, `x = t² - 2d`, so `x(x-1) = 2d²`, `d = ab` with `a² - 2b² = ±1`, and `t² = x + 2d` factors in each of four cases. Everything reduces to Fermat's
`x⁴ - y⁴ = z²`. The theorems of Ljunggren (`x² - 2y⁴ = -1`), Cohn and Mordell are not needed.

**N-19 (S, Prop. 4.7(a), Theorem D(b)).** The same method determines `Z_{2^n}` for all `n ≥ 3`: nine points. No finiteness theorem is needed.

**N-20 (S, Lemma 4.5(a), (b)).** The trigonometric argument and Niven's theorem can be replaced by: `τ_p(x,y) = x H(x²,y)` with `H` an irreducible form (Eisenstein, already used in Prop. 4.2(c)), so `τ_p(x,y) = 0` implies `x = 0` for `p > 3`, and `x = 0` or `x² = 3y` for `p = 3`.

**N-21 (S, Theorem A).** Theorem A follows from the Lefschetz–Hopf formula by Möbius inversion, without zeta functions: `l(f^m)` is a sum over the points of period `m` and, for `m` even, `m/2`. This also gives Dold's congruence `m ∣ l(f^m)`.

**N-22 (S, Lemma 3.3).** The polynomial `Q_m(1+X)` has nonnegative coefficients, by a direct induction on the primes.

**N-23 (S, Theorem B(d)).** `2d = t(t-1)` and `4d ≤ t²` give `0 ≤ t ≤ 2`.

**N-24 (S, p. 4801, Lemma 4.6 and Prop. 4.7).** Lemma 4.6 is used only for `t(t-1) = 2D^s` (elementary for `4 ∣ s`) and `t² - 1 = 3D^s`, `3 ∣ s`, which reduces to the cubic forms `a³ - 3b³`, `a³ - 6b³`, `a³ - 12b³`.

**N-36 (S, Appendix, pp. 4804–4805).** Alexander duality is not needed. If `W = K₁ ∪ K₂` with two circles that meet in one point, then `S³ ∖ K_i` has the homology of a circle, knotted or not (Hatcher, Prop. 2B.1: the complement of an embedded arc is acyclic), the union
of the two complements is `S³` without a point, and Mayer–Vietoris gives `H_1(S³ ∖ W) ≈ ℚ²` and nothing in higher degrees. So the comparison with the unknotted `W*` is not needed either. Lean: `hasHomologyOne_compl_figureEight`, for every `W ⊂ S³` homeomorphic to `S¹ ∨ S¹`.

**N-37 (C, Appendix).** "`V` is the connected sum of two open solid tori, one of them knotted": in Lean `V = h(int H)`, `H = (disc with two holes) × [-1,1]` and `h : H → S³` any embedding, so either torus, or both, can be knotted. `X = S³ ∖ V` is a deformation retract of `S³ ∖ h(core)`; the corrected direction
is the one of N-13 (`X ⊂ Y`, `Y` retracts to `X`). No tameness of `h` is needed for the homology. The paper calls `X` a compact manifold: for a smooth `h` it is a topological manifold with boundary, for some wild `h` it is not; Lean proves only that `X` is compact and has the homology (1).
Lean: `hasHomologyOne_compl_handlebody`.

**N-38 (S, realization; the paper does not discuss it).** The statements "every transversal map with `t`, `d` has such periods" would be empty if no map had these `t`, `d`. Every integer matrix `A` is the action on `H_1` of a transversal map of the disc with two holes `P`,
for one structure of manifold and one basis of `H_1` that do not depend on `A`. No perturbation is needed. The map is explicit: `f = ℬ - 𝒜`, where `𝒜`, `ℬ` turn on the unit circle as functions of `Im z` in two disjoint ranges of heights, so that one of them is always `1` and `f(P)` is in the figure eight.
The derivative of `f` has rank `≤ 1`, and at the points of a periodic orbit the vertical derivative is `0` or has absolute value `> 1`, so `det(1 - df^m) = 1 - ∏ ≠ 0`. Lean: `exists_isTransversal_toMatrix`, `exists_isTransversal_trace_det`, `ForcesPeriod.nonempty`.

**N-39 (S, Lemma 4.6; quoted from [Mo, p. 265], now proved).** `αt² + βt + γ = δD^s` with `αδ(β² - 4αγ) ≠ 0`, `s ≥ 3`. With `y = 2αt + β`, `a = β² - 4αγ`, `k = 4αδ` it is `y² - a = kD^s`. If `a` is a square, both factors `y ± c` are `s`-th powers up to finitely many rational factors, which gives binomial
Thue equations. If not, in `K = ℚ(√a)` one has `N^s(y + √a) = μξ^s` with finitely many `μ` (finiteness of the Selmer group `K(S,s)`), and the coefficient of `√a` is a Thue equation for a form of degree `s` without squared factors. No bound for the solutions, because Thue's theorem is proved through Roth's.
Lean: `finite_quadratic_eq_mul_pow`. The proofs of Prop. 4.7 do not use it: the two cases needed there have more elementary proofs (N-24).

**N-40 (P, pp. 4804–4805, Appendix).** "Since `H_q(S³, S³∖W) ≃ H_q(S³, S³∖W*)` it follows that `S³∖W` has the same homology groups as `S³∖W*`": the exact sequence gives this for `q = 0, 1`, but for the others only `dim H_2(S³∖W) = dim H_3(S³∖W)`.
One also needs `H_3(S³∖W) = 0`, which is true because `S³∖W` is an open proper subset of `S³`. Also, `H_q(S³, S³∖W)` is isomorphic to `Ȟ^{3-q}(W)`, not to `Ȟ^q(W)` (the displayed formula is right). The conclusion is correct; the Lean proof does not use this argument (N-36).

**N-41 (T).** p. 4784, Figure 1.3: the exceptional points `(0,d)`, `d > 0`, of Corollary E are not marked (`T` contains all the `(0,d)`; only those with `d ≤ 0` are marked). pp. 4781, 4804: "the connected sum of two open solid tori": the interior of the *boundary* connected sum of two solid tori.
p. 4781: "eventually knotted": "possibly knotted". pp. 4796, 4801: "sum of factors": "sum of terms".

**N-42 (P, p. 4801, proof of Prop. 4.7).** Lemma 4.6 gives finitely many pairs `(t,D)`, but the statement is about the pairs `(T,D)` with `g_{p^n}(T,D) = (t,D^{p^{n-1}})`. One needs also that the fibres of `g_{p^n}` are finite (Corollary 4.4), as in N-33.

## What the formalization proves from the literature or leaves out

**N-30 (C; quoted in the paper, now proved).** The Lefschetz–Hopf formula `L(g) = ∑_{g x = x} sign det(1 - dg(x))` was a hypothesis of the first version of the formalization, for the iterates `g = f^m`; now it is
the theorem `lefschetzHopf`, and Theorem A, Corollaries C and E, Prop. 2.1, Dold's congruence and `trace_det_integers` have no hypothesis from the literature. It holds for every compact Hausdorff `M` with charts in a finite dimensional model with corners and every
continuous `g` whose fixed points are in the interior, with `g` differentiable there and `det(1 - dg(x)) ≠ 0`. The charts need not be `C¹` compatible, so `IsManifold I 1 M` is not assumed in Theorem A; it is part of the definition of `ForcesPeriod`.
`ForcesPeriod` is not vacuous for any `(t,d)`: see N-38.

**N-31 (C).** The rational expression of `Z_f` (p. 4785) is proved for spaces with finite dimensional homology that vanishes in high degrees. Compact manifolds have both properties: `finite_homology`, `exists_subsingleton_homology`.

**N-35 (S, Lefschetz–Hopf for manifolds with boundary).** The route through Euclidean neighbourhood retracts is classical (Hanner, Dold). Other proofs treat a manifold with boundary through its double or a collar, and a `C¹` manifold through a compatible `C^∞` structure and a tubular neighbourhood. None is needed here. The model
`H` of a manifold with corners is a retract of the vector space `E`, so chart domains have the neighbourhood extension property (Tietze), it passes to finite unions of open sets (Hanner), and `M` embeds in a Euclidean space. So `M` itself, boundary
included, is a compact Euclidean neighbourhood retract, for which Lefschetz number and fixed point index agree (Dold). Differentiability is used only at the fixed points, which are in the interior. Lean: `isEuclideanNeighborhoodRetract_of_compactSpace`.

**N-32 (left out).** That the list of surfaces on p. 4781 is complete (see N-05); the products of the surfaces with acyclic manifolds (p. 4781, an example). (Lemma 4.6 was in this list; now it is proved, N-39.)
Manifolds are in `Type` (universe 0).
