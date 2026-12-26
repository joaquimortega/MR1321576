# M15. Every integer matrix is realized
`M = P` (closed disc with two holes, centres `±1`).
**Statement 2a** `exists_isTransversal_toMatrix` (order of the quantifiers: W1). There are a `C^∞` structure of manifold with boundary on `P` (model `𝓡∂ 2`) for which the inclusion `P → ℂ` is smooth with injective derivative, and a basis `b` of `H_1(P)`, the images of a generator of `H_1(S¹)` under
the circles `c_±` about the two holes, such that for every `A : Matrix (Fin 2) (Fin 2) ℤ` there is a continuous `f : P → P` with `IsTransversal (𝓡∂ 2) f` and `toMatrix b b f_{*1} = A`. In Lean `P` is the type `holedDisc`, equal to `{z | Φ z ≤ 0}` (G2), and `{Φ ≤ 0} = planarSurface 2` is a lemma. And `P` has the homology (1).
**Statement 2b** `exists_isTransversal_trace_det`: for all `t d : ℤ` such `f` with trace `t` and determinant `d` (take `A = !![0,-d;1,t]`). **2c** `ForcesPeriod.nonempty`: `¬ ForcesPeriod t d ∅`, and `ForcesPeriod t d A → A.Nonempty`.
*Proof.* (i) *Structure.* `Φ(z) = -(9-|z|²)(|z-1|²-1/4)(|z+1|²-1/4)`. `P = {Φ ≤ 0}`: outside `|z| ≤ 3` the first factor is negative and the others positive; in a hole exactly one factor is negative (the holes are disjoint and inside the disc). `0` is a regular value: on `Φ = 0` exactly one factor
vanishes, and its gradient is not zero there. TC `scalarRegularSublevelChartedSpace` with `isManifold_…`, `interior_…`, `contMDiff_subtypeVal_…`, `isInvertible_mfderiv_…`, `…_iff`. Interior `= {Φ < 0}`.
(ii) *The map.* `s(τ) = 3τ²-2τ³` on `[0,1]`, `0` before, `1` after: `C¹`, `s' = 6τ(1-τ)` on `[0,1]`, `0` outside. For `y = Im z`:
`σ_A = s(4y+1)`, `σ_B = s(4y)` (so `σ_A` moves only for `y ∈ (-1/4,0)`, `σ_B` only for `y ∈ (0,1/4)`). Put `e(x) = exp(2πix)`.
Right part `Re z > 1`: `𝒜 = e(a₁₁ σ_A)`, `ℬ = e(a₂₁ σ_B)`. Left part `Re z < -1`: `𝒜 = e(-a₁₂ σ_A)`, `ℬ = e(-a₂₂ σ_B)` (the circle about `-1`, counterclockwise, goes down there). Elsewhere `𝒜 = ℬ = 1`. **`f = ℬ - 𝒜`.**
At every point `𝒜 = 1` or `ℬ = 1`, so `f = 1 - 𝒜` or `f = -1 + ℬ`: `f(P) ⊂ W₀` (the two circles), inside the interior. `C¹`: a point of `P` with `Re z = ±1` has `|y| ≥ 1/2`, and near it all the `σ` are `0` or `1`, so `𝒜 = ℬ = 1` near it: `f` is the restriction of a map that is `C¹` on
a neighbourhood of `P`.
(iii) *Transversality.* `df(z)v = Im(v)·w(z)`, `w(z) = ∂f/∂y`. By induction `d(f^m)(x)v = Im(v)·(∏_{k<m-1} Im w(x_k))·w(x_{m-1})`, `x_k = f^k(x)`. For `L(v) = Im(v)W` on `ℂ`: `det(1-L) = 1 - Im W`. At a fixed point of `f^m`: `Im W = ∏_{k<m} Im w(x_k)`.
*Claim*: if `w(f(x)) ≠ 0` then `Im w(x) = 0` or `|Im w(x)| > 1`. Then the product (indices are cyclic) is `0` or has absolute value `> 1`, so `det ≠ 0`.
Proof of the claim: `x' = f(x)`, `w(x') ≠ 0` implies `|Im x'| < 1/4` and `|Re x'| > 1`. Say `x' = 1 - e(aσ)`, `σ = s(τ)`, `τ = 4y+1 ∈ (0,1)` (if `𝒜 = ℬ = 1`, `x' = 0`, excluded), `ψ = 2πaσ`: `cos ψ < 0`, `|sin ψ| < 1/4`, so `|cos ψ| > 9/10`,
and `aσ` is at distance `> 1/4` from `ℤ`; so `|a| ≥ 1`, `σ > 1/(4|a|)`, `1-σ > 1/(4|a|)`. As `min(σ,1-σ) ≤ s'(τ)/2` (for `τ ≤ 1/2`: `σ ≤ 3τ² ≤ 3τ(1-τ)`; symmetric), `s'(τ) > 1/(2|a|)`. `|Im w(x)| = |cos ψ|·2π|a|·4·s'(τ) > (9/10)·4π > 1`. The case `-1+e(aσ)` is the same.
*From `ℂ` to `P`*: with `ι` the inclusion, `ι ∘ f^m = F_m ∘ ι` near `x`, so `mfderiv f^m x` is conjugate to `dF_m(x)` by the invertible `mfderiv ι x` (same base point, `f^m x = x`); determinants of `1 - ·` agree.
(iv) *Homology of `P`.* `P ⊂ Y = ℂ \ {1,-1}` is a homotopy equivalence with inverse `π`: `E(·,s)`, `s` from `1` to `0`, stays in `P` and in `Y`. `ℂ\{1,-1} = U₊ ∩ U₋`, `U_± = ℂ \ {±1}`, `U₊ ∪ U₋ = ℂ`. (MV1): homology (1). (MV0): `(u₊,u₋)_* : H_1(P) → H_1(S¹)²` is bijective, `u_±(z) = (z∓1)/|z∓1|`, because `U_± → S¹` is a homotopy equivalence.
(v) *Action.* `c_±(ζ) = ±1+ζ : S¹ → P`. `u₊c₊ = id`, `u₋c₋ = id`; `u₋c₊(ζ) = (2+ζ)/|2+ζ|` has positive real part, so it is nullhomotopic, and `u₊c₋` similarly. So `b = (c₊*[S¹], c₋*[S¹])` is a basis (its image under `(u₊,u₋)_*` is the standard one). Degrees of `u_i f c_j : S¹ → S¹`:
`u₊∘f ≃ -𝒜` and `u₋∘f ≃ ℬ`, by segments: `f-1 = ℬ-𝒜-1` is `-𝒜` if `ℬ = 1`, and `ℬ-2` if `𝒜 = 1`, where `-𝒜 = -1`; the segment from `ℬ-2` to `-1` has real part `< 0`. The same for `f+1 = 1+ℬ-𝒜` and `ℬ`.
`𝒜∘c₊`: `c₊(ζ)` has `Re > 1` iff `Re ζ > 0`, never `Re < -1`; so `𝒜c₊(ζ) = e(a₁₁ s(4 Im ζ+1))` for `Re ζ > 0`, `1` otherwise: degree `a₁₁` (read on the lift `θ ∈ [-π,π]`). `𝒜∘c₋`: `Re ζ < 0`, `Im ζ` decreases: `e(-a₁₂ s(4 Im ζ+1))`: degree `a₁₂`. `ℬc₊`: `a₂₁`, `ℬc₋`: `a₂₂`.
`deg(-𝒜c_j) = deg(𝒜c_j)`. A map of degree `n` acts on `H_1(S¹;ℚ)` as `n` (TC: homotopic to `ζ ↦ ζⁿ`, `degree_toHomologicalOrientation_zpow_circle`, `singularHomologyMap_eq_degree_smul_id`). So `(u₊,u₋)_* f_* b_j = (a_{1j}, a_{2j})`, that is `toMatrix b b f_* = A`. ∎

## Lean
| Part | File | Main declarations |
|---|---|---|
| (i) the manifold | `Realization/Planar.lean` | `holedDiscFn` (= `Φ`), `exists_isManifold_holedDisc` |
| (ii), (iii) the map, expansion | `Realization/Map.lean` | `step`, `turn`, `turnsRight` (= `𝒜`), `turnsLeft` (= `ℬ`), `planarMap`, `slope`, `im_slope_eq_zero_or` |
| (iv), (v) the action on `H_1` | `Topology/CircleDegree.lean`, `Realization/Action.lean` | `homologyMap_circle`, `hasHomologyOne_holedDisc`, `exists_basis_holeCircle`, `toMatrix_homologyMap_of_eq_planarMap` |
| (vi) the theorems | `Realization/Main.lean` | `isTransversal_of_eq_planarMap`, `exists_isTransversal_toMatrix`, `exists_isTransversal_trace_det`, `ForcesPeriod.nonempty` |

The formulas were tested before the proofs with a literal Python transcription (400 random matrices): image in the figure eight, winding numbers equal to `A`, `|Im slope| ≥ 36` where only `> 1` is needed.

Depends on M11, M13 (`Topology/OpenCover`), M14 (`Planar/Gauge`). `Topology/CircleDegree` also has the common transversality criterion `detOneSub_ne_zero_of_semiconj`.
