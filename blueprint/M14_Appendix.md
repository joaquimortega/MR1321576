# M14. The Appendix
**Statement 1a** `hasHomologyOne_compl_of_circles`. `h₁ h₂ : Circle → S³` continuous and injective, `range h₁ ∩ range h₂ = {p}`. Then `S³ \ (range h₁ ∪ range h₂)` has the homology (1).
**Statement 1b** `hasHomologyOne_compl_figureEight`. The same for the complement of every `W ⊂ S³` homeomorphic to `figureEight = {z ∈ ℂ : |z-1| = 1 or |z+1| = 1}` (`S¹ ∨ S¹`).
*Proof.* `U_i = S³ \ range h_i` is open, `U₁ ∩ U₂` is the set of the statement, `U₁ ∪ U₂ = S³ \ {p}`, which is contractible. By TC `JordanBrouwer` (`n = 3`, `d = 2`), `H̃_1(U_i) ≈ ℚ` and `H̃_k(U_i) = 0`
for `k ≠ 1`. Apply (MV1). Nonempty: `S³` is not the union of two images of circles; or: `H̃_0(U₁∩U₂)` is defined and if `U₁ ∩ U₂ = ∅` then `S³\{p} = U₁ ⊔ U₂`, two disjoint nonempty open sets, but it is connected. ∎
This is the argument of the paper (the homology does not see the knot) with Mayer–Vietoris and the complement of one circle (Hatcher 2B.1) instead of Alexander duality.

**Definition of V.** `TC.handlebody 2 = P × [-1,1] ⊂ ℂ × ℝ`, `P = TC.planarSurface 2` = closed disc `|z| ≤ 3` minus the open discs of radius `1/2` about `±1`: the standard solid double torus, that is the
boundary connected sum of two solid tori. `V := h(interior (handlebody 2))` for a topological embedding `h : handlebody 2 → S³`; `X := S³ \ V`. "One of them knotted" is a condition on `h`; no condition is needed.
**Statement 1c** `hasHomologyOne_compl_handlebody`. For every continuous injective `h : handlebody 2 → S³`, `X = S³ \ h(interior)` is compact and has the homology (1).
The interior is the one in `ℂ × ℝ`: `V = h '' {x | ↑x ∈ interior (handlebody 2)}` (W4). For wild `h`, `X` need not be a manifold; for smooth `h` it is one. The docstring and the README say that only compactness and the homology are proved.
Some `h` exists: `handlebody 2 ⊂ ℂ × ℝ ≈ ℝ³ ⊂ S³` (small lemma, so the statement is not vacuous).
*Proof.* Core `W₀ = {(z,0) : |z-1| = 1 or |z+1| = 1} ⊂ interior`, two circles that meet in `(0,0)`. By 1a, `S³ \ h(W₀)` has the homology (1). Claim: `X` is a deformation retract of `S³ \ h(W₀)`.
(i) *The gauge* (`Planar/Gauge.lean`, used also in M15), on `Y = ℂ \ {1,-1}`. In the disc `|z-c| ≤ 1`, `c = ±1`: `π(z) = c + (z-c)/|z-c|`, `m(z) = 2(1-|z-c|)`. Outside both open discs: `π(z) = (2|Re z|/|z|²)z` (`π(0) = 0`), `m(z) = (|z|-ρ)/(3-ρ)`, `ρ = 2|Re z|/|z|`.
The definitions agree on `|z-c| = 1` (`π(z) = z`, `m = 0`). `π`, `m` are continuous on `Y` (at `0`: `|π(z)| ≤ |z|`, `0 ≤ m(z) ≤ |z|`); `π(Y) ⊂ figureEight`; `m ≥ 0`; `m = 0` exactly on the figure eight; `P = {z ∈ Y : m(z) ≤ 1}`.
`E(z,s) = π(z) + s(z-π(z))`. If `s ≥ 0` and `s ≤ 1` or `s·m(z) < 2`, then `E(z,s) ∈ Y`, `m(E(z,s)) = s·m(z)`. (In a disc `|E-c| = 1-s(1-r) ∈ (0,1]`; outside, `E = λz` with `λ|z|² ≥ 2|Re z|`, so `E` is outside too, with the same `ρ`.) `E` is jointly continuous, as `π` is.
(ii) *Retraction of the handlebody.* `g(z,u) = max(m(z),|u|)`: `handlebody = {z ∈ Y, g ≤ 1}`, zero exactly on `W₀`. Interior `= {g < 1}`: this set is open, and a point with `g = 1` is the limit, as `s ↓ 1`, of `(E(z,s),su)`, which has `g = s > 1`.
`F_τ(z,u) = (E(z,s), s u)`, `s = 1-τ+τ/g(z,u) ∈ [1, 1/g]`, on `handlebody \ W₀`, continuous as `g > 0` is continuous there. `F_0 = id`, `g(F_1) = 1`, `F_τ = id` where `g = 1`, `g(F_τ) = s g > 0`.
(iii) *Gluing.* `h(interior)` is open in `S³` (invariance of domain, dimension 3; TC `InvarianceOfDomain`), so `X` is closed; `h(handlebody) \ h(W₀)` is closed in `S³ \ h(W₀)`; the two cover it and meet in `h(frontier)`, where `F_τ = id`. So `h ∘ F_τ ∘ h⁻¹` on the
second and the identity on `X` glue to a continuous deformation. ∎
Erratum (N-13, already recorded): `X ⊂ Y` and `Y` retracts to `X`.

## Lean
`Planar/Gauge.lean`: `figureEight`, `holedDisc` (= `P`), `solidDoubleTorus` (= `handlebody 2`), `figProj` (= `π`), `gauge` (= `m`), `stretch` (= `E`); `continuousOn_stretch`, `stretch_mem`, `gauge_stretch`, `mem_holedDisc_iff_gauge`.
`Appendix/Wedge.lean`: `hasCircleHomology_compl_range`, `hasHomologyOne_compl_of_circles` (1a), `hasHomologyOne_compl_figureEight` (1b).
`Appendix/Handlebody.lean`: `hasHomologyOne_compl_handlebody` (1c), `exists_embedding_handlebody`.

The definitions `TC.planarSurface`, `TC.handlebody` are not used in the statements: copied into a file that imports only Mathlib they elaborate to different terms, and the comparator would refuse them. `holedDisc_eq_planarSurface` and
`solidDoubleTorus_eq_handlebody` say that ours are equal to them.
