/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.HomologyOne
import TransversalPeriods.TheoremA

/-!
# The Lefschetz zeta function (Section 2)

Franks' Proposition 2.1, the product formula (2) and the rational expression of `Z_f`.
See `blueprint/M10_Zeta.md`.
-/

namespace TP

open Function Manifold PowerSeries
open scoped PowerSeries.WithPiTopology

/-- `zetaSeries` turns sums into products. -/
theorem zetaSeries_add (L L' : ℕ → ℚ) :
    zetaSeries (fun m => L m + L' m) = zetaSeries L * zetaSeries L' := by sorry

/-- The basic factor: `exp (∑_j ε^j t^{pj} / j) = (1 - ε t^p)⁻¹`. -/
theorem zetaSeries_basic (ε : ℚ) {p : ℕ} (hp : 0 < p) :
    zetaSeries (fun m => if p ∣ m then p * ε ^ (m / p) else 0) =
      (1 - C ε * (X : ℚ⟦X⟧) ^ p)⁻¹ := by sorry

/-- The inversion formula (p. 4780): `L(f^m) = ∑_{r ∣ m} l(f^r)`. -/
theorem lefschetzNumber_eq_sum {M : Type} [TopologicalSpace M] (f : C(M, M)) {m : ℕ}
    (hm : 0 < m) : lefschetzNumber (iter f m) = ∑ r ∈ m.divisors, lefschetzPeriod f r := by sorry

/-- The formal relation (2): `Z(t) = ∏_{m ≥ 1} (1 - t^m)^{-l_m / m}`, for integers `l_m` divisible
by `m` and `L_m = ∑_{r ∣ m} l_r`. -/
theorem hasProd_zetaSeries {l : ℕ → ℤ} (hl : ∀ m : ℕ, 0 < m → (m : ℤ) ∣ l m) {L : ℕ → ℚ}
    (hL : ∀ m : ℕ, 0 < m → L m = ∑ r ∈ m.divisors, (l r : ℚ)) :
    HasProd (fun m : ℕ => powInt (1 - (X : ℚ⟦X⟧) ^ (m + 1)) (-(l (m + 1) / (m + 1 : ℕ))))
      (zetaSeries L) := by sorry

/-- The rational expression for one endomorphism:
`exp (∑ trace (φ^m) t^m / m) · det (1 - tφ) = 1`. -/
theorem zetaSeries_trace_mul {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (φ : V →ₗ[ℚ] V) :
    zetaSeries (fun m => LinearMap.trace ℚ V (φ ^ m)) * (φ.charpoly.reverse : ℚ⟦X⟧) = 1 := by sorry

/-- The rational expression of the zeta function (p. 4785), for a space whose homology is finite
dimensional and vanishes in degrees `≥ N`; `det (1 - t f_{*k})` is the reverse of the
characteristic polynomial. -/
theorem lefschetzZeta_mul_prod {M : Type} [TopologicalSpace M] [∀ k, Module.Finite ℚ (Homology M k)]
    {N : ℕ} (hN : ∀ k, N ≤ k → Subsingleton (Homology M k)) (f : C(M, M)) :
    lefschetzZeta f *
        ∏ k ∈ (Finset.range N).filter Even, ((homologyMap f k).charpoly.reverse : ℚ⟦X⟧) =
      ∏ k ∈ (Finset.range N).filter Odd, ((homologyMap f k).charpoly.reverse : ℚ⟦X⟧) := by sorry

section EigenvalueSigns

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- `sign det (1 - A) = (-1)^{u₊(A)}`. -/
theorem sign_det_one_sub (A : E →ₗ[ℝ] E) (h : LinearMap.det (1 - A) ≠ 0) :
    (SignType.sign (LinearMap.det (1 - A)) : ℤ) = (-1) ^ uPlus A := by sorry

/-- `sign det (1 - A²) = (-1)^{u₊(A) + u₋(A)}`. -/
theorem sign_det_one_sub_sq (A : E →ₗ[ℝ] E) (h : LinearMap.det (1 - A ^ 2) ≠ 0) :
    (SignType.sign (LinearMap.det (1 - A ^ 2)) : ℤ) = (-1) ^ (uPlus A + uMinus A) := by sorry

end EigenvalueSigns

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- `u₊` and `u₋` are well defined on periodic orbits: the characteristic polynomial of `d(f^p)` is
constant along an orbit of period `p`. -/
theorem charpoly_derivAt_apply {f : M → M} (hf : ContMDiff I I 1 f) {p : ℕ} {x : M}
    (hx : f^[p] x = x) :
    (derivAt I f^[p] (f x)).charpoly = (derivAt I f^[p] x).charpoly := by sorry

/-- **Proposition 2.1** (Franks): `Z_f(t) = ∏_γ (1 - (-1)^{u₋(γ)} t^{p(γ)})^{(-1)^{u₊(γ)+u₋(γ)+1}}`,
the product over the periodic orbits `γ`, with `x γ` any choice of a point in each orbit.
The convergence is that of the product topology; as the coefficients are integers, every coefficient
of the partial products is eventually constant. -/
theorem hasProd_lefschetzZeta [CompactSpace M] [T2Space M] {f : C(M, M)} (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) (x : orbits f → M) (hx : ∀ γ, x γ ∈ γ.1) :
    HasProd (fun γ : orbits f =>
      powInt (1 - C ((-1) ^ uMinus (derivAt I f^[γ.1.ncard] (x γ))) * (X : ℚ⟦X⟧) ^ γ.1.ncard)
        ((-1) ^ (uPlus (derivAt I f^[γ.1.ncard] (x γ)) +
          uMinus (derivAt I f^[γ.1.ncard] (x γ)) + 1)))
      (lefschetzZeta f) := by sorry

end TP
