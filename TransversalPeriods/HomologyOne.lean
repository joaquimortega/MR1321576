/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.RealCase

/-!
# Lefschetz numbers of maps of spaces with the homology (1)

`L(f^m) = 1 - (λ₁^m + λ₂^m)`, hence `l(f^m) = P_m(t, d)`; integrality of `t` and `d`.
See `blueprint/M08_Homology.md`.
-/

namespace TP

variable {M : Type} [TopologicalSpace M]

/-- Functoriality of homology: iterates. -/
theorem homologyMap_iter (f : C(M, M)) (m k : ℕ) :
    homologyMap (iter f m) k = homologyMap f k ^ m := by sorry

/-- `iter (iter f a) b = iter f (a * b)`. -/
theorem iter_iter (f : C(M, M)) (a b : ℕ) : iter (iter f a) b = iter f (a * b) := by sorry

/-- If `H_0(M; ℚ) ≈ ℚ` then `f_{*0}` is the identity. -/
theorem homologyMap_zero (h : Module.finrank ℚ (Homology M 0) = 1) (f : C(M, M)) :
    homologyMap f 0 = 1 := by sorry

/-- `L(f) = 1 - trace f_{*1}` for spaces with the homology (1). -/
theorem lefschetzNumber_eq (h : HasHomologyOne M) (f : C(M, M)) :
    lefschetzNumber f = 1 - LinearMap.trace ℚ (Homology M 1) (homologyMap f 1) := by sorry

/-- The power sums of the eigenvalues in dimension two: `trace (φ^r) = τ_r(trace φ, det φ)`. -/
theorem trace_pow_eq_tau {V : Type} [AddCommGroup V] [Module ℚ V] (h : Module.finrank ℚ V = 2)
    (φ : V →ₗ[ℚ] V) (r : ℕ) :
    LinearMap.trace ℚ V (φ ^ r) = tau r (LinearMap.trace ℚ V φ) (LinearMap.det φ) := by sorry

/-- `l(f^m) = P_m(t, d)`. -/
theorem lefschetzPeriod_eq_P (h : HasHomologyOne M) (f : C(M, M)) {t d : ℤ}
    (ht : LinearMap.trace ℚ (Homology M 1) (homologyMap f 1) = t)
    (hd : LinearMap.det (homologyMap f 1) = d) (m : ℕ) :
    lefschetzPeriod f m = (P m t d : ℤ) := by sorry

/-- In dimension two the eigenvalues are real exactly when `4 det φ ≤ (trace φ)²`. -/
theorem realEigenvalues_iff {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (h : Module.finrank ℚ V = 2) (φ : V →ₗ[ℚ] V) :
    RealEigenvalues φ ↔ 4 * LinearMap.det φ ≤ LinearMap.trace ℚ V φ ^ 2 := by sorry

/-- If the power sums `τ_1`, `τ_2`, `τ_4` of rational `t, d` are integers, then `t` and `d` are
integers. -/
theorem exists_int_of_tau {t d : ℚ} (h1 : ∃ z : ℤ, tau 1 t d = z) (h2 : ∃ z : ℤ, tau 2 t d = z)
    (h4 : ∃ z : ℤ, tau 4 t d = z) : ∃ a b : ℤ, t = a ∧ d = b := by sorry

/-- If all Lefschetz numbers `L(f^m)` are integers, then so are the trace and the determinant of
`f_{*1}` (in the paper `f_{*1}` "corresponds to some `2 × 2` integral matrix"). -/
theorem exists_int_trace_det (h : HasHomologyOne M) (f : C(M, M))
    (hL : ∀ m, 0 < m → ∃ z : ℤ, lefschetzNumber (iter f m) = z) :
    ∃ t d : ℤ, LinearMap.trace ℚ (Homology M 1) (homologyMap f 1) = t ∧
      LinearMap.det (homologyMap f 1) = d := by sorry

end TP
