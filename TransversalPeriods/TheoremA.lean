/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.Tau

/-!
# Theorem A: Lefschetz numbers of period `m` and periodic points

The proof goes directly from the Lefschetz–Hopf formula for the iterates to a formula for
`l(f^m)`, without zeta functions.  See `blueprint/M09_TheoremA.md`.
-/

namespace TP

open Function Manifold

section LinearAlgebra

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- `det q(A) ≥ 0` for a real polynomial `q` that is nonnegative on `ℝ`. -/
theorem det_aeval_nonneg {q : Polynomial ℝ} (hq : ∀ x : ℝ, 0 ≤ q.eval x) (A : E →ₗ[ℝ] E) :
    0 ≤ LinearMap.det (Polynomial.aeval A q) := by sorry

/-- `sign det (1 - A^k) = sign det (1 - A)` for `k` odd, if `det (1 - A^k) ≠ 0`. -/
theorem sign_det_one_sub_pow_of_odd (A : E →ₗ[ℝ] E) {k : ℕ} (hk : Odd k)
    (h : LinearMap.det (1 - A ^ k) ≠ 0) :
    SignType.sign (LinearMap.det (1 - A ^ k)) = SignType.sign (LinearMap.det (1 - A)) := by sorry

/-- `sign det (1 - A^k) = sign det (1 - A²)` for `k` even, if `det (1 - A^k) ≠ 0`. -/
theorem sign_det_one_sub_pow_of_even (A : E →ₗ[ℝ] E) {k : ℕ} (hk : Even k)
    (h : LinearMap.det (1 - A ^ k) ≠ 0) :
    SignType.sign (LinearMap.det (1 - A ^ k)) = SignType.sign (LinearMap.det (1 - A ^ 2)) := by
  sorry

end LinearAlgebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- The points of minimal period `m`. -/
def perPts (f : M → M) (m : ℕ) : Set M := {x | minimalPeriod f x = m}

/-- `Per(f)` in terms of `minimalPeriod`. -/
theorem mem_periods_iff {f : M → M} {m : ℕ} : m ∈ periods f ↔ 0 < m ∧ (perPts f m).Nonempty := by
  sorry

/-- Chain rule at a periodic point: `d(f^{pj})(x) = (d(f^p)(x))^j` if `f^p(x) = x`. -/
theorem derivAt_iterate_mul [IsManifold I 1 M] {f : M → M} (hf : ContMDiff I I 1 f) {p : ℕ}
    {x : M} (hx : f^[p] x = x) (j : ℕ) :
    derivAt I f^[p * j] x = derivAt I f^[p] x ^ j := by sorry

/-- `det (1 - d(f^p))` is constant along a periodic orbit. -/
theorem detOneSub_apply [IsManifold I 1 M] [FiniteDimensional ℝ E] {f : M → M}
    (hf : ContMDiff I I 1 f) {p : ℕ} {x : M} (hx : f^[p] x = x) :
    detOneSub I f^[p] (f x) = detOneSub I f^[p] x := by sorry

/-- A nondegenerate fixed point in the interior is isolated in the set of fixed points. -/
theorem eventually_ne_of_detOneSub_ne_zero [IsManifold I 1 M] [FiniteDimensional ℝ E]
    {g : M → M} (hg : ContMDiff I I 1 g) {x : M} (hx : g x = x) (hd : detOneSub I g x ≠ 0) :
    ∀ᶠ y in nhdsWithin x {x}ᶜ, g y ≠ y := by sorry

/-- "Since `M` is compact, the cardinal of `Fix(f^m)` is finite" (p. 4780). -/
theorem finite_fixedPoints_iterate [IsManifold I 1 M] [FiniteDimensional ℝ E] [CompactSpace M]
    [T2Space M] {f : M → M} (hf : IsTransversal I f) {m : ℕ} (hm : 0 < m) :
    (fixedPoints f^[m]).Finite := by sorry

/-- The formula for `l(f^m)`: only the points of period `m`, and of period `m/2` if `m` is even,
contribute. -/
theorem lefschetzPeriod_eq_sum [IsManifold I 1 M] [FiniteDimensional ℝ E] [CompactSpace M]
    [T2Space M] {f : C(M, M)} (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) {m : ℕ} (hm : 0 < m) :
    lefschetzPeriod f m =
      ((∑ᶠ x ∈ perPts f m, (SignType.sign (detOneSub I f^[m] x) : ℤ) +
        if Even m then ∑ᶠ x ∈ perPts f (m / 2), ((SignType.sign (detOneSub I f^[m] x) : ℤ) -
          (SignType.sign (detOneSub I f^[m / 2] x) : ℤ)) else 0 : ℤ) : ℚ) := by sorry

/-- The sum over the points of period `p` of a function that is constant along the orbits is
divisible by `p`. -/
theorem dvd_finsum_perPts {f : M → M} {p : ℕ} (hp : 0 < p) (hfin : (perPts f p).Finite)
    {s : M → ℤ} (hs : ∀ x ∈ perPts f p, s (f x) = s x) : (p : ℤ) ∣ ∑ᶠ x ∈ perPts f p, s x := by
  sorry

/-- **Theorem A**, both parts. -/
theorem mem_periods_of_lefschetzPeriod_ne_zero [IsManifold I 1 M] [FiniteDimensional ℝ E]
    [CompactSpace M] [T2Space M] {f : C(M, M)} (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) {m : ℕ} (hm : 0 < m)
    (h : lefschetzPeriod f m ≠ 0) :
    (Odd m → m ∈ periods f) ∧ (Even m → (({m / 2, m} : Set ℕ) ∩ periods f).Nonempty) := by sorry

/-- Dold's congruence for transversal maps (quoted on p. 4780): `m` divides `l(f^m)`. -/
theorem dold_dvd [IsManifold I 1 M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    {f : C(M, M)} (hf : IsTransversal I f) (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m))
    {m : ℕ} (hm : 0 < m) : ∃ z : ℤ, lefschetzPeriod f m = (m * z : ℤ) := by sorry

/-- The Lefschetz numbers of the iterates of a transversal map are integers. -/
theorem exists_int_lefschetzNumber [IsManifold I 1 M] [FiniteDimensional ℝ E] [CompactSpace M]
    [T2Space M] {f : C(M, M)} (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) {m : ℕ} (hm : 0 < m) :
    ∃ z : ℤ, lefschetzNumber (iter f m) = z := by sorry

end TP
