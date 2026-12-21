/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.OddPrimePowers
import TransversalPeriods.Zeta

/-!
# Main theorems: Theorems A, B, D and Corollaries C, E

See `blueprint/M11_Main.md`.  Corrected statements: Theorem D(a) (third part: `m` odd).
-/

namespace TP

open Function Manifold

section TheoremA

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [T2Space M]

/-- **Theorem A.** Let `f` be a transversal map of a compact manifold with `l(f^m) ≠ 0`, `m ≥ 1`.
(a) If `m` is odd then `m ∈ Per(f)`.  (b) If `m` is even then `{m/2, m} ∩ Per(f) ≠ ∅`.
The Lefschetz–Hopf formula for the iterates of `f` is assumed. -/
theorem theoremA {f : C(M, M)} (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) {m : ℕ} (hm : 0 < m)
    (h : lefschetzPeriod f m ≠ 0) :
    (Odd m → m ∈ periods f) ∧ (Even m → (({m / 2, m} : Set ℕ) ∩ periods f).Nonempty) := by sorry

/-- For a transversal map of a manifold with the homology (1), the trace and the determinant of
`f_{*1}` are integers; so the hypotheses `trace = t`, `det = d` with `t, d ∈ ℤ` below are no
restriction. -/
theorem trace_det_integers {f : C(M, M)} (hM : HasHomologyOne M) (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) :
    ∃ t d : ℤ, LinearMap.trace ℚ (Homology M 1) (homologyMap f 1) = t ∧
      LinearMap.det (homologyMap f 1) = d := by sorry

end TheoremA

/-- **Theorem B.** Let `M` have the rational homology (1) and let `t`, `d` be the trace and the
determinant of `f_{*1}`, whose eigenvalues are assumed real.  (Neither the manifold structure nor
transversality is needed.  The finiteness of `H_1` follows from `hM.one`; it is an instance argument
only because `RealEigenvalues` uses it.) -/
theorem theoremB {M : Type} [TopologicalSpace M] [Module.Finite ℚ (Homology M 1)]
    (hM : HasHomologyOne M) (f : C(M, M)) (hreal : RealEigenvalues (homologyMap f 1)) {t d : ℤ}
    (ht : LinearMap.trace ℚ (Homology M 1) (homologyMap f 1) = t)
    (hd : LinearMap.det (homologyMap f 1) = d) :
    (∀ m, 1 < m → Odd m → (lefschetzPeriod f m = 0 ↔
      (t, d) ∈ ({(1, 0), (-1, 0), (2, 1), (-2, 1)} ∪ {x | x.1 = 0 ∧ x.2 ≤ 0} : Set (ℤ × ℤ)))) ∧
    (lefschetzPeriod f 1 = lefschetzNumber f ∧ (lefschetzNumber f = 0 ↔ t = 1)) ∧
    (∀ m, 2 < m → Even m → (lefschetzPeriod f m = 0 ↔
      (t, d) ∈ ({(1, 0), (-1, 0), (2, 1), (-2, 1), (0, 0), (0, -1)} : Set (ℤ × ℤ)))) ∧
    (lefschetzPeriod f 2 = 0 ↔ (t, d) ∈ ({(1, 0), (2, 1), (0, 0)} : Set (ℤ × ℤ))) := by sorry

/-- **Corollary C.** `4d ≤ t²` says that the eigenvalues of `f_{*1}` are real
(`TP.realEigenvalues_iff`). -/
theorem corollaryC {t d : ℤ} (hreal : 4 * d ≤ t ^ 2) :
    ((t, d) ≠ (1, 0) → ForcesPeriod t d Set.univ) ∧
    ((t, d) ∉ ({(1, 0), (-1, 0), (2, 1), (-2, 1)} ∪ {x | x.1 = 0 ∧ x.2 ≤ 0} : Set (ℤ × ℤ)) →
      ∀ m, 1 < m → Odd m → ForcesPeriod t d {m}) ∧
    (t ≠ 1 → ForcesPeriod t d {1}) ∧
    ((t, d) ∉ ({(1, 0), (-1, 0), (2, 1), (-2, 1), (0, 0), (0, -1)} : Set (ℤ × ℤ)) →
      ∀ q, Odd q → ∀ k : ℕ, ForcesPeriod t d {2 ^ k * q, 2 ^ (k + 1) * q}) := by sorry

/-- `P_m` is the Lefschetz number of period `m`: for `M` with the homology (1),
`l(f^m) = 0 ↔ (t, d) ∈ Z_m`.  This connects Theorem D with maps. -/
theorem lefschetzPeriod_eq_zero_iff {M : Type} [TopologicalSpace M] (hM : HasHomologyOne M)
    (f : C(M, M)) {t d : ℤ} (ht : LinearMap.trace ℚ (Homology M 1) (homologyMap f 1) = t)
    (hd : LinearMap.det (homologyMap f 1) = d) (m : ℕ) :
    lefschetzPeriod f m = 0 ↔ (t, d) ∈ Z m := by sorry

/-- **Theorem D(a)**, corrected: the third part needs `m` odd. -/
theorem theoremD_a : (∀ m, 1 < m → Odd m → T ⊆ Z m) ∧ Z 1 = {x | x.1 = 1} ∧
    (∀ m, 9 ∣ m → Odd m → V ⊆ Z m) := by sorry

/-- The third part of **Theorem D(a)** as printed ("if `m` is a multiple of `9`, then `V ⊆ Z_m`") is
false; it fails for every even `m`. -/
theorem theoremD_a_printed_false : (¬ ∀ m, 0 < m → 9 ∣ m → V ⊆ Z m) ∧
    ∀ m, 0 < m → Even m → ¬ V ⊆ Z m := by sorry

/-- **Theorem D(b)**, with the exact value of `Z_{2^n}` for `n ≥ 3`. -/
theorem theoremD_b : Z 2 = {x | 2 * x.2 = x.1 * (x.1 - 1)} ∧
    Z 4 = {(1, 1), (-1, 1), (1, 0), (-1, 0), (0, -1), (0, 0), (2, 1), (-2, 1), (2, 6), (-2, 6)} ∧
    ∀ n, 3 ≤ n → Z (2 ^ n) = {(1, 1), (-1, 1), (1, 0), (-1, 0), (0, -1), (0, 0), (0, 1), (2, 1),
      (-2, 1)} := by sorry

/-- **Theorem D(c).** -/
theorem theoremD_c : Z 3 = T ∪ {x | 3 * x.2 = x.1 ^ 2 - 1} ∧
    ∀ n, 2 ≤ n → (Z (3 ^ n) \ (T ∪ V)).Finite := by sorry

/-- **Theorem D(d).** -/
theorem theoremD_d : (∀ p, p.Prime → 5 ≤ p → ∀ n, 1 ≤ n → (Z (p ^ n) \ T).Finite) ∧
    Z 5 \ T = {(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1), (2, 3), (-2, 3)} ∧
    ∀ n, 1 < n → Z (5 ^ n) \ T = {(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} := by sorry

/-- **Theorem D(e).** -/
theorem theoremD_e {p : ℕ} (hp : p.Prime) (h5 : 5 < p) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
    Z (p ^ n) \ T = {(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} := by sorry

/-- **Theorem D(f)**, with the converses. -/
theorem theoremD_f {m : ℕ} (hm : 0 < m) :
    ((1, 1) ∈ Z m ↔ m ∉ ({2, 3, 6} : Set ℕ)) ∧ ((-1, 1) ∈ Z m ↔ m ∉ ({1, 3} : Set ℕ)) := by sorry

/-- **Corollary E.** -/
theorem corollaryE :
    (∀ t d : ℤ, 2 * d ≠ t * (t - 1) → ForcesPeriod t d {1, 2}) ∧
    (∀ t d : ℤ, (t, d) ∉ ({x | 3 * x.2 = x.1 ^ 2 - 1} ∪ T : Set (ℤ × ℤ)) →
      ForcesPeriod t d {3}) ∧
    (∀ t d : ℤ, (t, d) ∉ ({(1, 1), (-1, 1), (1, 0), (-1, 0), (0, -1), (0, 0), (2, 1), (-2, 1),
      (2, 6), (-2, 6)} : Set (ℤ × ℤ)) → ForcesPeriod t d {2, 4}) ∧
    (∀ n, 3 ≤ n → ∃ S : Set (ℤ × ℤ), S.Finite ∧ ∀ t d, (t, d) ∉ S →
      ForcesPeriod t d {2 ^ (n - 1), 2 ^ n}) ∧
    (∀ n, 2 ≤ n → ∃ S : Set (ℤ × ℤ), S.Finite ∧ ∀ t d, (t, d) ∉ T ∪ V → (t, d) ∉ S →
      ForcesPeriod t d {3 ^ n}) ∧
    (∀ n, 1 ≤ n → ∀ t d : ℤ, (t, d) ∉ T ∪ ({(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1),
      (2, 3), (-2, 3)} : Set (ℤ × ℤ)) → ForcesPeriod t d {5 ^ n}) ∧
    (∀ n, 2 ≤ n → ForcesPeriod 2 3 {5 ^ n} ∧ ForcesPeriod (-2) 3 {5 ^ n}) ∧
    (∀ p, p.Prime → 5 < p → ∀ n, 1 ≤ n → ∃ S : Set (ℤ × ℤ), S.Finite ∧ ∀ t d, (t, d) ∉ T →
      (t, d) ∉ S → ForcesPeriod t d {p ^ n}) ∧
    (∀ p, p.Prime → 5 < p → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ t d : ℤ,
      (t, d) ∉ T ∪ ({(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} : Set (ℤ × ℤ)) →
      ForcesPeriod t d {p ^ n}) := by sorry

/-- The conjecture of p. 4784 is false: it fails for `m = 9` (`(1, 2) ∈ Z_9`) and for every even
`m > 6` (`(0, 1) ∈ Z_m`). The printed value of `Z_6` is also wrong. -/
theorem conjecture_printed_false : Z 9 ≠ conjecturedZ 9 ∧
    (∀ m, 6 < m → Even m → Z m ≠ conjecturedZ m) ∧
    Z 6 ≠ {(1, 0), (-1, 0), (0, -1), (0, 0), (2, 1), (-2, 1)} := by sorry

/-- For powers of two the conjecture of p. 4784 is true once `(0, 1)` is added. -/
theorem conjecture_two_pow {n : ℕ} (hn : 3 ≤ n) :
    Z (2 ^ n) = conjecturedZ (2 ^ n) ∪ {(0, 1)} := by sorry

end TP
