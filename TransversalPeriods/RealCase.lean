/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.Tau

/-!
# Real eigenvalues: the zeros of `P_m` with `4d ≤ t²` (Section 3, proof of Theorem B)

See `blueprint/M03_RealCase.md`.
-/

namespace TP

/-- If `4d ≤ t²`, then `t = a + b` and `d = a b` with `a, b` real and `|b| ≤ |a|`. -/
theorem exists_real_roots {t d : ℤ} (h : 4 * d ≤ t ^ 2) :
    ∃ a b : ℝ, |b| ≤ |a| ∧ (t : ℝ) = a + b ∧ (d : ℝ) = a * b := by sorry

/-- The region `R₁` of the paper has few integer points: if `t = a + b`, `d = a b` are integers
with `|a| ≤ 1.6` and `|b| ≤ 1`, then `(t, d)` is one of six points. -/
theorem mem_of_small_roots {t d : ℤ} {a b : ℝ} (ha : |a| ≤ 8 / 5) (hb : |b| ≤ 1)
    (ht : (t : ℝ) = a + b) (hd : (d : ℝ) = a * b) :
    (t, d) ∈ ({(1, 0), (-1, 0), (2, 1), (-2, 1), (0, 0), (0, -1)} : Set (ℤ × ℤ)) := by sorry

/-- For `m > 2` odd and `a > 0`, `|b| ≤ a`: if `Q_m(a) + Q_m(b) = 0` then `b = -a`, or `a ≤ 1.6`
and `|b| ≤ 1`. -/
theorem region_of_odd {m : ℕ} (hm : Odd m) (h1 : m ≠ 1) {a b : ℝ} (hab : |b| ≤ a)
    (h : Q m a + Q m b = 0) : b = -a ∨ (a ≤ 8 / 5 ∧ |b| ≤ 1) := by sorry

/-- For `m > 2` even and `|b| ≤ |a|`: if `Q_m(a) + Q_m(b) = 0` then `|a| ≤ 1.6` and `|b| ≤ 1`. -/
theorem region_of_even {m : ℕ} (hm : Even m) (h2 : 2 < m) {a b : ℝ} (hab : |b| ≤ |a|)
    (h : Q m a + Q m b = 0) : |a| ≤ 8 / 5 ∧ |b| ≤ 1 := by sorry

/-- Theorem B(a), arithmetic form. -/
theorem P_eq_zero_iff_of_odd {m : ℕ} (hm : Odd m) (h1 : m ≠ 1) {t d : ℤ} (h : 4 * d ≤ t ^ 2) :
    P m t d = 0 ↔ (t, d) ∈ ({(1, 0), (-1, 0), (2, 1), (-2, 1)} : Set (ℤ × ℤ)) ∨
      (t = 0 ∧ d ≤ 0) := by sorry

/-- Theorem B(c), arithmetic form. -/
theorem P_eq_zero_iff_of_even {m : ℕ} (hm : Even m) (h2 : 2 < m) {t d : ℤ}
    (h : 4 * d ≤ t ^ 2) :
    P m t d = 0 ↔
      (t, d) ∈ ({(1, 0), (-1, 0), (2, 1), (-2, 1), (0, 0), (0, -1)} : Set (ℤ × ℤ)) := by sorry

/-- Theorem B(d), arithmetic form. -/
theorem P_two_eq_zero_iff {t d : ℤ} (h : 4 * d ≤ t ^ 2) :
    P 2 t d = 0 ↔ (t, d) ∈ ({(1, 0), (2, 1), (0, 0)} : Set (ℤ × ℤ)) := by sorry

/-- The Lefschetz numbers of period `m` for a map of degree `D` of the circle:
`l(g^m) = ∑_{r ∣ m} μ(m/r) (1 - D^r)`.  They vanish exactly for `D = 1`, for `D = 0` and `m > 1`,
and for `D = -1` and `m > 2`.  In particular the sets `L_D` displayed on p. 4781 are wrong for
`D = -1` (the set is `{1, 2}`, not `{1}`) and `D = -2` (it is `ℕ`, not `ℕ ∖ {2}`). -/
theorem circle_eq_zero_iff {m : ℕ} (hm : m ≠ 0) (D : ℤ) :
    ∑ r ∈ m.divisors, ArithmeticFunction.moebius (m / r) * (1 - D ^ r) = 0 ↔
      D = 1 ∨ (D = 0 ∧ m ≠ 1) ∨ (D = -1 ∧ 2 < m) := by sorry

end TP
