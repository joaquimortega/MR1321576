/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.RealCase

/-!
# Powers of two: `Z_2`, `Z_4`, `Z_{2^n}` (Propositions 4.2(a), 4.7(a), 4.8, Theorem D(b))

An elementary proof by Fermat descent, which replaces the theorems of Ljunggren, Cohn and Mordell
quoted in the paper, and determines `Z_{2^n}` for all `n ≥ 3`.  See `blueprint/M04_PowersOfTwo.md`.
-/

namespace TP

/-- Fermat: `x⁴ - y⁴ = z²` has only trivial solutions. -/
theorem fourth_sub_fourth {x y z : ℤ} (h : x ^ 4 - y ^ 4 = z ^ 2) : y = 0 ∨ z = 0 := by sorry

/-- `u⁴ - 2b² = 1` implies `b = 0`. -/
theorem eq_zero_of_fourth_sub_two_sq {u b : ℤ} (h : u ^ 4 - 2 * b ^ 2 = 1) : b = 0 := by sorry

/-- `u⁴ + 1 = 2b²` implies `u² = 1`. -/
theorem sq_eq_one_of_fourth_add_one {u b : ℤ} (h : u ^ 4 + 1 = 2 * b ^ 2) : u ^ 2 = 1 := by sorry

/-- `a⁴ - 2b⁴ = ±1` implies `b = 0` or `b² = 1`. -/
theorem fourth_sub_two_fourth {a b : ℤ} (h : a ^ 4 - 2 * b ^ 4 = 1 ∨ a ^ 4 - 2 * b ^ 4 = -1) :
    b = 0 ∨ b ^ 2 = 1 := by sorry

/-- `w² = 1 + 8v⁴` implies `v = 0` or `v² = 1`. -/
theorem sq_eq_one_add_eight_fourth {w v : ℤ} (h : w ^ 2 = 1 + 8 * v ^ 4) :
    v = 0 ∨ v ^ 2 = 1 := by sorry

/-- `x(x-1) = 2y²` parametrized: `x` and `x - 1` are, up to a common sign, a square and twice a
square. -/
theorem exists_of_mul_pred_eq_two_sq {x y : ℤ} (h : x * (x - 1) = 2 * y ^ 2) :
    ∃ a b : ℤ, y = a * b ∧ ((x = a ^ 2 ∧ x - 1 = 2 * b ^ 2) ∨ (x = 2 * b ^ 2 ∧ x - 1 = a ^ 2) ∨
      (x = -a ^ 2 ∧ x - 1 = -(2 * b ^ 2)) ∨ (x = -(2 * b ^ 2) ∧ x - 1 = -a ^ 2)) := by sorry

/-- `x(x-1) = 2y⁴` has only the solutions with `y ∈ {0, 1, -1}`. -/
theorem sq_le_one_of_mul_pred_eq_two_fourth {x y : ℤ} (h : x * (x - 1) = 2 * y ^ 4) :
    y = 0 ∨ y ^ 2 = 1 := by sorry

/-- Proposition 4.2(a): `Z_2 = {(t, t(t-1)/2)}`. -/
theorem Z_two : Z 2 = {x | 2 * x.2 = x.1 * (x.1 - 1)} := by sorry

/-- The expression of `P_4` in the proof of Proposition 4.8. -/
theorem P_four (t d : ℤ) :
    P 4 t d = -(2 * d ^ 2 + (2 - 4 * t ^ 2) * d + t ^ 4 - t ^ 2) := by sorry

/-- Proposition 4.8. -/
theorem Z_four : Z 4 = {(1, 1), (-1, 1), (1, 0), (-1, 0), (0, -1), (0, 0), (2, 1), (-2, 1),
    (2, 6), (-2, 6)} := by sorry

/-- Theorem D(b) made explicit: for `n ≥ 3`, `Z_{2^n}` has exactly nine points.  The printed
theorem says only that it is finite, and the conjecture of p. 4784 omits `(0, 1)`. -/
theorem Z_two_pow {n : ℕ} (hn : 3 ≤ n) : Z (2 ^ n) = {(1, 1), (-1, 1), (1, 0), (-1, 0), (0, -1),
    (0, 0), (0, 1), (2, 1), (-2, 1)} := by sorry

end TP
