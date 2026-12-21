/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.Tau

/-!
# Squares in the Lucas sequence and `Z_5` (Proposition 4.2(c), second part)

Cohn's theorem that `t⁴ + 4 = 5b²` only for `t² ∈ {1, 4}`.  The Lucas numbers are
`τ_n(1, -1)`.  See `blueprint/M06_Lucas.md`.
-/

namespace TP

/-- `X² - 5Y² = -4` with `X, Y > 0` implies `X = L_n` for an odd `n`. -/
theorem exists_lucas_of_pell {X Y : ℤ} (hX : 0 < X) (hY : 0 < Y) (h : X ^ 2 - 5 * Y ^ 2 = -4) :
    ∃ n : ℕ, Odd n ∧ X = tau n 1 (-1) := by sorry

/-- `L_{m+2k} ≡ -L_m (mod L_k)` for `k` even. -/
theorem lucas_add_two_mul {k : ℕ} (hk : Even k) (m : ℕ) :
    tau k (1 : ℤ) (-1) ∣ tau (m + 2 * k) 1 (-1) + tau m 1 (-1) := by sorry

/-- `L_k ≡ 3 (mod 4)` and `L_k > 0` for `k` even, `3 ∤ k`. -/
theorem lucas_mod_four {k : ℕ} (hk : Even k) (h3 : ¬ 3 ∣ k) :
    tau k (1 : ℤ) (-1) % 4 = 3 ∧ 0 < tau k (1 : ℤ) (-1) := by sorry

/-- Cohn: `L_n` with `n` odd is a square only for `n = 1, 3`. -/
theorem lucas_eq_sq {n : ℕ} (hn : Odd n) {t : ℤ} (h : tau n (1 : ℤ) (-1) = t ^ 2) :
    n = 1 ∨ n = 3 := by sorry

/-- Cohn: `t⁴ + 4 = 5b²` implies `t² = 1` or `t² = 4`. -/
theorem sq_of_fourth_add_four {t b : ℤ} (h : t ^ 4 + 4 = 5 * b ^ 2) : t ^ 2 = 1 ∨ t ^ 2 = 4 := by
  sorry

/-- `P_5(t, d) = -t (t⁴ - 5dt² + 5d² - 1)`. -/
theorem P_five (t d : ℤ) : P 5 t d = -(t * (t ^ 4 - 5 * d * t ^ 2 + 5 * d ^ 2 - 1)) := by sorry

/-- Proposition 4.2(c), second part. -/
theorem Z_five :
    Z 5 \ T = {(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1), (2, 3), (-2, 3)} := by sorry

end TP
