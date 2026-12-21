/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.Defs

/-!
# The polynomials `Q_m` (Section 3, Lemmas 3.1–3.6 and Proposition 3.4)

See `blueprint/M01_QPoly.md`.
-/

namespace TP

open Polynomial

section Algebra

variable {R : Type*} [CommRing R]

/-- `Q_1(x) = x`. -/
theorem Q_one (x : R) : Q 1 x = x := by sorry

/-- `Q` commutes with ring homomorphisms. -/
theorem map_Q {S : Type*} [CommRing S] (φ : R →+* S) (m : ℕ) (x : R) :
    φ (Q m x) = Q m (φ x) := by sorry

/-- Lemma 3.1(a): `Q_m(x) = Q_{p₁⋯p_n}(x^{m/(p₁⋯p_n)})`, `p₁, …, p_n` the prime factors of `m`. -/
theorem Q_eq_Q_prod_primeFactors {m : ℕ} (hm : m ≠ 0) (x : R) :
    Q m x = Q (∏ p ∈ m.primeFactors, p) (x ^ (m / ∏ p ∈ m.primeFactors, p)) := by sorry

/-- Lemma 3.1(b), in the form used for induction: `Q_{pn}(x) = Q_n(x^p) - Q_n(x)` for `p ∤ n`. -/
theorem Q_prime_mul {p n : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) (x : R) :
    Q (p * n) x = Q n (x ^ p) - Q n x := by sorry

/-- Lemma 3.1(b). -/
theorem Q_squarefree {m p : ℕ} (hm : Squarefree m) (hp : p.Prime) (hpm : p ∣ m) (x : R) :
    Q m x = Q (m / p) (x ^ p) - Q (m / p) x := by sorry

/-- Lemma 3.1(a) for one repeated prime: `Q_{pn}(x) = Q_n(x^p)` for `p ∣ n`. -/
theorem Q_prime_mul_of_dvd {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) (x : R) :
    Q (p * n) x = Q n (x ^ p) := by sorry

/-- Lemma 3.1(c): `Q_m` is odd for `m` odd. -/
theorem Q_neg_of_odd {m : ℕ} (hm : Odd m) (x : R) : Q m (-x) = -Q m x := by sorry

/-- Lemma 3.1(d): `Q_m` is even for `4 ∣ m`. -/
theorem Q_neg_of_four_dvd {m : ℕ} (hm : 4 ∣ m) (x : R) : Q m (-x) = Q m x := by sorry

/-- Lemma 3.1(e): `Q_{2n}(x) = Q_n(x²) - Q_n(x)` for `n` odd. -/
theorem Q_two_mul_of_odd {n : ℕ} (hn : Odd n) (x : R) :
    Q (2 * n) x = Q n (x ^ 2) - Q n x := by sorry

/-- Lemma 3.1(f). -/
theorem Q_zero_right (m : ℕ) : Q m (0 : R) = 0 := by sorry

/-- Lemma 3.1(g). -/
theorem Q_one_right {m : ℕ} (hm : m ≠ 1) : Q m (1 : R) = 0 := by sorry

/-- Lemma 3.1(h). -/
theorem Q_neg_one_right {m : ℕ} (hm : 2 < m) : Q m (-1 : R) = 0 := by sorry

end Algebra

/-- Lemma 3.2: `|Q_m(x)| ≤ 2^n` for `|x| ≤ 1`, `n` the number of prime factors of `m`. -/
theorem abs_Q_le {m : ℕ} (hm : m ≠ 0) {x : ℝ} (hx : |x| ≤ 1) :
    |Q m x| ≤ 2 ^ m.primeFactors.card := by sorry

/-- The coefficients of `Q_m(1 + X)` are nonnegative (equivalent to Lemma 3.3). -/
theorem coeff_Q_one_add_X_nonneg (m i : ℕ) : 0 ≤ (Q m (1 + X : ℤ[X])).coeff i := by sorry

/-- Lemma 3.3: all derivatives of `Q_m` at `1` are nonnegative. -/
theorem eval_one_iterate_derivative_Q_nonneg (m i : ℕ) :
    0 ≤ (derivative^[i] (Q m (X : ℤ[X]))).eval 1 := by sorry

/-- Lemma 3.6(a), for all `m`: `Q_m'(1) = φ(m)`; for `m = p₁⋯p_n` this is `∏ (p_i - 1)`. -/
theorem eval_one_derivative_Q (m : ℕ) :
    (derivative (Q m (X : ℤ[X]))).eval 1 = m.totient := by sorry

/-- Lemma 3.6(a) as printed. -/
theorem eval_one_derivative_Q_squarefree {m : ℕ} (hm : Squarefree m) :
    (derivative (Q m (X : ℤ[X]))).eval 1 = ∏ p ∈ m.primeFactors, ((p : ℤ) - 1) := by sorry

/-- Lemma 3.6(b). -/
theorem eval_one_derivative_derivative_Q {m : ℕ} (hm : Squarefree m) :
    (derivative (derivative (Q m (X : ℤ[X])))).eval 1 =
      ∏ p ∈ m.primeFactors, ((p : ℤ) ^ 2 - 1) - ∏ p ∈ m.primeFactors, ((p : ℤ) - 1) := by sorry

/-- Proposition 3.4(a), monotonicity (on the closed half line). -/
theorem strictMonoOn_Q {m : ℕ} (hm : m ≠ 0) : StrictMonoOn (Q m : ℝ → ℝ) (Set.Ici 1) := by sorry

/-- Proposition 3.4(a), positivity. -/
theorem Q_pos {m : ℕ} (hm : m ≠ 0) {x : ℝ} (hx : 1 < x) : 0 < Q m x := by sorry

/-- Proposition 3.4(b), monotonicity (on the closed half line). -/
theorem strictMonoOn_Q_of_odd {m : ℕ} (hm : Odd m) :
    StrictMonoOn (Q m : ℝ → ℝ) (Set.Iic (-1)) := by sorry

/-- Proposition 3.4(b), sign. -/
theorem Q_neg_of_lt_neg_one {m : ℕ} (hm : Odd m) {x : ℝ} (hx : x < -1) : Q m x < 0 := by sorry

/-- Proposition 3.4(c), monotonicity (on the closed half line). -/
theorem strictAntiOn_Q_of_even {m : ℕ} (hm : Even m) (h0 : m ≠ 0) :
    StrictAntiOn (Q m : ℝ → ℝ) (Set.Iic (-1)) := by sorry

/-- Proposition 3.4(c), sign. -/
theorem Q_pos_of_lt_neg_one {m : ℕ} (hm : Even m) (h0 : m ≠ 0) {x : ℝ} (hx : x < -1) :
    0 < Q m x := by sorry

/-- Lemma 3.5(a). -/
theorem abs_Q_le_abs_Q_neg (m : ℕ) {x : ℝ} (hx : 1 ≤ x) : |Q m x| ≤ |Q m (-x)| := by sorry

/-- Lemma 3.5(b). -/
theorem Q_two_mul_le_Q_neg {n : ℕ} (hn : Odd n) {x : ℝ} (hx : 1 ≤ x) :
    Q (2 * n) x ≤ Q (2 * n) (-x) := by sorry

/-- Lemma 3.5(c). -/
theorem Q_prod_primeFactors_le {m : ℕ} (hm : m ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    Q (∏ p ∈ m.primeFactors, p) x ≤ Q m x := by sorry

/-- Lemma 3.6(c): `Q_m(1.6) ≥ 2^n` for `m > 2`, `n` the number of prime factors of `m`. -/
theorem two_pow_le_Q {m : ℕ} (hm : 2 < m) : (2 : ℝ) ^ m.primeFactors.card ≤ Q m (8 / 5) := by
  sorry

end TP
