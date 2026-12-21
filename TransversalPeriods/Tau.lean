/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.QPoly

/-!
# The polynomials `τ_r` and `P_m` (Section 4: Lemmas 4.1, 4.3, Corollary 4.4; Theorem D(a), (f))

See `blueprint/M02_Tau.md`.
-/

namespace TP

open ArithmeticFunction

section Algebra

variable {R : Type*} [CommRing R]

/-- `τ_r(a + b, a b) = a^r + b^r`. -/
theorem tau_add_mul (r : ℕ) (a b : R) : tau r (a + b) (a * b) = a ^ r + b ^ r := by sorry

/-- `τ` commutes with ring homomorphisms. -/
theorem map_tau {S : Type*} [CommRing S] (φ : R →+* S) (r : ℕ) (t d : R) :
    φ (tau r t d) = tau r (φ t) (φ d) := by sorry

/-- `P` commutes with ring homomorphisms. -/
theorem map_P {S : Type*} [CommRing S] (φ : R →+* S) (m : ℕ) (t d : R) :
    φ (P m t d) = P m (φ t) (φ d) := by sorry

/-- (8), with the correct range `m ≠ 1`: `P_m(t, d) = -∑_{r ∣ m} μ(m/r) τ_r(t, d)`. -/
theorem P_eq_neg_sum {m : ℕ} (hm : m ≠ 1) (t d : R) :
    P m t d = -∑ r ∈ m.divisors, ((moebius (m / r) : ℤ) : R) * tau r t d := by sorry

/-- `P_1(t, d) = 1 - t`. -/
theorem P_one (t d : R) : P 1 t d = 1 - t := by sorry

/-- (4): `-l(f^m) = Q_m(λ₁) + Q_m(λ₂)` for `m ≠ 1`. -/
theorem P_add_mul {m : ℕ} (hm : m ≠ 1) (a b : R) : P m (a + b) (a * b) = -(Q m a + Q m b) := by
  sorry

/-- `P_p = τ_1 - τ_p` for a prime `p`. -/
theorem P_prime {p : ℕ} (hp : p.Prime) (t d : R) : P p t d = t - tau p t d := by sorry

/-- `τ_r(-t, d) = (-1)^r τ_r(t, d)`. -/
theorem tau_neg (r : ℕ) (t d : R) : tau r (-t) d = (-1) ^ r * tau r t d := by sorry

/-- `t ∣ τ_r(t, d)` for `r` odd (proof of Lemma 4.1(b)). -/
theorem dvd_tau_of_odd {r : ℕ} (hr : Odd r) (t d : R) : t ∣ tau r t d := by sorry

end Algebra

/-- `τ_{kr}(t, d) = τ_r(τ_k(t, d), d^k)`. -/
theorem tau_mul (k r : ℕ) (t d : ℤ) : tau (k * r) t d = tau r (tau k t d) (d ^ k) := by sorry

/-- Lemma 4.3(a), integer form: `P_{p^n}(t, d) = P_p(τ_k(t, d), d^k)` for `n ≥ 1`, `k = p^{n-1}`.
This is the map `g_{p^n}` of the paper from the integer zeros of `P_{p^n}` to those of `P_p`. -/
theorem P_prime_pow {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (t d : ℤ) :
    P (p ^ n) t d = P p (tau (p ^ (n - 1)) t d) (d ^ p ^ (n - 1)) := by sorry

/-- Lemma 4.3, complex form (both (a) and (b)): if `x = μ₁^k + μ₂^k` and `y = (μ₁ μ₂)^k` with
`k = p^{n-1}`, then `P_{p^n}(μ₁ + μ₂, μ₁ μ₂) = P_p(x, y)`. -/
theorem P_prime_pow_complex {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (a b : ℂ) :
    P (p ^ n) (a + b) (a * b) =
      P p (a ^ p ^ (n - 1) + b ^ p ^ (n - 1)) ((a * b) ^ p ^ (n - 1)) := by sorry

/-- Lemma 4.1(b), corrected (the printed statement omits the exception `m = 1`): in `ℤ[t, d]`, `t`
divides `P_m` if and only if `m` is odd and `m ≠ 1`. -/
theorem X_dvd_P_iff {m : ℕ} (hm : m ≠ 0) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ∣ P m (MvPolynomial.X 0) (MvPolynomial.X 1) ↔
      Odd m ∧ m ≠ 1 := by sorry

/-- For fixed `D`, `x` and `k ≥ 1` the equation `τ_k(T, D) = x` has finitely many solutions `T`
(the fibres of `g_{p^n}` over a given `D`). -/
theorem finite_tau_eq {k : ℕ} (hk : k ≠ 0) (D x : ℤ) : {t : ℤ | tau k t D = x}.Finite := by sorry

/-- For fixed `y` and `k ≥ 1` the equation `D^k = y` has finitely many solutions. -/
theorem finite_pow_eq {k : ℕ} (hk : k ≠ 0) (y : ℤ) : {D : ℤ | D ^ k = y}.Finite := by sorry

/-- Corollary 4.4: the fibres of `(t, d) ↦ (τ_k(t, d), d^k)`, `k ≥ 1`, are finite. -/
theorem finite_fibre {k : ℕ} (hk : k ≠ 0) (z : ℤ × ℤ) :
    {w : ℤ × ℤ | (tau k w.1 w.2, w.2 ^ k) = z}.Finite := by sorry

/-! ### Sequences that are combinations of the indicators `[e ∣ k]` -/

/-- Möbius inversion for one indicator: `∑_{r ∣ m} μ(m/r) [e ∣ r] = [m = e]`. -/
theorem sum_moebius_dvd {m e : ℕ} (hm : m ≠ 0) (he : e ≠ 0) :
    ∑ r ∈ m.divisors, moebius (m / r) * (if e ∣ r then 1 else 0) = if m = e then 1 else 0 := by
  sorry

/-- `P_m(0, 1) = 0` exactly for `m ∉ {1, 2, 4}` (NOTEBOOK: the conjecture of p. 4784 misses
`(0, 1)` for even `m`). -/
theorem P_zero_one_eq_zero_iff {m : ℕ} (hm : m ≠ 0) :
    P m (0 : ℤ) 1 = 0 ↔ m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4 := by sorry

/-- Theorem D(f), first part, with the converse: `P_m(1, 1) = 0` exactly for `m ∉ {2, 3, 6}`. -/
theorem P_one_one_eq_zero_iff {m : ℕ} (hm : m ≠ 0) :
    P m (1 : ℤ) 1 = 0 ↔ m ≠ 2 ∧ m ≠ 3 ∧ m ≠ 6 := by sorry

/-- Theorem D(f), second part, with the converse: `P_m(-1, 1) = 0` exactly for `m ∉ {1, 3}`. -/
theorem P_neg_one_one_eq_zero_iff {m : ℕ} (hm : m ≠ 0) :
    P m (-1 : ℤ) 1 = 0 ↔ m ≠ 1 ∧ m ≠ 3 := by sorry

/-! ### Theorem D(a) -/

/-- Theorem D(a), first part: `T ⊆ Z_m` for `m > 1` odd. -/
theorem T_subset_Z {m : ℕ} (hm : Odd m) (h1 : m ≠ 1) : T ⊆ Z m := by sorry

/-- Theorem D(a), second part. -/
theorem Z_one : Z 1 = {x | x.1 = 1} := by sorry

/-- `τ_{3j}(3q, 3q²) = 0` for `j` odd: the correct range of (10). -/
theorem tau_three_mul_V {j : ℕ} (hj : Odd j) (q : ℤ) : tau (3 * j) (3 * q) (3 * q ^ 2) = 0 := by
  sorry

/-- Theorem D(a), third part, corrected: `V ⊆ Z_m` for `m` an **odd** multiple of `9`. -/
theorem V_subset_Z {m : ℕ} (h9 : 9 ∣ m) (hm : Odd m) : V ⊆ Z m := by sorry

/-- Theorem D(a), third part, and Lemma 4.5(c) are false as printed: `(3, 3) ∈ V`, but
`P_18(3, 3) = 39312`. -/
theorem V_not_subset_Z_eighteen : ¬ V ⊆ Z 18 := by sorry

/-- For no even `m ≠ 0` (in particular, for no even multiple of `9`) is `V` contained in `Z_m`. -/
theorem V_not_subset_Z_of_even {m : ℕ} (hm : Even m) (h0 : m ≠ 0) : ¬ V ⊆ Z m := by sorry

end TP
