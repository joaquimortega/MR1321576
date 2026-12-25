/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Defs

/-!
# The polynomials `Q_m` (Section 3, Lemmas 3.1–3.6 and Proposition 3.4)

See `blueprint/M01_QPoly.md`.

## Implementation notes

* Lemma 3.3 is proved by showing that `Q_m(1 + X)` is the image of a polynomial over `ℕ`; the
  substitutions are compositions in `ℕ[X]`.
* In Lemma 3.1(a), a divisor `r` of `p n` (`p ∣ n`) not dividing `n` is not squarefree, because a
  squarefree divisor of `n²` divides `n`.
* In Lemma 3.6(c) the case `rad m = 2` is treated separately (NOTEBOOK N-08).
-/

public section

namespace TP

open Polynomial

section Algebra

variable {R : Type*} [CommRing R]

/-- `Q_1(x) = x`. -/
theorem Q_one (x : R) : Q 1 x = x := by
  simp [Q]

/-- `Q` commutes with ring homomorphisms. -/
theorem map_Q {S : Type*} [CommRing S] (φ : R →+* S) (m : ℕ) (x : R) :
    φ (Q m x) = Q m (φ x) := by
  simp [Q, map_sum]

/-- `Q_m(x) = ∑_{r ∣ m} μ(m/r) x^r`. -/
theorem Q_eq_sum_moebius_div (m : ℕ) (x : R) :
    Q m x = ∑ r ∈ m.divisors, ((ArithmeticFunction.moebius (m / r) : ℤ) : R) * x ^ r := by
  rw [Q, ← Nat.sum_div_divisors m
    (fun r => ((ArithmeticFunction.moebius (m / r) : ℤ) : R) * x ^ r)]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hr) (Nat.mem_divisors.1 hr).2]

/-- The divisors of `p n` for `p` prime. -/
private lemma divisors_prime_mul {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p * n).divisors = n.divisors ∪ n.divisors.image (p * ·) := by
  rw [Nat.divisors_mul, hp.divisors, Finset.insert_eq, Finset.union_mul,
    Finset.singleton_mul, Finset.singleton_mul]
  simp [Finset.smul_finset_def]

/-- Lemma 3.1(a): `Q_m(x) = Q_{p₁⋯p_n}(x^{m/(p₁⋯p_n)})`, `p₁, …, p_n` the prime factors of `m`. -/
theorem Q_eq_Q_prod_primeFactors {m : ℕ} (hm : m ≠ 0) (x : R) :
    Q m x = Q (∏ p ∈ m.primeFactors, p) (x ^ (m / ∏ p ∈ m.primeFactors, p)) := by
  have hrad : ∏ p ∈ m.primeFactors, p ∣ m := Nat.prod_primeFactors_dvd m
  set s := ∏ p ∈ m.primeFactors, p with hs
  unfold Q
  rw [← Finset.sum_subset (Nat.divisors_subset_of_dvd hm hrad)]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have h : m / s * (s / r) = m / r := by
      rw [← Nat.mul_div_assoc _ (Nat.dvd_of_mem_divisors hr), Nat.div_mul_cancel hrad]
    rw [← pow_mul, h]
  · intro r hr hrs
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree, Int.cast_zero, zero_mul]
    intro hsq
    refine hrs (Nat.mem_divisors.2 ⟨?_, ne_zero_of_dvd_ne_zero hm hrad⟩)
    rw [← Nat.prod_primeFactors_of_squarefree hsq, hs]
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hr) hm)

/-- Lemma 3.1(b), in the form used for induction: `Q_{pn}(x) = Q_n(x^p) - Q_n(x)` for `p ∤ n`. -/
theorem Q_prime_mul {p n : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) (x : R) :
    Q (p * n) x = Q n (x ^ p) - Q n x := by
  have hdisj : Disjoint n.divisors (n.divisors.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr'
    exact hpn (dvd_trans (dvd_mul_right p a) (Nat.dvd_of_mem_divisors hr))
  unfold Q
  rw [divisors_prime_mul hp, Finset.sum_union hdisj,
    Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [← pow_mul, Nat.mul_div_assoc p (Nat.dvd_of_mem_divisors hr)]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hcop : Nat.Coprime p r := (Nat.Prime.coprime_iff_not_dvd hp).2 fun h =>
      hpn (h.trans (Nat.dvd_of_mem_divisors hr))
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp, Nat.mul_div_mul_left _ _ hp.pos]
    simp

/-- Lemma 3.1(b). -/
theorem Q_squarefree {m p : ℕ} (hm : Squarefree m) (hp : p.Prime) (hpm : p ∣ m) (x : R) :
    Q m x = Q (m / p) (x ^ p) - Q (m / p) x := by
  obtain ⟨n, rfl⟩ := hpm
  have hpn : ¬ p ∣ n := fun h => hp.not_isUnit (hm p (mul_dvd_mul_left p h))
  rw [Nat.mul_div_cancel_left n hp.pos, Q_prime_mul hp hpn]

/-- Lemma 3.1(a) for one repeated prime: `Q_{pn}(x) = Q_n(x^p)` for `p ∣ n`. -/
theorem Q_prime_mul_of_dvd {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) (x : R) :
    Q (p * n) x = Q n (x ^ p) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Q]
  unfold Q
  rw [← Finset.sum_subset
    (Nat.divisors_subset_of_dvd (mul_ne_zero hp.ne_zero hn) (dvd_mul_left n p))]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [← pow_mul, Nat.mul_div_assoc p (Nat.dvd_of_mem_divisors hr)]
  · intro r hr hrn
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree, Int.cast_zero, zero_mul]
    intro hsq
    have h2 : r ∣ n ^ 2 :=
      (Nat.dvd_of_mem_divisors hr).trans (sq n ▸ mul_dvd_mul_right hpn n)
    exact hrn (Nat.mem_divisors.2 ⟨(hsq.dvd_pow_iff_dvd two_ne_zero).1 h2, hn⟩)

/-- Lemma 3.1(c): `Q_m` is odd for `m` odd. -/
theorem Q_neg_of_odd {m : ℕ} (hm : Odd m) (x : R) : Q m (-x) = -Q m x := by
  unfold Q
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [(hm.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr))).neg_pow, mul_neg]

/-- Lemma 3.1(d): `Q_m` is even for `4 ∣ m`. -/
theorem Q_neg_of_four_dvd {m : ℕ} (hm : 4 ∣ m) (x : R) : Q m (-x) = Q m x := by
  refine Finset.sum_congr rfl fun r hr => ?_
  by_cases hsq : Squarefree r
  · have heven : Even (m / r) := by
      rw [← Nat.not_odd_iff_even]
      intro hodd
      have hcop : Nat.Coprime 4 (m / r) :=
        Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hodd)
      have h4 : 4 ∣ r := hcop.dvd_of_dvd_mul_right
        (by rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr)])
      exact Nat.prime_two.not_isUnit (hsq 2 h4)
    rw [heven.neg_pow]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]

/-- Lemma 3.1(e): `Q_{2n}(x) = Q_n(x²) - Q_n(x)` for `n` odd. -/
theorem Q_two_mul_of_odd {n : ℕ} (hn : Odd n) (x : R) :
    Q (2 * n) x = Q n (x ^ 2) - Q n x := by
  exact Q_prime_mul Nat.prime_two hn.not_two_dvd_nat x

/-- Lemma 3.1(f). -/
theorem Q_zero_right (m : ℕ) : Q m (0 : R) = 0 := by
  refine Finset.sum_eq_zero fun r hr => ?_
  have h : m / r ≠ 0 :=
    (Nat.div_pos (Nat.divisor_le hr) (Nat.pos_of_mem_divisors hr)).ne'
  rw [zero_pow h, mul_zero]

/-- Lemma 3.1(g). -/
theorem Q_one_right {m : ℕ} (hm : m ≠ 1) : Q m (1 : R) = 0 := by
  have h : ∑ r ∈ m.divisors, ArithmeticFunction.moebius r = 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply_ne hm]
  simp only [Q, one_pow, mul_one]
  rw [← Int.cast_sum, h, Int.cast_zero]

/-- Lemma 3.1(h). -/
theorem Q_neg_one_right {m : ℕ} (hm : 2 < m) : Q m (-1 : R) = 0 := by
  have h1 : m ≠ 1 := by omega
  rcases Nat.even_or_odd m with he | ho
  · by_cases h4 : 4 ∣ m
    · rw [Q_neg_of_four_dvd h4, Q_one_right h1]
    · obtain ⟨n, rfl⟩ := he.two_dvd
      have hn : Odd n := Nat.odd_iff.2 (by omega)
      have hn1 : n ≠ 1 := by omega
      rw [Q_two_mul_of_odd hn, neg_one_sq, Q_neg_of_odd hn, Q_one_right hn1, neg_zero,
        sub_zero]
  · rw [Q_neg_of_odd ho, Q_one_right h1, neg_zero]

end Algebra

/-- Lemma 3.2: `|Q_m(x)| ≤ 2^n` for `|x| ≤ 1`, `n` the number of prime factors of `m`. -/
theorem abs_Q_le {m : ℕ} (hm : m ≠ 0) {x : ℝ} (hx : |x| ≤ 1) :
    |Q m x| ≤ 2 ^ m.primeFactors.card := by
  have hsum : ∑ r ∈ m.divisors, |((ArithmeticFunction.moebius r : ℤ) : ℝ)| =
      2 ^ m.primeFactors.card := by
    have h1 : ∀ r, |((ArithmeticFunction.moebius r : ℤ) : ℝ)| =
        if Squarefree r then 1 else 0 := by
      intro r
      rw [← Int.cast_abs, ArithmeticFunction.abs_moebius]
      split <;> simp
    simp only [h1]
    rw [← Finset.sum_filter, Nat.sum_divisors_filter_squarefree hm, Finset.sum_const,
      Finset.card_powerset, Nat.factors_eq]
    simp [Nat.toFinset_factors]
  rw [← hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

/-- `(a + b)^n - a^n` is a "nonnegative" expression in any commutative semiring. -/
private lemma exists_add_pow_eq {S : Type*} [CommSemiring S] (a b : S) (n : ℕ) :
    ∃ d, (a + b) ^ n = a ^ n + d := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨a ^ n * b + d * (a + b), by rw [pow_succ, hd, pow_succ]; ring⟩

/-- A polynomial over `ℕ` composed with `X + y` dominates itself coefficientwise. -/
private lemma exists_comp_X_add_eq (a y : ℕ[X]) : ∃ d, a.comp (X + y) = a + d := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d, hd⟩ := hp
    obtain ⟨e, he⟩ := hq
    exact ⟨d + e, by rw [add_comp, hd, he]; ring⟩
  | monomial n c =>
    obtain ⟨d, hd⟩ := exists_add_pow_eq (X : ℕ[X]) y n
    refine ⟨C c * d, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, hd, mul_add]

/-- Composition of `Q_n(1 + X)` with a polynomial. -/
private lemma Q_one_add_X_comp (n : ℕ) (q : ℤ[X]) :
    (Q n (1 + X : ℤ[X])).comp q = Q n (1 + q) := by
  rw [← coe_compRingHom_apply, map_Q]
  simp

/-- `(1 + X)^p - 1` has coefficients in `ℕ`. -/
private lemma map_X_mul_geom_sum (p : ℕ) :
    (X * ∑ i ∈ Finset.range p, (1 + X) ^ i : ℕ[X]).map (Nat.castRingHom ℤ) =
      (1 + X) ^ p - 1 := by
  have h := mul_geom_sum (1 + X : ℤ[X]) p
  rw [add_sub_cancel_left] at h
  simpa [Polynomial.map_sum] using h

/-- The induction step `p ∤ n` of Lemma 3.3. -/
private lemma exists_map_Q_prime_mul {p n : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) (q : ℕ[X])
    (hq : q.map (Nat.castRingHom ℤ) = Q n (1 + X : ℤ[X])) :
    ∃ d : ℕ[X], d.map (Nat.castRingHom ℤ) = Q (p * n) (1 + X : ℤ[X]) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  set s : ℕ[X] := X * ∑ i ∈ Finset.range (k + 1), (1 + X) ^ i with hs
  have hsX : s = X + X * ∑ i ∈ Finset.range k, (1 + X) ^ (i + 1) := by
    rw [hs, Finset.sum_range_succ', pow_zero]
    ring
  obtain ⟨d, hd⟩ := exists_comp_X_add_eq q (X * ∑ i ∈ Finset.range k, (1 + X) ^ (i + 1))
  rw [← hsX] at hd
  refine ⟨d, ?_⟩
  have h := congrArg (Polynomial.map (Nat.castRingHom ℤ)) hd
  rw [map_comp, Polynomial.map_add, hq, hs, map_X_mul_geom_sum, Q_one_add_X_comp,
    add_sub_cancel] at h
  rw [Q_prime_mul hp hpn, h, add_sub_cancel_left]

/-- `Q_m(1 + X)` has coefficients in `ℕ`. -/
private lemma exists_map_Q_one_add_X (m : ℕ) :
    ∃ q : ℕ[X], q.map (Nat.castRingHom ℤ) = Q m (1 + X : ℤ[X]) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases eq_or_ne m 0 with rfl | h0
    · exact ⟨0, by simp [Q]⟩
    rcases eq_or_ne m 1 with rfl | h1
    · exact ⟨1 + X, by simp [Q_one]⟩
    have hp := Nat.minFac_prime h1
    obtain ⟨n, hn⟩ := Nat.minFac_dvd m
    set p := m.minFac
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact h0 (by simpa using hn)
    have hlt : n < m := hn ▸ lt_mul_left (Nat.pos_of_ne_zero hn0) hp.one_lt
    obtain ⟨q, hq⟩ := ih n hlt
    rw [hn]
    by_cases hpn : p ∣ n
    · refine ⟨q.comp (X * ∑ i ∈ Finset.range p, (1 + X) ^ i), ?_⟩
      rw [map_comp, hq, map_X_mul_geom_sum, Q_one_add_X_comp, add_sub_cancel,
        Q_prime_mul_of_dvd hp hpn]
    · exact exists_map_Q_prime_mul hp hpn q hq

/-- The coefficients of `Q_m(1 + X)` are nonnegative (equivalent to Lemma 3.3). -/
theorem coeff_Q_one_add_X_nonneg (m i : ℕ) : 0 ≤ (Q m (1 + X : ℤ[X])).coeff i := by
  obtain ⟨q, hq⟩ := exists_map_Q_one_add_X m
  rw [← hq, coeff_map]
  exact Int.natCast_nonneg _

/-- The Taylor coefficients of `Q_m` at `1`. -/
private lemma coeff_mul_factorial (m i : ℕ) :
    (Q m (1 + X : ℤ[X])).coeff i * (i.factorial : ℤ) =
      (derivative^[i] (Q m (X : ℤ[X]))).eval 1 := by
  have h : Q m (1 + X : ℤ[X]) = taylor 1 (Q m (X : ℤ[X])) := by
    rw [taylor_apply, ← coe_compRingHom_apply, map_Q]
    simp [add_comm]
  rw [h, taylor_coeff, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul,
    nsmul_eq_mul, mul_comm]

/-- Lemma 3.3: all derivatives of `Q_m` at `1` are nonnegative. -/
theorem eval_one_iterate_derivative_Q_nonneg (m i : ℕ) :
    0 ≤ (derivative^[i] (Q m (X : ℤ[X]))).eval 1 := by
  rw [← coeff_mul_factorial]
  exact mul_nonneg (coeff_Q_one_add_X_nonneg m i) (Int.natCast_nonneg _)

/-- Lemma 3.6(a), for all `m`: `Q_m'(1) = φ(m)`; for `m = p₁⋯p_n` this is `∏ (p_i - 1)`. -/
theorem eval_one_derivative_Q (m : ℕ) :
    (derivative (Q m (X : ℤ[X]))).eval 1 = m.totient := by
  have h : (derivative (Q m (X : ℤ[X]))).eval 1 =
      ∑ r ∈ m.divisors, ArithmeticFunction.moebius r * ((m / r : ℕ) : ℤ) := by
    simp [Q, derivative_X_pow, eval_finsetSum]
  rw [h]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun n => (n.totient : ℤ)) (g := fun n => (n : ℤ))).1
    (fun n _ => by exact_mod_cast Nat.sum_totient n) m hm
  simp only [Int.cast_id] at key
  rw [Nat.sum_divisorsAntidiagonal
    (fun a b => (ArithmeticFunction.moebius a : ℤ) * (b : ℤ))] at key
  exact key

/-- Lemma 3.6(a) as printed. -/
theorem eval_one_derivative_Q_squarefree {m : ℕ} (hm : Squarefree m) :
    (derivative (Q m (X : ℤ[X]))).eval 1 = ∏ p ∈ m.primeFactors, ((p : ℤ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors m
  rw [Nat.prod_primeFactors_of_squarefree hm, mul_comm m.totient] at h
  have h' := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm.ne_zero) h
  rw [eval_one_derivative_Q, h', Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

/-- The second derivative of `f(X^p) - f(X)` at `1`. -/
private lemma eval_one_derivative_derivative_comp_sub (f : ℤ[X]) {p : ℕ} (hp : 1 ≤ p) :
    (derivative (derivative (f.comp (X ^ p) - f))).eval 1 =
      (p : ℤ) ^ 2 * (derivative (derivative f)).eval 1 +
        (p : ℤ) * ((p : ℤ) - 1) * (derivative f).eval 1 -
          (derivative (derivative f)).eval 1 := by
  simp only [derivative_sub, derivative_comp, derivative_mul, derivative_X_pow,
    derivative_C, eval_sub, eval_add, eval_mul, eval_comp, eval_C, eval_pow, eval_X,
    one_pow, mul_one, zero_mul, zero_add, Nat.cast_sub hp, Nat.cast_one]
  ring

/-- Lemma 3.6(b). -/
theorem eval_one_derivative_derivative_Q {m : ℕ} (hm : Squarefree m) :
    (derivative (derivative (Q m (X : ℤ[X])))).eval 1 =
      ∏ p ∈ m.primeFactors, ((p : ℤ) ^ 2 - 1) - ∏ p ∈ m.primeFactors, ((p : ℤ) - 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases eq_or_ne m 1 with rfl | h1
    · simp [Q_one]
    obtain ⟨p, hp, n, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hn0 : n ≠ 0 := right_ne_zero_of_mul hm.ne_zero
    have hpn : ¬ p ∣ n := fun h => hp.not_isUnit (hm p (mul_dvd_mul_left p h))
    have hsq : Squarefree n := hm.squarefree_of_dvd (dvd_mul_left n p)
    have hQ : Q (p * n) (X : ℤ[X]) = (Q n (X : ℤ[X])).comp (X ^ p) - Q n X := by
      rw [Q_prime_mul hp hpn, ← coe_compRingHom_apply, map_Q]
      simp
    have hpf : (p * n).primeFactors = insert p n.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hn0, hp.primeFactors, Finset.insert_eq]
    have hnot : p ∉ n.primeFactors := fun h => hpn (Nat.dvd_of_mem_primeFactors h)
    rw [hQ, eval_one_derivative_derivative_comp_sub _ hp.one_le,
      ih n (lt_mul_left (Nat.pos_of_ne_zero hn0) hp.one_lt) hsq,
      eval_one_derivative_Q_squarefree hsq, hpf, Finset.prod_insert hnot,
      Finset.prod_insert hnot]
    ring

/-- `Q_m(x)` over `ℝ` as the Taylor expansion at `1`. -/
private lemma Q_eq_eval_map (m : ℕ) (x : ℝ) :
    Q m x = ((Q m (1 + X : ℤ[X])).map (Int.castRingHom ℝ)).eval (x - 1) := by
  rw [eval_map, ← coe_eval₂RingHom, map_Q]
  simp

/-- The coefficients of `Q_m(1 + X)` over `ℝ` are nonnegative. -/
private lemma coeff_map_Q_nonneg (m i : ℕ) :
    0 ≤ ((Q m (1 + X : ℤ[X])).map (Int.castRingHom ℝ)).coeff i := by
  rw [coeff_map]
  exact Int.cast_nonneg (coeff_Q_one_add_X_nonneg m i)

/-- The linear coefficient of `Q_m(1 + X)` is `φ(m)`. -/
private lemma coeff_one_map_Q (m : ℕ) :
    ((Q m (1 + X : ℤ[X])).map (Int.castRingHom ℝ)).coeff 1 = m.totient := by
  have h := coeff_mul_factorial m 1
  rw [Function.iterate_one, eval_one_derivative_Q, Nat.factorial_one, Nat.cast_one,
    mul_one] at h
  rw [coeff_map, h]
  simp

/-- `Q_m` is nonnegative on `[1, ∞)`. -/
private lemma Q_nonneg (m : ℕ) {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Q m x := by
  rw [Q_eq_eval_map, eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (coeff_map_Q_nonneg m i) (pow_nonneg (sub_nonneg.2 hx) i)

/-- Proposition 3.4(a), monotonicity (on the closed half line). -/
theorem strictMonoOn_Q {m : ℕ} (hm : m ≠ 0) : StrictMonoOn (Q m : ℝ → ℝ) (Set.Ici 1) := by
  intro a ha b _ hab
  have ha' : (0 : ℝ) ≤ a - 1 := sub_nonneg.2 ha
  have hab' : a - 1 < b - 1 := by linarith
  have h1 : 0 < ((Q m (1 + X : ℤ[X])).map (Int.castRingHom ℝ)).coeff 1 := by
    rw [coeff_one_map_Q]
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hm)
  rw [Q_eq_eval_map, Q_eq_eval_map m b, eval_eq_sum_range, eval_eq_sum_range]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨1, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha' hab'.le i)
      (coeff_map_Q_nonneg m i)
  · exact Finset.mem_range_succ_iff.2 (le_natDegree_of_ne_zero h1.ne')
  · rw [pow_one, pow_one]
    exact mul_lt_mul_of_pos_left hab' h1

/-- Proposition 3.4(a), positivity. -/
theorem Q_pos {m : ℕ} (hm : m ≠ 0) {x : ℝ} (hx : 1 < x) : 0 < Q m x := by
  rcases eq_or_ne m 1 with rfl | h1
  · rw [Q_one]
    linarith
  have h := strictMonoOn_Q hm (Set.self_mem_Ici) hx.le hx
  rwa [Q_one_right h1] at h

/-- Proposition 3.4(b), monotonicity (on the closed half line). -/
theorem strictMonoOn_Q_of_odd {m : ℕ} (hm : Odd m) :
    StrictMonoOn (Q m : ℝ → ℝ) (Set.Iic (-1)) := by
  intro a ha b hb hab
  have hm0 : m ≠ 0 := hm.pos.ne'
  have h := strictMonoOn_Q hm0 (show -b ∈ Set.Ici (1 : ℝ) from le_neg_of_le_neg (Set.mem_Iic.1 hb))
    (show -a ∈ Set.Ici (1 : ℝ) from le_neg_of_le_neg (Set.mem_Iic.1 ha)) (neg_lt_neg hab)
  rw [Q_neg_of_odd hm, Q_neg_of_odd hm] at h
  exact neg_lt_neg_iff.1 h

/-- Proposition 3.4(b), sign. -/
theorem Q_neg_of_lt_neg_one {m : ℕ} (hm : Odd m) {x : ℝ} (hx : x < -1) : Q m x < 0 := by
  have h := Q_pos hm.pos.ne' (x := -x) (by linarith)
  rw [Q_neg_of_odd hm] at h
  exact neg_pos.1 h

/-- For `m` even, either `4 ∣ m` or `m = 2n` with `n` odd. -/
private lemma four_dvd_or_two_mul_odd {m : ℕ} (hm : Even m) :
    4 ∣ m ∨ ∃ n, Odd n ∧ m = 2 * n := by
  obtain ⟨n, rfl⟩ := hm.two_dvd
  rcases Nat.even_or_odd n with h | h
  · exact .inl (mul_dvd_mul_left 2 h.two_dvd)
  · exact .inr ⟨n, h, rfl⟩

/-- For `n` odd, `Q_{2n}(-y) = Q_n(y²) + Q_n(y)`. -/
private lemma Q_two_mul_neg {n : ℕ} (hn : Odd n) (y : ℝ) :
    Q (2 * n) (-y) = Q n (y ^ 2) + Q n y := by
  rw [Q_two_mul_of_odd hn, neg_sq, Q_neg_of_odd hn, sub_neg_eq_add]

/-- For `m` even, `y ↦ Q_m(-y)` is strictly increasing on `[1, ∞)`. -/
private lemma strictMonoOn_Q_neg_of_even {m : ℕ} (hm : Even m) (h0 : m ≠ 0) :
    StrictMonoOn (fun y : ℝ => Q m (-y)) (Set.Ici 1) := by
  intro a ha b hb hab
  dsimp only
  rcases four_dvd_or_two_mul_odd hm with h4 | ⟨n, hn, rfl⟩
  · rw [Q_neg_of_four_dvd h4, Q_neg_of_four_dvd h4]
    exact strictMonoOn_Q h0 ha hb hab
  · have hn0 : n ≠ 0 := hn.pos.ne'
    have ha0 : (0 : ℝ) ≤ a := zero_le_one.trans ha
    rw [Q_two_mul_neg hn, Q_two_mul_neg hn]
    exact add_lt_add
      (strictMonoOn_Q hn0 (one_le_pow₀ (M₀ := ℝ) ha) (one_le_pow₀ (M₀ := ℝ) hb)
        (pow_lt_pow_left₀ hab ha0 two_ne_zero))
      (strictMonoOn_Q hn0 ha hb hab)

/-- Proposition 3.4(c), monotonicity (on the closed half line). -/
theorem strictAntiOn_Q_of_even {m : ℕ} (hm : Even m) (h0 : m ≠ 0) :
    StrictAntiOn (Q m : ℝ → ℝ) (Set.Iic (-1)) := by
  intro a ha b hb hab
  have h := strictMonoOn_Q_neg_of_even hm h0
    (show -b ∈ Set.Ici (1 : ℝ) from le_neg_of_le_neg (Set.mem_Iic.1 hb))
    (show -a ∈ Set.Ici (1 : ℝ) from le_neg_of_le_neg (Set.mem_Iic.1 ha)) (neg_lt_neg hab)
  simpa only [neg_neg] using h

/-- Proposition 3.4(c), sign. -/
theorem Q_pos_of_lt_neg_one {m : ℕ} (hm : Even m) (h0 : m ≠ 0) {x : ℝ} (hx : x < -1) :
    0 < Q m x := by
  have hy : 1 < -x := by linarith
  rw [← neg_neg x]
  rcases four_dvd_or_two_mul_odd hm with h4 | ⟨n, hn, rfl⟩
  · rw [Q_neg_of_four_dvd h4]
    exact Q_pos h0 hy
  · have hn0 : n ≠ 0 := hn.pos.ne'
    rw [Q_two_mul_neg hn]
    exact add_pos (Q_pos hn0 (one_lt_pow₀ hy two_ne_zero)) (Q_pos hn0 hy)

/-- Lemma 3.5(a). -/
theorem abs_Q_le_abs_Q_neg (m : ℕ) {x : ℝ} (hx : 1 ≤ x) : |Q m x| ≤ |Q m (-x)| := by
  rcases Nat.even_or_odd m with he | ho
  · rcases four_dvd_or_two_mul_odd he with h4 | ⟨n, hn, rfl⟩
    · rw [Q_neg_of_four_dvd h4]
    · rw [abs_of_nonneg (Q_nonneg _ hx)]
      refine le_trans ?_ (le_abs_self _)
      rw [Q_two_mul_neg hn, Q_two_mul_of_odd hn]
      linarith [Q_nonneg n hx]
  · rw [Q_neg_of_odd ho, abs_neg]

/-- Lemma 3.5(b). -/
theorem Q_two_mul_le_Q_neg {n : ℕ} (hn : Odd n) {x : ℝ} (hx : 1 ≤ x) :
    Q (2 * n) x ≤ Q (2 * n) (-x) := by
  rw [Q_two_mul_neg hn, Q_two_mul_of_odd hn]
  have := Q_nonneg n hx
  linarith

/-- Lemma 3.5(c). -/
theorem Q_prod_primeFactors_le {m : ℕ} (hm : m ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    Q (∏ p ∈ m.primeFactors, p) x ≤ Q m x := by
  have hrad : ∏ p ∈ m.primeFactors, p ∣ m := Nat.prod_primeFactors_dvd m
  have hs0 : ∏ p ∈ m.primeFactors, p ≠ 0 := ne_zero_of_dvd_ne_zero hm hrad
  have hk : m / ∏ p ∈ m.primeFactors, p ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hrad)
      (Nat.pos_of_ne_zero hs0)).ne'
  rw [Q_eq_Q_prod_primeFactors hm x]
  exact (strictMonoOn_Q hs0).monotoneOn hx (one_le_pow₀ (M₀ := ℝ) hx) (le_self_pow₀ hx hk)

/-- The first two Taylor terms of `Q_s` at `1`, for `s` squarefree. -/
private lemma le_Q_of_squarefree {s : ℕ} (hs : Squarefree s) {u : ℝ} (hu : 0 ≤ u) :
    (∏ p ∈ s.primeFactors, ((p : ℝ) - 1)) * u +
      ((∏ p ∈ s.primeFactors, ((p : ℝ) ^ 2 - 1) - ∏ p ∈ s.primeFactors, ((p : ℝ) - 1)) / 2)
        * u ^ 2 ≤ Q s (1 + u) := by
  set A := (Q s (1 + X : ℤ[X])).map (Int.castRingHom ℝ) with hA
  have h1 : A.coeff 1 = ∏ p ∈ s.primeFactors, ((p : ℝ) - 1) := by
    have h := coeff_mul_factorial s 1
    rw [Function.iterate_one, eval_one_derivative_Q_squarefree hs, Nat.factorial_one,
      Nat.cast_one, mul_one] at h
    rw [hA, coeff_map, h]
    simp
  have h2 : A.coeff 2 = (∏ p ∈ s.primeFactors, ((p : ℝ) ^ 2 - 1) -
      ∏ p ∈ s.primeFactors, ((p : ℝ) - 1)) / 2 := by
    have h := coeff_mul_factorial s 2
    rw [Function.iterate_succ_apply, Function.iterate_one,
      eval_one_derivative_derivative_Q hs, Nat.factorial_two] at h
    have h' := congrArg (Int.cast : ℤ → ℝ) h
    push_cast at h'
    rw [hA, coeff_map, eq_intCast]
    linarith
  rw [Q_eq_eval_map, add_sub_cancel_left, ← hA,
    eval_eq_sum_range' (n := A.natDegree + 3) (by omega), ← h2, ← h1]
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.range (A.natDegree + 3) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact Finset.mem_range.2 (by omega)
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
    mul_nonneg (coeff_map_Q_nonneg s i) (pow_nonneg hu i))
  rw [Finset.sum_pair (by norm_num), pow_one]

/-- `∏ (p² - 1) ≥ 3 · 8^{n-1}` for a set of `n ≥ 1` primes. -/
private lemma le_prod_sq_sub_one {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (h0 : S.Nonempty) :
    3 * (8 : ℝ) ^ (S.card - 1) ≤ ∏ p ∈ S, ((p : ℝ) ^ 2 - 1) := by
  have h8 : ∀ T ⊆ S, 2 ∉ T → (8 : ℝ) ^ T.card ≤ ∏ p ∈ T, ((p : ℝ) ^ 2 - 1) := by
    intro T hT h2
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
    have h3 : 3 ≤ p := by
      have := (hS p (hT hp)).two_le
      have : p ≠ 2 := fun h => h2 (h ▸ hp)
      omega
    have : (3 : ℝ) ≤ p := by exact_mod_cast h3
    nlinarith
  by_cases h2 : 2 ∈ S
  · have h := h8 (S.erase 2) (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
    rw [Finset.card_erase_of_mem h2] at h
    rw [← Finset.mul_prod_erase S _ h2]
    exact mul_le_mul (by norm_num) h (by positivity) (by norm_num)
  · refine le_trans ?_ (h8 S subset_rfl h2)
    obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by have := h0.card_pos; omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ']
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Lemma 3.6(c) for squarefree `s > 2`. -/
private lemma two_pow_le_Q_of_squarefree {s : ℕ} (hs : Squarefree s) (h2 : 2 < s) :
    (2 : ℝ) ^ s.primeFactors.card ≤ Q s (8 / 5) := by
  have h := le_Q_of_squarefree hs (u := 3 / 5) (by norm_num)
  rw [show (1 : ℝ) + 3 / 5 = 8 / 5 by norm_num] at h
  refine le_trans ?_ h
  have hprime : ∀ p ∈ s.primeFactors, p.Prime := fun p => Nat.prime_of_mem_primeFactors
  have ha : (0 : ℝ) ≤ ∏ p ∈ s.primeFactors, ((p : ℝ) - 1) :=
    Finset.prod_nonneg fun p hp =>
      sub_nonneg.2 (by exact_mod_cast (hprime p hp).one_le)
  have hne : s.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
  obtain hc | hc : s.primeFactors.card = 1 ∨ 2 ≤ s.primeFactors.card := by
    have := hne.card_pos
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hc
    have hsp : s = p := by
      rw [← Nat.prod_primeFactors_of_squarefree hs, hp, Finset.prod_singleton]
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    rw [hp, Finset.prod_singleton, Finset.prod_singleton, Finset.card_singleton]
    nlinarith
  · have hb := le_prod_sq_sub_one hprime hne
    obtain ⟨k, hk⟩ : ∃ k, s.primeFactors.card = k + 2 := ⟨s.primeFactors.card - 2, by omega⟩
    rw [hk] at hb ⊢
    rw [show k + 2 - 1 = k + 1 by omega, pow_succ] at hb
    have h28 : (2 : ℝ) ^ k ≤ 8 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h80 : (0 : ℝ) ≤ 8 ^ k := by positivity
    rw [pow_add]
    linarith

/-- Lemma 3.6(c): `Q_m(1.6) ≥ 2^n` for `m > 2`, `n` the number of prime factors of `m`. -/
theorem two_pow_le_Q {m : ℕ} (hm : 2 < m) : (2 : ℝ) ^ m.primeFactors.card ≤ Q m (8 / 5) := by
  have hm0 : m ≠ 0 := by omega
  by_cases h2 : m.primeFactors = {2}
  · have hQ := Q_eq_Q_prod_primeFactors hm0 (8 / 5 : ℝ)
    have hdvd := Nat.prod_primeFactors_dvd m
    rw [h2, Finset.prod_singleton] at hQ hdvd
    have hk : 2 ≤ m / 2 := by omega
    have hy : (64 / 25 : ℝ) ≤ (8 / 5) ^ (m / 2) :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hk)
    have h21 := Q_two_mul_of_odd odd_one ((8 / 5 : ℝ) ^ (m / 2))
    rw [mul_one, Q_one, Q_one] at h21
    rw [hQ, h21, h2, Finset.card_singleton]
    nlinarith
  · set s := ∏ p ∈ m.primeFactors, p
    have hpf : s.primeFactors = m.primeFactors :=
      Nat.primeFactors_prod fun p => Nat.prime_of_mem_primeFactors
    have hsq : Squarefree s := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun a ha b hb hab => ?_)
        fun p hp => (Nat.prime_of_mem_primeFactors hp).squarefree
      exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors ha) (Nat.prime_of_mem_primeFactors hb)).2 hab)
    have hs2 : 2 < s := by
      have h0 : s ≠ 0 := hsq.ne_zero
      have h1 : s ≠ 1 := by
        intro h
        have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
        rw [← hpf, h] at hne
        simp at hne
      have h3 : s ≠ 2 := by
        intro h
        rw [h, Nat.prime_two.primeFactors] at hpf
        exact h2 hpf.symm
      omega
    rw [← hpf]
    refine (two_pow_le_Q_of_squarefree hsq hs2).trans ?_
    exact Q_prod_primeFactors_le hm0 (by norm_num)

end TP
