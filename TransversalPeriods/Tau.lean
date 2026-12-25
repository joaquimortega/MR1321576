/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.QPoly

/-!
# The polynomials `τ_r` and `P_m` (Section 4: Lemmas 4.1, 4.3, Corollary 4.4; Theorem D(a), (f))

See `blueprint/M02_Tau.md`.

## Implementation notes

* The periodic formulas for `τ_r(0, 1)`, `τ_r(1, 1)`, `τ_r(-1, 1)` hold for all `r`, including
  `r = 0`, so they are proved by a single two-step induction.
-/

public section

namespace TP

open ArithmeticFunction Polynomial

section Algebra

variable {R : Type*} [CommRing R]

/-- `τ_r(a + b, a b) = a^r + b^r`. -/
theorem tau_add_mul (r : ℕ) (a b : R) : tau r (a + b) (a * b) = a ^ r + b ^ r := by
  induction r using Nat.twoStepInduction with
  | zero => simp [tau, one_add_one_eq_two]
  | one => simp [tau]
  | more r ih₀ ih₁ => rw [tau, ih₀, ih₁]; ring

/-- `τ` commutes with ring homomorphisms. -/
theorem map_tau {S : Type*} [CommRing S] (φ : R →+* S) (r : ℕ) (t d : R) :
    φ (tau r t d) = tau r (φ t) (φ d) := by
  induction r using Nat.twoStepInduction with
  | zero => simp only [tau, map_ofNat]
  | one => simp only [tau]
  | more r ih₀ ih₁ => simp only [tau, map_sub, map_mul, ih₀, ih₁]

/-- `P` commutes with ring homomorphisms. -/
theorem map_P {S : Type*} [CommRing S] (φ : R →+* S) (m : ℕ) (t d : R) :
    φ (P m t d) = P m (φ t) (φ d) := by
  simp only [P, map_sum, map_mul, map_intCast, map_sub, map_one, map_tau]

/-- (8), with the correct range `m ≠ 1`: `P_m(t, d) = -∑_{r ∣ m} μ(m/r) τ_r(t, d)`. -/
theorem P_eq_neg_sum {m : ℕ} (hm : m ≠ 1) (t d : R) :
    P m t d = -∑ r ∈ m.divisors, ((moebius (m / r) : ℤ) : R) * tau r t d := by
  have h : ∑ r ∈ m.divisors, ((moebius (m / r) : ℤ) : R) = 0 := by
    rw [← Int.cast_sum, Nat.sum_div_divisors m (fun d => moebius d), ← coe_mul_zeta_apply,
      moebius_mul_coe_zeta, one_apply_ne hm, Int.cast_zero]
  simp only [P, mul_sub, mul_one, Finset.sum_sub_distrib, h, zero_sub]

/-- `P_1(t, d) = 1 - t`. -/
theorem P_one (t d : R) : P 1 t d = 1 - t := by
  simp [P, tau]

/-- (4): `-l(f^m) = Q_m(λ₁) + Q_m(λ₂)` for `m ≠ 1`. -/
theorem P_add_mul {m : ℕ} (hm : m ≠ 1) (a b : R) : P m (a + b) (a * b) = -(Q m a + Q m b) := by
  rw [P_eq_neg_sum hm, Q_eq_sum_moebius_div, Q_eq_sum_moebius_div, ← Finset.sum_add_distrib]
  simp only [tau_add_mul, mul_add]

/-- `P_p = τ_1 - τ_p` for a prime `p`. -/
theorem P_prime {p : ℕ} (hp : p.Prime) (t d : R) : P p t d = t - tau p t d := by
  rw [P, hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos,
    moebius_apply_prime hp, moebius_apply_one, tau]
  push_cast
  ring

/-- `P_2(t, d) = 2d - t(t - 1)`. -/
theorem P_two (t d : R) : P 2 t d = 2 * d - t * (t - 1) := by
  rw [P_prime Nat.prime_two]
  simp only [tau]
  ring

/-- `τ_r` is homogeneous: `t` has weight `1` and `d` weight `2`. -/
theorem tau_homogeneous (r : ℕ) (c t d : R) :
    tau r (c * t) (c ^ 2 * d) = c ^ r * tau r t d := by
  induction r using Nat.twoStepInduction with
  | zero => simp [tau]
  | one => simp [tau]
  | more r ih₀ ih₁ => rw [tau, tau, ih₀, ih₁]; ring

/-- `τ_r(-t, d) = (-1)^r τ_r(t, d)`. -/
theorem tau_neg (r : ℕ) (t d : R) : tau r (-t) d = (-1) ^ r * tau r t d := by
  induction r using Nat.twoStepInduction with
  | zero => simp [tau]
  | one => simp [tau]
  | more r ih₀ ih₁ => rw [tau, tau, ih₀, ih₁]; ring

/-- `t ∣ τ_r(t, d)` for `r` odd (proof of Lemma 4.1(b)). -/
theorem dvd_tau_of_odd {r : ℕ} (hr : Odd r) (t d : R) : t ∣ tau r t d := by
  obtain ⟨k, rfl⟩ := hr
  induction k with
  | zero => simp [tau]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, tau]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

end Algebra

/-- The roots `a`, `b` of `z² - t z + d`, given a square root `s` of the discriminant. -/
theorem exists_add_mul_eq {K : Type*} [Field K] [NeZero (2 : K)] {t d s : K}
    (hs : s ^ 2 = t ^ 2 - 4 * d) : ∃ a b : K, t = a + b ∧ d = a * b := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨(t + s) / 2, (t - s) / 2, by field_simp; ring, ?_⟩
  field_simp
  linear_combination hs

/-- `τ_{kr}(t, d) = τ_r(τ_k(t, d), d^k)`. -/
theorem tau_mul (k r : ℕ) (t d : ℤ) : tau (k * r) t d = tau r (tau k t d) (d ^ k) := by
  apply Int.cast_injective (α := ℂ)
  have h : ∀ (r : ℕ) (t d : ℤ), ((tau r t d : ℤ) : ℂ) = tau r (t : ℂ) (d : ℂ) :=
    fun r t d => map_tau (Int.castRingHom ℂ) r t d
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((t : ℂ) ^ 2 - 4 * d) two_pos
  obtain ⟨a, b, ht, hd⟩ := exists_add_mul_eq hs
  rw [h, h, h, Int.cast_pow, ht, hd, tau_add_mul, tau_add_mul, mul_pow, tau_add_mul,
    pow_mul, pow_mul]

/-- `P_{p^{j+1}} = τ_{p^j} - τ_{p^{j+1}}`. -/
private theorem P_prime_pow_eq {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (j : ℕ) (t d : R) :
    P (p ^ (j + 1)) t d = tau (p ^ j) t d - tau (p ^ (j + 1)) t d := by
  have hdiv : ∀ i ≤ j + 1, p ^ (j + 1) / p ^ i = p ^ (j + 1 - i) :=
    fun i hi => Nat.pow_div hi hp.pos
  have h0 : ∑ i ∈ Finset.range j,
      ((moebius (p ^ (j + 1) / p ^ i) : ℤ) : R) * (1 - tau (p ^ i) t d) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [hdiv i (by lia), moebius_apply_prime_pow hp (by lia), ite_eq_right (by lia), Int.cast_zero,
      zero_mul]
  rw [P, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, h0,
    hdiv j (by lia), hdiv (j + 1) le_rfl, add_tsub_cancel_left, Nat.sub_self, pow_one, pow_zero,
    moebius_apply_prime hp, moebius_apply_one]
  push_cast
  ring

/-- Lemma 4.3(a), integer form: `P_{p^n}(t, d) = P_p(τ_k(t, d), d^k)` for `n ≥ 1`, `k = p^{n-1}`.
This is the map `g_{p^n}` of the paper from the integer zeros of `P_{p^n}` to those of `P_p`. -/
theorem P_prime_pow {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (t d : ℤ) :
    P (p ^ n) t d = P p (tau (p ^ (n - 1)) t d) (d ^ p ^ (n - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, add_tsub_cancel_right, P_prime hp, ← tau_mul, ← pow_succ,
    P_prime_pow_eq hp]

/-- Lemma 4.3, complex form (both (a) and (b)): if `x = μ₁^k + μ₂^k` and `y = (μ₁ μ₂)^k` with
`k = p^{n-1}`, then `P_{p^n}(μ₁ + μ₂, μ₁ μ₂) = P_p(x, y)`. -/
theorem P_prime_pow_complex {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (a b : ℂ) :
    P (p ^ n) (a + b) (a * b) =
      P p (a ^ p ^ (n - 1) + b ^ p ^ (n - 1)) ((a * b) ^ p ^ (n - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, add_tsub_cancel_right, P_prime hp, P_prime_pow_eq hp, mul_pow,
    tau_add_mul, tau_add_mul, tau_add_mul, ← pow_mul, ← pow_mul, ← pow_succ]

/-- Lemma 4.1(b), corrected (the printed statement omits the exception `m = 1`): in `ℤ[t, d]`, `t`
divides `P_m` if and only if `m` is odd and `m ≠ 1`. -/
theorem X_dvd_P_iff {m : ℕ} (hm : m ≠ 0) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ∣ P m (MvPolynomial.X 0) (MvPolynomial.X 1) ↔
      Odd m ∧ m ≠ 1 := by
  constructor
  · intro h
    have h0 : ∀ d : ℤ, P m 0 d = 0 := by
      intro d
      have := map_dvd (MvPolynomial.eval ![0, d]) h
      rw [map_P] at this
      simpa using this
    have h1 : m ≠ 1 := by
      rintro rfl
      simpa [P_one] using h0 0
    refine ⟨Nat.not_even_iff_odd.1 fun he => ?_, h1⟩
    have h2 : P m (2 + -2 : ℝ) (2 * -2) = 0 := by
      have := congrArg (Int.castRingHom ℝ) (h0 (-4))
      rw [map_P, _root_.map_zero] at this
      norm_num at this ⊢
      exact this
    rw [P_add_mul h1, neg_eq_zero] at h2
    have h3 : 0 < Q m (2 : ℝ) := Q_pos hm (by norm_num)
    have h4 : 0 < Q m (-2 : ℝ) := Q_pos_of_lt_neg_one he hm (by norm_num)
    exact (add_pos h3 h4).ne' h2
  · rintro ⟨ho, h1⟩
    rw [P_eq_neg_sum h1, dvd_neg]
    exact Finset.dvd_sum fun r hr =>
      dvd_mul_of_dvd_right (dvd_tau_of_odd (ho.of_dvd_nat (Nat.dvd_of_mem_divisors hr)) _ _) _

/-- `τ_k(X, D)` is monic of degree `k`, for `k = n + 1` and `k = n + 2`. -/
private theorem monic_natDegree_tau (D : ℤ) (n : ℕ) :
    ((tau (n + 1) (X : ℤ[X]) (C D)).Monic ∧ (tau (n + 1) (X : ℤ[X]) (C D)).natDegree = n + 1) ∧
      (tau (n + 2) (X : ℤ[X]) (C D)).Monic ∧
        (tau (n + 2) (X : ℤ[X]) (C D)).natDegree = n + 2 := by
  have step : ∀ (p q : ℤ[X]) (k : ℕ), p.Monic → p.natDegree = k + 1 → q.natDegree ≤ k →
      (X * p - C D * q).Monic ∧ (X * p - C D * q).natDegree = k + 2 := by
    intro p q k hp hpd hq
    have hXp : (X * p).natDegree = k + 2 := by
      rw [natDegree_X_mul hp.ne_zero, hpd]
    have hlt : (C D * q).natDegree < (X * p).natDegree :=
      lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans hq) (by lia)
    exact ⟨(monic_X.mul hp).sub_of_left (degree_lt_degree hlt),
      (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hXp⟩
  induction n with
  | zero =>
    refine ⟨by simp [tau, monic_X], ?_⟩
    rw [tau, tau, tau]
    exact step X 2 0 monic_X natDegree_X (natDegree_ofNat 2).le
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [tau]
    exact step _ _ (n + 1) ih.2.1 ih.2.2 ih.1.2.le

/-- For fixed `D`, `x` and `k ≥ 1` the equation `τ_k(T, D) = x` has finitely many solutions `T`
(the fibres of `g_{p^n}` over a given `D`). -/
theorem finite_tau_eq {k : ℕ} (hk : k ≠ 0) (D x : ℤ) : {t : ℤ | tau k t D = x}.Finite := by
  have hF := (monic_natDegree_tau D (k - 1)).1.2
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk)] at hF
  have h0 : tau k (X : ℤ[X]) (C D) - C x ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_sub_C, hF, natDegree_zero] at this
    exact hk this
  refine (finite_setOfPred_isRoot h0).subset fun t ht => ?_
  have h := map_tau (evalRingHom t) k (X : ℤ[X]) (C D)
  simp only [coe_evalRingHom, eval_X, eval_C] at h
  rw [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_C, h, sub_eq_zero]
  exact ht

/-- For fixed `y` and `k ≥ 1` the equation `D^k = y` has finitely many solutions. -/
theorem finite_pow_eq {k : ℕ} (hk : k ≠ 0) (y : ℤ) : {D : ℤ | D ^ k = y}.Finite := by
  refine (finite_setOfPred_isRoot
    (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hk) y)).subset fun D hD => ?_
  simpa [sub_eq_zero] using hD

/-- Corollary 4.4: the fibres of `(t, d) ↦ (τ_k(t, d), d^k)`, `k ≥ 1`, are finite. -/
theorem finite_fibre {k : ℕ} (hk : k ≠ 0) (z : ℤ × ℤ) :
    {w : ℤ × ℤ | (tau k w.1 w.2, w.2 ^ k) = z}.Finite := by
  refine ((finite_pow_eq hk z.2).biUnion fun D _ =>
    (finite_tau_eq hk D z.1).image fun t => (t, D)).subset fun w hw => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
  exact Set.mem_biUnion h2 ⟨w.1, h1, rfl⟩

/-! ### Sequences that are combinations of the indicators `[e ∣ k]` -/

/-- Möbius inversion for one indicator: `∑_{r ∣ m} μ(m/r) [e ∣ r] = [m = e]`. -/
theorem sum_moebius_dvd {m e : ℕ} (hm : m ≠ 0) (he : e ≠ 0) :
    ∑ r ∈ m.divisors, moebius (m / r) * (if e ∣ r then 1 else 0) = if m = e then 1 else 0 := by
  by_cases hem : e ∣ m
  · obtain ⟨k, rfl⟩ := hem
    have hk : k ≠ 0 := right_ne_zero_of_mul hm
    have himg : {r ∈ (e * k).divisors | e ∣ r} = k.divisors.image (e * ·) := by
      ext r
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨h, -⟩, s, rfl⟩
        exact ⟨s, ⟨(Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero he)).1 h, hk⟩, rfl⟩
      · rintro ⟨s, ⟨hs, -⟩, rfl⟩
        exact ⟨⟨mul_dvd_mul_left e hs, hm⟩, dvd_mul_right e s⟩
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, himg,
      Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero he) h]
    simp only [Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero he)]
    rw [Nat.sum_div_divisors k (fun d => moebius d), ← coe_mul_zeta_apply,
      moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    simp only [mul_eq_left₀ he]
  · have hne : m ≠ e := fun h => hem (by rw [h])
    have hr : ∀ r ∈ m.divisors, ¬ e ∣ r := fun r hr h =>
      hem (h.trans (Nat.dvd_of_mem_divisors hr))
    simp +contextual [hne, hr]

/-- If `τ_r(t, d) = ∑_{e ∈ F} c_e [e ∣ r]`, then `P_m(t, d) = -∑_{e ∈ F} c_e [m = e]`
for `m ≠ 1`. -/
private theorem P_eq_neg_sum_indicator {m : ℕ} (hm : m ≠ 0) (h1 : m ≠ 1) (t d : ℤ)
    (F : Finset ℕ) (c : ℕ → ℤ) (hF : ∀ e ∈ F, e ≠ 0)
    (h : ∀ r, tau r t d = ∑ e ∈ F, c e * (if e ∣ r then 1 else 0)) :
    P m t d = -∑ e ∈ F, c e * (if m = e then 1 else 0) := by
  simp only [P_eq_neg_sum h1, Int.cast_id, h, Finset.mul_sum, mul_left_comm (moebius _)]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.mul_sum, sum_moebius_dvd hm (hF e he)]

/-- `τ_r(0, 1)` has period `4`. -/
private theorem tau_zero_one (r : ℕ) :
    tau r (0 : ℤ) 1 = ∑ e ∈ {2, 4}, (if e = 2 then -2 else 4) * (if e ∣ r then 1 else 0) := by
  suffices H : tau r (0 : ℤ) 1 = -2 * (if 2 ∣ r then 1 else 0) + 4 * (if 4 ∣ r then 1 else 0) by
    rw [H]
    simp [Finset.sum_insert]
  induction r using Nat.twoStepInduction with
  | zero => simp [tau]
  | one => simp [tau]
  | more r ih₀ ih₁ =>
    rw [tau, ih₀, ih₁]
    split_ifs <;> lia

/-- `τ_r(1, 1)` has period `6`. -/
private theorem tau_one_one (r : ℕ) :
    tau r (1 : ℤ) 1 = ∑ e ∈ {1, 2, 3, 6},
      (if e = 1 then 1 else if e = 2 then -2 else if e = 3 then -3 else 6) *
        (if e ∣ r then 1 else 0) := by
  suffices H : tau r (1 : ℤ) 1 = 1 - 2 * (if 2 ∣ r then 1 else 0)
      - 3 * (if 3 ∣ r then 1 else 0) + 6 * (if 6 ∣ r then 1 else 0) by
    rw [H, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.reduceEqDiff, OfNat.ofNat_ne_one, ite_true, ite_false, one_dvd]
    split_ifs <;> lia
  induction r using Nat.twoStepInduction with
  | zero => simp [tau]
  | one => simp [tau]
  | more r ih₀ ih₁ =>
    rw [tau, ih₀, ih₁]
    split_ifs <;> lia

/-- `τ_r(-1, 1)` has period `3`. -/
private theorem tau_neg_one_one (r : ℕ) :
    tau r (-1 : ℤ) 1 = ∑ e ∈ {1, 3}, (if e = 1 then -1 else 3) * (if e ∣ r then 1 else 0) := by
  suffices H : tau r (-1 : ℤ) 1 = -1 + 3 * (if 3 ∣ r then 1 else 0) by
    rw [H]
    simp [Finset.sum_insert]
  induction r using Nat.twoStepInduction with
  | zero => simp [tau]
  | one => simp [tau]
  | more r ih₀ ih₁ =>
    rw [tau, ih₀, ih₁]
    split_ifs <;> lia

/-- `P_m(0, 1) = 0` exactly for `m ∉ {1, 2, 4}` (NOTEBOOK: the conjecture of p. 4784 misses
`(0, 1)` for even `m`). -/
theorem P_zero_one_eq_zero_iff {m : ℕ} (hm : m ≠ 0) :
    P m (0 : ℤ) 1 = 0 ↔ m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4 := by
  rcases eq_or_ne m 1 with rfl | h1
  · simp [P_one]
  rw [P_eq_neg_sum_indicator hm h1 0 1 _ _ (by decide) tau_zero_one]
  simp only [Int.reduceNeg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_insert,
    Finset.mem_singleton, neg_eq_zero, ite_eq_right_iff, ne_eq]
  split_ifs <;> lia

/-- Theorem D(f), first part, with the converse: `P_m(1, 1) = 0` exactly for `m ∉ {2, 3, 6}`. -/
theorem P_one_one_eq_zero_iff {m : ℕ} (hm : m ≠ 0) :
    P m (1 : ℤ) 1 = 0 ↔ m ≠ 2 ∧ m ≠ 3 ∧ m ≠ 6 := by
  rcases eq_or_ne m 1 with rfl | h1
  · simp [P_one]
  rw [P_eq_neg_sum_indicator hm h1 1 1 _ _ (by decide) tau_one_one]
  simp only [Int.reduceNeg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_insert, h1,
    Finset.mem_singleton, false_or, ↓reduceIte, neg_eq_zero, ite_eq_right_iff, ne_eq]
  split_ifs <;> lia

/-- Theorem D(f), second part, with the converse: `P_m(-1, 1) = 0` exactly for `m ∉ {1, 3}`. -/
theorem P_neg_one_one_eq_zero_iff {m : ℕ} (hm : m ≠ 0) :
    P m (-1 : ℤ) 1 = 0 ↔ m ≠ 1 ∧ m ≠ 3 := by
  rcases eq_or_ne m 1 with rfl | h1
  · simp [P_one]
  rw [P_eq_neg_sum_indicator hm h1 (-1) 1 _ _ (by decide) tau_neg_one_one]
  simp [h1]

/-! ### Theorem D(a) -/

/-- Theorem D(a), first part: `T ⊆ Z_m` for `m > 1` odd. -/
theorem T_subset_Z {m : ℕ} (hm : Odd m) (h1 : m ≠ 1) : T ⊆ Z m := by
  intro x (hx : x.1 = 0)
  change P m x.1 x.2 = 0
  rw [hx, P_eq_neg_sum h1, neg_eq_zero]
  refine Finset.sum_eq_zero fun r hr => ?_
  have := dvd_tau_of_odd (hm.of_dvd_nat (Nat.dvd_of_mem_divisors hr)) (0 : ℤ) x.2
  rw [zero_dvd_iff.1 this, mul_zero]

/-- Theorem D(a), second part. -/
theorem Z_one : Z 1 = {x | x.1 = 1} := by
  ext x
  change P 1 x.1 x.2 = 0 ↔ x.1 = 1
  rw [P_one, sub_eq_zero, eq_comm]

/-- `τ_{3j}(3q, 3q²) = 0` for `j` odd: the correct range of (10). -/
theorem tau_three_mul_V {j : ℕ} (hj : Odd j) (q : ℤ) : tau (3 * j) (3 * q) (3 * q ^ 2) = 0 := by
  have h3 : tau 3 (3 * q) (3 * q ^ 2) = 0 := by
    simp only [tau]
    ring
  rw [tau_mul, h3]
  exact zero_dvd_iff.1 (dvd_tau_of_odd hj 0 _)

/-- Theorem D(a), third part, corrected: `V ⊆ Z_m` for `m` an **odd** multiple of `9`. -/
theorem V_subset_Z {m : ℕ} (h9 : 9 ∣ m) (hm : Odd m) : V ⊆ Z m := by
  rintro _ ⟨q, rfl⟩
  change P m (3 * q) (3 * q ^ 2) = 0
  have h1 : m ≠ 1 := by
    rintro rfl
    exact absurd (Nat.le_of_dvd one_pos h9) (by norm_num)
  rw [P_eq_neg_sum h1, neg_eq_zero]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hrm := Nat.dvd_of_mem_divisors hr
  by_cases h3 : 3 ∣ r
  · obtain ⟨j, rfl⟩ := h3
    rw [tau_three_mul_V ((hm.of_dvd_nat hrm).of_dvd_nat (dvd_mul_left j 3)), mul_zero]
  · have h9' : 9 ∣ m / r := by
      have hco : Nat.Coprime 9 r :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
      exact hco.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' hrm])
    have hsq : ¬ Squarefree (m / r) := fun h =>
      absurd (Nat.isUnit_iff.1 (h 3 h9')) (by norm_num)
    rw [moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, zero_mul]

/-- Theorem D(a), third part, and Lemma 4.5(c) are false as printed: `(3, 3) ∈ V`, but
`P_18(3, 3) = 39312`. -/
theorem V_not_subset_Z_eighteen : ¬ V ⊆ Z 18 := by
  intro h
  have h0 : P 18 (3 : ℤ) 3 = 0 := h (show ((3 : ℤ), (3 : ℤ)) ∈ V from ⟨1, by norm_num⟩)
  have h1 : P 18 (3 : ℤ) 3 = 39312 := by decide +kernel
  rw [h1] at h0
  exact absurd h0 (by norm_num)

/-- `τ_r(3, 3) ≠ 0` for `r` even. -/
private theorem tau_three_three_ne_zero {r : ℕ} (hr : Even r) : tau r (3 : ℤ) 3 ≠ 0 := by
  obtain ⟨n, rfl⟩ := hr.two_dvd
  have h2 : tau 2 (3 : ℤ) 3 = 3 * 1 := by simp [tau]
  have h9 : (3 : ℤ) ^ 2 = 3 ^ 2 * 1 := by simp
  rw [tau_mul, h2, h9, tau_homogeneous]
  refine mul_ne_zero (pow_ne_zero _ three_ne_zero) ?_
  rw [tau_one_one, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Nat.reduceEqDiff, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, ite_true,
    ite_false, one_dvd]
  split_ifs <;> lia

/-- For no even `m ≠ 0` (in particular, for no even multiple of `9`) is `V` contained in `Z_m`. -/
theorem V_not_subset_Z_of_even {m : ℕ} (hm : Even m) (h0 : m ≠ 0) : ¬ V ⊆ Z m := by
  intro h
  have h1 : m ≠ 1 := by
    rintro rfl
    exact Nat.not_even_one hm
  have hF : P m (X * 3 : ℤ[X]) (X ^ 2 * 3) = 0 := by
    refine Polynomial.funext fun q => ?_
    have hq : P m (q * 3) (q ^ 2 * 3) = 0 :=
      h (show (q * 3, q ^ 2 * 3) ∈ V from ⟨q, by simp only [mul_comm]⟩)
    have := map_P (evalRingHom q) m (X * 3 : ℤ[X]) (X ^ 2 * 3)
    simp only [coe_evalRingHom, eval_mul, eval_pow, eval_X, eval_ofNat] at this
    rw [this, hq, eval_zero]
  have hs : ∀ r, tau r (X * 3 : ℤ[X]) (X ^ 2 * 3) = C (tau r (3 : ℤ) 3) * X ^ r := by
    intro r
    have h3 : tau r (3 : ℤ[X]) 3 = C (tau r (3 : ℤ) 3) :=
      (map_tau (C : ℤ →+* ℤ[X]) r 3 3).symm
    rw [tau_homogeneous, h3, mul_comm]
  have hc := congrArg (fun p => p.coeff m) hF
  simp only [P_eq_neg_sum h1, hs, coeff_neg, finsetSum_coeff, coeff_intCast_mul,
    coeff_C_mul_X_pow, coeff_zero, neg_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
    Nat.mem_divisors_self m h0, ite_true, Nat.div_self (Nat.pos_of_ne_zero h0), moebius_apply_one,
    Int.cast_one, one_mul] at hc
  exact tau_three_three_ne_zero hm hc

end TP
