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
    ∃ a b : ℝ, |b| ≤ |a| ∧ (t : ℝ) = a + b ∧ (d : ℝ) = a * b := by
  obtain ⟨a, b, ht, hd⟩ : ∃ a b : ℝ, (t : ℝ) = a + b ∧ (d : ℝ) = a * b := by
    have h' : (0 : ℝ) ≤ (t : ℝ) ^ 2 - 4 * d := by
      have : (4 : ℝ) * d ≤ (t : ℝ) ^ 2 := by exact_mod_cast h
      linarith
    have hs := Real.sq_sqrt h'
    refine ⟨(t + √((t : ℝ) ^ 2 - 4 * d)) / 2, (t - √((t : ℝ) ^ 2 - 4 * d)) / 2, by ring, ?_⟩
    linear_combination (1 / 4 : ℝ) * hs
  rcases le_total |b| |a| with hab | hab
  · exact ⟨a, b, hab, ht, hd⟩
  · exact ⟨b, a, hab, by rw [ht, add_comm], by rw [hd, mul_comm]⟩

/-- The region `R₁` of the paper has few integer points: if `t = a + b`, `d = a b` are integers
with `|a| ≤ 1.6` and `|b| ≤ 1`, then `(t, d)` is one of six points. -/
theorem mem_of_small_roots {t d : ℤ} {a b : ℝ} (ha : |a| ≤ 8 / 5) (hb : |b| ≤ 1)
    (ht : (t : ℝ) = a + b) (hd : (d : ℝ) = a * b) :
    (t, d) ∈ ({(1, 0), (-1, 0), (2, 1), (-2, 1), (0, 0), (0, -1)} : Set (ℤ × ℤ)) := by
  have ha' := abs_le.1 ha
  have hb' := abs_le.1 hb
  have htb : |(t : ℝ)| < 3 := by
    rw [ht]
    exact (abs_add_le a b).trans_lt (by linarith)
  have hdb : |(d : ℝ)| < 2 := by
    rw [hd, abs_mul]
    have := mul_le_mul ha hb (abs_nonneg b) (by norm_num)
    linarith
  have ht3 : |t| < 3 := by exact_mod_cast htb
  have hd2 : |d| < 2 := by exact_mod_cast hdb
  rw [abs_lt] at ht3 hd2
  have h4 : 4 * (d : ℝ) ≤ (t : ℝ) ^ 2 := by
    rw [ht, hd]
    nlinarith [sq_nonneg (a - b)]
  have h20 : a + b = 2 ∨ a + b = -2 → a * b ≠ 0 := fun h h0 => by
    rcases mul_eq_zero.1 h0 with h0 | h0 <;> rcases h with h | h <;> linarith
  obtain ⟨htl, htu⟩ := ht3
  obtain ⟨hdl, hdu⟩ := hd2
  interval_cases t <;> interval_cases d <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] <;>
    norm_num <;> norm_num at ht hd h4
  -- the points `(±2, -1)`, `(±2, 0)`, `(±1, -1)`
  · have : 0 < a * b := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith
  · exact h20 (Or.inr ht.symm) (by rcases hd with h | h <;> simp [h])
  · have hb1 : b = -1 - a := by linarith
    subst hb1
    nlinarith [mul_nonneg (show 0 ≤ -a by linarith) (show 0 ≤ 8 / 5 + a by linarith)]
  · have hb1 : b = 1 - a := by linarith
    subst hb1
    nlinarith [mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ 8 / 5 - a by linarith)]
  · have : 0 < a * b := mul_pos (by linarith) (by linarith)
    linarith
  · exact h20 (Or.inl ht.symm) (by rcases hd with h | h <;> simp [h])

/-- For `m > 2` odd and `|b| ≤ a`: if `Q_m(a) + Q_m(b) = 0` then `b = -a`, or `a ≤ 1.6`
and `|b| ≤ 1`. -/
theorem region_of_odd {m : ℕ} (hm : Odd m) (h1 : m ≠ 1) {a b : ℝ} (hab : |b| ≤ a)
    (h : Q m a + Q m b = 0) : b = -a ∨ (a ≤ 8 / 5 ∧ |b| ≤ 1) := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hm2 : 2 < m := by
    have := Nat.odd_iff.1 hm
    omega
  rcases le_or_gt a 1 with ha | ha
  · exact Or.inr ⟨by linarith, hab.trans ha⟩
  have hQa := Q_pos hm0 ha
  rcases lt_or_ge 1 b with hb | hb
  · linarith [Q_pos hm0 hb]
  rcases lt_or_ge b (-1) with hb' | hb'
  · left
    have h1 : Q m a = Q m (-b) := by
      rw [Q_neg_of_odd hm]
      linarith
    have := (strictMonoOn_Q hm0).injOn (Set.mem_Ici.2 ha.le)
      (Set.mem_Ici.2 (show (1 : ℝ) ≤ -b by linarith)) h1
    linarith
  have hb1 : |b| ≤ 1 := abs_le.2 ⟨hb', hb⟩
  refine Or.inr ⟨le_of_not_gt fun hc => ?_, hb1⟩
  have h1 : Q m (8 / 5 : ℝ) < Q m a :=
    strictMonoOn_Q hm0 (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 ha.le) hc
  have h2 := two_pow_le_Q hm2
  have h3 := (abs_le.1 (abs_Q_le hm0 hb1)).1
  linarith

private lemma Q_abs_le_of_even {m : ℕ} (hm : Even m) {a : ℝ} (ha : 1 ≤ |a|) :
    Q m |a| ≤ Q m a := by
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_neg h] at ha ⊢
  obtain ⟨n, rfl⟩ := hm.two_dvd
  rcases Nat.even_or_odd n with hn | hn
  · have h4 : 4 ∣ 2 * n := by
      have := Nat.even_iff.1 hn
      omega
    rw [Q_neg_of_four_dvd h4]
  · simpa using Q_two_mul_le_Q_neg hn ha

/-- For `m > 2` even and `|b| ≤ |a|`: if `Q_m(a) + Q_m(b) = 0` then `|a| ≤ 1.6` and `|b| ≤ 1`. -/
theorem region_of_even {m : ℕ} (hm : Even m) (h2 : 2 < m) {a b : ℝ} (hab : |b| ≤ |a|)
    (h : Q m a + Q m b = 0) : |a| ≤ 8 / 5 ∧ |b| ≤ 1 := by
  have hm0 : m ≠ 0 := by omega
  have hpos : ∀ x : ℝ, 1 < |x| → 0 < Q m x := fun x hx => by
    rcases lt_abs.1 hx with h | h
    · exact Q_pos hm0 h
    · exact Q_pos_of_lt_neg_one hm hm0 (by linarith)
  have hb : |b| ≤ 1 := le_of_not_gt fun hb => by
    linarith [hpos b hb, hpos a (hb.trans_le hab)]
  refine ⟨le_of_not_gt fun ha => ?_, hb⟩
  have ha1 : (1 : ℝ) ≤ |a| := by linarith
  have h1 : Q m (8 / 5 : ℝ) < Q m |a| :=
    strictMonoOn_Q hm0 (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 ha1) ha
  have h2 := two_pow_le_Q h2
  have h3 := (abs_le.1 (abs_Q_le hm0 hb)).1
  have h4 := Q_abs_le_of_even hm ha1
  linarith

private lemma P_eq_zero_iff_Q {m : ℕ} (h1 : m ≠ 1) {t d : ℤ} {a b : ℝ}
    (ht : (t : ℝ) = a + b) (hd : (d : ℝ) = a * b) : P m t d = 0 ↔ Q m a + Q m b = 0 := by
  have h := map_P (Int.castRingHom ℝ) m t d
  simp only [eq_intCast] at h
  rw [← Int.cast_eq_zero (α := ℝ), h, ht, hd, P_add_mul h1, neg_eq_zero]

/-- `P_m` vanishes at the six points with both roots in `{0, 1, -1}`. -/
private lemma P_eq_zero_of_mem {m : ℕ} (h2 : 2 < m) {t d : ℤ}
    (h : (t, d) ∈ ({(1, 0), (-1, 0), (2, 1), (-2, 1), (0, 0), (0, -1)} : Set (ℤ × ℤ))) :
    P m t d = 0 := by
  have h1 : m ≠ 1 := by omega
  have key : ∀ x y : ℤ, Q m x = 0 → Q m y = 0 → t = x + y → d = x * y → P m t d = 0 := by
    intro x y hx hy ht hd
    rw [ht, hd, P_add_mul h1, hx, hy, add_zero, neg_zero]
  have q0 : Q m (0 : ℤ) = 0 := Q_zero_right m
  have qp : Q m (1 : ℤ) = 0 := Q_one_right h1
  have qn : Q m (-1 : ℤ) = 0 := Q_neg_one_right h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key 1 0 qp q0 (by norm_num) (by norm_num)
  · exact key (-1) 0 qn q0 (by norm_num) (by norm_num)
  · exact key 1 1 qp qp (by norm_num) (by norm_num)
  · exact key (-1) (-1) qn qn (by norm_num) (by norm_num)
  · exact key 0 0 q0 q0 (by norm_num) (by norm_num)
  · exact key 1 (-1) qp qn (by norm_num) (by norm_num)

/-- Theorem B(a), arithmetic form. -/
theorem P_eq_zero_iff_of_odd {m : ℕ} (hm : Odd m) (h1 : m ≠ 1) {t d : ℤ} (h : 4 * d ≤ t ^ 2) :
    P m t d = 0 ↔ (t, d) ∈ ({(1, 0), (-1, 0), (2, 1), (-2, 1)} : Set (ℤ × ℤ)) ∨
      (t = 0 ∧ d ≤ 0) := by
  have hm2 : 2 < m := by
    have := Nat.odd_iff.1 hm
    omega
  constructor
  · intro hP
    obtain ⟨a, b, hab, ht, hd⟩ := exists_real_roots h
    have hQ := (P_eq_zero_iff_Q h1 ht hd).1 hP
    have key : b = -a ∨ (|a| ≤ 8 / 5 ∧ |b| ≤ 1) := by
      rcases le_or_gt 0 a with ha | ha
      · rw [abs_of_nonneg ha] at hab ⊢
        exact region_of_odd hm h1 hab hQ
      · rw [abs_of_neg ha] at hab ⊢
        have := region_of_odd hm h1 (a := -a) (b := -b) (by rwa [abs_neg])
          (by rw [Q_neg_of_odd hm, Q_neg_of_odd hm]; linarith)
        rwa [neg_inj, abs_neg] at this
    rcases key with rfl | ⟨ha, hb⟩
    · right
      refine ⟨by exact_mod_cast (show (t : ℝ) = 0 by rw [ht, add_neg_cancel]), ?_⟩
      have : (d : ℝ) ≤ 0 := by
        rw [hd]
        nlinarith [sq_nonneg a]
      exact_mod_cast this
    · have := mem_of_small_roots ha hb ht hd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this ⊢
      omega
  · rintro (hmem | ⟨ht, -⟩)
    · refine P_eq_zero_of_mem hm2 ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem ⊢
      omega
    · exact T_subset_Z hm h1 (show (t, d) ∈ T from ht)

/-- Theorem B(c), arithmetic form. -/
theorem P_eq_zero_iff_of_even {m : ℕ} (hm : Even m) (h2 : 2 < m) {t d : ℤ}
    (h : 4 * d ≤ t ^ 2) :
    P m t d = 0 ↔
      (t, d) ∈ ({(1, 0), (-1, 0), (2, 1), (-2, 1), (0, 0), (0, -1)} : Set (ℤ × ℤ)) := by
  have h1 : m ≠ 1 := by omega
  refine ⟨fun hP => ?_, P_eq_zero_of_mem h2⟩
  obtain ⟨a, b, hab, ht, hd⟩ := exists_real_roots h
  obtain ⟨ha, hb⟩ := region_of_even hm h2 hab ((P_eq_zero_iff_Q h1 ht hd).1 hP)
  exact mem_of_small_roots ha hb ht hd

/-- Theorem B(d), arithmetic form. -/
theorem P_two_eq_zero_iff {t d : ℤ} (h : 4 * d ≤ t ^ 2) :
    P 2 t d = 0 ↔ (t, d) ∈ ({(1, 0), (2, 1), (0, 0)} : Set (ℤ × ℤ)) := by
  have hP : P 2 t d = 2 * d - t * (t - 1) := by
    rw [P_prime Nat.prime_two]
    simp [tau]
    ring
  rw [hP, sub_eq_zero]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h2
    have h0 : 0 ≤ t := by nlinarith
    have h3 : t ≤ 2 := by nlinarith
    interval_cases t <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- `Q_m(D) ≠ 0` for an integer `|D| ≥ 2`. -/
private lemma Q_int_ne_zero {m : ℕ} (hm : m ≠ 0) {D : ℤ} (hD : 2 ≤ D ∨ D ≤ -2) :
    Q m D ≠ 0 := by
  intro h
  have h' : Q m (D : ℝ) = 0 := by
    have := map_Q (Int.castRingHom ℝ) m D
    rw [h, map_zero] at this
    exact this.symm
  rcases hD with hD | hD
  · have : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
    exact (Q_pos hm this).ne' h'
  · have : (D : ℝ) < -1 := by exact_mod_cast (show D < -1 by omega)
    rcases Nat.even_or_odd m with he | ho
    · exact (Q_pos_of_lt_neg_one he hm this).ne' h'
    · exact (Q_neg_of_lt_neg_one ho this).ne h'

private lemma sum_moebius_one_sub_pow (m : ℕ) (D : ℤ) :
    ∑ r ∈ m.divisors, ArithmeticFunction.moebius (m / r) * (1 - D ^ r)
      = Q m 1 - Q m D := by
  have h : ∀ x : ℤ, ∑ r ∈ m.divisors, ArithmeticFunction.moebius (m / r) * x ^ r = Q m x := by
    intro x
    rw [Q, ← Nat.sum_div_divisors m]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hr) (Nat.ne_zero_of_lt
      (Nat.pos_of_mem_divisors hr |>.trans_le (Nat.divisor_le hr))), Int.cast_id]
  simp only [mul_sub, Finset.sum_sub_distrib, ← h, one_pow]

/-- The Lefschetz numbers of period `m` for a map of degree `D` of the circle:
`l(g^m) = ∑_{r ∣ m} μ(m/r) (1 - D^r)`.  They vanish exactly for `D = 1`, for `D = 0` and `m > 1`,
and for `D = -1` and `m > 2`.  In particular the sets `L_D` displayed on p. 4781 are wrong for
`D = -1` (the set is `{1, 2}`, not `{1}`) and `D = -2` (it is `ℕ`, not `ℕ ∖ {2}`). -/
theorem circle_eq_zero_iff {m : ℕ} (hm : m ≠ 0) (D : ℤ) :
    ∑ r ∈ m.divisors, ArithmeticFunction.moebius (m / r) * (1 - D ^ r) = 0 ↔
      D = 1 ∨ (D = 0 ∧ m ≠ 1) ∨ (D = -1 ∧ 2 < m) := by
  rw [sum_moebius_one_sub_pow]
  rcases eq_or_ne m 1 with rfl | h1
  · rw [Q_one, Q_one]
    omega
  rw [Q_one_right h1, zero_sub, neg_eq_zero]
  rcases (show D = 0 ∨ D = 1 ∨ D = -1 ∨ (2 ≤ D ∨ D ≤ -2) by omega) with rfl | rfl | rfl | hD
  · simp [Q_zero_right, h1]
  · simp [Q_one_right h1]
  · rcases (show m = 2 ∨ 2 < m by omega) with rfl | h2
    · have : Q 2 (-1 : ℤ) = 2 := by
        simp [Q, Nat.prime_two.divisors, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      simp [this]
    · simp [Q_neg_one_right h2, h2]
  · have := Q_int_ne_zero hm hD
    simp only [this, false_iff]
    omega

end TP
