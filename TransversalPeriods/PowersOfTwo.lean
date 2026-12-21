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

## Implementation notes

`sq_eq_one_add_eight_fourth` is placed after `sq_le_one_of_mul_pred_eq_two_fourth`, which its proof
uses.
-/

namespace TP

/-- Two coprime nonnegative integers whose product is a square are squares. -/
private lemma exists_sq_sq_of_isCoprime {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : IsCoprime a b) (h : a * b = c ^ 2) : ∃ p q : ℤ, a = p ^ 2 ∧ b = q ^ 2 := by
  have key : ∀ x y : ℤ, 0 ≤ x → IsCoprime x y → x * y = c ^ 2 → ∃ p : ℤ, x = p ^ 2 := by
    intro x y hx hxy hm
    obtain ⟨p, hp | hp⟩ := Int.sq_of_isCoprime hxy hm
    · exact ⟨p, hp⟩
    · have : p ^ 2 = 0 := le_antisymm (by omega) (sq_nonneg p)
      exact ⟨0, by rw [hp, this]; norm_num⟩
  obtain ⟨p, hp⟩ := key a b ha hab h
  obtain ⟨q, hq⟩ := key b a hb hab.symm (by rw [mul_comm, h])
  exact ⟨p, q, hp, hq⟩

/-- The second branch of the descent: `y² = 2mn`, `x² = m² + n²`. -/
private lemma fermat_descent_even {m n x y : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Int.gcd m n = 1) (hm1 : m % 2 = 1) (hn0 : n % 2 = 0)
    (hy : y ^ 2 = 2 * m * n) (hx : x ^ 2 = m ^ 2 + n ^ 2) :
    ∃ e f k : ℤ, e ^ 4 - f ^ 4 = k ^ 2 ∧ f ≠ 0 ∧ k ≠ 0 ∧ e.natAbs < x.natAbs := by
  have hmn : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.2 hcop
  have h2 : IsCoprime m 2 := ⟨1, -(m / 2), by omega⟩
  obtain ⟨k, j, hk, hj⟩ := exists_sq_sq_of_isCoprime (c := y) hm.le (by omega : 0 ≤ 2 * n)
    (h2.mul_right hmn) (by linear_combination -hy)
  have hj2 : Even j := by
    have : Even (j ^ 2) := hj ▸ even_two_mul n
    exact (Int.even_pow.1 this).1
  obtain ⟨l, hl⟩ := hj2
  have hnl : n = 2 * l ^ 2 := by
    have : 2 * n = 2 * (2 * l ^ 2) := by rw [hj, hl]; ring
    omega
  have hpt : PythagoreanTriple (k ^ 2) (2 * l ^ 2) x := by
    unfold PythagoreanTriple
    rw [← hk, ← hnl]
    linear_combination -hx
  obtain ⟨r, s, h1, h2, h3, -⟩ := PythagoreanTriple.coprime_classification.1
    ⟨hpt, by rw [← hk, ← hnl]; exact hcop⟩
  have h1' : k ^ 2 = r ^ 2 - s ^ 2 ∧ 2 * l ^ 2 = 2 * r * s := by
    rcases h1 with h | ⟨h, -⟩
    · exact h
    · rw [← hk, mul_assoc] at h
      omega
  have hrs : r * s = l ^ 2 := by linarith [h1'.2]
  have hl0 : 0 < l ^ 2 := by omega
  have hr0 : r ≠ 0 := by rintro rfl; omega
  have hs0 : s ≠ 0 := by rintro rfl; rw [mul_zero] at hrs; omega
  obtain ⟨e, f, he, hf⟩ := exists_sq_sq_of_isCoprime (a := |r|) (b := |s|) (c := l)
    (abs_nonneg r) (abs_nonneg s) (Int.isCoprime_iff_gcd_eq_one.2 h3).abs_abs
    (by rw [← abs_mul, hrs, abs_of_pos hl0])
  have hr2 : r ^ 2 = e ^ 4 := by rw [← sq_abs, he]; ring
  have hs2 : s ^ 2 = f ^ 4 := by rw [← sq_abs, hf]; ring
  refine ⟨e, f, k, by rw [← hr2, ← hs2, h1'.1], ?_, ?_, ?_⟩
  · rintro rfl
    exact hs0 (abs_eq_zero.1 (by simpa using hf))
  · rintro rfl
    omega
  · have he1 : |e| ≤ e ^ 4 := by
      rw [← Even.pow_abs (by decide : Even 4)]
      exact le_self_pow₀ (by
        have : e ≠ 0 := by
          rintro rfl
          exact hr0 (abs_eq_zero.1 (by simpa using he))
        exact Int.one_le_abs this) four_ne_zero
    have hs1 : 0 < s ^ 2 := by positivity
    have hx1 : |x| = r ^ 2 + s ^ 2 := by
      have : 0 ≤ r ^ 2 + s ^ 2 := by positivity
      rcases h2 with h | h <;> rw [h]
      · exact abs_of_nonneg this
      · rw [abs_neg, abs_of_nonneg this]
    have : |e| < |x| := by omega
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
    exact_mod_cast this

/-- One step of Fermat's descent for coprime `x`, `y`. -/
private lemma fermat_descent {x y z : ℤ} (hxy : IsCoprime x y) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ e f k : ℤ, e ^ 4 - f ^ 4 = k ^ 2 ∧ f ≠ 0 ∧ k ≠ 0 ∧ e.natAbs < x.natAbs := by
  have hx : x ≠ 0 := by
    rintro rfl
    have h1 : 0 < y ^ 4 := Even.pow_pos (by decide) hy
    have h2 := sq_nonneg z
    rw [zero_pow four_ne_zero] at h
    omega
  have hcop : IsCoprime z (y ^ 2) := by
    have h1 : IsCoprime (x ^ 4) (y ^ 2) := hxy.pow
    have h2 : IsCoprime (z ^ 2) (y ^ 2) := by
      rw [show z ^ 2 = x ^ 4 + y ^ 2 * -(y ^ 2) by rw [← h]; ring]
      exact h1.add_mul_left_left _
    exact (IsCoprime.pow_left_iff two_pos).1 h2
  have hpt : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
    unfold PythagoreanTriple
    linear_combination -h
  obtain ⟨m, n, h1, h2, h3, h4⟩ := PythagoreanTriple.coprime_classification.1
    ⟨hpt, Int.isCoprime_iff_gcd_eq_one.1 hcop⟩
  have hx2 : x ^ 2 = m ^ 2 + n ^ 2 := by
    rcases h2 with h2 | h2
    · exact h2
    · have : 0 < x ^ 2 := by positivity
      have := sq_nonneg m
      have := sq_nonneg n
      omega
  rcases h1 with ⟨hzm, hym⟩ | ⟨hzm, hym⟩
  · -- `y² = 2mn`
    have hy2 : 0 < y ^ 2 := by positivity
    have hmn : 0 < m * n := by linarith
    have hy' : y ^ 2 = 2 * |m| * |n| := by
      rw [mul_assoc, ← abs_mul, abs_of_pos hmn, hym, mul_assoc]
    have hx' : x ^ 2 = |m| ^ 2 + |n| ^ 2 := by rw [sq_abs, sq_abs, hx2]
    have hm0 : 0 < |m| := abs_pos.2 (by rintro rfl; simp at hmn)
    have hn0 : 0 < |n| := abs_pos.2 (by rintro rfl; simp at hmn)
    have hg : Int.gcd |m| |n| = 1 :=
      Int.isCoprime_iff_gcd_eq_one.1 (Int.isCoprime_iff_gcd_eq_one.2 h3).abs_abs
    have hpm : |m| % 2 = m % 2 := by rcases abs_choice m with h | h <;> rw [h]; omega
    have hpn : |n| % 2 = n % 2 := by rcases abs_choice n with h | h <;> rw [h]; omega
    rcases h4 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact fermat_descent_even hn0 hm0 (by rwa [Int.gcd_comm]) (by omega) (by omega)
        (by rw [hy']; ring) (by rw [hx', add_comm])
    · exact fermat_descent_even hm0 hn0 hg (by omega) (by omega) hy' hx'
  · -- `y² = m² - n²`
    have hn : n ≠ 0 := by
      rintro rfl
      exact hz (by rw [hzm]; ring)
    refine ⟨m, n, y * x, ?_, hn, mul_ne_zero hy hx, ?_⟩
    · rw [mul_pow, hym, hx2]; ring
    · rw [Int.natAbs_lt_iff_sq_lt]
      have : 0 < n ^ 2 := by positivity
      omega

/-- Fermat: `x⁴ - y⁴ = z²` has only trivial solutions. -/
theorem fourth_sub_fourth {x y z : ℤ} (h : x ^ 4 - y ^ 4 = z ^ 2) : y = 0 ∨ z = 0 := by
  induction hN : x.natAbs using Nat.strong_induction_on generalizing x y z with
  | _ N ih =>
    by_contra hc
    rw [not_or] at hc
    obtain ⟨hy, hz⟩ := hc
    by_cases hxy : IsCoprime x y
    · obtain ⟨e, f, k, h1, hf, hk, hlt⟩ := fermat_descent hxy hy hz h
      rcases ih e.natAbs (hN ▸ hlt) h1 rfl with h2 | h2
      · exact hf h2
      · exact hk h2
    · rw [Int.isCoprime_iff_gcd_eq_one] at hxy
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hxy
      have hpd' : (p : ℤ) ∣ (Int.gcd x y : ℤ) := Int.natCast_dvd_natCast.2 hpd
      obtain ⟨x', hx'⟩ := hpd'.trans (Int.gcd_dvd_left x y)
      obtain ⟨y', hy'⟩ := hpd'.trans (Int.gcd_dvd_right x y)
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hz2 : ((p : ℤ) ^ 2) ^ 2 ∣ z ^ 2 :=
        ⟨x' ^ 4 - y' ^ 4, by rw [← h, hx', hy']; ring⟩
      obtain ⟨z', hz'⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hz2
      have h' : x' ^ 4 - y' ^ 4 = z' ^ 2 := by
        refine mul_left_cancel₀ (pow_ne_zero 4 hp0) ?_
        rw [hx', hy', hz'] at h
        linear_combination h
      have hx0 : x' ≠ 0 := by
        rintro rfl
        have h1 : 0 < y' ^ 4 :=
          Even.pow_pos (by decide) (by rintro rfl; exact hy (by rw [hy', mul_zero]))
        have h2 := sq_nonneg z'
        rw [zero_pow four_ne_zero] at h'
        omega
      have hlt : x'.natAbs < N := by
        rw [← hN, hx', Int.natAbs_mul, Int.natAbs_natCast]
        exact lt_mul_left (Int.natAbs_pos.2 hx0) hp.one_lt
      rcases ih x'.natAbs hlt h' rfl with h2 | h2
      · exact hy (by rw [hy', h2, mul_zero])
      · exact hz (by rw [hz', h2, mul_zero])

/-- `u⁴ - 2b² = 1` implies `b = 0`. -/
theorem eq_zero_of_fourth_sub_two_sq {u b : ℤ} (h : u ^ 4 - 2 * b ^ 2 = 1) : b = 0 := by
  have hu : Odd u := by
    have : Odd (u ^ 4) := ⟨b ^ 2, by omega⟩
    exact (Int.odd_pow' four_ne_zero).1 this
  obtain ⟨m, hm⟩ := hu
  -- `v = (u² + 1) / 2 = 2 w + 1`
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self m
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = 4 * j + 1 := ⟨_, rfl⟩
  have huv : u ^ 2 = 2 * v - 1 := by
    rw [hm, hv]; linear_combination (4 : ℤ) * hj
  have hb : b ^ 2 = 2 * v * (v - 1) := by
    have : u ^ 4 = (2 * v - 1) ^ 2 := by rw [← huv]; ring
    linarith
  have hbe : Even b := by
    have : Even (b ^ 2) := by
      rw [hb, mul_assoc]
      exact even_two_mul _
    exact (Int.even_pow.1 this).1
  obtain ⟨c, hc⟩ := hbe
  have hvw : (2 * j) * v = c ^ 2 := by
    have h4 : 4 * c ^ 2 = 2 * v * (v - 1) := by rw [← hb, hc]; ring
    have hv1 : v - 1 = 4 * j := by omega
    rw [hv1] at h4
    linarith
  have hj0 : 0 ≤ j := by
    have := sq_nonneg u
    omega
  obtain ⟨f, g, hf, -⟩ := exists_sq_sq_of_isCoprime (a := 2 * j) (b := v) (c := c)
    (by omega) (by omega) ⟨-2, 1, by omega⟩ hvw
  have h1 : (u - 2 * f) * (u + 2 * f) = 1 := by
    have : u ^ 2 = 4 * f ^ 2 + 1 := by omega
    linear_combination this
  have hf0 : f = 0 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> omega
  have hj' : j = 0 := by
    rw [hf0] at hf
    omega
  rw [hj', mul_zero, zero_mul] at hvw
  have hc0 : c = 0 := pow_eq_zero_iff two_ne_zero |>.1 hvw.symm
  omega

/-- `u⁴ + 1 = 2b²` implies `u² = 1`. -/
theorem sq_eq_one_of_fourth_add_one {u b : ℤ} (h : u ^ 4 + 1 = 2 * b ^ 2) : u ^ 2 = 1 := by
  have hu : Odd u := by
    have : Odd (u ^ 4) := by
      rw [Int.odd_iff]; omega
    exact (Int.odd_pow' four_ne_zero).1 this
  obtain ⟨w, hw⟩ : Odd (u ^ 4) := hu.pow
  have hb : b ^ 2 = w + 1 := by omega
  have h1 : b ^ 4 - u ^ 4 = w ^ 2 := by
    rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hb, hw]; ring
  rcases fourth_sub_fourth h1 with h2 | h2
  · rw [h2] at h
    omega
  · have h3 : (u ^ 2) ^ 2 = 1 := by
      rw [show (u ^ 2) ^ 2 = u ^ 4 by ring, hw, h2]; ring
    exact (pow_eq_one_iff_of_nonneg (sq_nonneg u) two_ne_zero).1 h3

/-- `a⁴ - 2b⁴ = ±1` implies `b = 0` or `b² = 1`. -/
theorem fourth_sub_two_fourth {a b : ℤ} (h : a ^ 4 - 2 * b ^ 4 = 1 ∨ a ^ 4 - 2 * b ^ 4 = -1) :
    b = 0 ∨ b ^ 2 = 1 := by
  rcases h with h | h
  · have h1 : b ^ 2 = 0 := eq_zero_of_fourth_sub_two_sq (u := a) (b := b ^ 2)
      (by linear_combination h)
    exact Or.inl ((pow_eq_zero_iff two_ne_zero).1 h1)
  · have h1 : a ^ 2 = 1 := sq_eq_one_of_fourth_add_one (u := a) (b := b ^ 2)
      (by linear_combination h)
    have h2 : (b ^ 2) ^ 2 = 1 := by
      rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, h1] at h
      linarith
    exact Or.inr ((pow_eq_one_iff_of_nonneg (sq_nonneg b) two_ne_zero).1 h2)

private lemma exists_of_mul_pred_of_pos {x y : ℤ} (hx : 1 ≤ x) (h : x * (x - 1) = 2 * y ^ 2) :
    ∃ a b : ℤ, y ^ 2 = (a * b) ^ 2 ∧
      ((x = a ^ 2 ∧ x - 1 = 2 * b ^ 2) ∨ (x = 2 * b ^ 2 ∧ x - 1 = a ^ 2)) := by
  rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
  · have h1 : k * (2 * k - 1) = y ^ 2 := by linarith
    obtain ⟨b, a, hb, ha⟩ := exists_sq_sq_of_isCoprime (a := k) (b := 2 * k - 1) (c := y)
      (by omega) (by omega) ⟨2, -1, by ring⟩ h1
    exact ⟨a, b, by rw [← h1, ha, hb]; ring, Or.inr ⟨by rw [hb], ha⟩⟩
  · have h1 : (2 * k + 1) * k = y ^ 2 := by linarith
    obtain ⟨a, b, ha, hb⟩ := exists_sq_sq_of_isCoprime (a := 2 * k + 1) (b := k) (c := y)
      (by omega) (by omega) ⟨1, -2, by ring⟩ h1
    exact ⟨a, b, by rw [← h1, ha, hb]; ring, Or.inl ⟨ha, by rw [← hb]; ring⟩⟩

/-- `x(x-1) = 2y²` parametrized: `x` and `x - 1` are, up to a common sign, a square and twice a
square. -/
theorem exists_of_mul_pred_eq_two_sq {x y : ℤ} (h : x * (x - 1) = 2 * y ^ 2) :
    ∃ a b : ℤ, y = a * b ∧ ((x = a ^ 2 ∧ x - 1 = 2 * b ^ 2) ∨ (x = 2 * b ^ 2 ∧ x - 1 = a ^ 2) ∨
      (x = -a ^ 2 ∧ x - 1 = -(2 * b ^ 2)) ∨ (x = -(2 * b ^ 2) ∧ x - 1 = -a ^ 2)) := by
  have key : ∃ a b : ℤ, y ^ 2 = (a * b) ^ 2 ∧
      ((x = a ^ 2 ∧ x - 1 = 2 * b ^ 2) ∨ (x = 2 * b ^ 2 ∧ x - 1 = a ^ 2) ∨
        (x = -a ^ 2 ∧ x - 1 = -(2 * b ^ 2)) ∨ (x = -(2 * b ^ 2) ∧ x - 1 = -a ^ 2)) := by
    rcases le_or_gt 1 x with hx | hx
    · obtain ⟨a, b, hy, h1 | h1⟩ := exists_of_mul_pred_of_pos hx h
      · exact ⟨a, b, hy, Or.inl h1⟩
      · exact ⟨a, b, hy, Or.inr (Or.inl h1)⟩
    · obtain ⟨a, b, hy, h1 | h1⟩ := exists_of_mul_pred_of_pos (x := 1 - x) (y := y)
        (by omega) (by linear_combination h)
      · exact ⟨a, b, hy, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩
      · exact ⟨a, b, hy, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
  obtain ⟨a, b, hy, hc⟩ := key
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy with hy | hy
  · exact ⟨a, b, hy, hc⟩
  · exact ⟨-a, b, by rw [hy, neg_mul], by simpa only [neg_sq] using hc⟩

/-- `x(x-1) = 2y⁴` has only the solutions with `y ∈ {0, 1, -1}`. -/
theorem sq_le_one_of_mul_pred_eq_two_fourth {x y : ℤ} (h : x * (x - 1) = 2 * y ^ 4) :
    y = 0 ∨ y ^ 2 = 1 := by
  obtain ⟨a, b, hab, hc⟩ := exists_of_mul_pred_eq_two_sq (x := x) (y := y ^ 2)
    (by rw [h]; ring)
  have hpm : a ^ 2 - 2 * b ^ 2 = 1 ∨ a ^ 2 - 2 * b ^ 2 = -1 := by omega
  have hcop : IsCoprime a b := by
    rcases hpm with h1 | h1
    · exact ⟨a, -(2 * b), by linear_combination h1⟩
    · exact ⟨-a, 2 * b, by linear_combination -h1⟩
  obtain ⟨e, f, he, hf⟩ := exists_sq_sq_of_isCoprime (a := |a|) (b := |b|) (c := y)
    (abs_nonneg a) (abs_nonneg b) hcop.abs_abs
    (by rw [← abs_mul, ← hab, abs_of_nonneg (sq_nonneg y)])
  have ha2 : a ^ 2 = e ^ 4 := by rw [← sq_abs, he]; ring
  have hb2 : b ^ 2 = f ^ 4 := by rw [← sq_abs, hf]; ring
  rw [ha2, hb2] at hpm
  have hy4 : (y ^ 2) ^ 2 = e ^ 4 * f ^ 4 := by rw [hab, mul_pow, ha2, hb2]
  rcases fourth_sub_two_fourth hpm with rfl | hf1
  · left
    rw [zero_pow four_ne_zero, mul_zero] at hy4
    exact (pow_eq_zero_iff two_ne_zero).1 ((pow_eq_zero_iff two_ne_zero).1 hy4)
  · right
    have hf4 : f ^ 4 = 1 := by rw [show f ^ 4 = (f ^ 2) ^ 2 by ring, hf1, one_pow]
    have he4 : e ^ 4 = (e ^ 2) ^ 2 := by ring
    rw [hf4, he4] at hpm
    have he2 : e ^ 2 = 1 := by
      have h0 := sq_nonneg e
      rcases (show e ^ 2 = 0 ∨ e ^ 2 = 1 ∨ 2 ≤ e ^ 2 by omega) with h1 | h1 | h1
      · rw [h1] at hpm; omega
      · exact h1
      · have : 2 ^ 2 ≤ (e ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        omega
    rw [he4, he2, hf4, one_pow, mul_one] at hy4
    exact (pow_eq_one_iff_of_nonneg (sq_nonneg y) two_ne_zero).1 hy4

/-- `w² = 1 + 8v⁴` implies `v = 0` or `v² = 1`. -/
theorem sq_eq_one_add_eight_fourth {w v : ℤ} (h : w ^ 2 = 1 + 8 * v ^ 4) :
    v = 0 ∨ v ^ 2 = 1 := by
  have hw : Odd w := by
    have : Odd (w ^ 2) := ⟨4 * v ^ 4, by omega⟩
    exact (Int.odd_pow' two_ne_zero).1 this
  obtain ⟨m, rfl⟩ := hw
  exact sq_le_one_of_mul_pred_eq_two_fourth (x := m + 1) (y := v) (by
    refine mul_left_cancel₀ (four_ne_zero (α := ℤ)) ?_
    linear_combination h)

/-- Proposition 4.2(a): `Z_2 = {(t, t(t-1)/2)}`. -/
theorem Z_two : Z 2 = {x | 2 * x.2 = x.1 * (x.1 - 1)} := by
  ext ⟨t, d⟩
  have h : P 2 t d = 2 * d - t * (t - 1) := by
    rw [P_prime Nat.prime_two]
    simp [tau]
    ring
  simp only [Z, Set.mem_ofPred_eq, h, sub_eq_zero]

/-- The expression of `P_4` in the proof of Proposition 4.8. -/
theorem P_four (t d : ℤ) :
    P 4 t d = -(2 * d ^ 2 + (2 - 4 * t ^ 2) * d + t ^ 4 - t ^ 2) := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, P_prime_pow Nat.prime_two two_ne_zero,
    P_prime Nat.prime_two]
  simp [tau]
  ring

/-! The four cases of `x(x-1) = 2d²` in Proposition 4.8, where `x = t² - 2d` and `d = ab`. -/

private lemma Z_four_case_one {t a b : ℤ} (h : a ^ 2 - 2 * b ^ 2 = 1)
    (ht : t ^ 2 = a * (a + 2 * b)) : b = 0 ∧ t ^ 2 = 1 := by
  wlog ha : 0 ≤ a generalizing a b
  · have := this (a := -a) (b := -b) (by linear_combination h) (by linear_combination ht) (by omega)
    exact ⟨by omega, this.2⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := sq_nonneg b
    omega
  have ha1 : 0 < a := by omega
  have hsum : 0 ≤ a + 2 * b :=
    nonneg_of_mul_nonneg_right (ht ▸ sq_nonneg t) ha1
  have hcop : IsCoprime a (a + 2 * b) := by
    have h1 : IsCoprime a (2 * b) := ⟨a, -b, by linear_combination h⟩
    have := h1.add_mul_left_right 1
    rwa [mul_one, add_comm] at this
  obtain ⟨u, v, hu, -⟩ := exists_sq_sq_of_isCoprime ha1.le hsum hcop ht.symm
  have hb : b = 0 := eq_zero_of_fourth_sub_two_sq (u := u) (b := b) (by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← hu, h])
  refine ⟨hb, ?_⟩
  subst hb
  linear_combination ht + h

private lemma Z_four_case_two {t a b : ℤ} (h : 2 * b ^ 2 - a ^ 2 = 1)
    (ht : t ^ 2 = 2 * b * (a + b)) : (t = 0 ∧ a * b = -1) ∨ (t ^ 2 = 4 ∧ a * b = 1) := by
  wlog hb : 0 ≤ b generalizing a b
  · have := this (a := -a) (b := -b) (by linear_combination h) (by linear_combination ht) (by omega)
    rwa [neg_mul_neg] at this
  have hb0 : b ≠ 0 := by
    rintro rfl
    have := sq_nonneg a
    omega
  have ha : Odd a := by
    have : Odd (a ^ 2) := ⟨b ^ 2 - 1, by omega⟩
    exact (Int.odd_pow' two_ne_zero).1 this
  have hbo : Odd b := by
    have h1 := Int.sq_emod_four_eq_one_of_odd ha
    have : Odd (b ^ 2) := by rw [Int.odd_iff]; omega
    exact (Int.odd_pow' two_ne_zero).1 this
  obtain ⟨c, hc⟩ := ha.add_odd hbo
  have hac : a = 2 * c - b := by omega
  have hte : Even t := by
    have : Even (t ^ 2) := by
      rw [ht, mul_assoc]
      exact even_two_mul _
    exact (Int.even_pow.1 this).1
  obtain ⟨s, hs⟩ := hte
  have hsbc : b * c = s ^ 2 := by
    refine mul_left_cancel₀ (four_ne_zero (α := ℤ)) ?_
    rw [hs, hc] at ht
    linear_combination -ht
  have hb1 : 0 < b := by omega
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_right (hsbc ▸ sq_nonneg s) hb1
  subst hac
  obtain ⟨u, v, hu, hv⟩ := exists_sq_sq_of_isCoprime (a := b) (b := c) (c := s) hb1.le hc0
    ⟨b + 4 * c, -(4 * c), by linear_combination h⟩ hsbc
  have h8 : (u ^ 2 + 2 * v ^ 2) ^ 2 = 1 + 8 * v ^ 4 := by
    rw [hu, hv] at h
    linear_combination h
  rcases sq_eq_one_add_eight_fourth h8 with rfl | hv1
  · left
    have hc' : c = 0 := by simpa using hv
    subst hc'
    have hb2 : b ^ 2 = 1 := by linear_combination h
    refine ⟨?_, by linear_combination -hb2⟩
    rw [mul_zero] at hsbc
    have hs0 : s = 0 := (pow_eq_zero_iff two_ne_zero).1 hsbc.symm
    omega
  · right
    have hc1 : c = 1 := by rw [hv, hv1]
    have h9 : (u ^ 2 + 2) ^ 2 = 3 ^ 2 := by
      rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hv1] at h8
      linear_combination h8
    have h3 : u ^ 2 + 2 = 3 :=
      (pow_left_inj₀ (by positivity) (by norm_num) two_ne_zero).1 h9
    have hb' : b = 1 := by omega
    subst hb' hc1
    exact ⟨by linear_combination ht, by norm_num⟩

private lemma Z_four_case_three {t a b : ℤ} (h : a ^ 2 + 1 = 2 * b ^ 2)
    (ht : t ^ 2 = a * (2 * b - a)) : t ^ 2 = 1 ∧ a * b = 1 := by
  wlog ha : 0 ≤ a generalizing a b
  · have := this (a := -a) (b := -b) (by linear_combination h) (by linear_combination ht) (by omega)
    rwa [neg_mul_neg] at this
  have ha0 : a ≠ 0 := by
    rintro rfl
    omega
  have ha1 : 0 < a := by omega
  have hsum : 0 ≤ 2 * b - a := nonneg_of_mul_nonneg_right (ht ▸ sq_nonneg t) ha1
  have hcop : IsCoprime a (2 * b - a) := by
    have h1 : IsCoprime a (2 * b) := ⟨-a, b, by linear_combination -h⟩
    have := h1.add_mul_left_right (-1)
    rwa [mul_neg_one, ← sub_eq_add_neg] at this
  obtain ⟨u, v, hu, -⟩ := exists_sq_sq_of_isCoprime ha1.le hsum hcop ht.symm
  have hu1 : u ^ 2 = 1 := sq_eq_one_of_fourth_add_one (u := u) (b := b) (by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← hu, h])
  have ha' : a = 1 := by rw [hu, hu1]
  subst ha'
  have hb : b ^ 2 = 1 := by omega
  have hb1 : b = 1 := by
    have := sq_nonneg t
    rcases sq_eq_one_iff.1 hb with h1 | h1
    · exact h1
    · omega
  subst hb1
  exact ⟨by linear_combination ht, by norm_num⟩

private lemma Z_four_case_four {t a b : ℤ} (h : a ^ 2 - 1 = 2 * b ^ 2)
    (ht : t ^ 2 = 2 * b * (a - b)) : (t = 0 ∧ a * b = 0) ∨ (t ^ 2 = 4 ∧ a * b = 6) := by
  wlog hb : 0 ≤ b generalizing a b
  · have := this (a := -a) (b := -b) (by linear_combination h) (by linear_combination ht) (by omega)
    rwa [neg_mul_neg] at this
  rcases hb.eq_or_lt with rfl | hb1
  · left
    rw [mul_zero, zero_mul] at ht
    exact ⟨(pow_eq_zero_iff two_ne_zero).1 ht, mul_zero a⟩
  right
  have ha : Odd a := by
    have : Odd (a ^ 2) := ⟨b ^ 2, by omega⟩
    exact (Int.odd_pow' two_ne_zero).1 this
  have hbe : Even b := by
    have h1 := Int.eight_dvd_sq_sub_one_of_odd ha
    have : Even (b ^ 2) := by rw [Int.even_iff]; omega
    exact (Int.even_pow.1 this).1
  have hsum : 0 ≤ a - b :=
    nonneg_of_mul_nonneg_right (ht ▸ sq_nonneg t) (by omega : 0 < 2 * b)
  have hcop : IsCoprime (2 * b) (a - b) := by
    have h1 : IsCoprime (a - b) b := ⟨a + b, -b, by linear_combination h⟩
    have h2 : IsCoprime (a - b) 2 := by
      obtain ⟨m, hm⟩ := ha.sub_even hbe
      exact ⟨1, -m, by omega⟩
    exact (h2.mul_right h1).symm
  obtain ⟨u, v, hu, hv⟩ := exists_sq_sq_of_isCoprime (by omega : 0 ≤ 2 * b) hsum hcop ht.symm
  have hue : Even u := by
    have : Even (u ^ 2) := hu ▸ even_two_mul b
    exact (Int.even_pow.1 this).1
  obtain ⟨k, hk⟩ := hue
  have hbk : b = 2 * k ^ 2 := by
    have : 2 * b = 2 * (2 * k ^ 2) := by rw [hu, hk]; ring
    omega
  have h8 : a ^ 2 = 1 + 8 * k ^ 4 := by
    rw [hbk] at h
    linear_combination h
  rcases sq_eq_one_add_eight_fourth h8 with rfl | hk1
  · omega
  have hb2 : b = 2 := by rw [hbk, hk1]; norm_num
  subst hb2
  have ha3 : a = 3 := by
    have h9 : a ^ 2 = 3 ^ 2 := by linear_combination h
    exact (pow_left_inj₀ (by omega) (by norm_num) two_ne_zero).1 h9
  subst ha3
  exact ⟨by linear_combination ht, by norm_num⟩

/-- Proposition 4.8. -/
theorem Z_four : Z 4 = {(1, 1), (-1, 1), (1, 0), (-1, 0), (0, -1), (0, 0), (2, 1), (-2, 1),
    (2, 6), (-2, 6)} := by
  ext ⟨t, d⟩
  simp only [Z, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
    P_four, neg_eq_zero]
  constructor
  · intro h
    obtain ⟨a, b, rfl, hc⟩ := exists_of_mul_pred_eq_two_sq (x := t ^ 2 - 2 * (d : ℤ)) (y := d)
      (by linear_combination h)
    have hsq : ∀ n : ℤ, t ^ 2 = n ^ 2 → t = n ∨ t = -n := fun n => sq_eq_sq_iff_eq_or_eq_neg.1
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨hb, ht⟩ := Z_four_case_one (t := t) (a := a) (b := b) (by omega)
        (by linear_combination h1)
      have := hsq 1 ht
      rw [hb, mul_zero]
      omega
    · rcases Z_four_case_two (t := t) (a := a) (b := b) (by omega)
        (by linear_combination h1) with ⟨ht, hd⟩ | ⟨ht, hd⟩
      · omega
      · have := hsq 2 ht
        omega
    · obtain ⟨ht, hd⟩ := Z_four_case_three (t := t) (a := a) (b := b) (by omega)
        (by linear_combination h1)
      have := hsq 1 ht
      omega
    · rcases Z_four_case_four (t := t) (a := a) (b := b) (by omega)
        (by linear_combination h1) with ⟨ht, hd⟩ | ⟨ht, hd⟩
      · omega
      · have := hsq 2 ht
        omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- A zero of `P_{2^n}`, `n ≥ 3`, has `|d| ≤ 1`. -/
private lemma abs_le_one_of_P_two_pow {n : ℕ} (hn : 3 ≤ n) {t d : ℤ} (h : P (2 ^ n) t d = 0) :
    d = 0 ∨ d = 1 ∨ d = -1 := by
  have hk : 2 ^ (n - 1) = 2 ^ (n - 3) * 4 := by
    rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
    norm_num
  rw [P_prime_pow Nat.prime_two (by omega), P_prime Nat.prime_two] at h
  generalize tau (2 ^ (n - 1)) t d = x at h
  rw [hk, pow_mul] at h
  have h1 : x * (x - 1) = 2 * (d ^ 2 ^ (n - 3)) ^ 4 := by
    simp [tau] at h
    linear_combination -h
  rcases sq_le_one_of_mul_pred_eq_two_fourth h1 with h2 | h2
  · exact Or.inl (pow_eq_zero_iff (pow_ne_zero _ two_ne_zero) |>.1 h2)
  · right
    rw [← pow_mul, mul_comm, pow_mul] at h2
    exact sq_eq_one_iff.1
      ((pow_eq_one_iff_of_nonneg (sq_nonneg d) (pow_ne_zero _ two_ne_zero)).1 h2)

/-- Theorem D(b) made explicit: for `n ≥ 3`, `Z_{2^n}` has exactly nine points.  The printed
theorem says only that it is finite, and the conjecture of p. 4784 omits `(0, 1)`. -/
theorem Z_two_pow {n : ℕ} (hn : 3 ≤ n) : Z (2 ^ n) = {(1, 1), (-1, 1), (1, 0), (-1, 0), (0, -1),
    (0, 0), (0, 1), (2, 1), (-2, 1)} := by
  have h8 : 8 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
  have hev : Even (2 ^ n) := Nat.even_pow.2 ⟨even_two, by omega⟩
  have h2 : 2 < 2 ^ n := by omega
  have h0 : 2 ^ n ≠ 0 := by omega
  ext ⟨t, d⟩
  constructor
  · intro h
    by_cases hd : 4 * d ≤ t ^ 2
    · have := (P_eq_zero_iff_of_even hev h2 hd).1 h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this ⊢
      omega
    · have hd1 : d = 1 := by
        have := sq_nonneg t
        have := abs_le_one_of_P_two_pow hn h
        omega
      subst hd1
      have ht : t = 0 ∨ t = 1 ∨ t = -1 := by
        have h1 : -2 < t := by nlinarith
        have h2 : t < 2 := by nlinarith
        omega
      rcases ht with rfl | rfl | rfl <;> simp
  · have key : ∀ t d : ℤ, 4 * d ≤ t ^ 2 → (t, d) ∈ ({(1, 0), (-1, 0), (2, 1), (-2, 1), (0, 0),
        (0, -1)} : Set (ℤ × ℤ)) → P (2 ^ n) t d = 0 := fun t d hd hm =>
      (P_eq_zero_iff_of_even hev h2 hd).2 hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    change _ → P (2 ^ n) t d = 0
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (P_one_one_eq_zero_iff h0).2 ⟨by omega, by omega, by omega⟩
    · exact (P_neg_one_one_eq_zero_iff h0).2 ⟨by omega, by omega⟩
    · exact key _ _ (by norm_num) (by simp)
    · exact key _ _ (by norm_num) (by simp)
    · exact key _ _ (by norm_num) (by simp)
    · exact key _ _ (by norm_num) (by simp)
    · exact (P_zero_one_eq_zero_iff h0).2 ⟨by omega, by omega, by omega⟩
    · exact key _ _ (by norm_num) (by simp)
    · exact key _ _ (by norm_num) (by simp)

end TP
