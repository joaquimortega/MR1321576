/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Tau

/-!
# Squares in the Lucas sequence and `Z_5` (Proposition 4.2(c), second part)

Cohn's theorem that `t⁴ + 4 = 5b²` only for `t² ∈ {1, 4}`.  The Lucas numbers are
`τ_n(1, -1)`.  See `blueprint/M06_Lucas.md`.
-/

public section

namespace TP

private lemma lucas_add_two (n : ℕ) :
    tau (n + 2) (1 : ℤ) (-1) = tau (n + 1) (1 : ℤ) (-1) + tau n (1 : ℤ) (-1) := by
  simp [tau]

private lemma lucas_fib_succ (m : ℕ) :
    2 * tau (m + 1) (1 : ℤ) (-1) = tau m (1 : ℤ) (-1) + 5 * (Nat.fib m : ℤ) ∧
      2 * (Nat.fib (m + 1) : ℤ) = tau m (1 : ℤ) (-1) + (Nat.fib m : ℤ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [tau]
  | one => simp [tau, Nat.fib_add_two]
  | more n h0 h1 =>
    have hf : ∀ k, (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := fun k => by
      exact_mod_cast Nat.fib_add_two
    rw [lucas_add_two (n + 1), lucas_add_two n, hf (n + 1), hf n]
    rw [lucas_add_two n, hf n] at h1
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

private lemma pell_descent_step (X Y ε : ℤ) (hX : 0 < X) (hY : 2 ≤ Y) (hε : ε = 1 ∨ ε = -1)
    (h : X ^ 2 - 5 * Y ^ 2 = 4 * ε) :
    ∃ X' Y' : ℤ, 0 < X' ∧ 0 < Y' ∧ Y' < Y ∧ X = Y + 2 * Y' ∧ X' = 2 * Y - Y' ∧
      X' ^ 2 - 5 * Y' ^ 2 = 4 * (-ε) := by
  have hev : Even (X - Y) := by
    have : Even (X ^ 2 - Y ^ 2) := ⟨2 * ε + 2 * Y ^ 2, by linear_combination h⟩
    simpa [Int.even_sub, Int.even_pow] using this
  obtain ⟨Y', hY'⟩ := hev
  have h4 : 4 ≤ Y ^ 2 := by nlinarith
  have hε1 : -1 ≤ ε ∧ ε ≤ 1 := by omega
  have hXY : Y < X := by
    refine lt_of_pow_lt_pow_left₀ 2 hX.le ?_
    linarith [hε1.1]
  have hX3 : X < 3 * Y := by
    refine lt_of_pow_lt_pow_left₀ 2 (by omega) ?_
    nlinarith [hε1.2]
  have hXe : X = Y + 2 * Y' := by omega
  refine ⟨2 * Y - Y', Y', by omega, by omega, by omega, hXe, rfl, ?_⟩
  subst hXe
  linear_combination -h

private lemma lucas_of_pell_aux (N : ℕ) : ∀ X Y ε : ℤ, Y.toNat = N → 0 < X → 0 < Y →
    (ε = 1 ∨ ε = -1) → X ^ 2 - 5 * Y ^ 2 = 4 * ε →
    ∃ n : ℕ, X = tau n 1 (-1) ∧ Y = Nat.fib n ∧ ε = (-1) ^ n := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro X Y ε hN hX hY hε h
    rcases (show Y = 1 ∨ 2 ≤ Y by omega) with rfl | hY2
    · rcases hε with rfl | rfl
      · have : X = 3 := by
          have h9 : X ^ 2 = 3 ^ 2 := by linear_combination h
          exact (pow_left_inj₀ hX.le (by norm_num) two_ne_zero).1 h9
        exact ⟨2, by simp [this, tau], by simp, by norm_num⟩
      · have : X = 1 := by
          have h1 : X ^ 2 = 1 ^ 2 := by linear_combination h
          exact (pow_left_inj₀ hX.le (by norm_num) two_ne_zero).1 h1
        exact ⟨1, by simp [this, tau], by simp, by norm_num⟩
    · obtain ⟨X', Y', hX', hY', hlt, hXe, hXe', h'⟩ := pell_descent_step X Y ε hX hY2 hε h
      obtain ⟨m, hm1, hm2, hm3⟩ := ih Y'.toNat (by omega) X' Y' (-ε) rfl hX' hY'
        (by omega) h'
      have hfs := lucas_fib_succ m
      rw [← hm1, ← hm2] at hfs
      refine ⟨m + 1, by omega, by omega, ?_⟩
      rw [pow_succ, ← hm3]
      ring

/-- `X² - 5Y² = -4` with `X, Y > 0` implies `X = L_n` for an odd `n`. -/
theorem exists_lucas_of_pell {X Y : ℤ} (hX : 0 < X) (hY : 0 < Y) (h : X ^ 2 - 5 * Y ^ 2 = -4) :
    ∃ n : ℕ, Odd n ∧ X = tau n 1 (-1) := by
  obtain ⟨n, h1, -, h3⟩ := lucas_of_pell_aux Y.toNat X Y (-1) rfl hX hY (Or.inr rfl)
    (by simpa using h)
  refine ⟨n, ?_, h1⟩
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow] at h3
    omega
  · exact ho

/-- `L_{m+2k} ≡ -L_m (mod L_k)` for `k` even. -/
theorem lucas_add_two_mul {k : ℕ} (hk : Even k) (m : ℕ) :
    tau k (1 : ℤ) (-1) ∣ tau (m + 2 * k) 1 (-1) + tau m 1 (-1) := by
  refine ⟨tau (m + k) 1 (-1), ?_⟩
  have h5 : √5 ^ 2 = (1 : ℝ) ^ 2 - 4 * -1 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨a, b, hs, hp⟩ := exists_add_mul_eq h5
  have hc : ∀ n, ((tau n (1 : ℤ) (-1) : ℤ) : ℝ) = a ^ n + b ^ n := fun n => by
    have := map_tau (Int.castRingHom ℝ) n 1 (-1)
    simp only [eq_intCast, Int.cast_one, Int.cast_neg] at this
    rw [this, hp, hs, tau_add_mul]
  have hk1 : a ^ k * b ^ k = 1 := by rw [← mul_pow, ← hp, hk.neg_one_pow]
  have key : ((tau (m + 2 * k) (1 : ℤ) (-1) + tau m 1 (-1) : ℤ) : ℝ)
      = ((tau k (1 : ℤ) (-1) * tau (m + k) 1 (-1) : ℤ) : ℝ) := by
    rw [Int.cast_add, Int.cast_mul, hc, hc, hc, hc]
    simp only [two_mul, pow_add]
    linear_combination (-(a ^ m) - b ^ m) * hk1
  exact_mod_cast key

private lemma lucas_pos : ∀ n : ℕ, 0 < tau n (1 : ℤ) (-1) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [tau]
  | one => simp [tau]
  | more n h0 h1 =>
    rw [lucas_add_two]
    exact add_pos h1 h0

private lemma lucas_mod_four_period (r q : ℕ) :
    tau (r + 6 * q) (1 : ℤ) (-1) % 4 = tau r (1 : ℤ) (-1) % 4 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h6 : ∀ n, tau (n + 6) (1 : ℤ) (-1)
        = 8 * tau (n + 1) (1 : ℤ) (-1) + 5 * tau n (1 : ℤ) (-1) := fun n => by
      simp only [lucas_add_two]
      ring
    rw [show r + 6 * (q + 1) = r + 6 * q + 6 by ring, h6]
    omega

/-- `L_k ≡ 3 (mod 4)` and `L_k > 0` for `k` even, `3 ∤ k`. -/
theorem lucas_mod_four {k : ℕ} (hk : Even k) (h3 : ¬ 3 ∣ k) :
    tau k (1 : ℤ) (-1) % 4 = 3 ∧ 0 < tau k (1 : ℤ) (-1) := by
  refine ⟨?_, lucas_pos k⟩
  have hk2 := Nat.even_iff.1 hk
  have h : k % 6 = 2 ∨ k % 6 = 4 := by omega
  conv_lhs => rw [← Nat.mod_add_div k 6]
  rw [lucas_mod_four_period]
  rcases h with h | h <;> simp [h, tau]

private lemma lucas_dvd_iterate {k : ℕ} (hk : Even k) (r j : ℕ) :
    tau k (1 : ℤ) (-1) ∣ tau (r + 2 * j * k) 1 (-1) - (-1) ^ j * tau r 1 (-1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := lucas_add_two_mul hk (r + 2 * j * k)
    rw [show r + 2 * j * k + 2 * k = r + 2 * (j + 1) * k by ring] at h
    have := dvd_sub h ih
    convert this using 1
    ring

/-- `-1` is not a square modulo `N ≡ 3 (mod 4)`, so `N` divides no `t² + 1` or `t² + 4`. -/
private lemma not_dvd_sq_add {N : ℕ} (hN : N % 4 = 3) (t c : ℤ) (hc : c = 1 ∨ c = 4) :
    ¬ (N : ℤ) ∣ t ^ 2 + c := by
  intro hd
  have h0 : (t : ZMod N) ^ 2 + (c : ZMod N) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 hd
    simpa using this
  have hn : Odd N := Nat.odd_iff.2 (by omega)
  have h1 : jacobiSym (-1) N = -1 := by
    rw [jacobiSym.at_neg_one hn, ZMod.χ₄_nat_three_mod_four hN]
  refine ZMod.nonsquare_of_jacobiSym_eq_neg_one h1 ?_
  rw [Int.cast_neg, Int.cast_one]
  rcases hc with rfl | rfl
  · rw [Int.cast_one] at h0
    exact ⟨t, by linear_combination -h0⟩
  · have h2 : (2 : ZMod N) * (((N + 1) / 2 : ℕ) : ZMod N) = 1 := by
      have : 2 * ((N + 1) / 2) = N + 1 := by omega
      have := congrArg (fun n : ℕ => (n : ZMod N)) this
      simpa using this
    set u : ZMod N := (((N + 1) / 2 : ℕ) : ZMod N)
    rw [Int.cast_ofNat] at h0
    exact ⟨t * u, by linear_combination (-u ^ 2) * h0 + (2 * u + 1) * h2⟩

/-- Cohn: `L_n` with `n` odd is a square only for `n = 1, 3`. -/
theorem lucas_eq_sq {n : ℕ} (hn : Odd n) {t : ℤ} (h : tau n (1 : ℤ) (-1) = t ^ 2) :
    n = 1 ∨ n = 3 := by
  by_contra hc
  rw [not_or] at hc
  have hn2 := Nat.odd_iff.1 hn
  obtain ⟨r, s, hr, hs, hns⟩ : ∃ r s : ℕ, (r = 1 ∨ r = 3) ∧ s ≠ 0 ∧ n = r + 4 * s :=
    ⟨n % 4, n / 4, by omega, by omega, by omega⟩
  obtain ⟨e, k, h3, hek⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show 2 * s ≠ 0 by omega) 3 (by norm_num)
  have h3o : Odd (3 ^ e) := Odd.pow (by decide)
  have hk : Even k := by
    have : Even (3 ^ e * k) := hek ▸ even_two_mul s
    exact (Nat.even_mul.1 this).resolve_left (Nat.not_even_iff_odd.2 h3o)
  have hdvd := lucas_dvd_iterate hk r (3 ^ e)
  rw [show r + 2 * 3 ^ e * k = n by rw [mul_assoc, ← hek]; omega, h3o.neg_one_pow, h] at hdvd
  obtain ⟨hmod, hpos⟩ := lucas_mod_four hk h3
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hpos.le
  rw [hN] at hdvd hmod
  have hLr : tau r (1 : ℤ) (-1) = 1 ∨ tau r (1 : ℤ) (-1) = 4 := by
    rcases hr with rfl | rfl <;> simp [tau]
  refine not_dvd_sq_add (N := N) (by omega) t _ hLr ?_
  simpa using hdvd

/-- Cohn: `t⁴ + 4 = 5b²` implies `t² = 1` or `t² = 4`. -/
theorem sq_of_fourth_add_four {t b : ℤ} (h : t ^ 4 + 4 = 5 * b ^ 2) : t ^ 2 = 1 ∨ t ^ 2 = 4 := by
  have ht : t ≠ 0 := by
    rintro rfl
    have : 5 * b ^ 2 = 4 := by linear_combination -h
    omega
  have hb : b ≠ 0 := by
    rintro rfl
    have : 0 ≤ t ^ 4 := by positivity
    omega
  obtain ⟨n, hn, htn⟩ := exists_lucas_of_pell (X := t ^ 2) (Y := |b|) (by positivity)
    (abs_pos.2 hb) (by rw [sq_abs]; linear_combination h)
  rcases lucas_eq_sq hn htn.symm with rfl | rfl
  · left; simpa [tau] using htn
  · right; simpa [tau] using htn

/-- `P_5(t, d) = -t (t⁴ - 5dt² + 5d² - 1)`. -/
theorem P_five (t d : ℤ) : P 5 t d = -(t * (t ^ 4 - 5 * d * t ^ 2 + 5 * d ^ 2 - 1)) := by
  rw [P_prime Nat.prime_five]
  simp only [tau]
  ring

/-- Proposition 4.2(c), second part. -/
theorem Z_five :
    Z 5 \ T = {(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1), (2, 3), (-2, 3)} := by
  ext ⟨t, d⟩
  simp only [Z, T, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq, P_five, neg_eq_zero, mul_eq_zero]
  constructor
  · rintro ⟨h | h, ht⟩
    · exact absurd h ht
    have he : t ^ 4 + 4 = 5 * (2 * d - t ^ 2) ^ 2 := by linear_combination (-4 : ℤ) * h
    rcases sq_of_fourth_add_four he with ht2 | ht2 <;>
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2] at he
    · have he2 : (2 * d - 1) ^ 2 = 1 := by omega
      have hd : d = 1 ∨ d = 0 := by
        rcases sq_eq_one_iff.1 he2 with h1 | h1 <;> omega
      rcases sq_eq_one_iff.1 ht2 with rfl | rfl <;> rcases hd with rfl | rfl <;> simp
    · have he2 : (2 * d - 4) ^ 2 = 2 ^ 2 := by omega
      have hd : d = 3 ∨ d = 1 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 he2 with h1 | h1 <;> omega
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg] at ht2
      rcases ht2 with rfl | rfl <;> rcases hd with rfl | rfl <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

end TP
