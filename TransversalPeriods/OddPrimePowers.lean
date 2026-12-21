/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.Lucas
import TransversalPeriods.PowersOfTwo
import TransversalPeriods.Thue

/-!
# Powers of odd primes (Propositions 4.2, 4.7(b), Lemma 4.5, Theorem D(c), (d), (e))

See `blueprint/M07_OddPrimePowers.md`.
-/

namespace TP

open Polynomial

/-- The polynomials `G_k` with `τ_{2k+1}(t, 1) = t G_k(t²)`: `G_0 = 1`, `G_1 = X - 3`,
`G_{k+2} = (X - 2) G_{k+1} - G_k`. For `p = 2k + 1` prime this is the polynomial `h` of the proof of
Proposition 4.2(c), divided by `2^{p-1}`. -/
noncomputable def G : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X - 3
  | k + 2 => (X - 2) * G (k + 1) - G k

/-- `G_k` is monic of degree `k`. -/
theorem monic_G (k : ℕ) : (G k).Monic ∧ (G k).natDegree = k := by sorry

/-- `τ_{2k+1}(t, d) = t · H_k(t², d)`, `H_k` the homogenization of `G_k`. -/
theorem tau_two_mul_add_one (k : ℕ) (t d : ℤ) :
    tau (2 * k + 1) t d = t * homEval (G k) (t ^ 2) d := by sorry

/-- `τ_{2k+1}(t, 1) = t G_k(t²)` over any commutative ring. -/
theorem tau_odd_one {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    tau (2 * k + 1) t 1 = t * aeval (t ^ 2) (G k) := by sorry

/-- For `p = 2k + 1` prime, `G_k` is irreducible (Eisenstein at `p`). -/
theorem irreducible_G {k : ℕ} (hp : (2 * k + 1).Prime) : Irreducible (G k) := by sorry

/-- An irreducible form of degree `≥ 2` has no nontrivial integer zero. -/
theorem eq_zero_of_homEval_eq_zero {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h)
    (h2 : 2 ≤ h.natDegree) {x y : ℤ} (h0 : homEval h x y = 0) : x = 0 ∧ y = 0 := by sorry

/-- Lemma 4.5(b), key step: for a prime `p > 3`, `τ_{p^j}(t, d) = 0` only for `t = 0`. -/
theorem eq_zero_of_tau_prime_pow {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (j : ℕ) {t d : ℤ}
    (h : tau (p ^ j) t d = 0) : t = 0 := by sorry

/-- Lemma 4.5(a), key step: `τ_{3^j}(t, d) = 0` only for `t = 0` or `t² = 3d`. -/
theorem eq_zero_or_of_tau_three_pow (j : ℕ) {t d : ℤ} (h : tau (3 ^ j) t d = 0) :
    t = 0 ∨ t ^ 2 = 3 * d := by sorry

/-- `t² = 3d` describes `V`. -/
theorem mem_V_iff {t d : ℤ} : (t, d) ∈ V ↔ t ^ 2 = 3 * d := by sorry

/-- Lemma 4.5(a): for `n ≥ 2` the integer points sent to `T` by `g_{3^n}` are those of `V ∪ T`. -/
theorem preimage_T_three {n : ℕ} (hn : 2 ≤ n) :
    {x : ℤ × ℤ | tau (3 ^ (n - 1)) x.1 x.2 = 0} = V ∪ T := by sorry

/-- Lemma 4.5(b): for a prime `p > 3` and `n ≥ 1` they are those of `T`. -/
theorem preimage_T {p n : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    {x : ℤ × ℤ | tau (p ^ (n - 1)) x.1 x.2 = 0} = T := by sorry

/-- Proposition 4.2(b): `Z_3 = T ∪ {(t, (t²-1)/3)}` (`t² ≡ 1 (mod 3)` means `t ≡ 1, 2`). -/
theorem Z_three : Z 3 = T ∪ {x | 3 * x.2 = x.1 ^ 2 - 1} := by sorry

/-- Proposition 4.2(c), first part: `Z_p ∖ T` is finite for every prime `p ≥ 5`. -/
theorem finite_Z_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : (Z p \ T).Finite := by sorry

/-- The case of Lemma 4.6 used for `Z_{3^n}`: `t² - 1 = 3D³` has finitely many solutions. -/
theorem finite_sq_sub_one_eq_three_cube : {x : ℤ × ℤ | x.1 ^ 2 - 1 = 3 * x.2 ^ 3}.Finite := by
  sorry

/-- Theorem D(c), second part: `Z_{3^n} ∖ (T ∪ V)` is finite for `n ≥ 2`. -/
theorem finite_Z_three_pow {n : ℕ} (hn : 2 ≤ n) : (Z (3 ^ n) \ (T ∪ V)).Finite := by sorry

/-- `(±1, 2) ∈ Z_9 ∖ (T ∪ V)`: the conjecture of p. 4784 fails for `m = 9`. -/
theorem mem_Z_nine : ((1, 2) : ℤ × ℤ) ∈ Z 9 ∧ ((-1, 2) : ℤ × ℤ) ∈ Z 9 := by sorry

/-- Theorem D(d), first part: `Z_{p^n} ∖ T` is finite for every prime `p ≥ 5` and `n ≥ 1`. -/
theorem finite_Z_prime_pow {p n : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hn : n ≠ 0) :
    (Z (p ^ n) \ T).Finite := by sorry

/-- The six points that belong to `Z_{p^n}` for every prime `p ≥ 5`. -/
theorem six_subset_Z {p n : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hn : n ≠ 0) :
    ({(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} : Set (ℤ × ℤ)) ⊆ Z (p ^ n) \ T := by
  sorry

/-- Points of `Z_m ∖ T`, `m > 1` odd, with `|d| ≤ 1`. -/
theorem mem_six_of_abs_le_one {m : ℕ} (hm : Odd m) (h1 : m ≠ 1) {t d : ℤ} (hd : |d| ≤ 1)
    (h : (t, d) ∈ Z m \ T) :
    (t, d) ∈ ({(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} : Set (ℤ × ℤ)) := by sorry

/-- Theorem D(d), last part: `Z_{5^n} ∖ T` for `n ≥ 2`. -/
theorem Z_five_pow {n : ℕ} (hn : 2 ≤ n) :
    Z (5 ^ n) \ T = {(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} := by sorry

/-- Theorem D(e). -/
theorem exists_Z_prime_pow {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Z (p ^ n) \ T = {(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} := by sorry

end TP
