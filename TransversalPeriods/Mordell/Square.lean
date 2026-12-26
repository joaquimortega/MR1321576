/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Int.Basic
import TauCeti.Data.Nat.Factorization.PowMul
import TauCeti.NumberTheory.DiophantineApproximation.Roth.BinaryForm

/-!
# The equation `y² - c² = k D ^ s`

See `blueprint/M18_Mordell.md`, case A.  The proof follows
`TauCeti/NumberTheory/SuperellipticEquation/WorkedExamples.lean`.
-/

public section

namespace TP

/-- If the values of `y` are bounded to a finite set, then the equation `y² - a = k D ^ s` has
finitely many integer solutions, as `y` determines `D` up to finitely many choices. -/
theorem finite_sq_sub_eq_of_fst_mem {a k : ℤ} (hk : k ≠ 0) {s : ℕ} (hs : s ≠ 0) {Y : Set ℤ}
    (hY : Y.Finite) : {p : ℤ × ℤ | p.1 ∈ Y ∧ p.1 ^ 2 - a = k * p.2 ^ s}.Finite := by
  refine (hY.biUnion fun y _ ↦
    (Set.finite_Icc (-|y ^ 2 - a|) |y ^ 2 - a|).image (Prod.mk y)).subset ?_
  rintro ⟨y, D⟩ ⟨hy, h⟩
  simp only [Set.mem_iUnion, Set.mem_image]
  refine ⟨y, hy, D, abs_le.mp ?_, rfl⟩
  dsimp only at h
  rcases eq_or_ne D 0 with rfl | hD
  · simp
  calc |D| ≤ |D| ^ s := le_self_pow₀ (Int.one_le_abs hD) hs
    _ ≤ |k| * |D| ^ s := le_mul_of_one_le_left (by positivity) (Int.one_le_abs hk)
    _ = |y ^ 2 - a| := by rw [h, abs_mul, abs_pow]

/-- If `y² - e² = k D ^ s`, then `k ^ (s - 1) (y + e)` is an `s`-th power, up to a divisor of a
fixed integer built from the primes of `S`, where `S` contains the primes dividing `2 e k`. -/
private theorem exists_factor {e k y D : ℤ} {s : ℕ} (hs : s ≠ 0) {S : Finset ℕ}
    (hS : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 * e * k → p ∈ S) (h : y ^ 2 - e ^ 2 = k * D ^ s) :
    ∃ a u : ℤ, a ∣ (∏ p ∈ S, (p : ℤ)) ^ (s - 1) ∧ k ^ (s - 1) * (y + e) = a * u ^ s := by
  refine Int.exists_dvd_and_eq_mul_pow_of_mul_eq_pow (Q := y - e) (y := k * D) hs ?_ ?_
  · have hk : k ^ (s - 1) * k = k ^ s := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [mul_pow, ← hk]
    linear_combination k ^ (s - 1) * h
  · intro p hp hP hQ
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    refine hS p hp ?_
    rcases hpZ.dvd_or_dvd hP with hpk | hpy
    · exact (hpZ.dvd_of_dvd_pow hpk).mul_left _
    · have : (p : ℤ) ∣ 2 * e := by
        have := dvd_sub hpy hQ
        rwa [show y + e - (y - e) = 2 * e by ring] at this
      exact this.mul_right _

/-- For integers `c, k ≠ 0` and `s ≥ 3`, the equation `y² - c² = k D ^ s` has finitely many integer
solutions. -/
theorem finite_sq_sub_sq_eq {c k : ℤ} (hc : c ≠ 0) (hk : k ≠ 0) {s : ℕ} (hs : 3 ≤ s) :
    {p : ℤ × ℤ | p.1 ^ 2 - c ^ 2 = k * p.2 ^ s}.Finite := by
  have hs0 : s ≠ 0 := by omega
  set S := (2 * c * k).natAbs.primeFactors
  set W : ℤ := (∏ p ∈ S, (p : ℤ)) ^ (s - 1)
  have hW : W ≠ 0 := pow_ne_zero _ <| Finset.prod_ne_zero_iff.mpr fun p hp ↦
    Int.natCast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hS : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 * c * k → p ∈ S := fun p hp h ↦
    Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp h,
      Int.natAbs_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hc) hk)⟩
  have hDiv : {a : ℤ | a ∣ W}.Finite :=
    (Set.finite_Icc (-|W|) |W|).subset fun a ha ↦
      abs_le.mp (Int.le_of_dvd (abs_pos.mpr hW) ((abs_dvd_abs a W).mpr ha))
  have hk' : k ^ (s - 1) ≠ 0 := pow_ne_zero _ hk
  have hm : 2 * c * k ^ (s - 1) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc) hk'
  have hinj : Function.Injective fun y : ℤ ↦ k ^ (s - 1) * (y + c) := fun _ _ h ↦
    add_right_cancel (mul_left_cancel₀ hk' h)
  -- The values `k ^ (s - 1) (y + c)` are the values `a u ^ s` at the solutions of the Thue
  -- equations `a u ^ s - b v ^ s = 2 c k ^ (s - 1)` with `a, b ∣ W`.
  have hX : (⋃ a ∈ {a : ℤ | a ∣ W}, ⋃ b ∈ {b : ℤ | b ∣ W},
      (fun q : ℤ × ℤ ↦ a * q.1 ^ s) ''
        {q : ℤ × ℤ | a * q.1 ^ s + -b * q.2 ^ s = 2 * c * k ^ (s - 1)}).Finite :=
    hDiv.biUnion fun a ha ↦ hDiv.biUnion fun b hb ↦
      (TauCeti.finite_setOf_mul_pow_add_mul_pow_eq hs (ne_zero_of_dvd_ne_zero hW ha)
        (neg_ne_zero.mpr (ne_zero_of_dvd_ne_zero hW hb)) hm).image _
  refine (finite_sq_sub_eq_of_fst_mem (a := c ^ 2) hk hs0 (hX.preimage hinj.injOn)).subset ?_
  rintro ⟨y, D⟩ h
  refine ⟨?_, h⟩
  obtain ⟨a, u, ha, hu⟩ := exists_factor hs0 hS h
  obtain ⟨b, v, hb, hv⟩ := exists_factor (e := -c) (k := k) (y := y) (D := D) hs0
    (fun p hp h ↦ hS p hp (by rwa [mul_neg, neg_mul, dvd_neg] at h)) (by rwa [neg_sq])
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨a, ha, b, hb, (u, v), by linear_combination -hu + hv, hu.symm⟩

end TP
