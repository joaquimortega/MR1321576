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

## Implementation notes

* `tau_odd_one` (over any commutative ring) comes before `tau_two_mul_add_one`, which is deduced
  from it over `ℂ`: with `s² = d ≠ 0`, `τ_r(t, d) = s^r τ_r(t / s, 1)`. The case `d = 0` is
  separate.
  This replaces the two-variable recurrence for the homogenizations of the blueprint.
* In `finite_sq_sub_one_eq_three_cube` the two subcases of `t` odd with `u = 2a³` or `u + 1 = 2a³`
  are stated with `(2a, b)`, a solution of `x³ - 12 y³ = ∓4`, and `t = 6b³ ∓ 1`.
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
theorem monic_G (k : ℕ) : (G k).Monic ∧ (G k).natDegree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [G]
  | one =>
    have h : (X - 3 : ℤ[X]) = X - C 3 := by rw [map_ofNat]
    rw [G, h]
    exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
  | more k ih0 ih1 =>
    have h2 : (X - 2 : ℤ[X]) = X - C 2 := by rw [map_ofNat]
    have hm : ((X - 2) * G (k + 1)).Monic := by
      rw [h2]; exact (monic_X_sub_C _).mul ih1.1
    have hd : ((X - 2) * G (k + 1)).natDegree = k + 2 := by
      rw [h2, (monic_X_sub_C (2 : ℤ)).natDegree_mul ih1.1, natDegree_X_sub_C, ih1.2]
      omega
    have hlt : (G k).natDegree < ((X - 2) * G (k + 1)).natDegree := by omega
    rw [G]
    exact ⟨hm.sub_of_left (degree_lt_degree hlt),
      (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd⟩

/-- `τ_{2k+1}(t, 1) = t G_k(t²)` over any commutative ring. -/
theorem tau_odd_one {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    tau (2 * k + 1) t 1 = t * aeval (t ^ 2) (G k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [tau, G]
  | one => simp [tau, G, map_ofNat]; ring
  | more k h1 h2 =>
    have e : tau (2 * (k + 2) + 1) t (1 : R) =
        (t ^ 2 - 2) * tau (2 * (k + 1) + 1) t 1 - tau (2 * k + 1) t 1 := by
      change tau (2 * k + 3 + 2) t (1 : R) = (t ^ 2 - 2) * tau (2 * k + 1 + 2) t 1 - _
      simp only [tau]; ring
    rw [e, h1, h2]; simp [G, map_ofNat]; ring

/-- `τ_r` is homogeneous of weight `r` when `d` has weight `2`. -/
private theorem tau_homogeneous {R : Type*} [CommRing R] (s t d : R) (r : ℕ) :
    tau r (s * t) (s ^ 2 * d) = s ^ r * tau r t d := by
  induction r using Nat.twoStepInduction with
  | zero => simp [tau]
  | one => simp [tau]
  | more r h1 h2 => simp only [tau, h1, h2]; ring

/-- `τ_r(t, 0) = t^r` for `r ≠ 0`. -/
private theorem tau_zero_right (t : ℤ) {r : ℕ} (hr : r ≠ 0) : tau r t 0 = t ^ r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  clear hr
  induction n with
  | zero => simp [tau]
  | succ n ih =>
    change tau (n + 2) t 0 = t ^ (n + 2)
    rw [tau, ih, zero_mul, sub_zero, ← pow_succ']

/-- `homEval h x 0 = x^{deg h}` for monic `h`. -/
private theorem homEval_zero_right {h : ℤ[X]} (hm : h.Monic) (x : ℤ) :
    homEval h x 0 = x ^ h.natDegree := by
  rw [homEval, Finset.sum_eq_single_of_mem h.natDegree (by simp)]
  · simp [hm.coeff_natDegree]
  · intro i hi hne
    have : h.natDegree - i ≠ 0 := by
      have := Finset.mem_range.1 hi
      omega
    simp [zero_pow this]

/-- `H(x, y) = y^n h(x / y)` for `y ≠ 0`. -/
private theorem cast_homEval {K : Type*} [Field K] [CharZero K] (h : ℤ[X]) (x : ℤ) {y : ℤ}
    (hy : y ≠ 0) :
    ((homEval h x y : ℤ) : K) = (y : K) ^ h.natDegree * aeval ((x : K) / y) h := by
  have hy' : (y : K) ≠ 0 := by exact_mod_cast hy
  rw [homEval, aeval_eq_sum_range, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ h.natDegree := by
    have := Finset.mem_range.1 hi
    omega
  rw [zsmul_eq_mul, div_pow, pow_sub₀ _ hy' hi' |> fun e =>
    show ((h.coeff i * x ^ i * y ^ (h.natDegree - i) : ℤ) : K) =
      h.coeff i * x ^ i * ((y : K) ^ h.natDegree * ((y : K) ^ i)⁻¹) by
        push_cast; rw [e]]
  ring

/-- `τ_{2k+1}(t, d) = t · H_k(t², d)`, `H_k` the homogenization of `G_k`. -/
theorem tau_two_mul_add_one (k : ℕ) (t d : ℤ) :
    tau (2 * k + 1) t d = t * homEval (G k) (t ^ 2) d := by
  have hm := monic_G k
  rcases eq_or_ne d 0 with rfl | hd
  · rw [homEval_zero_right hm.1, hm.2, tau_zero_right _ (by omega)]
    ring
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (d : ℂ) two_pos
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hd' (by simpa using hs.symm)
  apply Int.cast_injective (α := ℂ)
  have h1 : ((tau (2 * k + 1) t d : ℤ) : ℂ) = tau (2 * k + 1) (t : ℂ) (d : ℂ) := by
    simpa using map_tau (Int.castRingHom ℂ) (2 * k + 1) t d
  have h2 : tau (2 * k + 1) (t : ℂ) (d : ℂ) =
      s ^ (2 * k + 1) * tau (2 * k + 1) ((t : ℂ) / s) 1 := by
    rw [← tau_homogeneous, mul_one, mul_div_cancel₀ _ hs0, hs]
  rw [h1, h2, tau_odd_one, Int.cast_mul, cast_homEval (K := ℂ) _ _ hd, hm.2]
  have h3 : ((t : ℂ) / s) ^ 2 = ((t ^ 2 : ℤ) : ℂ) / (d : ℂ) := by
    rw [div_pow, hs, Int.cast_pow]
  rw [h3, pow_succ, pow_mul, hs]
  field_simp

/-- `G_k(0) = (-1)^k (2k + 1)`. -/
private theorem eval_zero_G (k : ℕ) : (G k).eval 0 = (-1) ^ k * ((2 * k + 1 : ℕ) : ℤ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [G]
  | one => simp [G]
  | more k h1 h2 =>
    rw [G, eval_sub, eval_mul, h1, h2]
    simp only [eval_sub, eval_X, eval_ofNat]
    push_cast
    ring

/-- Modulo the prime `p = 2k + 1`, `G_k` is `X^k`. -/
private theorem map_G_eq_X_pow {k : ℕ} [Fact (2 * k + 1).Prime] :
    (G k).map (algebraMap ℤ (AlgebraicClosure (ZMod (2 * k + 1)))) = X ^ k := by
  set F := AlgebraicClosure (ZMod (2 * k + 1))
  have : CharP F (2 * k + 1) :=
    charP_of_injective_algebraMap (algebraMap (ZMod (2 * k + 1)) F).injective _
  refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : F)).infinite_compl.mono ?_)
  intro z hz
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  have ht : t ≠ 0 := by
    rintro rfl
    exact hz (by simp)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (C 1 * X ^ 2 + C (-t) * X + C (1 : F))
    (by rw [degree_quadratic one_ne_zero]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at ha
  have hab : a * (t - a) = 1 := by linear_combination -ha
  have h1 : tau (2 * k + 1) t 1 = t ^ (2 * k + 1) := by
    have := tau_add_mul (2 * k + 1) a (t - a)
    rwa [← add_pow_char, add_sub_cancel, hab] at this
  rw [tau_odd_one, pow_succ' t (2 * k), pow_mul] at h1
  rw [Set.mem_ofPred_eq, eval_map_algebraMap, eval_pow, eval_X]
  exact mul_left_cancel₀ ht h1

/-- The non-leading coefficients of `G_k` are divisible by `p = 2k + 1`. -/
private theorem dvd_coeff_G {k i : ℕ} (hp : (2 * k + 1).Prime) (hi : i < k) :
    ((2 * k + 1 : ℕ) : ℤ) ∣ (G k).coeff i := by
  have : Fact (2 * k + 1).Prime := ⟨hp⟩
  have : CharP (AlgebraicClosure (ZMod (2 * k + 1))) (2 * k + 1) :=
    charP_of_injective_algebraMap (algebraMap (ZMod (2 * k + 1)) _).injective _
  have h := congrArg (fun q => q.coeff i) (map_G_eq_X_pow (k := k))
  simp only [coeff_map, coeff_X_pow, ite_eq_right hi.ne, eq_intCast] at h
  exact (CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod (2 * k + 1))) _ _).1 h

/-- For `p = 2k + 1` prime, `G_k` is irreducible (Eisenstein at `p`). -/
theorem irreducible_G {k : ℕ} (hp : (2 * k + 1).Prime) : Irreducible (G k) := by
  have hm := monic_G k
  have hk : k ≠ 0 := by
    rintro rfl
    exact Nat.not_prime_one hp
  have hp' : Prime ((2 * k + 1 : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hI : (Ideal.span {((2 * k + 1 : ℕ) : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hp'.ne_zero).2 hp'
  refine IsEisensteinAt.irreducible (𝓟 := Ideal.span {((2 * k + 1 : ℕ) : ℤ)})
    ⟨?_, ?_, ?_⟩ hI hm.1.isPrimitive (by omega)
  · rw [hm.1.leadingCoeff]
    exact (Ideal.ne_top_iff_one _).1 hI.ne_top
  · intro i hi
    rw [Ideal.mem_span_singleton]
    exact dvd_coeff_G hp (by omega)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_zero_eq_eval_zero,
      eval_zero_G]
    intro h
    rw [IsUnit.dvd_mul_left (isUnit_one.neg.pow k), sq] at h
    have h' : (2 * k + 1) * (2 * k + 1) ∣ 2 * k + 1 := by exact_mod_cast h
    have := Nat.le_of_dvd (by omega) h'
    have : 2 * (2 * k + 1) ≤ (2 * k + 1) * (2 * k + 1) := Nat.mul_le_mul_right _ (by omega)
    omega

/-- An irreducible form of degree `≥ 2` has no nontrivial integer zero. -/
theorem eq_zero_of_homEval_eq_zero {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h)
    (h2 : 2 ≤ h.natDegree) {x y : ℤ} (h0 : homEval h x y = 0) : x = 0 ∧ y = 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [homEval_zero_right hm] at h0
    exact ⟨eq_zero_of_pow_eq_zero h0, rfl⟩
  exfalso
  have h1 := cast_homEval (K := ℚ) h x hy
  rw [h0, Int.cast_zero, eq_comm, mul_eq_zero] at h1
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have h2 : aeval ((x : ℚ) / y) h = 0 := h1.resolve_left (pow_ne_zero _ hy')
  have hirr' := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hirr
  have h3 := degree_eq_one_of_irreducible_of_root hirr' (x := (x : ℚ) / y)
    (by rwa [IsRoot, eval_map_algebraMap])
  have h4 : (h.map (algebraMap ℤ ℚ)).natDegree = 1 := natDegree_eq_of_degree_eq_some h3
  rw [hm.natDegree_map] at h4
  omega

/-- Lemma 4.5(b), key step: for a prime `p > 3`, `τ_{p^j}(t, d) = 0` only for `t = 0`. -/
theorem eq_zero_of_tau_prime_pow {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (j : ℕ) {t d : ℤ}
    (h : tau (p ^ j) t d = 0) : t = 0 := by
  induction j generalizing t d with
  | zero => simpa [tau] using h
  | succ j ih =>
    obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega)
    rw [pow_succ, tau_mul, tau_two_mul_add_one, mul_eq_zero] at h
    rcases h with h | h
    · exact ih h
    have h2 : 2 ≤ (G k).natDegree := by
      rw [(monic_G k).2]
      omega
    have := (eq_zero_of_homEval_eq_zero (monic_G k).1 (irreducible_G hp) h2 h).1
    exact ih (eq_zero_of_pow_eq_zero this)

/-- `τ_3(t, d) = t³ - 3td`. -/
private theorem tau_three (t d : ℤ) : tau 3 t d = t ^ 3 - 3 * t * d := by
  change tau (1 + 2) t d = _
  simp only [tau]
  ring

/-- The cubic `X³ - 6X² + 9X - 3`, Eisenstein at `3`. -/
private noncomputable def cubicThree : ℤ[X] := X ^ 3 - C 6 * X ^ 2 + C 9 * X - C 3

private theorem natDegree_cubicThree : cubicThree.natDegree = 3 := by
  unfold cubicThree
  compute_degree!

private theorem monic_cubicThree : cubicThree.Monic := by
  unfold cubicThree
  monicity!

private theorem homEval_cubicThree (x y : ℤ) :
    homEval cubicThree x y = x ^ 3 - 6 * x ^ 2 * y + 9 * x * y ^ 2 - 3 * y ^ 3 := by
  rw [homEval, natDegree_cubicThree]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cubicThree, coeff_sub, coeff_add,
    coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  ring

private theorem irreducible_cubicThree : Irreducible cubicThree := by
  have h3 : Prime (3 : ℤ) := Int.prime_three
  have hI : (Ideal.span {(3 : ℤ)}).IsPrime := (Ideal.span_singleton_prime h3.ne_zero).2 h3
  refine IsEisensteinAt.irreducible (𝓟 := Ideal.span {(3 : ℤ)}) ⟨?_, ?_, ?_⟩ hI
    monic_cubicThree.isPrimitive (by rw [natDegree_cubicThree]; omega)
  · rw [monic_cubicThree.leadingCoeff]
    exact (Ideal.ne_top_iff_one _).1 hI.ne_top
  · intro i hi
    rw [natDegree_cubicThree] at hi
    rw [Ideal.mem_span_singleton]
    interval_cases i <;>
      simp only [cubicThree, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
        coeff_C] <;> norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [cubicThree, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num

/-- Lemma 4.5(a), key step: `τ_{3^j}(t, d) = 0` only for `t = 0` or `t² = 3d`. -/
theorem eq_zero_or_of_tau_three_pow (j : ℕ) {t d : ℤ} (h : tau (3 ^ j) t d = 0) :
    t = 0 ∨ t ^ 2 = 3 * d := by
  induction j using Nat.strong_induction_on generalizing t d with
  | _ j ih =>
    match j, ih, h with
    | 0, _, h => exact Or.inl (by simpa [tau] using h)
    | 1, _, h =>
      rw [pow_one, tau_three] at h
      have : t * (t ^ 2 - 3 * d) = 0 := by linear_combination h
      exact (mul_eq_zero.1 this).imp_right sub_eq_zero.1
    | j + 2, ih, h =>
      rw [pow_succ, tau_mul, tau_three] at h
      set x := tau (3 ^ (j + 1)) t d with hx
      have h' : x * (x ^ 2 - 3 * d ^ 3 ^ (j + 1)) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h' with h0 | h0
      · exact ih (j + 1) (by omega) h0
      rw [pow_succ 3 j, tau_mul, tau_three] at hx
      rw [pow_succ 3 j, pow_mul] at h0
      set x' := tau (3 ^ j) t d
      set y' := d ^ 3 ^ j
      have h1 : homEval cubicThree (x' ^ 2) y' = 0 := by
        rw [homEval_cubicThree]
        rw [hx] at h0
        linear_combination h0
      have h2 := (eq_zero_of_homEval_eq_zero monic_cubicThree irreducible_cubicThree
        (by rw [natDegree_cubicThree]; omega) h1).1
      exact ih j (by omega) (eq_zero_of_pow_eq_zero h2)

/-- `t² = 3d` describes `V`. -/
theorem mem_V_iff {t d : ℤ} : (t, d) ∈ V ↔ t ^ 2 = 3 * d := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
    ring
  · intro h
    obtain ⟨k, rfl⟩ : (3 : ℤ) ∣ t := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨d, h⟩
    refine ⟨k, Prod.ext rfl ?_⟩
    change d = 3 * k ^ 2
    linarith

/-- Lemma 4.5(a): for `n ≥ 2` the integer points sent to `T` by `g_{3^n}` are those of `V ∪ T`. -/
theorem preimage_T_three {n : ℕ} (hn : 2 ≤ n) :
    {x : ℤ × ℤ | tau (3 ^ (n - 1)) x.1 x.2 = 0} = V ∪ T := by
  have hodd : ∀ m : ℕ, Odd (3 ^ m) := fun m => Odd.pow (by decide)
  ext ⟨t, d⟩
  constructor
  · intro h
    rcases eq_zero_or_of_tau_three_pow _ h with h | h
    · exact Or.inr h
    · exact Or.inl (mem_V_iff.2 h)
  · rintro (h | h)
    · obtain ⟨q, hq⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      change tau (3 ^ (2 + m - 1)) (3 * q) (3 * q ^ 2) = 0
      rw [show 2 + m - 1 = m + 1 by omega, pow_succ']
      exact tau_three_mul_V (hodd m) q
    · change t = 0 at h
      subst h
      exact zero_dvd_iff.1 (dvd_tau_of_odd (hodd _) 0 d)

/-- Lemma 4.5(b): for a prime `p > 3` and `n ≥ 1` they are those of `T`. -/
theorem preimage_T {p n : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    {x : ℤ × ℤ | tau (p ^ (n - 1)) x.1 x.2 = 0} = T := by
  ext ⟨t, d⟩
  constructor
  · exact fun h => eq_zero_of_tau_prime_pow hp h3 _ h
  · intro h
    change t = 0 at h
    subst h
    have hodd : Odd (p ^ (n - 1)) := (hp.odd_of_ne_two (by omega)).pow
    exact zero_dvd_iff.1 (dvd_tau_of_odd hodd 0 d)

/-- Proposition 4.2(b): `Z_3 = T ∪ {(t, (t²-1)/3)}` (`t² ≡ 1 (mod 3)` means `t ≡ 1, 2`). -/
theorem Z_three : Z 3 = T ∪ {x | 3 * x.2 = x.1 ^ 2 - 1} := by
  ext ⟨t, d⟩
  change P 3 t d = 0 ↔ t = 0 ∨ 3 * d = t ^ 2 - 1
  have h : P 3 t d = t * (3 * d - (t ^ 2 - 1)) := by
    rw [P_prime Nat.prime_three, tau_three]
    ring
  rw [h, mul_eq_zero, sub_eq_zero]

/-- Finiteness in `(t², d)` implies finiteness in `(t, d)`. -/
private theorem finite_of_sq_mem {S : Set (ℤ × ℤ)} (hS : S.Finite) :
    {x : ℤ × ℤ | (x.1 ^ 2, x.2) ∈ S}.Finite := by
  refine (hS.biUnion fun z _ => (Set.finite_Icc (-z.1) z.1).prod (Set.finite_singleton z.2)).subset
    fun x hx => Set.mem_biUnion hx ⟨?_, rfl⟩
  have h := Int.natAbs_le_self_sq x.1
  exact abs_le.1 (by rwa [Int.abs_eq_natAbs])

/-- Proposition 4.2(c), first part: `Z_p ∖ T` is finite for every prime `p ≥ 5`. -/
theorem finite_Z_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : (Z p \ T).Finite := by
  rcases eq_or_lt_of_le h5 with rfl | h6
  · rw [Z_five]
    exact Set.toFinite _
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega)
  have h3 : 3 ≤ (G k).natDegree := by
    rw [(monic_G k).2]
    omega
  refine (finite_of_sq_mem (thue (monic_G k).1 (irreducible_G hp) h3 one_ne_zero)).subset ?_
  rintro ⟨t, d⟩ ⟨hZ, hT⟩
  change P (2 * k + 1) t d = 0 at hZ
  change ¬ t = 0 at hT
  rw [P_prime hp, tau_two_mul_add_one, sub_eq_zero] at hZ
  exact (mul_right_eq_self₀.1 hZ.symm).resolve_right hT

/-- The case `t` even of `t² - 1 = 3D³`. -/
private theorem cubes_of_even {t D : ℤ} (ht : Even t) (h : t ^ 2 - 1 = 3 * D ^ 3) :
    (∃ a b : ℤ, a ^ 3 - 3 * b ^ 3 = 2 ∧ t = a ^ 3 - 1) ∨
      (∃ a b : ℤ, a ^ 3 - 3 * b ^ 3 = -2 ∧ t = a ^ 3 + 1) := by
  obtain ⟨s, hs⟩ := ht
  have hcop : IsCoprime (t - 1) (t + 1) := ⟨s, 1 - s, by rw [hs]; ring⟩
  have h3 : (3 : ℤ) ∣ (t - 1) * (t + 1) := ⟨D ^ 3, by linear_combination h⟩
  rcases Int.prime_three.dvd_or_dvd h3 with ⟨v, hv⟩ | ⟨v, hv⟩
  · have hc : IsCoprime v (t + 1) := hcop.of_isCoprime_of_dvd_left (hv ▸ dvd_mul_left v 3)
    have he : v * (t + 1) = D ^ 3 := by
      apply mul_left_cancel₀ (three_ne_zero (α := ℤ))
      linear_combination h - (t + 1) * hv
    obtain ⟨⟨b, hb⟩, a, ha⟩ := Int.eq_pow_of_mul_eq_pow_odd hc (by decide) he
    exact Or.inl ⟨a, b, by omega, by omega⟩
  · have hc : IsCoprime (t - 1) v := hcop.of_isCoprime_of_dvd_right (hv ▸ dvd_mul_left v 3)
    have he : (t - 1) * v = D ^ 3 := by
      apply mul_left_cancel₀ (three_ne_zero (α := ℤ))
      linear_combination h - (t - 1) * hv
    obtain ⟨⟨a, ha⟩, b, hb⟩ := Int.eq_pow_of_mul_eq_pow_odd hc (by decide) he
    exact Or.inr ⟨a, b, by omega, by omega⟩

/-- Splitting `u (u + 1) = 6 E³` into cubes. -/
private theorem cubes_of_mul_succ {u E : ℤ} (h : u * (u + 1) = 6 * E ^ 3) :
    (∃ a b : ℤ, a ^ 3 - 6 * b ^ 3 = -1 ∧ 2 * u + 1 = 2 * a ^ 3 + 1) ∨
    (∃ a b : ℤ, a ^ 3 - 6 * b ^ 3 = 1 ∧ 2 * u + 1 = 2 * a ^ 3 - 1) ∨
    (∃ a b : ℤ, a ^ 3 - 12 * b ^ 3 = -4 ∧ 2 * u + 1 = 6 * b ^ 3 - 1) ∨
    (∃ a b : ℤ, a ^ 3 - 12 * b ^ 3 = 4 ∧ 2 * u + 1 = 6 * b ^ 3 + 1) := by
  have hcop : IsCoprime u (u + 1) := ⟨-1, 1, by ring⟩
  have split : ∀ v w : ℤ, v ∣ u → w ∣ u + 1 → v * w = E ^ 3 →
      (∃ a, v = a ^ 3) ∧ ∃ b, w = b ^ 3 := fun v w hv hw he =>
    Int.eq_pow_of_mul_eq_pow_odd
      ((hcop.of_isCoprime_of_dvd_left hv).of_isCoprime_of_dvd_right hw) (by decide) he
  have h2 : 2 ∣ u ∨ 2 ∣ u + 1 := by omega
  have h3 : 3 ∣ u ∨ 3 ∣ u + 1 :=
    Int.prime_three.dvd_or_dvd ⟨2 * E ^ 3, by linear_combination h⟩
  have h6 : (6 : ℤ) ≠ 0 := by decide
  rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · obtain ⟨v, hv⟩ : 6 ∣ u := by omega
    have he : v * (u + 1) = E ^ 3 :=
      mul_left_cancel₀ h6 (by linear_combination h - (u + 1) * hv)
    obtain ⟨⟨b, hb⟩, a, ha⟩ := split v (u + 1) (hv ▸ dvd_mul_left v 6) dvd_rfl he
    exact Or.inr <| Or.inl ⟨a, b, by omega, by omega⟩
  · obtain ⟨v, hv⟩ := h2
    obtain ⟨w, hw⟩ := h3
    have he : v * w = E ^ 3 :=
      mul_left_cancel₀ h6 (by linear_combination h - (u + 1) * hv - 2 * v * hw)
    obtain ⟨⟨a, ha⟩, b, hb⟩ := split v w (hv ▸ dvd_mul_left v 2) (hw ▸ dvd_mul_left w 3) he
    refine Or.inr <| Or.inr <| Or.inl ⟨2 * a, b, ?_, by omega⟩
    rw [mul_pow]
    omega
  · obtain ⟨v, hv⟩ := h3
    obtain ⟨w, hw⟩ := h2
    have he : v * w = E ^ 3 :=
      mul_left_cancel₀ h6 (by linear_combination h - (u + 1) * hv - 3 * v * hw)
    obtain ⟨⟨b, hb⟩, a, ha⟩ := split v w (hv ▸ dvd_mul_left v 3) (hw ▸ dvd_mul_left w 2) he
    refine Or.inr <| Or.inr <| Or.inr ⟨2 * a, b, ?_, by omega⟩
    rw [mul_pow]
    omega
  · obtain ⟨w, hw⟩ : 6 ∣ u + 1 := by omega
    have he : u * w = E ^ 3 :=
      mul_left_cancel₀ h6 (by linear_combination h - u * hw)
    obtain ⟨⟨a, ha⟩, b, hb⟩ := split u w dvd_rfl (hw ▸ dvd_mul_left w 6) he
    exact Or.inl ⟨a, b, by omega, by omega⟩

/-- The case `t` odd of `t² - 1 = 3D³`. -/
private theorem cubes_of_odd {t D : ℤ} (ht : Odd t) (h : t ^ 2 - 1 = 3 * D ^ 3) :
    (∃ a b : ℤ, a ^ 3 - 6 * b ^ 3 = -1 ∧ t = 2 * a ^ 3 + 1) ∨
    (∃ a b : ℤ, a ^ 3 - 6 * b ^ 3 = 1 ∧ t = 2 * a ^ 3 - 1) ∨
    (∃ a b : ℤ, a ^ 3 - 12 * b ^ 3 = -4 ∧ t = 6 * b ^ 3 - 1) ∨
    (∃ a b : ℤ, a ^ 3 - 12 * b ^ 3 = 4 ∧ t = 6 * b ^ 3 + 1) := by
  obtain ⟨u, rfl⟩ := ht
  have h4 : 4 * (u * (u + 1)) = 3 * D ^ 3 := by linear_combination h
  have h2 : (2 : ℤ) ∣ 3 * D ^ 3 := ⟨2 * (u * (u + 1)), by linear_combination -h4⟩
  obtain ⟨E, rfl⟩ : (2 : ℤ) ∣ D :=
    Int.prime_two.dvd_of_dvd_pow ((Int.prime_two.dvd_or_dvd h2).resolve_left (by decide))
  exact cubes_of_mul_succ (E := E)
    (mul_left_cancel₀ (four_ne_zero (α := ℤ)) (by linear_combination h4))

/-- The case of Lemma 4.6 used for `Z_{3^n}`: `t² - 1 = 3D³` has finitely many solutions. -/
theorem finite_sq_sub_one_eq_three_cube : {x : ℤ × ℤ | x.1 ^ 2 - 1 = 3 * x.2 ^ 3}.Finite := by
  have hS : {t : ℤ | ∃ D : ℤ, t ^ 2 - 1 = 3 * D ^ 3}.Finite := by
    have h := fun (c m : ℤ) (h3 : 3 ∣ c) (h9 : ¬ 9 ∣ c) (hm : m ≠ 0) =>
      thue_cubic h3 h9 hm
    have h1 := (h 3 2 (by decide) (by decide) (by decide)).image fun x => x.1 ^ 3 - 1
    have h2 := (h 3 (-2) (by decide) (by decide) (by decide)).image fun x => x.1 ^ 3 + 1
    have h3 := (h 6 (-1) (by decide) (by decide) (by decide)).image fun x => 2 * x.1 ^ 3 + 1
    have h4 := (h 6 1 (by decide) (by decide) (by decide)).image fun x => 2 * x.1 ^ 3 - 1
    have h5 := (h 12 (-4) (by decide) (by decide) (by decide)).image fun x => 6 * x.2 ^ 3 - 1
    have h6 := (h 12 4 (by decide) (by decide) (by decide)).image fun x => 6 * x.2 ^ 3 + 1
    refine (((((h1.union h2).union h3).union h4).union h5).union h6).subset ?_
    rintro t ⟨D, hD⟩
    rcases Int.even_or_odd t with ht | ht
    · rcases cubes_of_even ht hD with ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩
      · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl ⟨(a, b), hab, rfl⟩
      · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨(a, b), hab, rfl⟩
    · rcases cubes_of_odd ht hD with ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩ |
        ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩
      · exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨(a, b), hab, rfl⟩
      · exact Or.inl <| Or.inl <| Or.inr ⟨(a, b), hab, rfl⟩
      · exact Or.inl <| Or.inr ⟨(a, b), hab, rfl⟩
      · exact Or.inr ⟨(a, b), hab, rfl⟩
  refine (hS.biUnion fun t _ => (Set.finite_singleton t).prod
    (finite_pow_eq three_ne_zero ((t ^ 2 - 1) / 3))).subset fun x hx => ?_
  change x.1 ^ 2 - 1 = 3 * x.2 ^ 3 at hx
  refine Set.mem_biUnion (x := x.1) ⟨x.2, hx⟩ ⟨rfl, ?_⟩
  change x.2 ^ 3 = (x.1 ^ 2 - 1) / 3
  omega

/-- The preimage of a finite set under `(t, d) ↦ (τ_k(t, d), d^k)` is finite. -/
private theorem finite_of_tau_mem {k : ℕ} (hk : k ≠ 0) {F : Set (ℤ × ℤ)} (hF : F.Finite) :
    {w : ℤ × ℤ | (tau k w.1 w.2, w.2 ^ k) ∈ F}.Finite :=
  Set.Finite.preimage' (f := fun w : ℤ × ℤ => (tau k w.1 w.2, w.2 ^ k)) hF
    fun z _ => finite_fibre hk z

/-- Theorem D(c), second part: `Z_{3^n} ∖ (T ∪ V)` is finite for `n ≥ 2`. -/
theorem finite_Z_three_pow {n : ℕ} (hn : 2 ≤ n) : (Z (3 ^ n) \ (T ∪ V)).Finite := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hk : 2 + m - 1 = m + 1 := by omega
  have hF := finite_sq_sub_one_eq_three_cube.image fun z : ℤ × ℤ => (z.1, z.2 ^ 3)
  refine (finite_of_tau_mem (k := 3 ^ (m + 1)) (by positivity) hF).subset ?_
  rintro ⟨t, d⟩ ⟨hZ, hTV⟩
  have hx : tau (3 ^ (m + 1)) t d ≠ 0 := fun h => by
    have : (t, d) ∈ V ∪ T := by
      rw [← preimage_T_three hn, hk]
      exact h
    exact hTV this.symm
  change P (3 ^ (2 + m)) t d = 0 at hZ
  rw [P_prime_pow Nat.prime_three (by omega), hk] at hZ
  have h3 : (tau (3 ^ (m + 1)) t d, d ^ 3 ^ (m + 1)) ∈ Z 3 := hZ
  rw [Z_three] at h3
  rcases h3 with h3 | h3
  · exact absurd h3 hx
  change 3 * d ^ 3 ^ (m + 1) = tau (3 ^ (m + 1)) t d ^ 2 - 1 at h3
  have he : (d ^ 3 ^ m) ^ 3 = d ^ 3 ^ (m + 1) := by rw [← pow_mul, ← pow_succ]
  exact ⟨(tau (3 ^ (m + 1)) t d, d ^ 3 ^ m), by
    change _ ^ 2 - 1 = 3 * (d ^ 3 ^ m) ^ 3
    rw [he, h3], Prod.ext rfl he⟩

/-- `(±1, 2) ∈ Z_9 ∖ (T ∪ V)`: the conjecture of p. 4784 fails for `m = 9`. -/
theorem mem_Z_nine : ((1, 2) : ℤ × ℤ) ∈ Z 9 ∧ ((-1, 2) : ℤ × ℤ) ∈ Z 9 := by
  have h : ∀ t : ℤ, t ^ 2 = 1 → (t, (2 : ℤ)) ∈ Z 9 := fun t ht => by
    change P (3 ^ 2) t 2 = 0
    rw [P_prime_pow Nat.prime_three two_ne_zero]
    have h3 : (tau 3 t 2, (2 : ℤ) ^ 3) ∈ Z 3 := by
      rw [Z_three]
      refine Or.inr ?_
      change 3 * (2 : ℤ) ^ 3 = tau 3 t 2 ^ 2 - 1
      rw [tau_three]
      linear_combination (-(t ^ 4) + 11 * t ^ 2 - 25) * ht
    exact h3
  exact ⟨h 1 (by norm_num), h (-1) (by norm_num)⟩

/-- The map `g_{p^n}` sends `Z_{p^n} ∖ T` to `Z_p ∖ T`. -/
private theorem tau_mem_Z_diff {p n : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hn : n ≠ 0) {t d : ℤ}
    (h : (t, d) ∈ Z (p ^ n) \ T) :
    (tau (p ^ (n - 1)) t d, d ^ p ^ (n - 1)) ∈ Z p \ T := by
  obtain ⟨hZ, hT⟩ := h
  change P (p ^ n) t d = 0 at hZ
  rw [P_prime_pow hp hn] at hZ
  exact ⟨hZ, fun h => hT (eq_zero_of_tau_prime_pow hp (by omega) _ h)⟩

/-- Theorem D(d), first part: `Z_{p^n} ∖ T` is finite for every prime `p ≥ 5` and `n ≥ 1`. -/
theorem finite_Z_prime_pow {p n : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hn : n ≠ 0) :
    (Z (p ^ n) \ T).Finite := by
  refine (finite_of_tau_mem (k := p ^ (n - 1)) (pow_ne_zero _ hp.ne_zero)
    (finite_Z_prime hp h5)).subset ?_
  rintro ⟨t, d⟩ h
  exact tau_mem_Z_diff hp h5 hn h

/-- The six points that belong to `Z_{p^n}` for every prime `p ≥ 5`. -/
theorem six_subset_Z {p n : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hn : n ≠ 0) :
    ({(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} : Set (ℤ × ℤ)) ⊆ Z (p ^ n) \ T := by
  have hodd : Odd (p ^ n) := (hp.odd_of_ne_two (by omega)).pow
  have h5' : 5 ≤ p ^ n := h5.trans (Nat.le_self_pow hn p)
  have h1 : p ^ n ≠ 1 := by omega
  have h0 : p ^ n ≠ 0 := by omega
  have h6 : p ^ n ≠ 6 := fun h => by
    rw [h] at hodd
    exact absurd hodd (by decide)
  have hr : ∀ t d : ℤ, t ≠ 0 → 4 * d ≤ t ^ 2 →
      (t, d) ∈ ({(1, 0), (-1, 0), (2, 1), (-2, 1)} : Set (ℤ × ℤ)) → (t, d) ∈ Z (p ^ n) \ T :=
    fun t d ht hd hm => ⟨(P_eq_zero_iff_of_odd hodd h1 hd).2 (Or.inl hm), ht⟩
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨(P_one_one_eq_zero_iff h0).2 ⟨by omega, by omega, h6⟩, one_ne_zero (α := ℤ)⟩
  · exact ⟨(P_neg_one_one_eq_zero_iff h0).2 ⟨h1, by omega⟩, show (-1 : ℤ) ≠ 0 by decide⟩
  all_goals exact hr _ _ (by decide) (by decide) (by simp)

/-- Points of `Z_m ∖ T`, `m > 1` odd, with `|d| ≤ 1`. -/
theorem mem_six_of_abs_le_one {m : ℕ} (hm : Odd m) (h1 : m ≠ 1) {t d : ℤ} (hd : |d| ≤ 1)
    (h : (t, d) ∈ Z m \ T) :
    (t, d) ∈ ({(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} : Set (ℤ × ℤ)) := by
  obtain ⟨hZ, hT⟩ := h
  change P m t d = 0 at hZ
  change ¬ t = 0 at hT
  rcases le_or_gt (4 * d) (t ^ 2) with h4 | h4
  · rcases (P_eq_zero_iff_of_odd hm h1 h4).1 hZ with h | h
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
      tauto
    · exact absurd h.1 hT
  have hd' := abs_le.1 hd
  have h0 := sq_nonneg t
  obtain rfl : d = 1 := by omega
  have ht : |t| < 2 := abs_lt_of_sq_lt_sq (by omega) (by decide)
  rw [abs_lt] at ht
  obtain rfl | rfl : t = 1 ∨ t = -1 := by omega
  all_goals simp

/-- Theorem D(d), last part: `Z_{5^n} ∖ T` for `n ≥ 2`. -/
theorem Z_five_pow {n : ℕ} (hn : 2 ≤ n) :
    Z (5 ^ n) \ T = {(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} := by
  have h5 : Nat.Prime 5 := by norm_num
  have hn0 : n ≠ 0 := by omega
  refine Set.Subset.antisymm ?_ (six_subset_Z h5 le_rfl hn0)
  rintro ⟨t, d⟩ h
  have h' := tau_mem_Z_diff h5 le_rfl hn0 h
  rw [Z_five] at h'
  have hk : 5 ≤ 5 ^ (n - 1) := Nat.le_self_pow (by omega) 5
  have hd : |d| ≤ 1 := by
    by_contra hd
    have h32 : (32 : ℤ) ≤ |d ^ 5 ^ (n - 1)| := by
      rw [abs_pow]
      calc (32 : ℤ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ 5 ^ (n - 1) := pow_le_pow_right₀ one_le_two hk
        _ ≤ |d| ^ 5 ^ (n - 1) := pow_le_pow_left₀ zero_le_two (by omega) _
    have h3 : |d ^ 5 ^ (n - 1)| ≤ 3 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h'
      rw [abs_le]
      omega
    omega
  exact mem_six_of_abs_le_one (Odd.pow (by decide)) (Nat.one_lt_pow hn0 (by decide)).ne' hd h

/-- Theorem D(e). -/
theorem exists_Z_prime_pow {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Z (p ^ n) \ T = {(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} := by
  obtain ⟨B, hB⟩ := ((finite_Z_prime hp h5.le).image fun z => z.2.natAbs).bddAbove
  refine ⟨B + 2, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  refine Set.Subset.antisymm ?_ (six_subset_Z hp h5.le hn0)
  rintro ⟨t, d⟩ h
  have hle : (d ^ p ^ (n - 1)).natAbs ≤ B :=
    hB ⟨_, tau_mem_Z_diff hp h5.le hn0 h, rfl⟩
  have hk : B < p ^ (n - 1) := by
    have := Nat.lt_pow_self (n := n - 1) hp.one_lt
    omega
  have hd : |d| ≤ 1 := by
    by_contra hd
    have h2 : 2 ≤ d.natAbs := by
      rw [Int.abs_eq_natAbs] at hd
      omega
    have h3 : 2 ^ p ^ (n - 1) ≤ B := by
      rw [Int.natAbs_pow] at hle
      exact (Nat.pow_le_pow_left h2 _).trans hle
    have h4 := Nat.lt_two_pow_self (n := p ^ (n - 1))
    omega
  have hodd : Odd (p ^ n) := (hp.odd_of_ne_two (by omega)).pow
  exact mem_six_of_abs_le_one hodd (Nat.one_lt_pow hn0 hp.one_lt).ne' hd h

end TP
