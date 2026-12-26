/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
import Mathlib.Algebra.QuadraticAlgebra.Integral
import TauCeti.NumberTheory.DiophantineApproximation.Roth.BinaryForm

/-!
# A Thue equation for the powers of a quadratic field

See `blueprint/M18_Mordell.md`, case B.
-/

public section

namespace TP

open MvPolynomial

/-- The integer forms `A_n`, `B_n` with `(e + f t) (X₀ + t X₁) ^ n = A_n + t B_n`, `t ^ 2 = a`. -/
private noncomputable def formPair (a e f : ℤ) :
    ℕ → MvPolynomial (Fin 2) ℤ × MvPolynomial (Fin 2) ℤ
  | 0 => (C e, C f)
  | n + 1 => (X 0 * (formPair a e f n).1 + C a * (X 1 * (formPair a e f n).2),
      X 1 * (formPair a e f n).1 + X 0 * (formPair a e f n).2)

private lemma isHomogeneous_formPair (a e f : ℤ) (n : ℕ) :
    (formPair a e f n).1.IsHomogeneous n ∧ (formPair a e f n).2.IsHomogeneous n := by
  induction n with
  | zero => exact ⟨isHomogeneous_C _ _, isHomogeneous_C _ _⟩
  | succ n ih =>
    simp only [formPair]
    rw [add_comm n 1]
    exact ⟨((isHomogeneous_X _ _).mul ih.1).add (((isHomogeneous_X _ _).mul ih.2).C_mul _),
      ((isHomogeneous_X _ _).mul ih.1).add ((isHomogeneous_X _ _).mul ih.2)⟩

private lemma formPair_identity {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 2) ℤ →+* R)
    {a : ℤ} (e f : ℤ) {t : R} (ht : t ^ 2 = a) (n : ℕ) :
    ((e : R) + f * t) * (φ (X 0) + t * φ (X 1)) ^ n =
      φ (formPair a e f n).1 + t * φ (formPair a e f n).2 := by
  have hC : ∀ z : ℤ, φ (C z) = z := fun z ↦ eq_intCast (φ.comp C) z
  induction n with
  | zero => simp [formPair, mul_comm]
  | succ n ih =>
    simp only [formPair, map_add, map_mul, hC]
    rw [pow_succ, ← mul_assoc, ih]
    linear_combination (φ (X 1) * φ (formPair a e f n).2) * ht

private lemma eq_zero_of_sq_eq_mul_sq {a e f : ℤ} (ha : ¬ IsSquare a) (h : e ^ 2 = a * f ^ 2) :
    e = 0 ∧ f = 0 := by
  have hf : f = 0 := by
    by_contra hf
    have hf' : (f : ℚ) ≠ 0 := by exact_mod_cast hf
    refine ha (Rat.isSquare_intCast_iff.1 ⟨e / f, ?_⟩)
    have h' : (e : ℚ) ^ 2 = a * f ^ 2 := by exact_mod_cast h
    field_simp
    linear_combination -h'
  exact ⟨by simpa [hf] using h, hf⟩

private lemma eval_pderiv_eq_zero_of_sq_dvd {σ R : Type*} [CommRing R] {L F : MvPolynomial σ R}
    (h : L ^ 2 ∣ F) {p : σ → R} (hL : eval p L = 0) (i : σ) : eval p (pderiv i F) = 0 := by
  obtain ⟨G, rfl⟩ := h
  simp [pow_two, hL]

/-- The partial derivatives of `ν (X₀ + θ X₁) ^ (n+1) - ν' (X₀ - θ X₁) ^ (n+1)` have no common
zero on a line `α X₀ + β X₁ = 0`. -/
private lemma not_sq_dvd_sub_pow {θ ν ν' α β : ℂ} (hθ : θ ≠ 0) (hν : ν ≠ 0) (hν' : ν' ≠ 0)
    {n : ℕ} (hn : n ≠ 0) (h : (α, β) ≠ (0, 0)) :
    ¬ (C α * X 0 + C β * X 1 : MvPolynomial (Fin 2) ℂ) ^ 2 ∣
      C ν * (X 0 + C θ * X 1) ^ (n + 1) - C ν' * (X 0 - C θ * X 1) ^ (n + 1) := by
  intro hd
  have hL : eval ![β, -α] (C α * X 0 + C β * X 1 : MvPolynomial (Fin 2) ℂ) = 0 := by
    simp [mul_comm]
  have h0 := eval_pderiv_eq_zero_of_sq_dvd hd hL 0
  have h1 := eval_pderiv_eq_zero_of_sq_dvd hd hL 1
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, add_tsub_cancel_right,
    map_add, pderiv_X, Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true,
    Pi.single_eq_of_ne, smul_eq_mul, mul_zero, derivation_C, add_zero, mul_one, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, sub_zero, map_mul, eval_C, map_natCast, map_one, map_pow,
    eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg,
    sub_neg_eq_add, zero_ne_one, zero_add, zero_sub, smul_neg] at h0 h1
  have hn' : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h0' : ν * (β + -(θ * α)) ^ n - ν' * (β + θ * α) ^ n = 0 := by
    refine (mul_eq_zero.1 (?_ : ((n : ℂ) + 1) * _ = 0)).resolve_left hn'
    linear_combination h0
  have h1' : ν * (β + -(θ * α)) ^ n + ν' * (β + θ * α) ^ n = 0 := by
    refine (mul_eq_zero.1 (?_ : (((n : ℂ) + 1) * θ) * _ = 0)).resolve_left (mul_ne_zero hn' hθ)
    linear_combination h1
  have hp : ν * (β + -(θ * α)) ^ n = 0 := by linear_combination (h0' + h1') / 2
  have hq : ν' * (β + θ * α) ^ n = 0 := by linear_combination (h1' - h0') / 2
  have hp' := (pow_eq_zero_iff hn).1 ((mul_eq_zero.1 hp).resolve_left hν)
  have hq' := (pow_eq_zero_iff hn).1 ((mul_eq_zero.1 hq).resolve_left hν')
  have hβ : β = 0 := by linear_combination (hp' + hq') / 2
  have hα : θ * α = 0 := by linear_combination (hq' - hp') / 2
  exact h (by rw [(mul_eq_zero.1 hα).resolve_left hθ, hβ])

private lemma not_sq_dvd_formPair {a e f : ℤ} (ha : ¬ IsSquare a) (hef : ¬ (e = 0 ∧ f = 0))
    {s : ℕ} (hs : 2 ≤ s) (α β : ℂ) (h : (α, β) ≠ (0, 0)) :
    ¬ (C α * X 0 + C β * X 1) ^ 2 ∣ (formPair a e f s).2.map (Int.castRingHom ℂ) := by
  intro hd
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) two_pos
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    have : a = 0 := by exact_mod_cast (by simpa using hθ.symm : (a : ℂ) = 0)
    exact ha (this ▸ IsSquare.zero)
  have hνν : ((e : ℂ) + f * θ) * (e - f * θ) ≠ 0 := by
    intro h0
    have : (e : ℂ) ^ 2 = a * f ^ 2 := by linear_combination h0 + (f : ℂ) ^ 2 * hθ
    exact hef (eq_zero_of_sq_eq_mul_sq ha (by exact_mod_cast this))
  have ht : (C θ : MvPolynomial (Fin 2) ℂ) ^ 2 = (a : MvPolynomial (Fin 2) ℂ) := by
    rw [← map_pow, hθ, map_intCast]
  have h1 := formPair_identity (MvPolynomial.map (Int.castRingHom ℂ)) e f ht (n + 1)
  have h2 := formPair_identity (MvPolynomial.map (Int.castRingHom ℂ)) e f
    (t := -C θ) (by rw [neg_sq, ht]) (n + 1)
  refine not_sq_dvd_sub_pow hθ0 (left_ne_zero_of_mul hνν) (right_ne_zero_of_mul hνν)
    (Nat.ne_of_gt (by omega : 0 < n)) h ?_
  have key : C ((e : ℂ) + f * θ) * (X 0 + C θ * X 1) ^ (n + 1) -
      C ((e : ℂ) - f * θ) * (X 0 - C θ * X 1) ^ (n + 1) =
      2 * C θ * (formPair a e f (n + 1)).2.map (Int.castRingHom ℂ) := by
    simp only [map_X, neg_mul, mul_neg, ← sub_eq_add_neg] at h1 h2
    simp only [map_add, map_sub, map_mul, map_intCast]
    linear_combination h1 - h2
  rw [key]
  exact hd.mul_left _

private lemma finite_setOf_eval_formPair {a e f : ℤ} (ha : ¬ IsSquare a)
    (hef : ¬ (e = 0 ∧ f = 0)) {s : ℕ} (hs : 3 ≤ s) {m : ℤ} (hm : m ≠ 0) :
    {p : ℤ × ℤ | eval ![p.1, p.2] (formPair a e f s).2 = m}.Finite :=
  (isHomogeneous_formPair a e f s).2.finite_setOf_eval_eq
    (not_sq_dvd_formPair ha hef (by omega)) hs hm

private lemma exists_two_mul_mul_eq {a : ℤ} [Fact (¬ IsSquare a)]
    {ξ : QuadraticAlgebra ℚ (a : ℚ) 0} (hξ : IsIntegral ℤ ξ) :
    ∃ u v : ℤ, 2 * (a : QuadraticAlgebra ℚ (a : ℚ) 0) * ξ = u + v * ⟨0, 1⟩ := by
  obtain ⟨t, ht⟩ := QuadraticAlgebra.trace_mem_range_of_isIntegral hξ
  have hω : IsIntegral ℤ (⟨0, 1⟩ : QuadraticAlgebra ℚ (a : ℚ) 0) :=
    QuadraticAlgebra.isIntegral_omega ⟨a, by simp⟩ ⟨0, by simp⟩
  obtain ⟨v, hv⟩ := QuadraticAlgebra.trace_mem_range_of_isIntegral (hω.mul hξ)
  simp only [QuadraticAlgebra.trace_def, QuadraticAlgebra.re_mul, zero_mul, add_zero,
    mul_one, zero_add, eq_intCast] at ht hv
  refine ⟨a * t, v, ?_⟩
  ext
  · simp [ht, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring
  · simp [hv, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring

private lemma exists_int_mul_eq {a : ℤ} [Fact (¬ IsSquare a)]
    {μ : QuadraticAlgebra ℚ (a : ℚ) 0} (hμ : μ ≠ 0) :
    ∃ L e f : ℤ, L ≠ 0 ∧ (L : QuadraticAlgebra ℚ (a : ℚ) 0) * μ = e + f * ⟨0, 1⟩ ∧
      ¬ (e = 0 ∧ f = 0) := by
  have hL : (μ.re.den : ℤ) * μ.im.den ≠ 0 :=
    mul_ne_zero (by exact_mod_cast μ.re.den_nz) (by exact_mod_cast μ.im.den_nz)
  have h : (((μ.re.den : ℤ) * μ.im.den : ℤ) : QuadraticAlgebra ℚ (a : ℚ) 0) * μ =
      (μ.re.num * μ.im.den : ℤ) + (μ.im.num * μ.re.den : ℤ) * ⟨0, 1⟩ := by
    ext
    · simp [← Rat.mul_den_eq_num]; ring
    · simp [← Rat.mul_den_eq_num]; ring
  refine ⟨_, _, _, hL, h, fun ⟨he, hf⟩ ↦ ?_⟩
  rw [he, hf] at h
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  exact (mul_eq_zero.1 h).elim (fun h' ↦ hL (by
    have := congrArg QuadraticAlgebra.re h'
    exact_mod_cast this)) hμ

/-- The values of the two forms at the coordinates of `2 a ξ`. -/
private lemma eval_formPair {a e f L m y u v : ℤ} {s : ℕ}
    {μ ξ : QuadraticAlgebra ℚ (a : ℚ) 0}
    (hμ : (L : QuadraticAlgebra ℚ (a : ℚ) 0) * μ = e + f * ⟨0, 1⟩)
    (hξ : 2 * (a : QuadraticAlgebra ℚ (a : ℚ) 0) * ξ = u + v * ⟨0, 1⟩)
    (h : (m : QuadraticAlgebra ℚ (a : ℚ) 0) * ((y : QuadraticAlgebra ℚ (a : ℚ) 0) + ⟨0, 1⟩) =
      μ * ξ ^ s) :
    eval ![u, v] (formPair a e f s).2 = L * m * (2 * a) ^ s ∧
      eval ![u, v] (formPair a e f s).1 = L * m * (2 * a) ^ s * y := by
  have ht : (⟨0, 1⟩ : QuadraticAlgebra ℚ (a : ℚ) 0) ^ 2 = (a : QuadraticAlgebra ℚ (a : ℚ) 0) := by
    ext <;> simp [pow_two]
  have key := formPair_identity
    ((Int.castRingHom (QuadraticAlgebra ℚ (a : ℚ) 0)).comp (eval ![u, v])) e f ht s
  simp only [RingHom.comp_apply, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, eq_intCast] at key
  rw [mul_comm (⟨0, 1⟩ : QuadraticAlgebra ℚ (a : ℚ) 0) (v : QuadraticAlgebra ℚ (a : ℚ) 0),
    ← hξ, ← hμ] at key
  have key' : ((L * m * (2 * a) ^ s : ℤ) : QuadraticAlgebra ℚ (a : ℚ) 0) *
      ((y : QuadraticAlgebra ℚ (a : ℚ) 0) + ⟨0, 1⟩) =
      (eval ![u, v] (formPair a e f s).1 : ℤ) +
        ⟨0, 1⟩ * (eval ![u, v] (formPair a e f s).2 : ℤ) := by
    rw [← key, mul_pow]
    push_cast
    linear_combination (L : QuadraticAlgebra ℚ (a : ℚ) 0) *
      (2 * (a : QuadraticAlgebra ℚ (a : ℚ) 0)) ^ s * h
  have hre := congrArg QuadraticAlgebra.re key'
  have him := congrArg QuadraticAlgebra.im key'
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast] at hre him
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at hre him
  exact ⟨by exact_mod_cast him.symm, by exact_mod_cast hre.symm⟩

/-- Let `K = ℚ(θ)`, `θ² = a`, for an integer `a` that is not a square, and let `μ ∈ K`, `m ≠ 0` and
`s ≥ 3`.  Then `m (y + θ) = μ ξ ^ s` for an algebraic integer `ξ ∈ K` only for finitely many
integers `y`. -/
theorem finite_mul_add_eq_mul_pow {a : ℤ} [Fact (¬ IsSquare a)] (μ : QuadraticAlgebra ℚ (a : ℚ) 0)
    {m : ℤ} (hm : m ≠ 0) {s : ℕ} (hs : 3 ≤ s) :
    {y : ℤ | ∃ ξ : QuadraticAlgebra ℚ (a : ℚ) 0, IsIntegral ℤ ξ ∧
      (m : QuadraticAlgebra ℚ (a : ℚ) 0) * ((y : QuadraticAlgebra ℚ (a : ℚ) 0) + ⟨0, 1⟩) =
        μ * ξ ^ s}.Finite := by
  have ha : ¬ IsSquare a := Fact.out
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ IsSquare.zero)
  by_cases hμ : μ = 0
  · refine Set.finite_empty.subset fun y ⟨ξ, _, h⟩ ↦ ?_
    have := congrArg QuadraticAlgebra.im h
    simp [hμ, hm] at this
  obtain ⟨L, e, f, hL, hLμ, hef⟩ := exists_int_mul_eq hμ
  have hm' : L * m * (2 * a) ^ s ≠ 0 :=
    mul_ne_zero (mul_ne_zero hL hm) (pow_ne_zero _ (mul_ne_zero two_ne_zero ha0))
  refine ((finite_setOf_eval_formPair ha hef hs hm').image fun p ↦
    MvPolynomial.eval ![p.1, p.2] (formPair a e f s).1 / (L * m * (2 * a) ^ s)).subset ?_
  rintro y ⟨ξ, hξ, h⟩
  obtain ⟨u, v, huv⟩ := exists_two_mul_mul_eq hξ
  obtain ⟨hB, hA⟩ := eval_formPair hLμ huv h
  exact ⟨(u, v), hB, by simp only [hA, Int.mul_ediv_cancel_left _ hm']⟩

end TP
