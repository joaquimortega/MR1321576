/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.CircleMaps.Power
import Mathlib.Analysis.Real.Pi.Irrational
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop.Basic

/-!
# Transversal maps of the circle of degree `1`, `0` and `-1`

See `blueprint/M17_CircleMaps.md`.
-/

public section

namespace TP

open Function Manifold TauCeti
open scoped unitInterval ComplexConjugate

/-! ### Degree `1` -/

private noncomputable def rotOne : C(Circle, Circle) :=
  ContinuousMap.const Circle (Circle.exp 1) * ContinuousMap.id Circle

private theorem rotOne_iterate_ne {m : ℕ} (hm : 0 < m) (z : Circle) : rotOne^[m] z ≠ z := by
  intro h
  have e : ⇑rotOne = (Circle.exp 1 * ·) := rfl
  rw [e, mul_left_iterate] at h
  change Circle.exp 1 ^ m * z = z at h
  rw [mul_eq_right, ← Circle.exp_nsmul, Circle.exp_eq_one] at h
  obtain ⟨n, hn⟩ := h
  rw [nsmul_eq_mul, mul_one] at hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul, Nat.cast_eq_zero] at hn
    omega
  have : Irrational ((n : ℝ) * (2 * Real.pi)) :=
    (irrational_pi.natCast_mul two_ne_zero).intCast_mul hn0
  rw [← hn] at this
  exact Nat.not_irrational m this

/-- The rotation by the angle `1`, of degree `1`, has no periodic points. -/
theorem exists_circle_map_one : ∃ g : C(Circle, Circle), IsTransversal (𝓡 1) g ∧
    homologyMap g 1 = LinearMap.id ∧ periods g = ∅ := by
  refine ⟨rotOne, ?_, ?_, ?_⟩
  · refine isTransversal_circle (G := fun w => (Circle.exp 1 : ℂ) * w) (fun z => rfl)
      (fun z => contDiffAt_const.mul contDiffAt_id) fun m hm z h => ?_
    exact absurd h (rotOne_iterate_ne hm z)
  · have : rotOne.circleDegree = 1 := by
      rw [rotOne, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const,
        ContinuousMap.circleDegree_id, zero_add]
    rw [homologyMap_circle, this, Int.cast_one, one_smul]
  · refine Set.eq_empty_of_forall_notMem fun m hm => ?_
    obtain ⟨hm0, x, hx, -⟩ := hm
    exact rotOne_iterate_ne hm0 x hx

/-- A map with a fixed point, all of whose periodic points are fixed, has the only period `1`. -/
private theorem periods_eq_singleton_one {X : Type} {f : X → X} {a : X} (ha : f a = a)
    (h : ∀ m, 0 < m → ∀ x, f^[m] x = x → f x = x) : periods f = {1} := by
  ext m
  constructor
  · rintro ⟨hm, x, hx, hmin⟩
    refine Set.mem_singleton_iff.2 (by_contra fun h1 => ?_)
    exact hmin 1 one_pos (by omega) (h m hm x hx)
  · rintro rfl
    exact ⟨one_pos, a, ha, fun k hk hk1 => by omega⟩

/-! ### Degree `0` -/

/-- A constant map. -/
theorem exists_circle_map_zero : ∃ g : C(Circle, Circle), IsTransversal (𝓡 1) g ∧
    homologyMap g 1 = 0 ∧ periods g = {1} := by
  refine ⟨ContinuousMap.const Circle 1, ?_, ?_, ?_⟩
  · refine isTransversal_circle (G := fun _ => 1) (fun z => rfl)
      (fun z => contDiffAt_const) fun m hm z _ => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hm
    have e : (fun _ : ℂ => (1 : ℂ))^[n + 1] = fun _ => 1 := by
      rw [iterate_succ']
      rfl
    rw [e, deriv_const]
    exact zero_ne_one
  · rw [homologyMap_circle, ContinuousMap.circleDegree_const, Int.cast_zero, zero_smul]
  · refine periods_eq_singleton_one (a := 1) rfl fun m hm x hx => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hm
    rw [iterate_succ_apply'] at hx
    exact hx

/-! ### Degree `-1` -/

private theorem one_add_two_mul_ne_zero (z : Circle) : 1 + 2 * (z : ℂ) ≠ 0 := by
  intro h
  have : ‖2 * (z : ℂ)‖ = ‖(-1 : ℂ)‖ := by
    rw [eq_neg_of_add_eq_zero_right h]
  simp at this

private theorem conj_two_add (z : Circle) : (z : ℂ) * conj (2 + (z : ℂ)) = 1 + 2 * (z : ℂ) := by
  have h : (z : ℂ) * conj (z : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  rw [map_add, map_ofNat]
  linear_combination h

private theorem norm_moebius (z : Circle) : ‖(2 + (z : ℂ)) / (1 + 2 * (z : ℂ))‖ = 1 := by
  have h : ‖1 + 2 * (z : ℂ)‖ = ‖2 + (z : ℂ)‖ := by
    rw [← conj_two_add, norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj]
  rw [norm_div, ← h, div_self (norm_ne_zero_iff.2 (one_add_two_mul_ne_zero z))]

private noncomputable def moebius : C(Circle, Circle) where
  toFun z := ⟨(2 + (z : ℂ)) / (1 + 2 * (z : ℂ)), mem_sphere_zero_iff_norm.2 (norm_moebius z)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.div (by fun_prop) (by fun_prop) one_add_two_mul_ne_zero

private theorem coe_moebius (z : Circle) :
    (moebius z : ℂ) = (2 + (z : ℂ)) / (1 + 2 * (z : ℂ)) := rfl

private theorem re_moebius_mul_pos (z : Circle) :
    0 < ((moebius z : ℂ) * conj ((z ^ (-1 : ℤ) : Circle) : ℂ)).re := by
  have hd := one_add_two_mul_ne_zero z
  have h1 : (z : ℂ) * conj (z : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hn : (Complex.normSq (1 + 2 * (z : ℂ)) : ℂ)
      = (1 + 2 * (z : ℂ)) * (conj (z : ℂ) * (2 + (z : ℂ))) := by
    rw [← Complex.mul_conj, ← conj_two_add z, map_mul, Complex.conj_conj, conj_two_add]
  have e : (moebius z : ℂ) * conj ((z ^ (-1 : ℤ) : Circle) : ℂ)
      = (2 + (z : ℂ)) ^ 2 / (Complex.normSq (1 + 2 * (z : ℂ)) : ℂ) := by
    have h0 : (Complex.normSq (1 + 2 * (z : ℂ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Complex.normSq_pos.2 hd).ne'
    rw [zpow_neg_one, Circle.coe_inv_eq_conj, Complex.conj_conj, coe_moebius,
      div_mul_eq_mul_div, div_eq_div_iff hd h0, hn]
    linear_combination ((2 + (z : ℂ)) ^ 2 * (1 + 2 * (z : ℂ))) * h1
  rw [e, Complex.div_ofReal_re]
  refine div_pos ?_ (Complex.normSq_pos.2 hd)
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [sq, Complex.mul_re]
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, zero_add]
  nlinarith [sq_nonneg ((z : ℂ).re + 1)]

private theorem circleDegree_moebius : moebius.circleDegree = -1 := by
  rw [circleDegree_eq_of_re_pos moebius ⟨(· ^ (-1 : ℤ)), continuous_zpow _⟩ re_moebius_mul_pos,
    ContinuousMap.circleDegree_zpow]

private theorem moebius_iterate_identity (z : Circle) (m : ℕ) :
    3 ^ m * ((moebius^[m] z : ℂ) - 1) * ((z : ℂ) + 1)
      = (-1) ^ m * ((z : ℂ) - 1) * ((moebius^[m] z : ℂ) + 1) := by
  induction m with
  | zero => simp [mul_comm]
  | succ n ih =>
    rw [iterate_succ_apply', coe_moebius]
    have hd := one_add_two_mul_ne_zero (moebius^[n] z)
    generalize (moebius^[n] z : ℂ) = w at ih hd ⊢
    field_simp
    linear_combination (-3 : ℂ) * ih

private theorem eq_one_or_of_moebius_iterate {m : ℕ} (hm : 0 < m) {z : Circle}
    (h : moebius^[m] z = z) : z = 1 ∨ (z : ℂ) = -1 := by
  have e := moebius_iterate_identity z m
  rw [h] at e
  have e' : ((3 : ℂ) ^ m - (-1) ^ m) * (((z : ℂ) - 1) * ((z : ℂ) + 1)) = 0 := by
    linear_combination e
  have h3 : (3 : ℂ) ^ m - (-1) ^ m ≠ 0 := by
    intro h0
    have := congrArg norm (sub_eq_zero.1 h0)
    rw [norm_pow, norm_pow, norm_neg, norm_one, one_pow, RCLike.norm_ofNat,
      pow_eq_one_iff_of_nonneg (by norm_num) hm.ne'] at this
    norm_num at this
  rcases mul_eq_zero.1 ((mul_eq_zero.1 e').resolve_left h3) with h1 | h1
  · exact Or.inl (Circle.ext (by simpa using sub_eq_zero.1 h1))
  · exact Or.inr (eq_neg_of_add_eq_zero_left h1)

private theorem moebius_fixed {m : ℕ} (hm : 0 < m) {z : Circle} (h : moebius^[m] z = z) :
    moebius z = z := by
  refine Circle.ext ?_
  rw [coe_moebius, div_eq_iff (one_add_two_mul_ne_zero z)]
  rcases eq_one_or_of_moebius_iterate hm h with rfl | h1
  · rw [Circle.coe_one]; ring
  · rw [h1]; ring

private theorem hasDerivAt_moebius {w : ℂ} (hw : 1 + 2 * w ≠ 0) :
    HasDerivAt (fun x : ℂ => (2 + x) / (1 + 2 * x)) (-3 / (1 + 2 * w) ^ 2) w := by
  have h := ((hasDerivAt_id w).const_add 2).div
    (((hasDerivAt_id w).const_mul 2).const_add 1) hw
  refine h.congr_deriv ?_
  simp only [id]
  ring

private theorem deriv_moebius_iterate_ne_one {m : ℕ} (hm : 0 < m) {w a : ℂ}
    (hfix : (2 + w) / (1 + 2 * w) = w) (hw : 1 + 2 * w ≠ 0) (ha : -3 / (1 + 2 * w) ^ 2 = a)
    (hn : ‖a‖ ≠ 1) : deriv (fun x : ℂ => (2 + x) / (1 + 2 * x))^[m] w ≠ 1 := by
  rw [((hasDerivAt_moebius hw).iterate w hfix m).deriv, ha]
  intro h
  have := congrArg norm h
  rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne'] at this
  exact hn this

private theorem isTransversal_moebius : IsTransversal (𝓡 1) moebius := by
  refine isTransversal_circle (G := fun x => (2 + x) / (1 + 2 * x)) coe_moebius
    (fun z => ?_) fun m hm z h => ?_
  · exact (contDiffAt_const.add contDiffAt_id).div
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (one_add_two_mul_ne_zero z)
  rcases eq_one_or_of_moebius_iterate hm h with rfl | h1
  · rw [Circle.coe_one]
    refine deriv_moebius_iterate_ne_one (a := -1 / 3) hm ?_ ?_ ?_ ?_ <;> norm_num
  · rw [h1]
    refine deriv_moebius_iterate_ne_one (a := -3) hm ?_ ?_ ?_ ?_ <;> norm_num

/-- The map `z ↦ (2 + z) / (1 + 2 z)`, of degree `-1`: its only periodic points are the fixed points
`1` and `-1`, with derivatives `-1/3` and `-3`. -/
theorem exists_circle_map_neg_one : ∃ g : C(Circle, Circle), IsTransversal (𝓡 1) g ∧
    homologyMap g 1 = -LinearMap.id ∧ periods g = {1} := by
  refine ⟨moebius, isTransversal_moebius, ?_, ?_⟩
  · rw [homologyMap_circle, circleDegree_moebius, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
  · refine periods_eq_singleton_one (a := 1) (Circle.ext ?_) fun m hm x hx => moebius_fixed hm hx
    rw [coe_moebius, Circle.coe_one]
    norm_num

end TP
