/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Realization.Map
public import TransversalPeriods.Topology.CircleDegree
public import TransversalPeriods.Topology.OpenCover
import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# The homology of the disc with two holes and the action of the explicit maps

See `blueprint/M15_Realization.md`, (iv), (v).
-/

public section

namespace TP

open Set CategoryTheory Limits TauCeti ComplexConjugate
open scoped unitInterval

theorem holeCircle_mem (i : Fin 2) (ζ : Circle) :
    (if i = 0 then 1 else -1) + (ζ : ℂ) ∈ holedDisc := by
  have h : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
  have h2 : ‖(2 : ℂ)‖ = 2 := Complex.norm_ofNat 2
  have h3 : ‖(1 : ℂ) + ζ‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, h]; norm_num)
  have h4 : ‖(-1 : ℂ) + ζ‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_neg, norm_one, h]; norm_num)
  have h5 : 1 ≤ ‖(2 : ℂ) + ζ‖ := by
    have := norm_sub_norm_le (2 : ℂ) (-ζ)
    rw [norm_neg, h, h2, sub_neg_eq_add] at this
    linarith
  have h6 : 1 ≤ ‖(-2 : ℂ) + ζ‖ := by
    have := norm_sub_norm_le (2 : ℂ) ζ
    rw [h, h2, norm_sub_rev, show (ζ : ℂ) - 2 = -2 + ζ by ring] at this
    linarith
  rw [holedDisc, mem_ofPred_eq]
  split_ifs
  · rw [add_sub_cancel_left, show (1 : ℂ) + ζ + 1 = 2 + ζ by ring, h]
    exact ⟨by linarith, by norm_num, by linarith⟩
  · rw [show (-1 : ℂ) + ζ - 1 = -2 + ζ by ring, show (-1 : ℂ) + ζ + 1 = ζ by ring, h]
    exact ⟨by linarith, by linarith, by norm_num⟩

/-- The circle of radius `1` about the hole at `1` (`i = 0`) or at `-1` (`i = 1`), counterclockwise,
as a map into the disc with two holes. -/
@[expose] def holeCircle (i : Fin 2) : C(Circle, holedDisc) where
  toFun ζ := ⟨(if i = 0 then 1 else -1) + ζ, holeCircle_mem i ζ⟩
  continuous_toFun := by fun_prop

/-- The linear map `H_1(S¹; ℚ) → H_1(P; ℚ)` induced by `holeCircle i`, `P` the disc with two
holes. -/
@[expose] noncomputable def holeCircleMap (i : Fin 2) :
    Homology Circle 1 →ₗ[ℚ] Homology holedDisc 1 :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).map
    (TopCat.ofHom (holeCircle i))).hom

local notation "push" => homologyHom 1

/-! ### The disc with two holes: homology -/

/-- The direction `f x / ‖f x‖` of a function without zeros. -/
private noncomputable def direction {X : Type*} [TopologicalSpace X] (f : C(X, ℂ))
    (hf : ∀ x, f x ≠ 0) : C(X, Circle) where
  toFun x := ⟨f x / ‖f x‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hf x))])⟩
  continuous_toFun := Continuous.subtype_mk (f.continuous.div
    (Complex.continuous_ofReal.comp f.continuous.norm)
    fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hf x))) _

/-- The plane without a point is homotopy equivalent to the circle. -/
private noncomputable def circleEquivCompl (c : ℂ) :
    ContinuousMap.HomotopyEquiv Circle {z : ℂ | z ≠ c} where
  toFun := ⟨fun ζ => ⟨c + ζ, fun h => Circle.coe_ne_zero ζ (by simp at h)⟩, by fun_prop⟩
  invFun := direction ⟨fun z => (z : ℂ) - c, by fun_prop⟩ fun z => sub_ne_zero.2 z.property
  left_inv := by
    refine (show _ = ContinuousMap.id Circle from ?_) ▸ ContinuousMap.Homotopic.refl _
    refine ContinuousMap.ext fun ζ => Circle.ext ?_
    change (c + ζ - c) / (‖c + ζ - c‖ : ℂ) = ζ
    simp
  right_inv := by
    have pos : ∀ (t : I) (z : {z : ℂ | z ≠ c}),
        0 < (1 - (t : ℝ)) / ‖(z : ℂ) - c‖ + t := by
      intro t z
      have hz : 0 < ‖(z : ℂ) - c‖ := norm_pos_iff.2 (sub_ne_zero.2 z.property)
      rcases t.property.2.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.2 h) hz) t.property.1
      · simp [h]
    have cont : Continuous fun p : I × {z : ℂ | z ≠ c} =>
        c + (((1 - (p.1 : ℝ)) / ‖(p.2 : ℂ) - c‖ + p.1 : ℝ) : ℂ) * ((p.2 : ℂ) - c) := by
      have : Continuous fun p : I × {z : ℂ | z ≠ c} => (1 - (p.1 : ℝ)) / ‖(p.2 : ℂ) - c‖ :=
        Continuous.div (by fun_prop) (by fun_prop)
          fun p => norm_ne_zero_iff.2 (sub_ne_zero.2 p.2.property)
      fun_prop
    refine ⟨⟨⟨fun p => ⟨_, fun h => ?_⟩, cont.subtype_mk _⟩, fun z => ?_, fun z => ?_⟩⟩
    · rw [add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero] at h
      exact h.elim (pos p.1 p.2).ne' (sub_ne_zero.2 p.2.property)
    · apply Subtype.ext
      change c + _ = c + (((z : ℂ) - c) / (‖(z : ℂ) - c‖ : ℂ))
      simp [div_eq_inv_mul]
    · apply Subtype.ext
      simp

/-- `ℂ ∖ {1, -1}` has the homology (1). -/
private theorem hasHomologyOne_puncturedPlane : HasHomologyOne puncturedPlane := by
  have hU : {z : ℂ | z ≠ 1} ∪ {z : ℂ | z ≠ -1} = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases h : z = 1
    · exact Or.inr (show z ≠ -1 by rw [h]; norm_num)
    · exact Or.inl h
  have : ContractibleSpace ↥({z : ℂ | z ≠ 1} ∪ {z : ℂ | z ≠ -1}) := by
    rw [hU]
    exact convex_univ.contractibleSpace univ_nonempty
  exact hasHomologyOne_inter (Y := ℂ) isOpen_ne isOpen_ne
    ⟨0, zero_ne_one, show (0 : ℂ) ≠ -1 by norm_num⟩
    (fun k => isZero_reducedSingularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℚ ℚ) _ k)
    (hasCircleHomology_circle.of_homotopyEquiv (circleEquivCompl 1))
    (hasCircleHomology_circle.of_homotopyEquiv (circleEquivCompl (-1)))

/-- The parameter of the retraction of `ℂ ∖ {1, -1}` onto the disc with two holes. -/
private noncomputable def shrink (z : ℂ) : ℝ := 1 / max 1 (gauge z)

private theorem shrink_bounds (z : ℂ) : 0 ≤ shrink z ∧ shrink z ≤ 1 :=
  ⟨div_nonneg zero_le_one (zero_le_one.trans (le_max_left _ _)),
    (div_le_one (lt_max_of_lt_left one_pos)).2 (le_max_left _ _)⟩

private theorem continuous_shrink : Continuous fun z : puncturedPlane => shrink z :=
  continuous_const.div (continuous_const.max continuousOn_gauge.domRestrict)
    fun _ => (lt_max_of_lt_left one_pos).ne'

private theorem stretch_shrink_mem {z : ℂ} (hz : z ∈ puncturedPlane) :
    stretch z (shrink z) ∈ holedDisc := by
  have h := shrink_bounds z
  rw [mem_holedDisc_iff_gauge]
  refine ⟨stretch_mem hz h.1 (Or.inl h.2), ?_⟩
  rw [gauge_stretch hz h.1 (Or.inl h.2), shrink, one_div_mul_eq_div]
  exact (div_le_one (lt_max_of_lt_left one_pos)).2 (le_max_right _ _)

private theorem continuous_stretch_comp {X : Type*} [TopologicalSpace X] {z : X → ℂ} {s : X → ℝ}
    (hz : Continuous z) (hs : Continuous s) (h : ∀ x, z x ∈ puncturedPlane) :
    Continuous fun x => stretch (z x) (s x) :=
  continuousOn_stretch.comp_continuous (hz.prodMk hs) fun x => ⟨h x, mem_univ _⟩

/-- The disc with two holes is a deformation retract of `ℂ ∖ {1, -1}`. -/
private noncomputable def puncturedEquivHoled :
    ContinuousMap.HomotopyEquiv puncturedPlane holedDisc where
  toFun := ⟨fun z => ⟨stretch z (shrink z), stretch_shrink_mem z.property⟩,
    (continuous_stretch_comp continuous_subtypeVal continuous_shrink
      fun z => z.property).subtype_mk _⟩
  invFun := ⟨fun z => ⟨z, (mem_holedDisc_iff_gauge.1 z.property).1⟩, by fun_prop⟩
  left_inv := by
    have le : ∀ (t : I) (z : ℂ), 0 ≤ (1 - (t : ℝ)) * shrink z + t ∧
        (1 - (t : ℝ)) * shrink z + t ≤ 1 := by
      intro t z
      have h := shrink_bounds z
      have t0 := t.property.1
      have t1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.property.2
      exact ⟨add_nonneg (mul_nonneg t1 h.1) t0, by nlinarith [mul_le_mul_of_nonneg_left h.2 t1]⟩
    have cont : Continuous fun p : I × puncturedPlane =>
        stretch p.2 ((1 - (p.1 : ℝ)) * shrink p.2 + p.1) := by
      have := continuous_shrink.comp (continuous_snd (X := I) (Y := puncturedPlane))
      exact continuous_stretch_comp (by fun_prop) (by fun_prop) fun p => p.2.property
    refine ⟨⟨⟨fun p => ⟨_, stretch_mem p.2.property (le p.1 p.2).1 (Or.inl (le p.1 p.2).2)⟩,
      cont.subtype_mk _⟩, fun z => ?_, fun z => ?_⟩⟩
    · apply Subtype.ext
      change stretch z _ = stretch z (shrink z)
      simp
    · apply Subtype.ext
      simp [stretch_one]
  right_inv := by
    refine (show _ = ContinuousMap.id holedDisc from ?_) ▸ ContinuousMap.Homotopic.refl _
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    have h : shrink z = 1 := by
      rw [shrink, max_eq_left (mem_holedDisc_iff_gauge.1 z.property).2, div_one]
    change stretch z (shrink z) = z
    rw [h, stretch_one]

/-! ### Degrees of circle maps -/

/-- The degree of a circle map given by `n` turns along a parameter that increases by `1`. -/
private theorem circleDegree_eq_of_turn (g : C(Circle, Circle)) (n : ℤ) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (h1 : φ 1 = φ 0 + 1)
    (hg : ∀ t : I, (g (unitToCircle t) : ℂ) = turn n (φ t)) : g.circleDegree = n := by
  have := g.sub_eq_circleDegree_mul (θ := fun t : I => 2 * Real.pi * (n * φ t)) (by fun_prop)
    fun t => by
      refine Circle.ext ?_
      rw [hg, Circle.coe_exp, turn]
      push_cast
      rfl
  simp only [Icc.coe_one, Icc.coe_zero, h1] at this
  have e : (g.circleDegree : ℝ) * (2 * Real.pi) = n * (2 * Real.pi) := by
    rw [← this]
    ring
  exact_mod_cast mul_right_cancel₀ (by positivity) e

private theorem turn_one_sub (n : ℤ) (x : ℝ) : turn n (1 - x) = turn (-n) x := by
  rw [turn, turn, ← mul_one (Complex.exp (2 * Real.pi * (((-n : ℤ) : ℂ) * x) * Complex.I)),
    ← Complex.exp_int_mul_two_pi_mul_I n, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem turn_add_one (n : ℤ) (x : ℝ) : turn n (x + 1) = turn n x := by
  rw [turn, turn, ← mul_one (Complex.exp (2 * Real.pi * ((n : ℂ) * x) * Complex.I)),
    ← Complex.exp_int_mul_two_pi_mul_I n, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem turn_step_eq_one (n : ℤ) {y b : ℝ} (hy : y = 1 ∨ y = -1) (hb : 0 ≤ b)
    (hb1 : b ≤ 1) : turn n (step (4 * y + b)) = 1 := by
  rcases hy with rfl | rfl
  · rw [step, ite_eq_right (by linarith), ite_eq_left (by linarith), turn_one]
  · rw [step, ite_eq_left (by linarith), turn_zero]

private theorem im_eq_of_re_eq_zero {ζ : Circle} (h : (ζ : ℂ).re = 0) :
    (ζ : ℂ).im = 1 ∨ (ζ : ℂ).im = -1 := by
  have := Circle.normSq_coe ζ
  rw [Complex.normSq_apply, h] at this
  exact mul_self_eq_one_iff.1 (by linarith)

private theorem re_unitToCircle (t : I) :
    (unitToCircle t : ℂ).re = Real.cos (2 * Real.pi * t) := by
  rw [unitToCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

private theorem im_unitToCircle (t : I) :
    (unitToCircle t : ℂ).im = Real.sin (2 * Real.pi * t) := by
  rw [unitToCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

private theorem cos_nonneg_of_le {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 4) :
    0 ≤ Real.cos (2 * Real.pi * t) := by
  have := Real.pi_pos
  exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩

private theorem cos_nonpos_of_mem {t : ℝ} (h0 : 1 / 4 ≤ t) (h : t ≤ 3 / 4) :
    Real.cos (2 * Real.pi * t) ≤ 0 := by
  have := Real.pi_pos
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)

private theorem cos_nonneg_of_ge {t : ℝ} (h0 : 3 / 4 ≤ t) (h : t ≤ 1) :
    0 ≤ Real.cos (2 * Real.pi * t) := by
  have := Real.pi_pos
  rw [← Real.cos_sub_two_pi]
  exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩

private theorem sin_quarter : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
  rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]

private theorem sin_three_quarters : Real.sin (2 * Real.pi * (3 / 4)) = -1 := by
  rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_two]

/-- Degree of a map that turns `n` times along the right half of the circle and is `1` on the
left half. -/
private theorem circleDegree_right_arc (g : C(Circle, Circle)) (n : ℤ) {b : ℝ} (hb : 0 ≤ b)
    (hb1 : b ≤ 1) (hg : ∀ ζ : Circle, (g ζ : ℂ) =
      if 0 < (ζ : ℂ).re then turn n (step (4 * (ζ : ℂ).im + b)) else 1) :
    g.circleDegree = n := by
  have pos : ∀ ζ : Circle, 0 ≤ (ζ : ℂ).re → (g ζ : ℂ) = turn n (step (4 * (ζ : ℂ).im + b)) := by
    intro ζ h
    rw [hg]
    split_ifs with h'
    · rfl
    · exact (turn_step_eq_one n (im_eq_of_re_eq_zero (le_antisymm (not_lt.1 h') h)) hb hb1).symm
  let s : ℝ → ℝ := fun t => step (4 * Real.sin (2 * Real.pi * t) + b)
  have hs : Continuous s := continuous_step.comp (by fun_prop)
  have e1 : s (1 / 4) = 1 := by
    simp only [s, sin_quarter, step]
    rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
  have e3 : s (3 / 4) = 0 := by
    simp only [s, sin_three_quarters, step]
    rw [ite_eq_left (by linarith)]
  have e0 : s 1 = s 0 := by simp [s]
  refine circleDegree_eq_of_turn g n
    (fun t => if t ≤ 1 / 4 then s t else if t ≤ 3 / 4 then 1 else s t + 1) ?_ ?_ fun t => ?_
  · refine Continuous.if_le hs (Continuous.if_le continuous_const (hs.add continuous_const)
      continuous_id continuous_const fun t ht => ?_) continuous_id continuous_const fun t ht => ?_
    · rw [ht, e3, zero_add]
    · rw [ht, ite_eq_left (by norm_num), e1]
  · norm_num [e0]
  · split_ifs with h1 h3
    · rw [pos _ (by rw [re_unitToCircle]; exact cos_nonneg_of_le t.property.1 h1), im_unitToCircle]
    · rw [hg, ite_eq_right, turn_one]
      rw [re_unitToCircle]
      exact not_lt.2 (cos_nonpos_of_mem (not_le.1 h1).le h3)
    · rw [pos _ (by rw [re_unitToCircle]; exact cos_nonneg_of_ge (not_le.1 h3).le t.property.2),
        im_unitToCircle, turn_add_one]

/-- Degree of a map that turns `-n` times along the left half of the circle (going down) and is
`1` on the right half. -/
private theorem circleDegree_left_arc (g : C(Circle, Circle)) (n : ℤ) {b : ℝ} (hb : 0 ≤ b)
    (hb1 : b ≤ 1) (hg : ∀ ζ : Circle, (g ζ : ℂ) =
      if (ζ : ℂ).re < 0 then turn (-n) (step (4 * (ζ : ℂ).im + b)) else 1) :
    g.circleDegree = n := by
  have neg : ∀ ζ : Circle, (ζ : ℂ).re ≤ 0 →
      (g ζ : ℂ) = turn (-n) (step (4 * (ζ : ℂ).im + b)) := by
    intro ζ h
    rw [hg]
    split_ifs with h'
    · rfl
    · exact (turn_step_eq_one _ (im_eq_of_re_eq_zero (le_antisymm h (not_lt.1 h'))) hb hb1).symm
  let s : ℝ → ℝ := fun t => 1 - step (4 * Real.sin (2 * Real.pi * t) + b)
  have hs : Continuous s := continuous_const.sub (continuous_step.comp (by fun_prop))
  have e1 : s (1 / 4) = 0 := by
    simp only [s, sin_quarter, step]
    rw [ite_eq_right (by linarith), ite_eq_left (by linarith), sub_self]
  have e3 : s (3 / 4) = 1 := by
    simp only [s, sin_three_quarters, step]
    rw [ite_eq_left (by linarith), sub_zero]
  refine circleDegree_eq_of_turn g n
    (fun t => if t ≤ 1 / 4 then 0 else if t ≤ 3 / 4 then s t else 1) ?_ ?_ fun t => ?_
  · refine Continuous.if_le continuous_const (Continuous.if_le hs continuous_const
      continuous_id continuous_const fun t ht => ?_) continuous_id continuous_const fun t ht => ?_
    · rw [ht, e3]
    · rw [ht, ite_eq_left (by norm_num), e1]
  · norm_num
  · split_ifs with h1 h3
    · rw [hg, ite_eq_right, turn_zero]
      rw [re_unitToCircle]
      exact not_lt.2 (cos_nonneg_of_le t.property.1 h1)
    · rw [neg _ (by rw [re_unitToCircle]; exact cos_nonpos_of_mem (not_le.1 h1).le h3),
        im_unitToCircle, turn_one_sub]
    · rw [hg, ite_eq_right, turn_one]
      rw [re_unitToCircle]
      exact not_lt.2 (cos_nonneg_of_ge (not_le.1 h3).le t.property.2)

/-! ### The two projections of the disc with two holes to the circle -/

private theorem sub_hole_ne_zero (i : Fin 2) (z : holedDisc) :
    (z : ℂ) - (if i = 0 then 1 else -1) ≠ 0 := by
  have h := (mem_holedDisc_iff_gauge.1 z.property).1
  split_ifs
  · exact sub_ne_zero.2 h.1
  · exact sub_ne_zero.2 h.2

/-- `z ↦ (z ∓ 1) / ‖z ∓ 1‖`. -/
private noncomputable def holeProj (i : Fin 2) : C(holedDisc, Circle) :=
  direction ⟨fun z => (z : ℂ) - (if i = 0 then 1 else -1), by fun_prop⟩ (sub_hole_ne_zero i)

/-- A criterion for the degree of a map that factors through `holeProj i`. -/
private theorem circleDegree_holeProj (i : Fin 2) (F : C(Circle, holedDisc))
    (h : C(Circle, Circle))
    (hp : ∀ ζ, 0 < (((F ζ : ℂ) - (if i = 0 then 1 else -1)) * conj (h ζ : ℂ)).re) :
    ((holeProj i).comp F).circleDegree = h.circleDegree := by
  refine circleDegree_eq_of_re_pos _ _ fun ζ => ?_
  change 0 < ((((F ζ : ℂ) - (if i = 0 then 1 else -1)) /
    (‖(F ζ : ℂ) - (if i = 0 then 1 else -1)‖ : ℂ)) * conj (h ζ : ℂ)).re
  rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
  exact div_pos (hp ζ) (norm_pos_iff.2 (sub_hole_ne_zero i (F ζ)))

private theorem circleDegree_holeProj_holeCircle (i j : Fin 2) :
    ((holeProj i).comp (holeCircle j)).circleDegree = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    rw [← ContinuousMap.circleDegree_id]
    refine circleDegree_holeProj i _ _ fun ζ => ?_
    change 0 < (((if i = 0 then 1 else -1) + (ζ : ℂ) - (if i = 0 then 1 else -1)) *
      conj (ζ : ℂ)).re
    rw [add_sub_cancel_left, Complex.mul_conj, Circle.normSq_coe]
    simp
  · let w : Circle := if i = 0 then ⟨-1, mem_sphere_zero_iff_norm.2 (by simp)⟩ else 1
    rw [← ContinuousMap.circleDegree_const w]
    refine circleDegree_holeProj i _ _ fun ζ => ?_
    have h := abs_le.1 ((Complex.abs_re_le_norm (ζ : ℂ)).trans_eq (Circle.norm_coe ζ))
    change 0 < (((if j = 0 then 1 else -1) + (ζ : ℂ) - (if i = 0 then 1 else -1)) *
      conj (w : ℂ)).re
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    · simp [w]
      linarith [h.2]
    · simp [w]
      linarith [h.1]

/-- The coordinates in the basis of the two circles are read off by the two projections. -/
private theorem homologyMap_holeProj_holeCircleMap (i j : Fin 2) (g : Homology Circle 1) :
    push (holeProj i) (holeCircleMap j g) = if i = j then g else 0 := by
  change push (holeProj i) (push (holeCircle j) g) = _
  rw [← homologyHom_comp_apply]
  change homologyMap ((holeProj i).comp (holeCircle j)) 1 g = _
  rw [homologyMap_circle, circleDegree_holeProj_holeCircle]
  split_ifs <;> simp

/-! ### The turns as circle maps -/

private noncomputable def rightTurns (A : Matrix (Fin 2) (Fin 2) ℤ) : C(holedDisc, Circle) where
  toFun z := ⟨turnsRight A z, mem_sphere_zero_iff_norm.2 (norm_turnsRight A z)⟩
  continuous_toFun := (continuousOn_turnsRight A).domRestrict.subtype_mk _

private noncomputable def leftTurns (A : Matrix (Fin 2) (Fin 2) ℤ) : C(holedDisc, Circle) where
  toFun z := ⟨turnsLeft A z, mem_sphere_zero_iff_norm.2 (norm_turnsLeft A z)⟩
  continuous_toFun := (continuousOn_turnsLeft A).domRestrict.subtype_mk _

private theorem circleDegree_rightTurns (A : Matrix (Fin 2) (Fin 2) ℤ) (j : Fin 2) :
    ((rightTurns A).comp (holeCircle j)).circleDegree = A 0 j := by
  have h : ∀ ζ : Circle, -1 ≤ (ζ : ℂ).re ∧ (ζ : ℂ).re ≤ 1 := fun ζ =>
    abs_le.1 ((Complex.abs_re_le_norm (ζ : ℂ)).trans_eq (Circle.norm_coe ζ))
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · refine circleDegree_right_arc _ _ zero_le_one le_rfl fun ζ => ?_
    change turnsRight A (1 + (ζ : ℂ)) = _
    have h' : ¬ 1 + (ζ : ℂ).re < -1 := by linarith [(h ζ).1]
    simp [turnsRight, h']
  · refine circleDegree_left_arc _ _ zero_le_one le_rfl fun ζ => ?_
    change turnsRight A (-1 + (ζ : ℂ)) = _
    have h' : ¬ 1 < -1 + (ζ : ℂ).re := by linarith [(h ζ).2]
    have e : -1 + (ζ : ℂ).re < -1 ↔ (ζ : ℂ).re < 0 := by constructor <;> intro <;> linarith
    simp [turnsRight, h', e]

private theorem circleDegree_leftTurns (A : Matrix (Fin 2) (Fin 2) ℤ) (j : Fin 2) :
    ((leftTurns A).comp (holeCircle j)).circleDegree = A 1 j := by
  have h : ∀ ζ : Circle, -1 ≤ (ζ : ℂ).re ∧ (ζ : ℂ).re ≤ 1 := fun ζ =>
    abs_le.1 ((Complex.abs_re_le_norm (ζ : ℂ)).trans_eq (Circle.norm_coe ζ))
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · refine circleDegree_right_arc _ _ le_rfl zero_le_one fun ζ => ?_
    change turnsLeft A (1 + (ζ : ℂ)) = _
    have h' : ¬ 1 + (ζ : ℂ).re < -1 := by linarith [(h ζ).1]
    simp [turnsLeft, h']
  · refine circleDegree_left_arc _ _ le_rfl zero_le_one fun ζ => ?_
    change turnsLeft A (-1 + (ζ : ℂ)) = _
    have h' : ¬ 1 < -1 + (ζ : ℂ).re := by linarith [(h ζ).2]
    have e : -1 + (ζ : ℂ).re < -1 ↔ (ζ : ℂ).re < 0 := by constructor <;> intro <;> linarith
    simp [turnsLeft, h', e]

private theorem circleDegree_holeProj_planarMap (A : Matrix (Fin 2) (Fin 2) ℤ)
    (f : C(holedDisc, holedDisc)) (hf : ∀ x, (f x : ℂ) = planarMap A x) (i j : Fin 2) :
    ((holeProj i).comp (f.comp (holeCircle j))).circleDegree = A i j := by
  have re_le : ∀ w : ℂ, ‖w‖ = 1 → w.re ≤ 1 := fun w hw => (Complex.re_le_norm w).trans_eq hw
  have sq : ∀ w : ℂ, ‖w‖ = 1 → w * conj w = 1 := fun w hw => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    simp
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · let m : C(Circle, Circle) :=
      ContinuousMap.const Circle ⟨-1, mem_sphere_zero_iff_norm.2 (by simp)⟩
    rw [circleDegree_holeProj 0 _ (m * (rightTurns A).comp (holeCircle j)),
      ContinuousMap.circleDegree_mul, show m.circleDegree = 0 from
        ContinuousMap.circleDegree_const _, zero_add,
      circleDegree_rightTurns]
    intro ζ
    change 0 < (((f (holeCircle j ζ) : ℂ) - 1) *
      conj (-1 * turnsRight A (holeCircle j ζ))).re
    rw [hf, planarMap, map_mul, map_neg, map_one]
    rcases turnsRight_eq_one_or A (holeCircle j ζ) with h | h
    · rw [h, map_one]
      have := re_le _ (norm_turnsLeft A (holeCircle j ζ))
      norm_num
      linarith
    · have e := sq _ (norm_turnsRight A (holeCircle j ζ))
      rw [h]
      ring_nf
      rw [e]
      simp
  · rw [circleDegree_holeProj 1 _ ((leftTurns A).comp (holeCircle j)), circleDegree_leftTurns]
    intro ζ
    change 0 < (((f (holeCircle j ζ) : ℂ) - -1) * conj (turnsLeft A (holeCircle j ζ))).re
    rw [hf, planarMap]
    rcases turnsRight_eq_one_or A (holeCircle j ζ) with h | h
    · rw [h, show ∀ w : ℂ, w - 1 - -1 = w by intro; ring,
        sq _ (norm_turnsLeft A _)]
      simp
    · have := re_le _ (norm_turnsRight A (holeCircle j ζ))
      rw [h, map_one, mul_one]
      norm_num
      linarith

/-- The disc with two holes has the rational homology (1). -/
theorem hasHomologyOne_holedDisc : HasHomologyOne holedDisc :=
  hasHomologyOne_puncturedPlane.of_homotopyEquiv puncturedEquivHoled

/-- The classes of the circles about the two holes are a basis of `H_1`. -/
theorem exists_basis_holeCircle {g : Homology Circle 1} (hg : g ≠ 0) :
    ∃ b : Module.Basis (Fin 2) ℚ (Homology holedDisc 1), ∀ i, b i = holeCircleMap i g := by
  have li : LinearIndependent ℚ fun i => holeCircleMap i g := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have := congrArg (push (holeProj i)) hc
    simp only [map_sum, map_smul, homologyMap_holeProj_holeCircleMap, map_zero, smul_ite,
      smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    exact (smul_eq_zero.1 this).resolve_right hg
  refine ⟨basisOfLinearIndependentOfCardEqFinrank li ?_, fun i => ?_⟩
  · rw [Fintype.card_fin, hasHomologyOne_holedDisc.one]
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The map `planarMap A` acts on `H_1` as the matrix `A`, in the basis of the two circles. -/
theorem toMatrix_homologyMap_of_eq_planarMap (A : Matrix (Fin 2) (Fin 2) ℤ)
    (f : C(holedDisc, holedDisc)) (hf : ∀ x, (f x : ℂ) = planarMap A x)
    {g : Homology Circle 1} (hg : g ≠ 0) (b : Module.Basis (Fin 2) ℚ (Homology holedDisc 1))
    (hb : ∀ i, b i = holeCircleMap i g) :
    LinearMap.toMatrix b b (homologyMap f 1) = A.map (Int.cast : ℤ → ℚ) := by
  have coord : ∀ (i : Fin 2) (x : Homology holedDisc 1),
      push (holeProj i) x = b.repr x i • g := by
    intro i x
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, hb, homologyMap_holeProj_holeCircleMap, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.map_apply]
  refine smul_left_injective ℚ hg (?_ : _ • g = _ • g)
  rw [← coord, hb]
  change push (holeProj i) (push f (push (holeCircle j) g)) = _
  rw [← homologyHom_comp_apply f, ← homologyHom_comp_apply (holeProj i)]
  change homologyMap ((holeProj i).comp (f.comp (holeCircle j))) 1 g = _
  rw [homologyMap_circle, circleDegree_holeProj_planarMap A f hf]
  rfl

end TP
