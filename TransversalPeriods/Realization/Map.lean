/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Planar.Gauge

/-!
# An explicit map of the disc with two holes for every integer matrix

See `blueprint/M15_Realization.md`, (ii), (iii).
-/

public section

namespace TP

open Set
open scoped Topology

/-- The `C¹` step from `0` to `1` on `[0, 1]`. -/
@[expose] noncomputable def step (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if 1 ≤ x then 1 else 3 * x ^ 2 - 2 * x ^ 3

/-- `turn n x = exp (2 π i n x)`: `n` turns of the unit circle for `x ∈ [0, 1]`. -/
@[expose] noncomputable def turn (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * (n * x) * Complex.I)

/-- The turns about the hole at `1`. -/
@[expose] noncomputable def turnsRight (A : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) : ℂ :=
  if 1 < z.re then turn (A 0 0) (step (4 * z.im + 1))
  else if z.re < -1 then turn (-A 0 1) (step (4 * z.im + 1)) else 1

/-- The turns about the hole at `-1`. -/
@[expose] noncomputable def turnsLeft (A : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) : ℂ :=
  if 1 < z.re then turn (A 1 0) (step (4 * z.im))
  else if z.re < -1 then turn (-A 1 1) (step (4 * z.im)) else 1

/-- The map whose restriction to the disc with two holes acts on `H_1` as the matrix `A`.  At every
point one of the two terms is `1`, so its values are in the figure eight.  In general it is not
continuous on `ℂ`. -/
@[expose] noncomputable def planarMap (A : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) : ℂ :=
  turnsLeft A z - turnsRight A z

private lemma step_of_nonpos {x : ℝ} (h : x ≤ 0) : step x = 0 := ite_eq_left h

private lemma step_of_one_le {x : ℝ} (h : 1 ≤ x) : step x = 1 := by
  rw [step, ite_eq_right (by linarith), ite_eq_left h]

private lemma step_of_mem {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    step x = 3 * x ^ 2 - 2 * x ^ 3 := by
  unfold step
  split_ifs with a b
  · obtain rfl : x = 0 := le_antisymm a h₀
    norm_num
  · obtain rfl : x = 1 := le_antisymm h₁ b
    norm_num
  · rfl

private lemma hasDerivAt_cubic (x : ℝ) :
    HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) (6 * (x * (1 - x))) x := by
  refine (((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)).congr_deriv ?_
  push_cast
  ring

private lemma hasDerivAt_step_zero : HasDerivAt step 0 0 := by
  have hl : HasDerivWithinAt step 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr (fun y hy => step_of_nonpos hy)
      (step_of_nonpos le_rfl)
  have hr : HasDerivWithinAt step 0 (Ici 0) 0 := by
    have h := (hasDerivAt_cubic 0).hasDerivWithinAt (s := Ici 0)
    rw [zero_mul, mul_zero] at h
    refine h.congr_of_eventuallyEq ?_ (by rw [step_of_nonpos le_rfl]; norm_num)
    filter_upwards [Ico_mem_nhdsGE (zero_lt_one' ℝ)] with y hy
    exact step_of_mem hy.1 hy.2.le
  simpa [Iic_union_Ici] using hl.union hr

private lemma hasDerivAt_step_one : HasDerivAt step 0 1 := by
  have hr : HasDerivWithinAt step 0 (Ici 1) 1 :=
    (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr (fun y hy => step_of_one_le hy)
      (step_of_one_le le_rfl)
  have hl : HasDerivWithinAt step 0 (Iic 1) 1 := by
    have h := (hasDerivAt_cubic 1).hasDerivWithinAt (s := Iic 1)
    rw [sub_self, mul_zero, mul_zero] at h
    refine h.congr_of_eventuallyEq ?_ (by rw [step_of_one_le le_rfl]; norm_num)
    filter_upwards [Ioc_mem_nhdsLE (zero_lt_one' ℝ)] with y hy
    exact step_of_mem hy.1.le hy.2
  simpa [Iic_union_Ici] using hl.union hr

private lemma hasDerivAt_step (x : ℝ) : HasDerivAt step (6 * max 0 (x * (1 - x))) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_left (by nlinarith), mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy using step_of_nonpos (le_of_lt hy)
  · simpa using hasDerivAt_step_zero
  rcases lt_trichotomy x 1 with h1 | rfl | h1
  · rw [max_eq_right (by nlinarith)]
    refine (hasDerivAt_cubic x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h h1] with y hy using step_of_mem hy.1.le hy.2.le
  · simpa using hasDerivAt_step_one
  · rw [max_eq_left (by nlinarith), mul_zero]
    refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h1] with y hy using step_of_one_le (le_of_lt hy)

private lemma contDiff_step : ContDiff ℝ 1 step := by
  refine contDiff_one_iff_deriv.2 ⟨fun x => (hasDerivAt_step x).differentiableAt, ?_⟩
  rw [funext fun x => (hasDerivAt_step x).deriv]
  fun_prop

/-- The step is continuous. -/
theorem continuous_step : Continuous step := contDiff_step.continuous

private lemma turn_eq (n : ℤ) (x : ℝ) :
    turn n x = Complex.exp ((2 * Real.pi * (n * x) : ℝ) * Complex.I) := by
  simp [turn]

private lemma norm_turn (n : ℤ) (x : ℝ) : ‖turn n x‖ = 1 := by
  rw [turn_eq, Complex.norm_exp_ofReal_mul_I]

private lemma turn_re (n : ℤ) (x : ℝ) : (turn n x).re = Real.cos (2 * Real.pi * (n * x)) := by
  rw [turn_eq, Complex.exp_ofReal_mul_I_re]

private lemma turn_im (n : ℤ) (x : ℝ) : (turn n x).im = Real.sin (2 * Real.pi * (n * x)) := by
  rw [turn_eq, Complex.exp_ofReal_mul_I_im]

private lemma turn_int_zero (x : ℝ) : turn 0 x = 1 := by simp [turn]

/-- No turn at `x = 0`. -/
theorem turn_zero (n : ℤ) : turn n 0 = 1 := by simp [turn]

/-- `n` full turns at `x = 1`. -/
theorem turn_one (n : ℤ) : turn n 1 = 1 := by
  rw [turn, ← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

private lemma turn_step_of_nonpos (n : ℤ) {t : ℝ} (h : t ≤ 0) : turn n (step t) = 1 := by
  rw [step_of_nonpos h, turn_zero]

private lemma turn_step_of_one_le (n : ℤ) {t : ℝ} (h : 1 ≤ t) : turn n (step t) = 1 := by
  rw [step_of_one_le h, turn_one]

private lemma hasDerivAt_turn_step (n : ℤ) (c y : ℝ) :
    HasDerivAt (fun y => turn n (step (4 * y + c)))
      (turn n (step (4 * y + c)) * (2 * Real.pi * n * Complex.I) *
        (24 * max 0 ((4 * y + c) * (1 - (4 * y + c))) : ℝ)) y := by
  have h1 : HasDerivAt (fun y : ℝ => 4 * y + c) 4 y := by
    simpa using ((hasDerivAt_id y).const_mul 4).add_const c
  have h2 := ((hasDerivAt_step (4 * y + c)).comp y h1).ofReal_comp
  have h3 := ((h2.const_mul (2 * Real.pi * n * Complex.I)).cexp)
  refine (h3.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [turn, Function.comp_apply]
    ring_nf
  · simp only [turn, Function.comp_apply]
    push_cast
    ring_nf

private lemma contDiff_turn_step (n : ℤ) (c : ℝ) :
    ContDiff ℝ 1 (fun y => turn n (step (4 * y + c))) := by
  have h : ContDiff ℝ 1 (fun y : ℝ => step (4 * y + c)) := contDiff_step.comp (by fun_prop)
  have h' : ContDiff ℝ 1 (fun y : ℝ => (step (4 * y + c) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h
  unfold turn
  exact (contDiff_const.mul (contDiff_const.mul h')
    |>.mul contDiff_const).cexp

theorem norm_turnsRight (A : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) : ‖turnsRight A z‖ = 1 := by
  unfold turnsRight
  split_ifs <;> simp [norm_turn]

theorem norm_turnsLeft (A : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) : ‖turnsLeft A z‖ = 1 := by
  unfold turnsLeft
  split_ifs <;> simp [norm_turn]

theorem turnsRight_eq_one_or (A : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) :
    turnsRight A z = 1 ∨ turnsLeft A z = 1 := by
  rcases le_total z.im 0 with h | h
  · right
    unfold turnsLeft
    split_ifs <;> first | rfl | exact turn_step_of_nonpos _ (by linarith)
  · left
    unfold turnsRight
    split_ifs <;> first | rfl | exact turn_step_of_one_le _ (by linarith)

theorem planarMap_mem_figureEight (A : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) :
    planarMap A z ∈ figureEight := by
  rcases turnsRight_eq_one_or A z with h | h
  · right
    rw [planarMap, h, sub_add_cancel, norm_turnsLeft]
  · left
    rw [planarMap, h, sub_sub_cancel_left, norm_neg, norm_turnsRight]

/-- Away from the two strips `1 ≤ |Re z|`, `|Im z| ≤ 1 / 4`, both terms are `1`. -/
private lemma turns_eq_one (A : Matrix (Fin 2) (Fin 2) ℤ) {z : ℂ}
    (h : |z.re| < 1 ∨ 1 / 4 < |z.im|) : turnsRight A z = 1 ∧ turnsLeft A z = 1 := by
  unfold turnsRight turnsLeft
  rcases h with h | h
  · obtain ⟨h1, h2⟩ := abs_lt.1 h
    simp [not_lt.2 h1.le, not_lt.2 h2.le]
  rcases lt_abs.1 h with h | h
  · constructor <;> split_ifs <;>
      first | rfl | exact turn_step_of_one_le _ (by linarith)
  · constructor <;> split_ifs <;>
      first | rfl | exact turn_step_of_nonpos _ (by linarith)

private lemma eventually_flat {z : ℂ} (h : |z.re| < 1 ∨ 1 / 4 < |z.im|) :
    ∀ᶠ w in 𝓝 z, |w.re| < 1 ∨ 1 / 4 < |w.im| := by
  have h1 : IsOpen {w : ℂ | |w.re| < 1} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {w : ℂ | 1 / 4 < |w.im|} := isOpen_lt continuous_const (by fun_prop)
  exact (h1.union h2).mem_nhds h

private lemma abs_im_of_abs_re_eq_one {z : ℂ} (hz : z ∈ holedDisc) (h : |z.re| = 1) :
    1 / 2 ≤ |z.im| := by
  rcases (abs_eq zero_le_one).1 h with h | h
  · have e : z - 1 = z.im * Complex.I := by apply Complex.ext <;> simp [h]
    simpa [e] using hz.2.1
  · have e : z + 1 = z.im * Complex.I := by apply Complex.ext <;> simp [h]
    simpa [e] using hz.2.2

/-- Near a point of the disc with two holes both terms depend only on the height. -/
private lemma exists_turns_eventuallyEq (A : Matrix (Fin 2) (Fin 2) ℤ) {z : ℂ}
    (hz : z ∈ holedDisc) : ∃ m n : ℤ,
      turnsLeft A =ᶠ[𝓝 z] (fun w => turn m (step (4 * w.im))) ∧
      turnsRight A =ᶠ[𝓝 z] (fun w => turn n (step (4 * w.im + 1))) := by
  by_cases hflat : |z.re| < 1 ∨ 1 / 4 < |z.im|
  · refine ⟨0, 0, ?_, ?_⟩ <;> filter_upwards [eventually_flat hflat] with w hw
    · rw [turn_int_zero, (turns_eq_one A hw).2]
    · rw [turn_int_zero, (turns_eq_one A hw).1]
  rw [not_or, not_lt, not_lt] at hflat
  have hne : |z.re| ≠ 1 := fun h => by
    linarith [abs_im_of_abs_re_eq_one hz h, hflat.2]
  rcases lt_abs.1 (lt_of_le_of_ne hflat.1 hne.symm) with h | h
  · refine ⟨A 1 0, A 0 0, ?_, ?_⟩ <;>
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h] with w hw
    · exact ite_eq_left hw
    · exact ite_eq_left hw
  · have h' : z.re < -1 := by linarith
    refine ⟨-A 1 1, -A 0 1, ?_, ?_⟩ <;>
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h'] with w hw
    · have hw' : w.re < -1 := hw
      rw [turnsLeft, ite_eq_right (by linarith), ite_eq_left hw']
    · have hw' : w.re < -1 := hw
      rw [turnsRight, ite_eq_right (by linarith), ite_eq_left hw']

theorem continuousOn_turnsRight (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ContinuousOn (turnsRight A) holedDisc := by
  intro z hz
  obtain ⟨-, n, -, h⟩ := exists_turns_eventuallyEq A hz
  have hc : Continuous fun w : ℂ => turn n (step (4 * w.im + 1)) :=
    (contDiff_turn_step n 1).continuous.comp Complex.continuous_im
  exact (hc.continuousAt.congr h.symm).continuousWithinAt

theorem continuousOn_turnsLeft (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ContinuousOn (turnsLeft A) holedDisc := by
  intro z hz
  obtain ⟨m, -, h, -⟩ := exists_turns_eventuallyEq A hz
  have hc : Continuous fun w : ℂ => turn m (step (4 * w.im)) := by
    have := (contDiff_turn_step m 0).continuous.comp Complex.continuous_im
    simpa only [add_zero, Function.comp_def] using this
  exact (hc.continuousAt.congr h.symm).continuousWithinAt

theorem contDiffAt_planarMap (A : Matrix (Fin 2) (Fin 2) ℤ) {z : ℂ} (hz : z ∈ holedDisc) :
    ContDiffAt ℝ 1 (planarMap A) z := by
  obtain ⟨m, n, hm, hn⟩ := exists_turns_eventuallyEq A hz
  have hG : ContDiff ℝ 1 fun y => turn m (step (4 * y + 0)) - turn n (step (4 * y + 1)) :=
    (contDiff_turn_step m 0).sub (contDiff_turn_step n 1)
  refine (hG.comp Complex.imCLM.contDiff).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hm, hn] with w h1 h2
  simp [planarMap, h1, h2]

/-- The derivative of `planarMap A` in the direction `i`. -/
noncomputable def slope (A : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) : ℂ :=
  fderiv ℝ (planarMap A) z Complex.I

/-- The derivative at `y` of `y ↦ turn n (step (4 y + c))`. -/
private noncomputable def rate (n : ℤ) (c y : ℝ) : ℂ :=
  turn n (step (4 * y + c)) * (2 * Real.pi * n * Complex.I) *
    (24 * max 0 ((4 * y + c) * (1 - (4 * y + c))) : ℝ)

private lemma hasFDerivAt_planarMap (A : Matrix (Fin 2) (Fin 2) ℤ) {z : ℂ} {m n : ℤ}
    (hm : turnsLeft A =ᶠ[𝓝 z] (fun w => turn m (step (4 * w.im))))
    (hn : turnsRight A =ᶠ[𝓝 z] (fun w => turn n (step (4 * w.im + 1)))) :
    HasFDerivAt (planarMap A) (Complex.imCLM.smulRight (rate m 0 z.im - rate n 1 z.im)) z := by
  have hG := (hasDerivAt_turn_step m 0 z.im).sub (hasDerivAt_turn_step n 1 z.im)
  have h := hG.hasFDerivAt.comp z (Complex.imCLM.hasFDerivAt (x := z))
  refine (h.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [hm, hn] with w h1 h2
    simp [planarMap, h1, h2]
  · ext v
    simp [rate]

/-- `planarMap A` depends only on `Im z`, near every point of the disc with two holes. -/
theorem fderiv_planarMap_apply (A : Matrix (Fin 2) (Fin 2) ℤ) {z : ℂ} (hz : z ∈ holedDisc)
    (v : ℂ) : fderiv ℝ (planarMap A) z v = v.im * slope A z := by
  obtain ⟨m, n, hm, hn⟩ := exists_turns_eventuallyEq A hz
  have h := (hasFDerivAt_planarMap A hm hn).fderiv
  simp [slope, h]

private lemma slope_eq_zero_of_flat (A : Matrix (Fin 2) (Fin 2) ℤ) {w : ℂ}
    (h : |w.re| < 1 ∨ 1 / 4 < |w.im|) : slope A w = 0 := by
  have h0 : planarMap A =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [eventually_flat h] with v hv
    simp [planarMap, turns_eq_one A hv]
  simp [slope, h0.fderiv_eq]

private lemma quarter_le_of_cos_nonpos {t : ℝ} (ht : 0 ≤ t)
    (h : Real.cos (2 * Real.pi * t) ≤ 0) : 1 / 4 ≤ t := by
  by_contra! hc
  have hp := Real.pi_pos
  have : 0 < Real.cos (2 * Real.pi * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  linarith

private lemma half_le_abs_mul_deriv_step {k : ℤ} {τ : ℝ} (h₀ : 0 < τ) (h₁ : τ < 1)
    (hc : Real.cos (2 * Real.pi * (k * step τ)) ≤ 0) :
    1 / 2 ≤ |(k : ℝ)| * (6 * (τ * (1 - τ))) := by
  have hs : step τ = 3 * τ ^ 2 - 2 * τ ^ 3 := step_of_mem h₀.le h₁.le
  have hs0 : 0 ≤ step τ := by rw [hs]; nlinarith [mul_pos h₀ h₀]
  have hs1 : 0 ≤ 1 - step τ := by
    rw [hs]; nlinarith [mul_nonneg (sq_nonneg (1 - τ)) (by linarith : 0 ≤ 1 + 2 * τ)]
  have hc' : Real.cos (2 * Real.pi * (|(k : ℝ)| * step τ)) ≤ 0 := by
    rcases abs_choice (k : ℝ) with e | e <;> rw [e]
    · exact hc
    · rwa [neg_mul, mul_neg, Real.cos_neg]
  have hx : 1 / 4 ≤ |(k : ℝ)| * step τ :=
    quarter_le_of_cos_nonpos (mul_nonneg (abs_nonneg _) hs0) hc'
  have hy : 1 / 4 ≤ |(k : ℝ)| * (1 - step τ) := by
    refine quarter_le_of_cos_nonpos (mul_nonneg (abs_nonneg _) hs1) ?_
    have e : 2 * Real.pi * (|(k : ℝ)| * (1 - step τ)) =
        (|k| : ℤ) * (2 * Real.pi) - 2 * Real.pi * (|(k : ℝ)| * step τ) := by
      push_cast; ring
    rwa [e, Real.cos_int_mul_two_pi_sub]
  rcases le_total τ (1 / 2) with h | h
  · have : step τ ≤ 3 * (τ * (1 - τ)) := by
      rw [hs]; nlinarith [mul_nonneg h₀.le (mul_nonneg h₀.le h₀.le),
        mul_nonneg h₀.le (by linarith : 0 ≤ 1 - 2 * τ)]
    nlinarith [mul_le_mul_of_nonneg_left this (abs_nonneg (k : ℝ))]
  · have : 1 - step τ ≤ 3 * (τ * (1 - τ)) := by
      have h' : 0 ≤ 1 - τ := by linarith
      rw [hs]; nlinarith [mul_nonneg h' (mul_nonneg h' h'),
        mul_nonneg h' (by linarith : 0 ≤ 2 * τ - 1)]
    nlinarith [mul_le_mul_of_nonneg_left this (abs_nonneg (k : ℝ))]

private lemma one_lt_abs_im_rate {k : ℤ} {c y : ℝ}
    (hc : Real.cos (2 * Real.pi * (k * step (4 * y + c))) ≤ 0)
    (hs : |Real.sin (2 * Real.pi * (k * step (4 * y + c)))| ≤ 1 / 4) :
    1 < |(rate k c y).im| := by
  set τ := 4 * y + c with hτ
  have h₀ : 0 < τ := by
    by_contra! h
    rw [step_of_nonpos h] at hc
    norm_num at hc
  have h₁ : τ < 1 := by
    by_contra! h
    rw [step_of_one_le h, mul_one, mul_comm, Real.cos_int_mul_two_pi] at hc
    norm_num at hc
  have hk := half_le_abs_mul_deriv_step h₀ h₁ hc
  have hcos : 1 / 2 ≤ |Real.cos (2 * Real.pi * (k * step τ))| := by
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * (k * step τ))
    rw [← sq_abs (Real.sin _), ← sq_abs (Real.cos _)] at this
    nlinarith [abs_nonneg (Real.sin (2 * Real.pi * (k * step τ))),
      abs_nonneg (Real.cos (2 * Real.pi * (k * step τ)))]
  have hpos : 0 < τ * (1 - τ) := mul_pos h₀ (by linarith)
  have e : (rate k c y).im = 8 * Real.pi * (k * (6 * (τ * (1 - τ)))) *
      Real.cos (2 * Real.pi * (k * step τ)) := by
    rw [rate, ← hτ, max_eq_right hpos.le, Complex.im_mul_ofReal, ← turn_re]
    simp [Complex.mul_im, Complex.mul_re]
    ring
  rw [e, abs_mul, abs_mul, abs_mul (k : ℝ), abs_of_pos (by positivity : 0 < 8 * Real.pi),
    abs_of_pos (by positivity : 0 < 6 * (τ * (1 - τ)))]
  have hπ := Real.pi_gt_three
  have h12 : 12 ≤ 8 * Real.pi * (|(k : ℝ)| * (6 * (τ * (1 - τ)))) := by
    nlinarith [mul_le_mul hπ.le hk (by norm_num) Real.pi_pos.le]
  nlinarith [mul_le_mul h12 hcos (by norm_num) (by positivity)]

private lemma one_lt_abs_im_rate_of_turn {k : ℤ} {c y : ℝ} {w : ℂ}
    (hw : w = turn k (step (4 * y + c)) - 1 ∨ w = 1 - turn k (step (4 * y + c)))
    (hre : 1 ≤ |w.re|) (him : |w.im| ≤ 1 / 4) : 1 < |(rate k c y).im| := by
  have hle := Real.cos_le_one (2 * Real.pi * (k * step (4 * y + c)))
  have key : |w.re| = 1 - Real.cos (2 * Real.pi * (k * step (4 * y + c))) ∧
      |w.im| = |Real.sin (2 * Real.pi * (k * step (4 * y + c)))| := by
    rcases hw with rfl | rfl
    · rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, turn_re,
        turn_im, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact ⟨rfl, rfl⟩
    · rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub, turn_re,
        turn_im, abs_neg, abs_of_nonneg (by linarith)]
      exact ⟨rfl, rfl⟩
  exact one_lt_abs_im_rate (by linarith [key.1]) (key.2 ▸ him)

/-- Expansion: if the derivative does not vanish at the image of `z`, then the vertical derivative
at `z` of the height is `0` or has absolute value greater than `1`. -/
theorem im_slope_eq_zero_or (A : Matrix (Fin 2) (Fin 2) ℤ) {z : ℂ} (hz : z ∈ holedDisc)
    (h : slope A (planarMap A z) ≠ 0) : (slope A z).im = 0 ∨ 1 < |(slope A z).im| := by
  have hflat : ¬(|(planarMap A z).re| < 1 ∨ 1 / 4 < |(planarMap A z).im|) :=
    fun hf => h (slope_eq_zero_of_flat A hf)
  rw [not_or, not_lt, not_lt] at hflat
  obtain ⟨m, n, hm, hn⟩ := exists_turns_eventuallyEq A hz
  have hs : slope A z = rate m 0 z.im - rate n 1 z.im := by
    simp [slope, (hasFDerivAt_planarMap A hm hn).fderiv]
  have hw : planarMap A z = turn m (step (4 * z.im + 0)) - turn n (step (4 * z.im + 1)) := by
    rw [add_zero, planarMap, hm.eq_of_nhds, hn.eq_of_nhds]
  right
  rcases le_total z.im 0 with hy | hy
  · have h0 : rate m 0 z.im = 0 := by
      rw [rate, max_eq_left (by nlinarith)]
      simp
    rw [turn_step_of_nonpos m (by linarith : 4 * z.im + 0 ≤ 0)] at hw
    rw [hs, h0, zero_sub, Complex.neg_im, abs_neg]
    exact one_lt_abs_im_rate_of_turn (.inr hw) hflat.1 hflat.2
  · have h1 : rate n 1 z.im = 0 := by
      rw [rate, max_eq_left (by nlinarith)]
      simp
    rw [turn_step_of_one_le n (by linarith : 1 ≤ 4 * z.im + 1)] at hw
    rw [hs, h1, sub_zero]
    exact one_lt_abs_im_rate_of_turn (.inl hw) hflat.1 hflat.2

end TP
