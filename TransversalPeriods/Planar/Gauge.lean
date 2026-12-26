/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.LowDimTopology.Handlebody.Basic

/-!
# The figure eight as a core of the disc with two holes

On `ℂ ∖ {1, -1}` there are a projection `figProj` onto the figure eight and a continuous function
`gauge ≥ 0`, such that `figProj z + s (z - figProj z)` has gauge `s * gauge z`.  The figure
eight is `{gauge = 0}` and the closed disc with two holes, `holedDisc`, is `{gauge ≤ 1}`.
See `blueprint/M14_Appendix.md`, (i).
-/

public section

namespace TP

open Set

/-- The figure eight `S¹ ∨ S¹` in the plane: the union of the circles of radius `1` about `1` and
`-1`, which meet at `0`. -/
@[expose] def figureEight : Set ℂ := {z | ‖z - 1‖ = 1 ∨ ‖z + 1‖ = 1}

/-- The closed disc with two holes: the disc of radius `3` about `0` without the open discs of
radius `1 / 2` about `1` and `-1`. -/
@[expose] def holedDisc : Set ℂ := {z | ‖z‖ ≤ 3 ∧ 1 / 2 ≤ ‖z - 1‖ ∧ 1 / 2 ≤ ‖z + 1‖}

/-- The disc with two holes is compact. -/
theorem isCompact_holedDisc : IsCompact holedDisc := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le continuous_const (continuous_id.add continuous_const).norm))
  · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 3)).subset fun z hz =>
      mem_closedBall_zero_iff.2 hz.1

/-- The closed solid double torus `(disc with two holes) × [-1, 1] ⊆ ℂ × ℝ`. -/
@[expose] def solidDoubleTorus : Set (ℂ × ℝ) := holedDisc ×ˢ Icc (-1) 1

/-- `holedDisc` is the disc with two holes of Tau Ceti. -/
theorem holedDisc_eq_planarSurface : holedDisc = TauCeti.planarSurface 2 := by
  ext z
  have h0 : ((2 * ((0 : Fin 2) : ℕ) + 1 - (2 : ℕ) : ℝ) : ℂ) = -1 := by norm_num
  have h1 : ((2 * ((1 : Fin 2) : ℕ) + 1 - (2 : ℕ) : ℝ) : ℂ) = 1 := by norm_num
  simp only [TauCeti.mem_planarSurface, TauCeti.planarSurface.holeCenter_def, Fin.forall_fin_two,
    h0, h1, sub_neg_eq_add, holedDisc, mem_ofPred_eq]
  norm_num [and_comm]

/-- `solidDoubleTorus` is the standard handlebody of genus two of Tau Ceti. -/
theorem solidDoubleTorus_eq_handlebody : solidDoubleTorus = TauCeti.handlebody 2 := by
  ext x
  rw [TauCeti.mem_handlebody, ← holedDisc_eq_planarSurface]
  rfl

/-- The plane without the points `1` and `-1`. -/
@[expose] def puncturedPlane : Set ℂ := {z | z ≠ 1 ∧ z ≠ -1}

/-- The projection of `ℂ ∖ {1, -1}` onto the figure eight: radial from `1` and `-1` in the discs of
radius `1` about these points, and radial towards `0` outside them. -/
noncomputable def figProj (z : ℂ) : ℂ :=
  if ‖z - 1‖ ≤ 1 then 1 + (z - 1) / (‖z - 1‖ : ℂ)
  else if ‖z + 1‖ ≤ 1 then -1 + (z + 1) / (‖z + 1‖ : ℂ)
  else ((2 * |z.re| / ‖z‖ ^ 2 : ℝ) : ℂ) * z

/-- The gauge of `ℂ ∖ {1, -1}`: it vanishes on the figure eight and is `1` on the boundary of the
disc with two holes. -/
noncomputable def gauge (z : ℂ) : ℝ :=
  if ‖z - 1‖ ≤ 1 then 2 * (1 - ‖z - 1‖)
  else if ‖z + 1‖ ≤ 1 then 2 * (1 - ‖z + 1‖)
  else (‖z‖ - 2 * |z.re| / ‖z‖) / (3 - 2 * |z.re| / ‖z‖)

/-- The point `figProj z + s (z - figProj z)`. Its gauge is `s * gauge z` if `s ≤ 1` or
`s * gauge z < 2` (`TP.gauge_stretch`). -/
noncomputable def stretch (z : ℂ) (s : ℝ) : ℂ := figProj z + s * (z - figProj z)


private lemma norm_sub_one_sq (z : ℂ) : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 - 2 * z.re + 1 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

private lemma norm_add_one_sq (z : ℂ) : ‖z + 1‖ ^ 2 = ‖z‖ ^ 2 + 2 * z.re + 1 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im]
  ring

private lemma outer_iff (z : ℂ) :
    (1 ≤ ‖z - 1‖ ∧ 1 ≤ ‖z + 1‖) ↔ 2 * |z.re| ≤ ‖z‖ ^ 2 := by
  have h1 := norm_sub_one_sq z
  have h2 := norm_add_one_sq z
  rw [← one_le_sq_iff₀ (norm_nonneg (z - 1)), ← one_le_sq_iff₀ (norm_nonneg (z + 1)), h1, h2]
  rcases abs_cases z.re with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> constructor
  all_goals intro H
  all_goals first
    | exact ⟨by linarith [H], by linarith [H]⟩
    | linarith [H.1, H.2]

private lemma eq_zero_of_both {z : ℂ} (h1 : ‖z - 1‖ ≤ 1) (h2 : ‖z + 1‖ ≤ 1) : z = 0 := by
  have e1 := norm_sub_one_sq z
  have e2 := norm_add_one_sq z
  have l1 := pow_le_one₀ (n := 2) (norm_nonneg (z - 1)) h1
  have l2 := pow_le_one₀ (n := 2) (norm_nonneg (z + 1)) h2
  have : ‖z‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  simpa using this

private lemma cases_region (z : ℂ) :
    ‖z - 1‖ ≤ 1 ∨ ‖z + 1‖ ≤ 1 ∨ (1 ≤ ‖z - 1‖ ∧ 1 ≤ ‖z + 1‖ ∧ z ≠ 0) := by
  by_cases h1 : ‖z - 1‖ ≤ 1
  · exact Or.inl h1
  by_cases h2 : ‖z + 1‖ ≤ 1
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ⟨(not_le.1 h1).le, (not_le.1 h2).le, ?_⟩)
  rintro rfl
  simp at h1

private lemma figProj_right {z : ℂ} (h : ‖z - 1‖ ≤ 1) :
    figProj z = 1 + (z - 1) / (‖z - 1‖ : ℂ) := ite_eq_left h

private lemma gauge_right {z : ℂ} (h : ‖z - 1‖ ≤ 1) : gauge z = 2 * (1 - ‖z - 1‖) := ite_eq_left h

private lemma figProj_zero : figProj 0 = 0 := by
  rw [figProj_right (by simp)]
  simp

private lemma gauge_zero : gauge 0 = 0 := by
  rw [gauge_right (by simp)]
  simp

private lemma norm_neg_sub_one (z : ℂ) : ‖-z - 1‖ = ‖z + 1‖ := by
  rw [← norm_neg (z + 1), neg_add']

private lemma norm_neg_add_one (z : ℂ) : ‖-z + 1‖ = ‖z - 1‖ := by
  rw [← norm_neg (z - 1), neg_sub, neg_add_eq_sub]

private lemma figProj_neg (z : ℂ) : figProj (-z) = -figProj z := by
  by_cases hz : z = 0
  · simp [hz, figProj_zero]
  unfold figProj
  rw [norm_neg_sub_one, norm_neg_add_one, norm_neg, Complex.neg_re, abs_neg]
  by_cases h1 : ‖z - 1‖ ≤ 1
  · have h2 : ¬ ‖z + 1‖ ≤ 1 := fun h2 => hz (eq_zero_of_both h1 h2)
    rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1]
    ring
  by_cases h2 : ‖z + 1‖ ≤ 1
  · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
    ring
  rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]
  ring

private lemma gauge_neg (z : ℂ) : gauge (-z) = gauge z := by
  by_cases hz : z = 0
  · simp [hz]
  unfold gauge
  rw [norm_neg_sub_one, norm_neg_add_one, norm_neg, Complex.neg_re, abs_neg]
  by_cases h1 : ‖z - 1‖ ≤ 1
  · have h2 : ¬ ‖z + 1‖ ≤ 1 := fun h2 => hz (eq_zero_of_both h1 h2)
    rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1]
  by_cases h2 : ‖z + 1‖ ≤ 1
  · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
  rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]

private lemma stretch_neg (z : ℂ) (s : ℝ) : stretch (-z) s = -stretch z s := by
  simp only [stretch, figProj_neg]
  ring

private lemma neg_mem_punctured {z : ℂ} : -z ∈ puncturedPlane ↔ z ∈ puncturedPlane := by
  have key : ∀ w : ℂ, w ∈ puncturedPlane → -w ∈ puncturedPlane := fun w h =>
    ⟨fun e => h.2 (by rw [← e, neg_neg]), fun e => h.1 (neg_inj.1 e)⟩
  exact ⟨fun h => by simpa using key _ h, key z⟩

/-- The formulas of the outer region, which hold also on the two circles. -/
private lemma outer_formulas {z : ℂ} (h1 : 1 ≤ ‖z - 1‖) (h2 : 1 ≤ ‖z + 1‖) (hz : z ≠ 0) :
    figProj z = ((2 * |z.re| / ‖z‖ ^ 2 : ℝ) : ℂ) * z ∧
      gauge z = (‖z‖ - 2 * |z.re| / ‖z‖) / (3 - 2 * |z.re| / ‖z‖) := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have key : ∀ w : ℂ, ‖w‖ ≠ 0 → ‖w - 1‖ = 1 → 1 ≤ ‖w + 1‖ →
      2 * |w.re| = ‖w‖ ^ 2 := by
    intro w _ hw1 hw2
    have e := norm_sub_one_sq w
    rw [hw1] at e
    have := (outer_iff w).1 ⟨hw1.ge, hw2⟩
    linarith [le_abs_self w.re]
  by_cases r1 : ‖z - 1‖ ≤ 1
  · have e := le_antisymm r1 h1
    have k := key z hn e h2
    rw [figProj_right r1, gauge_right r1, e, k, div_self (pow_ne_zero 2 hn),
      show ‖z‖ ^ 2 / ‖z‖ = ‖z‖ by field_simp]
    constructor <;> simp
  by_cases r2 : ‖z + 1‖ ≤ 1
  · have e := le_antisymm r2 h2
    have k := key (-z) (by simpa using hz) (by rwa [norm_neg_sub_one]) (by
      rwa [norm_neg_add_one])
    rw [Complex.neg_re, abs_neg, norm_neg] at k
    have p : figProj z = z := by
      have := figProj_right (z := -z) (by rw [norm_neg_sub_one, e])
      rw [figProj_neg, norm_neg_sub_one, e] at this
      simpa [neg_eq_iff_eq_neg, sub_eq_add_neg] using this
    have q : gauge z = 0 := by
      rw [← gauge_neg, gauge_right (by rw [norm_neg_sub_one, e]), norm_neg_sub_one, e]
      ring
    rw [p, q, k, div_self (pow_ne_zero 2 hn), show ‖z‖ ^ 2 / ‖z‖ = ‖z‖ by field_simp]
    constructor <;> simp
  exact ⟨by rw [figProj, ite_eq_right r1, ite_eq_right r2],
    by rw [gauge, ite_eq_right r1, ite_eq_right r2]⟩

private lemma outer_bounds {z : ℂ} (h : 2 * |z.re| ≤ ‖z‖ ^ 2) (hz : z ≠ 0) :
    0 ≤ 2 * |z.re| / ‖z‖ ∧ 2 * |z.re| / ‖z‖ ≤ ‖z‖ ∧ 2 * |z.re| / ‖z‖ ≤ 2 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hn]
    nlinarith
  · rw [div_le_iff₀ hn]
    linarith [Complex.abs_re_le_norm z]

private lemma outer_small {z : ℂ} (h : 2 * |z.re| ≤ ‖z‖ ^ 2) :
    ‖figProj z‖ ≤ ‖z‖ ∧ 0 ≤ gauge z ∧ gauge z ≤ ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz, figProj_zero, gauge_zero]
  obtain ⟨h1, h2⟩ := (outer_iff z).2 h
  obtain ⟨p, q⟩ := outer_formulas h1 h2 hz
  obtain ⟨a, b, c⟩ := outer_bounds h hz
  have : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine ⟨?_, ?_, ?_⟩
  · rw [p, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc 2 * |z.re| / ‖z‖ ^ 2 * ‖z‖ = 2 * |z.re| / ‖z‖ := by field_simp
      _ ≤ ‖z‖ := b
  · rw [q]
    exact div_nonneg (by linarith) (by linarith)
  · rw [q, div_le_iff₀ (by linarith)]
    nlinarith

private lemma continuousOn_of_regions {β : Type*} [TopologicalSpace β] (f : ℂ → β)
    (h1 : ContinuousOn f ({z | ‖z - 1‖ ≤ 1} ∩ puncturedPlane))
    (h2 : ContinuousOn f ({z | ‖z + 1‖ ≤ 1} ∩ puncturedPlane))
    (h3 : ContinuousOn f ({z | 2 * |z.re| ≤ ‖z‖ ^ 2} ∩ puncturedPlane)) :
    ContinuousOn f puncturedPlane := by
  intro z hz
  have key : ∀ A : Set ℂ, IsClosed A → ContinuousOn f (A ∩ puncturedPlane) →
      ContinuousWithinAt f (A ∩ puncturedPlane) z := by
    intro A hA h
    by_cases hzA : z ∈ A
    · exact h z ⟨hzA, hz⟩
    · exact continuousWithinAt_of_notMem_closure fun hc =>
        hzA (hA.closure_subset (closure_mono inter_subset_left hc))
  have c1 := key _ (isClosed_le (by fun_prop) continuous_const) h1
  have c2 := key _ (isClosed_le (by fun_prop) continuous_const) h2
  have c3 := key _ (isClosed_le (by fun_prop) (by fun_prop)) h3
  refine ((c1.union c2).union c3).mono fun w hw => ?_
  rcases cases_region w with h | h | ⟨a, b, -⟩
  · exact Or.inl (Or.inl ⟨h, hw⟩)
  · exact Or.inl (Or.inr ⟨h, hw⟩)
  · exact Or.inr ⟨(outer_iff w).1 ⟨a, b⟩, hw⟩

private lemma continuousOn_right :
    ContinuousOn figProj ({z | ‖z - 1‖ ≤ 1} ∩ puncturedPlane) ∧
      ContinuousOn gauge ({z | ‖z - 1‖ ≤ 1} ∩ puncturedPlane) := by
  constructor
  · refine ContinuousOn.congr ?_ fun z hz => figProj_right hz.1
    refine continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_)
    simpa [sub_eq_zero] using hz.2.1
  · exact ContinuousOn.congr (f := fun z => 2 * (1 - ‖z - 1‖)) (by fun_prop)
      fun z hz => gauge_right hz.1

private lemma continuousOn_left :
    ContinuousOn figProj ({z | ‖z + 1‖ ≤ 1} ∩ puncturedPlane) ∧
      ContinuousOn gauge ({z | ‖z + 1‖ ≤ 1} ∩ puncturedPlane) := by
  have m : MapsTo (fun z : ℂ => -z) ({z | ‖z + 1‖ ≤ 1} ∩ puncturedPlane)
      ({z | ‖z - 1‖ ≤ 1} ∩ puncturedPlane) := fun z hz =>
    ⟨by simpa only [mem_ofPred_eq, norm_neg_sub_one] using hz.1, neg_mem_punctured.2 hz.2⟩
  constructor
  · refine (continuousOn_right.1.comp continuousOn_neg m).neg.congr fun z _ => ?_
    simp [figProj_neg]
  · refine (continuousOn_right.2.comp continuousOn_neg m).congr fun z _ => ?_
    simp [gauge_neg]

private lemma continuousWithinAt_outer_zero :
    ContinuousWithinAt figProj {z | 2 * |z.re| ≤ ‖z‖ ^ 2} 0 ∧
      ContinuousWithinAt gauge {z | 2 * |z.re| ≤ ‖z‖ ^ 2} 0 := by
  have t : Filter.Tendsto (fun z : ℂ => ‖z‖) (nhdsWithin 0 {z | 2 * |z.re| ≤ ‖z‖ ^ 2})
      (nhds 0) := tendsto_norm_zero.mono_left nhdsWithin_le_nhds
  constructor
  · rw [ContinuousWithinAt, figProj_zero]
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun z hz => ?_) t
    exact (outer_small hz).1
  · rw [ContinuousWithinAt, gauge_zero]
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun z hz => ?_) t
    rw [Real.norm_of_nonneg (outer_small hz).2.1]
    exact (outer_small hz).2.2

private lemma continuousOn_outer :
    ContinuousOn figProj ({z | 2 * |z.re| ≤ ‖z‖ ^ 2} ∩ puncturedPlane) ∧
      ContinuousOn gauge ({z | 2 * |z.re| ≤ ‖z‖ ^ 2} ∩ puncturedPlane) := by
  refine (forall₂_and.1 fun z (hz : z ∈ {z | 2 * |z.re| ≤ ‖z‖ ^ 2} ∩ puncturedPlane) => ?_)
  by_cases h0 : z = 0
  · subst h0
    exact ⟨continuousWithinAt_outer_zero.1.mono inter_subset_left,
      continuousWithinAt_outer_zero.2.mono inter_subset_left⟩
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hd : 3 - 2 * |z.re| / ‖z‖ ≠ 0 := by
    have := (outer_bounds hz.1 h0).2.2
    linarith
  have ev : ∀ᶠ w in nhdsWithin z ({z | 2 * |z.re| ≤ ‖z‖ ^ 2} ∩ puncturedPlane),
      figProj w = ((2 * |w.re| / ‖w‖ ^ 2 : ℝ) : ℂ) * w ∧
        gauge w = (‖w‖ - 2 * |w.re| / ‖w‖) / (3 - 2 * |w.re| / ‖w‖) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)]
      with w hw hw0
    obtain ⟨a, b⟩ := (outer_iff w).2 hw.1
    exact outer_formulas a b hw0
  have e := outer_formulas ((outer_iff z).2 hz.1).1 ((outer_iff z).2 hz.1).2 h0
  constructor
  · refine ContinuousAt.continuousWithinAt ?_ |>.congr_of_eventuallyEq
      (ev.mono fun _ h => h.1) e.1
    refine (Complex.continuous_ofReal.continuousAt.comp ?_).mul continuousAt_id
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 hn)
  · refine ContinuousAt.continuousWithinAt ?_ |>.congr_of_eventuallyEq
      (ev.mono fun _ h => h.2) e.2
    have c : ContinuousAt (fun w : ℂ => 2 * |w.re| / ‖w‖) z :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hn
    exact (continuous_norm.continuousAt.sub c).div (continuousAt_const.sub c) hd

theorem stretch_one (z : ℂ) : stretch z 1 = z := by
  simp [stretch]

theorem stretch_zero (z : ℂ) : stretch z 0 = figProj z := by
  simp [stretch]

theorem continuousOn_figProj : ContinuousOn figProj puncturedPlane := by
  exact continuousOn_of_regions _ continuousOn_right.1 continuousOn_left.1 continuousOn_outer.1

theorem continuousOn_gauge : ContinuousOn gauge puncturedPlane := by
  exact continuousOn_of_regions _ continuousOn_right.2 continuousOn_left.2 continuousOn_outer.2

theorem continuousOn_stretch :
    ContinuousOn (fun p : ℂ × ℝ => stretch p.1 p.2) (puncturedPlane ×ˢ univ) := by
  have h : ContinuousOn (fun p : ℂ × ℝ => figProj p.1) (puncturedPlane ×ˢ univ) :=
    continuousOn_figProj.comp continuousOn_fst fun p hp => hp.1
  exact h.add ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul
    (continuous_fst.continuousOn.sub h))

theorem gauge_nonneg (z : ℂ) : 0 ≤ gauge z := by
  rcases cases_region z with h | h | ⟨a, b, -⟩
  · rw [gauge_right h]
    linarith
  · rw [← gauge_neg, gauge_right (by rwa [norm_neg_sub_one]), norm_neg_sub_one]
    linarith
  · exact (outer_small ((outer_iff z).1 ⟨a, b⟩)).2.1

theorem figureEight_subset_puncturedPlane : figureEight ⊆ puncturedPlane := by
  intro z hz
  constructor <;> rintro rfl <;> norm_num [figureEight] at hz

private lemma gauge_eq_zero_iff_right {z : ℂ} (h : ‖z - 1‖ ≤ 1) :
    gauge z = 0 ↔ z ∈ figureEight := by
  rw [gauge_right h]
  refine ⟨fun e => Or.inl (by linarith), ?_⟩
  rintro (e | e)
  · rw [e]
    ring
  · rw [eq_zero_of_both h e.le]
    simp

private lemma neg_mem_figureEight {z : ℂ} : -z ∈ figureEight ↔ z ∈ figureEight := by
  simp only [figureEight, mem_ofPred_eq, norm_neg_sub_one, norm_neg_add_one]
  exact or_comm

theorem gauge_eq_zero_iff {z : ℂ} : gauge z = 0 ↔ z ∈ figureEight := by
  rcases cases_region z with h | h | ⟨a, b, h0⟩
  · exact gauge_eq_zero_iff_right h
  · rw [← gauge_neg, ← neg_mem_figureEight]
    exact gauge_eq_zero_iff_right (by rwa [norm_neg_sub_one])
  have ho := (outer_iff z).1 ⟨a, b⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hd : 3 - 2 * |z.re| / ‖z‖ ≠ 0 := by
    have := (outer_bounds ho h0).2.2
    linarith
  rw [(outer_formulas a b h0).2, div_eq_zero_iff, or_iff_left hd, sub_eq_zero,
    eq_div_iff hn.ne', ← sq]
  have e1 := norm_sub_one_sq z
  have e2 := norm_add_one_sq z
  simp only [figureEight, mem_ofPred_eq,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg (z - 1)) two_ne_zero,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg (z + 1)) two_ne_zero, e1, e2]
  constructor
  · intro e
    rcases abs_cases z.re with ⟨k, _⟩ | ⟨k, _⟩
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (e | e) <;> linarith [le_abs_self z.re, neg_le_abs z.re]

private lemma figProj_right_mem {z : ℂ} (h : ‖z - 1‖ ≤ 1) (hz : z ≠ 1) :
    figProj z ∈ figureEight := by
  have hn : ‖z - 1‖ ≠ 0 := by simpa [sub_eq_zero] using hz
  left
  rw [figProj_right h, add_sub_cancel_left, norm_div, Complex.norm_real, norm_norm, div_self hn]

private lemma figProj_of_right {z : ℂ} (h : ‖z - 1‖ = 1) : figProj z = z := by
  rw [figProj_right h.le, h]
  simp

theorem figProj_mem {z : ℂ} (hz : z ∈ puncturedPlane) : figProj z ∈ figureEight := by
  rcases cases_region z with h | h | ⟨a, b, h0⟩
  · exact figProj_right_mem h hz.1
  · rw [← neg_mem_figureEight, ← figProj_neg]
    exact figProj_right_mem (by rwa [norm_neg_sub_one]) (neg_mem_punctured.2 hz).1
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  rw [(outer_formulas a b h0).1]
  set t := 2 * |z.re| / ‖z‖ ^ 2 with ht
  have k : t * ‖z‖ ^ 2 = 2 * |z.re| := by
    rw [ht]
    field_simp
  have n : ‖(t : ℂ) * z‖ ^ 2 = t * (2 * |z.re|) := by
    rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, ← k]
    ring
  simp only [figureEight, mem_ofPred_eq,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg ((t : ℂ) * z - 1)) two_ne_zero,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg ((t : ℂ) * z + 1)) two_ne_zero,
    norm_sub_one_sq, norm_add_one_sq, n, Complex.re_ofReal_mul]
  rcases abs_cases z.re with ⟨e, _⟩ | ⟨e, _⟩
  · exact Or.inl (by rw [e]; ring)
  · exact Or.inr (by rw [e]; ring)

theorem figProj_of_mem {z : ℂ} (hz : z ∈ figureEight) : figProj z = z := by
  rcases hz with h | h
  · exact figProj_of_right h
  · have := figProj_of_right (z := -z) (by rwa [norm_neg_sub_one])
    rwa [figProj_neg, neg_inj] at this

private lemma stretch_right {z : ℂ} (h : ‖z - 1‖ ≤ 1) (hz : z ≠ 1) {s : ℝ} (hs : 0 ≤ s)
    (hg : s ≤ 1 ∨ s * gauge z < 2) :
    stretch z s ∈ puncturedPlane ∧ gauge (stretch z s) = s * gauge z := by
  have hr : 0 < ‖z - 1‖ := by simpa [sub_eq_zero] using hz
  rw [gauge_right h] at hg ⊢
  set r := ‖z - 1‖ with hrd
  set ρ := 1 - s * (1 - r) with hρ
  have ρpos : 0 < ρ := by
    rcases hg with hg | hg
    · nlinarith
    · nlinarith
  have ρle : ρ ≤ 1 := by nlinarith
  have hw : stretch z s - 1 = (ρ : ℂ) * ((z - 1) / (r : ℂ)) := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [stretch, figProj_right h, ← hrd, hρ]
    push_cast
    field_simp
    ring
  have nw : ‖stretch z s - 1‖ = ρ := by
    rw [hw, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, ← hrd,
      Real.norm_of_nonneg ρpos.le, Real.norm_of_nonneg hr.le, div_self hr.ne', mul_one]
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, ?_⟩
  · rw [e, sub_self, norm_zero] at nw
    exact ρpos.ne nw
  · rw [e] at nw
    norm_num at nw
    linarith
  · rw [gauge_right (nw.le.trans ρle), nw, hρ]
    ring

private lemma stretch_outer {z : ℂ} (a : 1 ≤ ‖z - 1‖) (b : 1 ≤ ‖z + 1‖) (h0 : z ≠ 0) {s : ℝ}
    (hs : 0 ≤ s) : stretch z s ∈ puncturedPlane ∧ gauge (stretch z s) = s * gauge z := by
  have : 0 < ‖z‖ := norm_pos_iff.2 h0
  have ho := (outer_iff z).1 ⟨a, b⟩
  set c := 2 * |z.re| / ‖z‖ ^ 2 with hc
  have c0 : 0 ≤ c := by positivity
  have c1 : c ≤ 1 := (div_le_one (by positivity)).2 ho
  set l := c + s * (1 - c) with hl
  have lc : c ≤ l := by nlinarith
  have hw : stretch z s = (l : ℂ) * z := by
    rw [stretch, (outer_formulas a b h0).1, ← hc, hl]
    push_cast
    ring
  rcases (c0.trans lc).eq_or_lt with l0 | lpos
  · have s0 : s = 0 := by
      have c00 : c = 0 := le_antisymm (by linarith) c0
      rw [hl, c00] at l0
      linarith
    rw [hw, ← l0, s0]
    norm_num [puncturedPlane, gauge_zero]
  have nw : ‖(l : ℂ) * z‖ = l * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg lpos.le]
  have rw' : |((l : ℂ) * z).re| = l * |z.re| := by
    rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos lpos]
  have ck : c * ‖z‖ ^ 2 = 2 * |z.re| := by
    rw [hc]
    field_simp
  have ow : 2 * |((l : ℂ) * z).re| ≤ ‖(l : ℂ) * z‖ ^ 2 := by
    rw [nw, rw']
    nlinarith [mul_le_mul_of_nonneg_right lc (sq_nonneg ‖z‖), lpos]
  obtain ⟨a', b'⟩ := (outer_iff _).2 ow
  have w0 : (l : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast lpos.ne') h0
  rw [hw]
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, ?_⟩
  · rw [e, sub_self, norm_zero] at a'
    linarith
  · rw [e, neg_add_cancel, norm_zero] at b'
    linarith
  have k : 2 * |((l : ℂ) * z).re| / ‖(l : ℂ) * z‖ = 2 * |z.re| / ‖z‖ := by
    have := lpos.ne'
    rw [nw, rw']
    field_simp
  have e : l * ‖z‖ - 2 * |z.re| / ‖z‖ = s * (‖z‖ - 2 * |z.re| / ‖z‖) := by
    have : 2 * |z.re| / ‖z‖ = c * ‖z‖ := by
      rw [← ck]
      field_simp
    rw [this, hl]
    ring
  rw [(outer_formulas a' b' w0).2, (outer_formulas a b h0).2, k, nw, e, mul_div_assoc]

private lemma stretch_spec {z : ℂ} (hz : z ∈ puncturedPlane) {s : ℝ} (hs : 0 ≤ s)
    (h : s ≤ 1 ∨ s * gauge z < 2) :
    stretch z s ∈ puncturedPlane ∧ gauge (stretch z s) = s * gauge z := by
  rcases cases_region z with r | r | ⟨a, b, h0⟩
  · exact stretch_right r hz.1 hs h
  · have := stretch_right (z := -z) (by rwa [norm_neg_sub_one]) (neg_mem_punctured.2 hz).1 hs
      (by rwa [gauge_neg])
    rwa [stretch_neg, gauge_neg, gauge_neg, neg_mem_punctured] at this
  · exact stretch_outer a b h0 hs

theorem stretch_mem {z : ℂ} (hz : z ∈ puncturedPlane) {s : ℝ} (hs : 0 ≤ s)
    (h : s ≤ 1 ∨ s * gauge z < 2) : stretch z s ∈ puncturedPlane := by
  exact (stretch_spec hz hs h).1

theorem gauge_stretch {z : ℂ} (hz : z ∈ puncturedPlane) {s : ℝ} (hs : 0 ≤ s)
    (h : s ≤ 1 ∨ s * gauge z < 2) : gauge (stretch z s) = s * gauge z := by
  exact (stretch_spec hz hs h).2

private lemma mem_holedDisc_right {z : ℂ} (h : ‖z - 1‖ ≤ 1) :
    z ∈ holedDisc ↔ z ∈ puncturedPlane ∧ gauge z ≤ 1 := by
  rw [gauge_right h]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨⟨?_, ?_⟩, by linarith⟩
    · rintro rfl
      norm_num at h1
    · rintro rfl
      norm_num at h2
  · rintro ⟨-, hg⟩
    have t1 : ‖z‖ ≤ ‖z - 1‖ + 1 := by simpa using norm_add_le (z - 1) 1
    have t2 : (2 : ℝ) ≤ ‖z + 1‖ + ‖z - 1‖ := by
      have := norm_sub_le (z + 1) (z - 1)
      rw [show z + 1 - (z - 1) = 2 by ring] at this
      simpa using this
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma neg_mem_holedDisc {z : ℂ} : -z ∈ holedDisc ↔ z ∈ holedDisc := by
  simp only [holedDisc, mem_ofPred_eq, norm_neg, norm_neg_sub_one, norm_neg_add_one]
  rw [and_comm (a := 1 / 2 ≤ ‖z + 1‖)]

/-- The closed disc with two holes is `{gauge ≤ 1}`. -/
theorem mem_holedDisc_iff_gauge {z : ℂ} :
    z ∈ holedDisc ↔ z ∈ puncturedPlane ∧ gauge z ≤ 1 := by
  rcases cases_region z with h | h | ⟨a, b, h0⟩
  · exact mem_holedDisc_right h
  · rw [← neg_mem_holedDisc, ← neg_mem_punctured, ← gauge_neg]
    exact mem_holedDisc_right (by rwa [norm_neg_sub_one])
  have hp : z ∈ puncturedPlane := by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e] at a
      norm_num at a
    · rw [e] at b
      norm_num at b
  have hd : 0 < 3 - 2 * |z.re| / ‖z‖ := by
    have := (outer_bounds ((outer_iff z).1 ⟨a, b⟩) h0).2.2
    linarith
  rw [(outer_formulas a b h0).2, div_le_one hd, sub_le_sub_iff_right]
  have h1 : 1 / 2 ≤ ‖z - 1‖ := by linarith
  have h2 : 1 / 2 ≤ ‖z + 1‖ := by linarith
  exact ⟨fun h => ⟨hp, h.1⟩, fun h => ⟨h.2, h1, h2⟩⟩

end TP
