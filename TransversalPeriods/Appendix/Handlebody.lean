/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Appendix.Wedge
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Appendix: the complement in `S³` of an open solid double torus

See `blueprint/M14_Appendix.md`, (ii), (iii).
-/

public section

namespace TP

open Set Filter Topology Module
open scoped unitInterval

/-! ### The gauge of the solid double torus -/

/-- The gauge of the solid double torus: it vanishes on the core and is `1` on the boundary. -/
private noncomputable def boxGauge (p : ℂ × ℝ) : ℝ := max (gauge p.1) |p.2|

private lemma mem_solid_iff {p : ℂ × ℝ} :
    p ∈ solidDoubleTorus ↔ p.1 ∈ puncturedPlane ∧ boxGauge p ≤ 1 := by
  rw [solidDoubleTorus, mem_prod, mem_holedDisc_iff_gauge, mem_Icc, ← abs_le, boxGauge,
    max_le_iff, and_assoc]

private lemma isOpen_puncturedPlane : IsOpen puncturedPlane :=
  (isOpen_ne (x := (1 : ℂ))).inter (isOpen_ne (x := (-1 : ℂ)))

private lemma continuousOn_boxGauge : ContinuousOn boxGauge (puncturedPlane ×ˢ univ) := by
  have h : MapsTo Prod.fst (puncturedPlane ×ˢ (univ : Set ℝ)) puncturedPlane :=
    fun _ hp => (mem_prod.1 hp).1
  exact continuous_max.comp_continuousOn ((continuousOn_gauge.comp continuousOn_fst h).prodMk
    continuous_snd.abs.continuousOn)

private lemma boxGauge_nonneg (p : ℂ × ℝ) : 0 ≤ boxGauge p :=
  (abs_nonneg p.2).trans (le_max_right _ _)

private lemma boxGauge_eq_zero_iff {p : ℂ × ℝ} :
    boxGauge p = 0 ↔ p.1 ∈ figureEight ∧ p.2 = 0 := by
  rw [← gauge_eq_zero_iff]
  constructor
  · intro h
    have h1 : gauge p.1 ≤ 0 := h ▸ le_max_left _ _
    have h2 : |p.2| ≤ 0 := h ▸ le_max_right _ _
    exact ⟨le_antisymm h1 (gauge_nonneg _), abs_nonpos_iff.1 h2⟩
  · rintro ⟨h1, h2⟩
    simp [boxGauge, h1, h2]

/-- Stretching a point by `s` from the core multiplies the gauge by `s`. -/
private lemma boxGauge_stretch {p : ℂ × ℝ} (hp : p.1 ∈ puncturedPlane) {s : ℝ} (hs : 0 ≤ s)
    (h : s * boxGauge p < 2) :
    stretch p.1 s ∈ puncturedPlane ∧ boxGauge (stretch p.1 s, s * p.2) = s * boxGauge p := by
  have h' : s ≤ 1 ∨ s * gauge p.1 < 2 :=
    Or.inr ((mul_le_mul_of_nonneg_left (le_max_left _ _) hs).trans_lt h)
  refine ⟨stretch_mem hp hs h', ?_⟩
  rw [boxGauge, boxGauge, gauge_stretch hp hs h', abs_mul, abs_of_nonneg hs,
    mul_max_of_nonneg _ _ hs]

private lemma continuous_stretch_right {z : ℂ} (hz : z ∈ puncturedPlane) :
    Continuous fun s : ℝ => stretch z s :=
  continuousOn_stretch.comp_continuous (Continuous.prodMk_right z) fun _ => ⟨hz, mem_univ _⟩

private lemma boxGauge_lt_one_of_mem_interior {p : ℂ × ℝ} (hp : p ∈ interior solidDoubleTorus) :
    boxGauge p < 1 := by
  obtain ⟨h1, h2⟩ := mem_solid_iff.1 (interior_subset hp)
  refine h2.lt_of_ne fun hg => ?_
  have hc : Continuous fun s : ℝ => (stretch p.1 s, s * p.2) :=
    (continuous_stretch_right h1).prodMk (continuous_id.mul continuous_const)
  have hmem : ∀ᶠ s in 𝓝 (1 : ℝ), (stretch p.1 s, s * p.2) ∈ interior solidDoubleTorus :=
    hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa [stretch_one] using hp))
  obtain ⟨s, ⟨hs, hs2⟩, hs1⟩ := ((hmem.and (Iio_mem_nhds one_lt_two)).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1))).exists
  have h := boxGauge_stretch h1 (s := s) (zero_le_one.trans (le_of_lt hs1))
    (by rw [hg, mul_one]; exact hs2)
  have := (mem_solid_iff.1 (interior_subset hs)).2
  rw [h.2, hg, mul_one] at this
  exact this.not_gt hs1

private lemma interior_solid :
    interior solidDoubleTorus = {p | p.1 ∈ puncturedPlane ∧ boxGauge p < 1} := by
  refine Subset.antisymm (fun p hp => ⟨(mem_solid_iff.1 (interior_subset hp)).1,
    boxGauge_lt_one_of_mem_interior hp⟩) (interior_maximal
      (fun p hp => mem_solid_iff.2 ⟨hp.1, hp.2.le⟩) ?_)
  have h := continuousOn_boxGauge.isOpen_inter_preimage
    (isOpen_puncturedPlane.prod isOpen_univ) (isOpen_Iio (a := (1 : ℝ)))
  convert h using 1
  ext p
  simp

private lemma notMem_interior_iff {p : ℂ × ℝ} (hp : p ∈ solidDoubleTorus) :
    p ∉ interior solidDoubleTorus ↔ boxGauge p = 1 := by
  obtain ⟨h1, h2⟩ := mem_solid_iff.1 hp
  rw [interior_solid]
  exact ⟨fun h => h2.antisymm (not_lt.1 fun hlt => h ⟨h1, hlt⟩), fun h h' => h'.2.ne h⟩

/-! ### The deformation of the solid minus its core -/

/-- The stretching factor of the deformation. -/
private noncomputable def factor (τ : ℝ) (p : ℂ × ℝ) : ℝ := 1 - τ + τ / boxGauge p

/-- The deformation of the solid double torus without its core onto its boundary. -/
private noncomputable def deform (τ : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (stretch p.1 (factor τ p), factor τ p * p.2)

private lemma deform_zero (p : ℂ × ℝ) : deform 0 p = p := by
  simp [deform, factor, stretch_one]

private lemma deform_of_boxGauge_eq_one (τ : ℝ) {p : ℂ × ℝ} (hg : boxGauge p = 1) :
    deform τ p = p := by
  simp [deform, factor, hg, stretch_one]

private lemma deform_spec {p : ℂ × ℝ} (hp : p ∈ solidDoubleTorus) (h0 : boxGauge p ≠ 0)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    deform τ p ∈ solidDoubleTorus ∧ boxGauge (deform τ p) = (1 - τ) * boxGauge p + τ ∧
      boxGauge (deform τ p) ≠ 0 := by
  obtain ⟨h1, h2⟩ := mem_solid_iff.1 hp
  have hg : 0 < boxGauge p := (boxGauge_nonneg p).lt_of_ne' h0
  have hs : 0 ≤ factor τ p :=
    add_nonneg (sub_nonneg.2 hτ.2) (div_nonneg hτ.1 hg.le)
  have hsg : factor τ p * boxGauge p = (1 - τ) * boxGauge p + τ := by
    rw [factor, add_mul, div_mul_cancel₀ _ h0]
  have hle : (1 - τ) * boxGauge p + τ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hτ.2)
    linarith
  have hpos : 0 < (1 - τ) * boxGauge p + τ := by
    rcases hτ.1.eq_or_lt with h | h
    · simpa [← h] using hg
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hτ.2) hg.le) h
  have h := boxGauge_stretch h1 hs (hsg ▸ hle.trans_lt one_lt_two)
  have hb : boxGauge (deform τ p) = (1 - τ) * boxGauge p + τ := h.2.trans hsg
  exact ⟨mem_solid_iff.2 ⟨h.1, hb ▸ hle⟩, hb, hb ▸ hpos.ne'⟩

private lemma continuousOn_deform :
    ContinuousOn (fun q : ℝ × ℂ × ℝ => deform q.1 q.2)
      (univ ×ˢ {p | p ∈ solidDoubleTorus ∧ boxGauge p ≠ 0}) := by
  set S : Set (ℝ × ℂ × ℝ) := univ ×ˢ {p | p ∈ solidDoubleTorus ∧ boxGauge p ≠ 0}
  have hS : MapsTo Prod.snd S (puncturedPlane ×ˢ univ) := fun q hq =>
    ⟨(mem_solid_iff.1 hq.2.1).1, mem_univ _⟩
  have hf : ContinuousOn (fun q : ℝ × ℂ × ℝ => factor q.1 q.2) S :=
    (continuousOn_const.sub continuousOn_fst).add
      (continuousOn_fst.div (continuousOn_boxGauge.comp continuousOn_snd hS) fun q hq => hq.2.2)
  refine ContinuousOn.prodMk ?_ (hf.mul (continuous_snd.comp continuous_snd).continuousOn)
  exact continuousOn_stretch.comp
    ((continuous_fst.comp continuous_snd).continuousOn.prodMk hf)
    fun q hq => ⟨(hS hq).1, mem_univ _⟩

/-! ### The core and the gluing -/

private lemma isCompact_solid : IsCompact solidDoubleTorus :=
  isCompact_holedDisc.prod isCompact_Icc

private lemma isCompact_figureEight : IsCompact figureEight := by
  have h : figureEight = Metric.sphere (1 : ℂ) 1 ∪ Metric.sphere (-1 : ℂ) 1 := by
    ext z
    simp [figureEight]
  rw [h]
  exact (isCompact_sphere _ _).union (isCompact_sphere _ _)

private lemma core_mem {z : ℂ} (hz : z ∈ figureEight) :
    ((z, 0) : ℂ × ℝ) ∈ solidDoubleTorus ∧ boxGauge (z, 0) = 0 := by
  have hp := figureEight_subset_puncturedPlane hz
  have h0 : boxGauge (z, 0) = 0 := (boxGauge_eq_zero_iff (p := (z, 0))).2 ⟨hz, rfl⟩
  exact ⟨mem_solid_iff.2 ⟨hp, h0.le.trans zero_le_one⟩, h0⟩

/-- The image of the core, a set homeomorphic to the figure eight. -/
private lemma exists_core (h : solidDoubleTorus → Sphere3) (hc : Continuous h)
    (hi : Function.Injective h) :
    ∃ W : Set Sphere3, Nonempty (W ≃ₜ figureEight) ∧
      (∀ x : solidDoubleTorus, h x ∈ W ↔ boxGauge x = 0) ∧ W ⊆ range h := by
  have : CompactSpace figureEight := isCompact_iff_compactSpace.1 isCompact_figureEight
  set c : figureEight → Sphere3 := fun z => h ⟨((z : ℂ), 0), (core_mem z.property).1⟩
  have hcc : Continuous c :=
    hc.comp ((continuous_subtypeVal.prodMk continuous_const).subtype_mk _)
  have hci : Function.Injective c := fun a b hab =>
    Subtype.ext (congrArg Prod.fst (Subtype.ext_iff.1 (hi hab)))
  refine ⟨range c, ⟨(hcc.isClosedEmbedding hci).isEmbedding.toHomeomorph.symm⟩, fun x => ?_,
    range_subset_iff.2 fun z => mem_range_self _⟩
  constructor
  · rintro ⟨z, hz⟩
    rw [← hi hz]
    exact (core_mem z.property).2
  · intro hx
    obtain ⟨h1, h2⟩ := boxGauge_eq_zero_iff.1 hx
    exact ⟨⟨(x : ℂ × ℝ).1, h1⟩, congrArg h (Subtype.ext (Prod.ext rfl h2.symm))⟩

/-- An embedding of the solid, and its inverse, as functions on the ambient spaces. -/
private lemma exists_ambient (h : solidDoubleTorus → Sphere3) (hc : Continuous h)
    (hi : Function.Injective h) :
    ∃ (H : ℂ × ℝ → Sphere3) (K : Sphere3 → ℂ × ℝ), (∀ x : solidDoubleTorus, H x = h x) ∧
      ContinuousOn H solidDoubleTorus ∧ InjOn H solidDoubleTorus ∧ ContinuousOn K (range h) ∧
      ∀ x : solidDoubleTorus, K (h x) = x := by
  classical
  have : CompactSpace solidDoubleTorus := isCompact_iff_compactSpace.1 isCompact_solid
  set e := (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph
  have h0 : (0 : ℂ × ℝ) ∈ solidDoubleTorus := by
    refine ⟨?_, by simp⟩
    norm_num [holedDisc]
  set H : ℂ × ℝ → Sphere3 := fun p => if hp : p ∈ solidDoubleTorus then h ⟨p, hp⟩ else h ⟨0, h0⟩
  set K : Sphere3 → ℂ × ℝ := fun y => if hy : y ∈ range h then (e.symm ⟨y, hy⟩ : ℂ × ℝ) else 0
  have hH : ∀ x : solidDoubleTorus, H x = h x := fun x => dite_eq_left x.property
  refine ⟨H, K, hH, ?_, fun a ha b hb hab => ?_, ?_, fun x => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr fun x => (hH x).symm
  · rw [hH ⟨a, ha⟩, hH ⟨b, hb⟩] at hab
    exact Subtype.ext_iff.1 (hi hab)
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtypeVal.comp e.symm.continuous).congr fun y => ?_
    simp only [Function.comp_apply, domRestrict_apply, K, dite_eq_left y.property, Subtype.coe_eta]
  · have hx : h x ∈ range h := mem_range_self x
    have : e.symm ⟨h x, hx⟩ = x := e.symm_apply_eq.2 rfl
    simp only [K, dite_eq_left hx, this]

private lemma isOpen_image_interior {H : ℂ × ℝ → Sphere3}
    (hc : ContinuousOn H solidDoubleTorus) (hi : InjOn H solidDoubleTorus) :
    IsOpen (H '' interior solidDoubleTorus) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact IsOpen.image_of_continuousOn_of_injOn (E := ℂ × ℝ) (F := EuclideanSpace ℝ (Fin 3))
    isOpen_interior (hc.mono interior_subset) (hi.mono interior_subset) (by simp)

private lemma image_interior_eq {h : solidDoubleTorus → Sphere3} {H : ℂ × ℝ → Sphere3}
    (hH : ∀ x : solidDoubleTorus, H x = h x) :
    h '' {x | (x : ℂ × ℝ) ∈ interior solidDoubleTorus} = H '' interior solidDoubleTorus := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, hH x⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, interior_subset hp⟩, hp, (hH ⟨p, _⟩).symm⟩

open scoped Classical in
/-- The deformation of `Wᶜ`: `deform` transported by the embedding, the identity outside it. -/
private noncomputable def glued (h : solidDoubleTorus → Sphere3) (H : ℂ × ℝ → Sphere3)
    (K : Sphere3 → ℂ × ℝ) (W : Set Sphere3) (q : I × ↥Wᶜ) : Sphere3 :=
  if (q.2 : Sphere3) ∈ range h then H (deform q.1 (K q.2)) else q.2

section Glued

variable {h : solidDoubleTorus → Sphere3} {H : ℂ × ℝ → Sphere3} {K : Sphere3 → ℂ × ℝ}
  {W : Set Sphere3}

private lemma glued_of_eq (hK : ∀ x : solidDoubleTorus, K (h x) = x) (t : I) (y : ↥Wᶜ)
    (x : solidDoubleTorus) (hxy : h x = y) : glued h H K W (t, y) = H (deform t x) := by
  have hr : (y : Sphere3) ∈ range h := hxy ▸ mem_range_self x
  refine (ite_eq_left hr).trans ?_
  simp only [← hxy, hK]

private lemma glued_of_notMem_range (t : I) (y : ↥Wᶜ) (hy : (y : Sphere3) ∉ range h) :
    glued h H K W (t, y) = y :=
  ite_eq_right hy

private lemma glued_of_notMem_image (hi : Function.Injective h)
    (hH : ∀ x : solidDoubleTorus, H x = h x) (hK : ∀ x : solidDoubleTorus, K (h x) = x)
    (t : I) (y : ↥Wᶜ)
    (hy : (y : Sphere3) ∉ h '' {x | (x : ℂ × ℝ) ∈ interior solidDoubleTorus}) :
    glued h H K W (t, y) = y := by
  by_cases hr : (y : Sphere3) ∈ range h
  · obtain ⟨x, hx⟩ := hr
    have hg := (notMem_interior_iff x.property).1 fun hmem => hy (hx ▸ hi.mem_set_image.2 hmem)
    rw [glued_of_eq hK t y x hx, deform_of_boxGauge_eq_one _ hg, hH, hx]
  · exact glued_of_notMem_range t y hr

private lemma continuous_glued (hc : Continuous h) (hi : Function.Injective h)
    (hH : ∀ x : solidDoubleTorus, H x = h x) (hK : ∀ x : solidDoubleTorus, K (h x) = x)
    (hHc : ContinuousOn H solidDoubleTorus) (hKc : ContinuousOn K (range h))
    (hcl : IsClosed (h '' {x | (x : ℂ × ℝ) ∈ interior solidDoubleTorus})ᶜ)
    (h0 : ∀ (y : ↥Wᶜ) (x : solidDoubleTorus), h x = y → boxGauge x ≠ 0) :
    Continuous (glued h H K W) := by
  have : CompactSpace solidDoubleTorus := isCompact_iff_compactSpace.1 isCompact_solid
  have hy : Continuous fun q : I × ↥Wᶜ => (q.2 : Sphere3) :=
    continuous_subtypeVal.comp continuous_snd
  have h1 : ContinuousOn (glued h H K W) {q | (q.2 : Sphere3) ∈ range h} := by
    have hD : ContinuousOn (fun q : I × ↥Wᶜ => deform q.1 (K q.2))
        {q | (q.2 : Sphere3) ∈ range h} := by
      refine continuousOn_deform.comp (f := fun q : I × ↥Wᶜ => ((q.1 : ℝ), K q.2))
        ((continuous_subtypeVal.comp continuous_fst).continuousOn.prodMk
          (hKc.comp hy.continuousOn fun q hq => hq)) fun q ⟨x, hx⟩ => ⟨mem_univ _, ?_⟩
      simp only [← hx, hK]
      exact ⟨x.property, h0 q.2 x hx⟩
    refine (hHc.comp hD fun q ⟨x, hx⟩ => ?_).congr fun q hq => ite_eq_left hq
    simp only [← hx, hK]
    exact (deform_spec x.property (h0 q.2 x hx) q.1.property).1
  have h2 : ContinuousOn (glued h H K W)
      {q | (q.2 : Sphere3) ∈ (h '' {x | (x : ℂ × ℝ) ∈ interior solidDoubleTorus})ᶜ} :=
    hy.continuousOn.congr fun q hq => glued_of_notMem_image hi hH hK q.1 q.2 hq
  have hcov : {q : I × ↥Wᶜ | (q.2 : Sphere3) ∈ range h} ∪
      {q | (q.2 : Sphere3) ∈ (h '' {x | (x : ℂ × ℝ) ∈ interior solidDoubleTorus})ᶜ} = univ :=
    eq_univ_of_forall fun q => or_iff_not_imp_left.2 fun hq hv =>
      hq (image_subset_range _ _ hv)
  rw [← continuousOn_univ, ← hcov]
  exact h1.union_of_isClosed h2 ((isCompact_range hc).isClosed.preimage hy) (hcl.preimage hy)

end Glued

/-- The complement of the open solid is a deformation retract of the complement of the core. -/
private lemma nonempty_homotopyEquiv (h : solidDoubleTorus → Sphere3) (hc : Continuous h)
    (hi : Function.Injective h) (W : Set Sphere3)
    (hW : ∀ x : solidDoubleTorus, h x ∈ W ↔ boxGauge x = 0) (hWr : W ⊆ range h) :
    Nonempty (ContinuousMap.HomotopyEquiv
      ↥(h '' {x | (x : ℂ × ℝ) ∈ interior solidDoubleTorus})ᶜ ↥Wᶜ) := by
  obtain ⟨H, K, hH, hHc, hHi, hKc, hK⟩ := exists_ambient h hc hi
  set V := h '' {x : solidDoubleTorus | (x : ℂ × ℝ) ∈ interior solidDoubleTorus}
  have hVmem : ∀ x : solidDoubleTorus, h x ∈ V ↔ (x : ℂ × ℝ) ∈ interior solidDoubleTorus :=
    fun x => hi.mem_set_image
  have hcl : IsClosed Vᶜ :=
    (image_interior_eq hH ▸ isOpen_image_interior hHc hHi).isClosed_compl
  have hAB : Vᶜ ⊆ Wᶜ := by
    refine compl_subset_compl.2 fun y hy => ?_
    obtain ⟨x, rfl⟩ := hWr hy
    refine (hVmem x).2 (not_not.1 fun hx => ?_)
    rw [notMem_interior_iff x.property, (hW x).1 hy] at hx
    exact zero_ne_one hx
  have h0 : ∀ (y : ↥Wᶜ) (x : solidDoubleTorus), h x = y → boxGauge x ≠ 0 :=
    fun y x hxy hg => y.property (hxy ▸ (hW x).2 hg)
  refine ⟨ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction hAB (glued h H K W)
    (continuous_glued hc hi hH hK hHc hKc hcl h0) ?_ ?_ ?_ ?_⟩
  · intro q
    by_cases hr : (q.2 : Sphere3) ∈ range h
    · obtain ⟨x, hx⟩ := hr
      have hs := deform_spec x.property (h0 q.2 x hx) q.1.property
      rw [show glued h H K W q = H (deform q.1 x) from glued_of_eq hK q.1 q.2 x hx,
        hH ⟨_, hs.1⟩]
      exact fun hmem => hs.2.2 ((hW ⟨_, hs.1⟩).1 hmem)
    · rw [show glued h H K W q = q.2 from glued_of_notMem_range q.1 q.2 hr]
      exact q.2.property
  · intro y
    by_cases hr : (y : Sphere3) ∈ range h
    · obtain ⟨x, hx⟩ := hr
      rw [glued_of_eq hK 0 y x hx, Set.Icc.coe_zero, deform_zero, hH, hx]
    · exact glued_of_notMem_range 0 y hr
  · intro y
    by_cases hr : (y : Sphere3) ∈ range h
    · obtain ⟨x, hx⟩ := hr
      have hs := deform_spec x.property (h0 y x hx) (τ := 1) ⟨zero_le_one, le_rfl⟩
      rw [glued_of_eq hK 1 y x hx, Set.Icc.coe_one, hH ⟨_, hs.1⟩]
      refine fun hmem => (notMem_interior_iff hs.1).2 ?_ ((hVmem ⟨_, hs.1⟩).1 hmem)
      rw [hs.2.1, sub_self, zero_mul, zero_add]
    · rw [glued_of_notMem_range 1 y hr]
      exact fun hmem => hr (image_subset_range _ _ hmem)
  · intro t y hy
    rwa [glued_of_notMem_image hi hH hK t y hy]

/-- **Appendix**, the space `X = S³ ∖ V`.  `solidDoubleTorus` is the closed solid double torus
`(disc with two holes) × [-1, 1] ⊆ ℂ × ℝ`, that is, two solid tori joined along a disc of their
boundaries, and `V = h(interior)` for any embedding `h` of it in `S³`: either torus, or both, can be
knotted.  Then `X` is compact and has the rational homology (1).  That `X` is a topological manifold
with boundary (true for smooth `h`, false for some wild `h`) is not part of the statement. -/
theorem hasHomologyOne_compl_handlebody (h : solidDoubleTorus → Sphere3) (hc : Continuous h)
    (hi : Function.Injective h) :
    IsCompact (h '' {x | (x : ℂ × ℝ) ∈ interior solidDoubleTorus})ᶜ ∧
      HasHomologyOne ↥(h '' {x | (x : ℂ × ℝ) ∈ interior solidDoubleTorus})ᶜ := by
  obtain ⟨H, K, hH, hHc, hHi, -, -⟩ := exists_ambient h hc hi
  obtain ⟨W, hWe, hW, hWr⟩ := exists_core h hc hi
  obtain ⟨E⟩ := nonempty_homotopyEquiv h hc hi W hW hWr
  refine ⟨?_, (hasHomologyOne_compl_figureEight W hWe).of_homotopyEquiv E.symm⟩
  exact (image_interior_eq hH ▸ isOpen_image_interior hHc hHi).isClosed_compl.isCompact

/-- The solid double torus can be embedded in `S³`, so `hasHomologyOne_compl_handlebody` is not
vacuous. -/
theorem exists_embedding_handlebody :
    ∃ h : solidDoubleTorus → Sphere3, Continuous h ∧ Function.Injective h := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let v : Sphere3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let τ := stereographic' 3 v
  have ht : τ.target = univ := stereographic'_target v
  refine ⟨fun x => τ.symm (L x), ?_, fun a b hab => ?_⟩
  · exact τ.continuousOn_symm.comp_continuous (L.continuous.comp continuous_subtypeVal)
      fun x => by simp [ht]
  · exact Subtype.ext (L.injective (τ.symm.injOn (by simp [ht]) (by simp [ht]) hab))

end TP
