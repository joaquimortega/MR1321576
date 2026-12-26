/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Planar.Gauge
public import TransversalPeriods.Topology.OpenCover
public import TauCeti.AlgebraicTopology.Singular.JordanBrouwer

/-!
# Appendix: the complement in `S³` of an embedded `S¹ ∨ S¹`

See `blueprint/M14_Appendix.md`.  The paper uses Alexander duality; here Mayer–Vietoris and the
complement of one embedded circle (Hatcher, Proposition 2B.1) are enough.
-/

public section

namespace TP

open Metric Set CategoryTheory Limits TauCeti

/-- The sphere `S³`. -/
abbrev Sphere3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The complement of an embedded circle in `S³`, knotted or not, has the homology of a circle. -/
theorem hasCircleHomology_compl_range {h : Circle → Sphere3} (hc : Continuous h)
    (hi : Function.Injective h) : HasCircleHomology ↥(range h)ᶜ := by
  have hF : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1 := finrank_euclideanSpace_fin
  let g : sphere (0 : ℂ) 1 → Sphere3 := h
  have hg : Continuous g := hc
  have hgi : Function.Injective g := hi
  refine ⟨fun k hk => ?_, ?_⟩
  · exact isZero_reducedSingularHomologyFunctor_sphere_compl_range_sphere (ModuleCat.of ℚ ℚ)
      hF hg hgi (by rw [Complex.finrank_real_complex]; omega)
  · have e := reducedSingularHomologySphereComplRangeSphereIso (ModuleCat.of ℚ ℚ) (i := 1)
      (by rw [hF, Complex.finrank_real_complex]) hg hgi
    exact ((reducedSingularHomologySuccIso (ModuleCat.of ℚ ℚ) 0).symm.app _ ≪≫
      e).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)

/-- An embedded circle has a point different from a given one. -/
private theorem exists_mem_range_ne {h : Circle → Sphere3} (hi : Function.Injective h)
    (p : Sphere3) : ∃ q ∈ range h, q ≠ p := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Circle
  by_cases ha : h a = p
  · exact ⟨h b, mem_range_self b, fun hb => hab (hi (ha.trans hb.symm))⟩
  · exact ⟨h a, mem_range_self a, ha⟩

/-- If two circles embedded in `S³` meet in exactly one point, the complement of their union has the
homology (1). -/
theorem hasHomologyOne_compl_of_circles {h₁ h₂ : Circle → Sphere3} (hc₁ : Continuous h₁)
    (hi₁ : Function.Injective h₁) (hc₂ : Continuous h₂) (hi₂ : Function.Injective h₂)
    {p : Sphere3} (hp : range h₁ ∩ range h₂ = {p}) :
    HasHomologyOne ↥(range h₁ ∪ range h₂)ᶜ := by
  have hA : IsOpen (range h₁)ᶜ := (isCompact_range hc₁).isClosed.isOpen_compl
  have hB : IsOpen (range h₂)ᶜ := (isCompact_range hc₂).isClosed.isOpen_compl
  have hU : (range h₁)ᶜ ∪ (range h₂)ᶜ = {p}ᶜ := by rw [← compl_inter, hp]
  have hne : ((range h₁)ᶜ ∩ (range h₂)ᶜ).Nonempty := by
    have := contractibleSpace_sphere_compl_singleton p
    have hconn : _root_.IsPreconnected ({p}ᶜ : Set Sphere3) :=
      isPreconnected_iff_preconnectedSpace.mpr inferInstance
    have key : ∀ q, q ≠ p → q ∈ range h₁ → q ∉ range h₂ := fun q hq h1 h2 =>
      hq (mem_singleton_iff.mp (hp ▸ ⟨h1, h2⟩ : q ∈ ({p} : Set Sphere3)))
    obtain ⟨a, ha, hap⟩ := exists_mem_range_ne hi₂ p
    obtain ⟨b, hb, hbp⟩ := exists_mem_range_ne hi₁ p
    exact (hconn _ _ hA hB hU.ge ⟨a, hap, fun h => key a hap h ha⟩
      ⟨b, hbp, key b hbp hb⟩).mono inter_subset_right
  rw [compl_union]
  refine hasHomologyOne_inter hA hB hne (fun k => ?_)
    (hasCircleHomology_compl_range hc₁ hi₁) (hasCircleHomology_compl_range hc₂ hi₂)
  rw [hU]
  exact isZero_reducedSingularHomologyFunctor_sphere_compl_singleton (ModuleCat.of ℚ ℚ) p k

/-- Two points of the unit circle with `1 + a = -1 + b` are `a = -1` and `b = 1`. -/
private theorem one_add_eq_neg_one_add {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : 1 + a = -1 + b) : 1 + a = 0 := by
  have h1 : ‖(1 + a) - 1‖ = 1 := by rw [add_sub_cancel_left, ha]
  have h2 : ‖(1 + a) + 1‖ = 1 := by rw [h, neg_add_eq_sub, sub_add_cancel, hb]
  have key := parallelogram_law_with_norm ℝ (1 + a) 1
  rw [h1, h2, norm_one] at key
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))

/-- The two circles of a space homeomorphic to the figure eight. -/
private theorem exists_circles_figureEight (W : Set Sphere3) (e : W ≃ₜ figureEight) :
    ∃ h₁ h₂ : Circle → Sphere3, ∃ p : Sphere3, Continuous h₁ ∧ Function.Injective h₁ ∧
      Continuous h₂ ∧ Function.Injective h₂ ∧ range h₁ ∩ range h₂ = {p} ∧
      range h₁ ∪ range h₂ = W := by
  let c₁ : Circle → figureEight := fun a =>
    ⟨1 + (a : ℂ), Or.inl (by rw [add_sub_cancel_left, Circle.norm_coe])⟩
  let c₂ : Circle → figureEight := fun b =>
    ⟨-1 + (b : ℂ), Or.inr (by rw [neg_add_eq_sub, sub_add_cancel, Circle.norm_coe])⟩
  let f : figureEight → Sphere3 := fun z => (e.symm z : Sphere3)
  have hf : Continuous f := continuous_subtypeVal.comp e.symm.continuous
  have hfi : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hc₁ : Continuous c₁ := by fun_prop
  have hc₂ : Continuous c₂ := by fun_prop
  have hi₁ : Function.Injective c₁ := fun a b h =>
    Circle.coe_injective (add_left_cancel (congrArg Subtype.val h))
  have hi₂ : Function.Injective c₂ := fun a b h =>
    Circle.coe_injective (add_left_cancel (congrArg Subtype.val h))
  have h0 : (0 : ℂ) ∈ figureEight := Or.inl (by simp)
  have hinter : range c₁ ∩ range c₂ = {⟨0, h0⟩} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨?_, ?_⟩)
    · rintro z ⟨⟨a, rfl⟩, b, hb⟩
      exact Subtype.ext (one_add_eq_neg_one_add a.norm_coe b.norm_coe
        (congrArg Subtype.val hb).symm)
    · exact ⟨⟨-1, by simp [Submonoid.unitSphere]⟩, Subtype.ext (add_neg_cancel 1)⟩
    · exact ⟨1, Subtype.ext (neg_add_cancel 1)⟩
  have hunion : range c₁ ∪ range c₂ = univ := by
    refine eq_univ_of_forall fun ⟨z, hz⟩ => ?_
    rcases hz with hz | hz
    · exact Or.inl ⟨⟨z - 1, by simpa [Submonoid.unitSphere] using hz⟩,
        Subtype.ext (add_sub_cancel 1 z)⟩
    · exact Or.inr ⟨⟨z + 1, by simpa [Submonoid.unitSphere] using hz⟩,
        Subtype.ext (neg_add_cancel_comm_assoc 1 z)⟩
  refine ⟨f ∘ c₁, f ∘ c₂, f ⟨0, h0⟩, hf.comp hc₁, hfi.comp hi₁, hf.comp hc₂, hfi.comp hi₂,
    ?_, ?_⟩
  · rw [range_comp, range_comp, ← image_inter hfi, hinter, image_singleton]
  · rw [range_comp, range_comp, ← image_union, hunion, image_univ]
    exact (e.symm.surjective.range_comp (Subtype.val : W → Sphere3)).trans Subtype.range_coe

/-- **Appendix**, the space `S³ ∖ W`.  If `W ⊆ S³` is homeomorphic to `S¹ ∨ S¹`, with any of the
circles knotted, then `S³ ∖ W` has the rational homology (1): the homology does not see the knot. -/
theorem hasHomologyOne_compl_figureEight (W : Set Sphere3) (hW : Nonempty (W ≃ₜ figureEight)) :
    HasHomologyOne ↥Wᶜ := by
  obtain ⟨e⟩ := hW
  obtain ⟨h₁, h₂, p, hc₁, hi₁, hc₂, hi₂, hp, hW⟩ := exists_circles_figureEight W e
  rw [← hW]
  exact hasHomologyOne_compl_of_circles hc₁ hi₁ hc₂ hi₂ hp

end TP
