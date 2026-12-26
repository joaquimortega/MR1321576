/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Surfaces.Sum
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
public import TauCeti.AlgebraicTopology.Singular.Torus.Basic
public import TauCeti.Geometry.Manifold.Instances.Projectivization

/-!
# The surfaces on p. 4781 of the paper

See `blueprint/M16_Surfaces.md`, and NOTEBOOK N-05.
-/

public section

namespace TP

open Metric Module Topology
open scoped LinearAlgebra.Projectivization

/-- The sphere `S²`. -/
abbrev Sphere2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The torus `S¹ × S¹`. -/
abbrev Torus2 : Type := Circle × Circle

/-- The real projective plane. -/
abbrev RP2 : Type := ℙ ℝ (Fin 3 → ℝ)

theorem hasBetti_sphere2 : HasBetti Sphere2 0 1 := by
  have h : HasBetti (TopCat.sphere.{0} 2) 0 1 :=
    { finite_one := ModuleCat.finite_singularHomology_sphere _ 2 1
      finite_two := ModuleCat.finite_singularHomology_sphere _ 2 2
      one := (ModuleCat.finrank_singularHomology_sphere _ 2 1).trans (by simp)
      two := (ModuleCat.finrank_singularHomology_sphere _ 2 2).trans (by simp) }
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1 := finrank_euclideanSpace_fin
  exact h.of_homotopyEquiv (TauCeti.sphereHomeomorphTopCatSphere hE).symm.toHomotopyEquiv

theorem hasBetti_torus2 : HasBetti Torus2 2 1 := by
  have h : HasBetti (Fin 2 → TopCat.sphere.{0} 1) 2 1 :=
    { finite_one := ModuleCat.finite_singularHomology_torus _ (Fin 2) 1
      finite_two := ModuleCat.finite_singularHomology_torus _ (Fin 2) 2
      one := (ModuleCat.finrank_singularHomology_torus _ (Fin 2) 1).trans (by simp)
      two := (ModuleCat.finrank_singularHomology_torus _ (Fin 2) 2).trans (by simp) }
  have hE : finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  let c : Circle ≃ₜ TopCat.sphere.{0} 1 := TauCeti.sphereHomeomorphTopCatSphere hE
  exact h.of_homotopyEquiv
    (Homeomorph.finTwoArrow.trans (c.symm.prodCongr c.symm)).toHomotopyEquiv

theorem hasBetti_rp2 : HasBetti RP2 0 0 := by
  have h₁ : Subsingleton (Homology RP2 1) := by
    have e := TauCeti.RealProjectiveSpace.singularHomologyProjectivizationLinearEquivOfOdd
      ℚ (N := 2) (k := 1) odd_one one_lt_two
    have : Subsingleton (ℚ ⧸ ℚ ∙ (2 : ℚ)) := by
      rw [Submodule.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top]
      exact isUnit_iff_ne_zero.mpr two_ne_zero
    exact e.toEquiv.subsingleton
  have h₂ : Subsingleton (Homology RP2 2) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.RealProjectiveSpace.isZero_singularHomology_projectivization_of_even
        ℚ (N := 2) (k := 2) (IsRegular.of_ne_zero two_ne_zero).right even_two two_ne_zero)
  exact
    { finite_one := inferInstance
      finite_two := inferInstance
      one := finrank_zero_of_subsingleton
      two := finrank_zero_of_subsingleton }

private instance : T2Space RP2 :=
  (TauCeti.RealProjectiveSpace.homeomorphProjectivization (n := 2)).t2Space

private instance : ConnectedSpace RP2 :=
  let h := TauCeti.RealProjectiveSpace.homeomorphProjectivization (n := 2)
  h.surjective.connectedSpace h.continuous

private instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private instance : ConnectedSpace Sphere2 :=
  isConnected_iff_connectedSpace.mp <| isConnected_sphere
    (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one

/-- The model space of the charts of the torus. -/
private abbrev TorusModel : Type := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)

private noncomputable instance : ChartedSpace TorusModel Torus2 :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1))) (Circle × Circle))

private theorem finrank_torusModel : finrank ℝ TorusModel = 2 := by simp

private theorem finrank_rp2Model : finrank ℝ (Fin 2 → ℝ) = 2 := finrank_fin_fun ℝ

private theorem hasBetti_rp2_connSum {e₁ e₂ : Plane → RP2} (h₁ : IsOpenEmbedding e₁)
    (h₂ : IsOpenEmbedding e₂) : HasBetti (ConnSum e₁ e₂) 1 0 :=
  HasBetti.connSum finrank_rp2Model hasBetti_rp2 hasBetti_rp2 h₁ h₂

private theorem hasHomologyOne_sphere2_holes (e : Fin 3 → Plane → Sphere2)
    (he : DisjointDiscs e) : HasHomologyOne (withHoles e) :=
  hasBetti_sphere2.hasHomologyOne_withHoles (E := EuclideanSpace ℝ (Fin 2))
    finrank_euclideanSpace_fin (by norm_num) rfl he

private theorem hasHomologyOne_torus2_holes (e : Fin 1 → Plane → Torus2)
    (he : DisjointDiscs e) : HasHomologyOne (withHoles e) :=
  hasBetti_torus2.hasHomologyOne_withHoles finrank_torusModel one_pos rfl he

private theorem hasHomologyOne_rp2_three {e₁ e₂ e₄ : Plane → RP2}
    {e₃ : Plane → ConnSum e₁ e₂} (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (h₃ : IsOpenEmbedding e₃) (h₄ : IsOpenEmbedding e₄) : HasHomologyOne (ConnSum e₃ e₄) := by
  obtain ⟨_, _, ⟨_⟩⟩ := isSurface_connSum (E := Fin 2 → ℝ) h₁ h₂
  obtain ⟨_, _, ⟨_⟩⟩ := isSurface_connSum (E := Fin 2 → ℝ) h₃ h₄
  have h : HasBetti (ConnSum e₃ e₄) 2 0 :=
    HasBetti.connSum finrank_rp2Model (hasBetti_rp2_connSum h₁ h₂) hasBetti_rp2 h₃ h₄
  exact h.hasHomologyOne finrank_rp2Model

private theorem hasHomologyOne_rp2_two_holes {e₁ e₂ : Plane → RP2}
    {e : Fin 1 → Plane → ConnSum e₁ e₂} (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (he : DisjointDiscs e) : HasHomologyOne (withHoles e) := by
  obtain ⟨_, _, ⟨_⟩⟩ := isSurface_connSum (E := Fin 2 → ℝ) h₁ h₂
  exact (hasBetti_rp2_connSum h₁ h₂).hasHomologyOne_withHoles finrank_rp2Model one_pos rfl he

private theorem hasHomologyOne_rp2_holes (e : Fin 2 → Plane → RP2) (he : DisjointDiscs e) :
    HasHomologyOne (withHoles e) :=
  hasBetti_rp2.hasHomologyOne_withHoles finrank_rp2Model two_pos rfl he

/-- **The list of surfaces on p. 4781, corrected** (NOTEBOOK N-05).  The following spaces have the
rational homology (1): the sphere with 3 holes, the torus with 1 hole, the connected sum of three
projective planes, the connected sum of two projective planes with 1 hole, and the projective plane
with **2** holes (the paper says 3).  Only the homology is proved: neither that the spaces with
holes are manifolds with boundary, nor that there are no other surfaces with this homology. -/
theorem hasHomologyOne_surfaces :
    (∀ e : Fin 3 → Plane → Sphere2, DisjointDiscs e → HasHomologyOne (withHoles e)) ∧
    (∀ e : Fin 1 → Plane → Torus2, DisjointDiscs e → HasHomologyOne (withHoles e)) ∧
    (∀ (e₁ e₂ e₄ : Plane → RP2) (e₃ : Plane → ConnSum e₁ e₂), IsOpenEmbedding e₁ →
      IsOpenEmbedding e₂ → IsOpenEmbedding e₃ → IsOpenEmbedding e₄ →
        HasHomologyOne (ConnSum e₃ e₄)) ∧
    (∀ (e₁ e₂ : Plane → RP2) (e : Fin 1 → Plane → ConnSum e₁ e₂), IsOpenEmbedding e₁ →
      IsOpenEmbedding e₂ → DisjointDiscs e → HasHomologyOne (withHoles e)) ∧
    (∀ e : Fin 2 → Plane → RP2, DisjointDiscs e → HasHomologyOne (withHoles e)) :=
  ⟨hasHomologyOne_sphere2_holes, hasHomologyOne_torus2_holes,
    fun _ _ _ _ h₁ h₂ h₃ h₄ => hasHomologyOne_rp2_three h₁ h₂ h₃ h₄,
    fun _ _ _ h₁ h₂ he => hasHomologyOne_rp2_two_holes h₁ h₂ he, hasHomologyOne_rp2_holes⟩

/-- The projective plane with 3 holes, which is in the list of the paper, does not have the homology
(1): the dimension of `H_1` is 3. -/
theorem finrank_homology_rp2_three_holes (e : Fin 3 → Plane → RP2) (he : DisjointDiscs e) :
    finrank ℚ (Homology (withHoles e) 1) = 3 ∧ ¬ HasHomologyOne (withHoles e) := by
  have h : finrank ℚ (Homology (withHoles e) 1) = 3 :=
    (hasBetti_rp2.withHoles finrank_rp2Model (by norm_num : 0 < 3) he).one
  refine ⟨h, fun h' => ?_⟩
  have := h'.one
  omega

/-- The discs in `TP.hasHomologyOne_surfaces` and `TP.finrank_homology_rp2_three_holes` exist.  For
`k = 1` this gives the discs of the connected sums, also `e₃` in the sum of three planes. -/
theorem exists_disjointDiscs_surfaces (k : ℕ) :
    (∃ e : Fin k → Plane → Sphere2, DisjointDiscs e) ∧
    (∃ e : Fin k → Plane → Torus2, DisjointDiscs e) ∧
    (∃ e : Fin k → Plane → RP2, DisjointDiscs e) ∧
    ∀ e₁ e₂ : Plane → RP2, IsOpenEmbedding e₁ → IsOpenEmbedding e₂ →
      ∃ e : Fin k → Plane → ConnSum e₁ e₂, DisjointDiscs e := by
  refine ⟨exists_disjointDiscs (E := EuclideanSpace ℝ (Fin 2)) finrank_euclideanSpace_fin _ k,
    exists_disjointDiscs finrank_torusModel _ k, exists_disjointDiscs finrank_rp2Model _ k,
    fun e₁ e₂ h₁ h₂ => ?_⟩
  obtain ⟨_, _, ⟨_⟩⟩ := isSurface_connSum (E := Fin 2 → ℝ) h₁ h₂
  exact exists_disjointDiscs finrank_rp2Model _ k

end TP
