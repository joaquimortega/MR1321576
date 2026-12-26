/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.HomologyOne
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced

/-!
# Mayer–Vietoris for two open sets with acyclic union

See `blueprint/M13_OpenCover.md`.  The passage to the subspace `A ∪ B` follows
`TauCeti/AlgebraicTopology/Singular/MayerVietoris/Reduced.lean`.
-/

public section

namespace TP

open CategoryTheory Limits Set TauCeti

section Induced

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- `ContinuousMap.singularHomologyMap` with rational coefficients, typed as a map between the
groups `Homology`.  Tau Ceti's lemmas state it for the homology of the singular chains, which is
the same by definition, but `rw` does not see through this on classes of type `Homology`. -/
@[expose] noncomputable def homologyHom (n : ℕ) (f : C(X, Y)) :
    Homology X n →ₗ[ℚ] Homology Y n :=
  ContinuousMap.singularHomologyMap ℚ n f

/-- `ContinuousMap.singularHomologyMap_comp` for `homologyHom`. -/
theorem homologyHom_comp_apply (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (x : Homology X n) :
    homologyHom n (g.comp f) x = homologyHom n g (homologyHom n f x) :=
  ContinuousMap.singularHomologyMap_comp g f x

end Induced

/-- The homology (1) is invariant under homotopy equivalence. -/
theorem HasHomologyOne.of_homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (h : HasHomologyOne X) : HasHomologyOne Y := by
  have E : ∀ k, Homology X k ≃ₗ[ℚ] Homology Y k := fun k =>
    (e.singularHomologyIso (ModuleCat.of ℚ ℚ) k).toLinearEquiv
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · rw [← (E 0).finrank_eq]
    exact h.zero
  · rw [← (E 1).finrank_eq]
    exact h.one
  · have := h.two_le k hk
    exact (E k).symm.toEquiv.subsingleton

/-- `X` has the reduced rational homology of the circle. -/
structure HasCircleHomology (X : Type) [TopologicalSpace X] : Prop where
  /-- The reduced homology vanishes in the degrees `k ≠ 1`. -/
  isZero : ∀ k, k ≠ 1 →
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) k).obj (TopCat.of X))
  /-- `H_1(X; ℚ) ≈ ℚ`. -/
  finrank_one : Module.finrank ℚ (Homology X 1) = 1

/-- Having the reduced homology of a circle is invariant under homotopy equivalence. -/
theorem HasCircleHomology.of_homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (h : HasCircleHomology X) : HasCircleHomology Y :=
  ⟨fun k hk => (h.isZero k hk).of_iso (e.reducedSingularHomologyIso (ModuleCat.of ℚ ℚ) k).symm,
    ((e.singularHomologyIso (ModuleCat.of ℚ ℚ) 1).toLinearEquiv.finrank_eq).symm.trans
      h.finrank_one⟩

open Topology in
/-- The two inclusions `A ∩ B → A`, `A ∩ B → B` induce an isomorphism
`H_{n+1}(A ∩ B) ≈ H_{n+1}(A) × H_{n+1}(B)`, if `A`, `B` are open with acyclic union: the
Mayer–Vietoris theorem for the cover of the subspace `A ∪ B`, transported to the sets `A`, `B`,
`A ∩ B`. -/
theorem bijective_homology_inter_prod {Y : Type} [TopologicalSpace Y] {A B : Set Y}
    (hA : IsOpen A) (hB : IsOpen B)
    (hE : ∀ k, IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) k).obj
      (TopCat.of ↥(A ∪ B)))) (n : ℕ) :
    Function.Bijective fun x =>
      (ContinuousMap.singularHomologyMap ℚ (n + 1)
          (ContinuousMap.inclusion (inter_subset_left (s := A) (t := B))) x,
        ContinuousMap.singularHomologyMap ℚ (n + 1)
          (ContinuousMap.inclusion (inter_subset_right (s := A) (t := B))) x) := by
  let U : Set ↥(A ∪ B) := Subtype.val ⁻¹' A
  let V : Set ↥(A ∪ B) := Subtype.val ⁻¹' B
  have hUV : U ∪ V = univ := eq_univ_of_forall fun y => y.property
  let eU : ↥U ≃ₜ ↥A := IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (subset_union_left.trans Subtype.range_coe.symm.subset)
  let eV : ↥V ≃ₜ ↥B := IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (subset_union_right.trans Subtype.range_coe.symm.subset)
  let eUV : ↥(U ∩ V) ≃ₜ ↥(A ∩ B) := IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (inter_subset_left.trans (subset_union_left.trans Subtype.range_coe.symm.subset))
  have bij : ∀ {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (e : X ≃ₜ Z),
      Function.Bijective (ContinuousMap.singularHomologyMap ℚ (n + 1) e.toContinuousMap) := by
    intro X Z _ _ e
    refine Function.bijective_iff_has_inverse.mpr
      ⟨ContinuousMap.singularHomologyMap ℚ (n + 1) e.symm.toContinuousMap, fun x => ?_, fun z => ?_⟩
    · rw [← ContinuousMap.singularHomologyMap_comp, Homeomorph.symm_comp_toContinuousMap,
        ContinuousMap.singularHomologyMap_id]
    · rw [← ContinuousMap.singularHomologyMap_comp, Homeomorph.toContinuousMap_comp_symm,
        ContinuousMap.singularHomologyMap_id]
  have sqU : (ContinuousMap.inclusion (inter_subset_left (s := A) (t := B))).comp
        eUV.toContinuousMap =
      eU.toContinuousMap.comp (ContinuousMap.inclusion (inter_subset_left (s := U) (t := V))) :=
    ContinuousMap.ext fun _ => Subtype.ext rfl
  have sqV : (ContinuousMap.inclusion (inter_subset_right (s := A) (t := B))).comp
        eUV.toContinuousMap =
      eV.toContinuousMap.comp (ContinuousMap.inclusion (inter_subset_right (s := U) (t := V))) :=
    ContinuousMap.ext fun _ => Subtype.ext rfl
  have hMV := bijective_singularHomologyMap_inclusion_prod_neg (k := ℚ) (n := n)
    (hA.preimage continuous_subtypeVal) (hB.preimage continuous_subtypeVal) hUV
    (hE (n + 1)) (hE (n + 2))
  have hΦ := (bij eU).prodMap ((bij eV).comp (neg_involutive.bijective
    (α := ((singularChains ℚ).obj (TopCat.of ↥V)).homology (n + 1))))
  refine (Function.Bijective.of_comp_iff _ (bij eUV)).mp ?_
  convert hΦ.comp hMV using 1
  funext x
  refine Prod.ext ?_ ?_
  · simp only [Function.comp_apply, Prod.map_apply]
    rw [← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp, sqU]
  · simp only [Function.comp_apply, Prod.map_apply, neg_neg]
    rw [← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp, sqV]

/-- The reduced zeroth homology of `A ∩ B` vanishes, and it is nonempty: `H_0 ≈ ℚ`. -/
private theorem finrank_zero_inter {Y : Type} [TopologicalSpace Y] {A B : Set Y} (hA : IsOpen A)
    (hB : IsOpen B) (hne : (A ∩ B).Nonempty)
    (hE : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) 1).obj
      (TopCat.of ↥(A ∪ B))))
    (hA0 : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) 0).obj (TopCat.of A)))
    (hB0 : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) 0).obj (TopCat.of B))) :
    Module.finrank ℚ (Homology ↥(A ∩ B) 0) = 1 := by
  have hred : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) 0).obj
      (TopCat.of ↥(A ∩ B))) := by
    rw [IsZero.iff_id_eq_zero]
    exact TopCat.eq_zero_of_comp_reducedSingularHomologyFunctor_map_inclusion
      (ModuleCat.of ℚ ℚ) (Y := TopCat.of Y) (D := A ∩ B) (E := A ∪ B) hA hB
      inter_subset_left inter_subset_right Subset.rfl rfl hE (𝟙 _) (hA0.eq_of_tgt _ _)
      (hB0.eq_of_tgt _ _)
  obtain ⟨x, hx⟩ := hne
  rw [reducedSingularHomologyFunctor_zero_obj] at hred
  have : Mono ((TopCat.of ↥(A ∩ B)).singularHomology₀ε (ModuleCat.of ℚ ℚ)) :=
    Preadditive.mono_of_isZero_kernel _ hred
  have : IsSplitEpi ((TopCat.of ↥(A ∩ B)).singularHomology₀ε (ModuleCat.of ℚ ℚ)) :=
    IsSplitEpi.mk' ⟨_, singularHomology₀Section_singularHomology₀ε (ModuleCat.of ℚ ℚ)
      (X := TopCat.of ↥(A ∩ B)) ⟨x, hx⟩⟩
  have := isIso_of_mono_of_isSplitEpi
    ((TopCat.of ↥(A ∩ B)).singularHomology₀ε (ModuleCat.of ℚ ℚ))
  exact (asIso ((TopCat.of ↥(A ∩ B)).singularHomology₀ε
    (ModuleCat.of ℚ ℚ))).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)

/-- `H_k(X; ℚ) = 0` for `k ≥ 2` if `X` has the homology of a circle. -/
private theorem HasCircleHomology.subsingleton {X : Type} [TopologicalSpace X]
    (h : HasCircleHomology X) (n : ℕ) : Subsingleton (Homology X (n + 2)) :=
  ModuleCat.subsingleton_of_isZero <| (h.isZero (n + 2) (by omega)).of_iso
    ((reducedSingularHomologySuccIso (ModuleCat.of ℚ ℚ) (n + 1)).app (TopCat.of X)).symm

/-- If `A`, `B` are open in `Y`, `A ∪ B` is acyclic, `A`, `B` have the homology of a circle and
`A ∩ B` is not empty, then `A ∩ B` has the homology (1). -/
theorem hasHomologyOne_inter {Y : Type} [TopologicalSpace Y] {A B : Set Y} (hA : IsOpen A)
    (hB : IsOpen B) (hne : (A ∩ B).Nonempty)
    (hE : ∀ k, IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) k).obj
      (TopCat.of ↥(A ∪ B))))
    (hA1 : HasCircleHomology A) (hB1 : HasCircleHomology B) : HasHomologyOne ↥(A ∩ B) := by
  refine ⟨finrank_zero_inter hA hB hne (hE 1) (hA1.isZero 0 zero_ne_one)
    (hB1.isZero 0 zero_ne_one), ?_, fun k hk => ?_⟩
  · have : Module.Finite ℚ (Homology A 1) :=
      Module.finite_of_finrank_pos (by rw [hA1.finrank_one]; exact zero_lt_one)
    have : Module.Finite ℚ (Homology B 1) :=
      Module.finite_of_finrank_pos (by rw [hB1.finrank_one]; exact zero_lt_one)
    let f : Homology ↥(A ∩ B) 1 →ₗ[ℚ] Homology A 1 × Homology B 1 :=
      (ContinuousMap.singularHomologyMap ℚ 1
          (ContinuousMap.inclusion (inter_subset_left (s := A) (t := B)))).prod
        (ContinuousMap.singularHomologyMap ℚ 1
          (ContinuousMap.inclusion (inter_subset_right (s := A) (t := B))))
    rw [(LinearEquiv.ofBijective f (bijective_homology_inter_prod hA hB hE 0)).finrank_eq,
      Module.finrank_prod, hA1.finrank_one, hB1.finrank_one]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have : Subsingleton (((singularChains ℚ).obj (TopCat.of ↥A)).homology (n + 1 + 1)) :=
      hA1.subsingleton n
    have : Subsingleton (((singularChains ℚ).obj (TopCat.of ↥B)).homology (n + 1 + 1)) :=
      hB1.subsingleton n
    exact (bijective_homology_inter_prod hA hB hE (n + 1)).injective.subsingleton

end TP
