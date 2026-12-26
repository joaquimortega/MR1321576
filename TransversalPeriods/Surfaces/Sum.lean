/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Surfaces.Holes
public import TauCeti.Geometry.Manifold.ConnectedSum.Topology
public import TauCeti.Geometry.Manifold.ConnectedSum.Smooth
public import TransversalPeriods.Topology.OpenCover
public import TransversalPeriods.Topology.CircleDegree
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

/-!
# The rational homology of the connected sum of two surfaces

See `blueprint/M16_Surfaces.md`, (S3).
-/

public section

namespace TP

open AlgebraicTopology CategoryTheory CategoryTheory.Limits EuclideanGeometry Function Module Set
  TauCeti Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The gluing relation of the connected sum: for `v ≠ 0`, the point `e₁ v` of `X` is glued to the
point `e₂ (v / ‖v‖²)` of `Y`. -/
@[expose] def GlueRel (e₁ : Plane → X) (e₂ : Plane → Y)
    (p q : {x : X // x ≠ e₁ 0} ⊕ {y : Y // y ≠ e₂ 0}) : Prop :=
  ∃ (v : Plane) (x : {x : X // x ≠ e₁ 0}) (y : {y : Y // y ≠ e₂ 0}), v ≠ 0 ∧ p = .inl x ∧
    q = .inr y ∧ e₁ v = x ∧ e₂ ((‖v‖ ^ 2)⁻¹ • v) = y

/-- The connected sum of `X` and `Y` along the discs `e₁ : ℝ² → X` and `e₂ : ℝ² → Y`: the centres
`e₁ 0`, `e₂ 0` are removed, and the punctured discs are glued by the inversion of `ℝ²` in the unit
circle. -/
@[expose] def ConnSum (e₁ : Plane → X) (e₂ : Plane → Y) : Type :=
  Quot (GlueRel e₁ e₂)

instance (e₁ : Plane → X) (e₂ : Plane → Y) : TopologicalSpace (ConnSum e₁ e₂) :=
  inferInstanceAs (TopologicalSpace (Quot (GlueRel e₁ e₂)))

/-- `ConnSum` is the connected sum of Tau Ceti. -/
theorem nonempty_homeomorph_connectedSum [T1Space X] [T1Space Y] (e₁ : Plane → X)
    (e₂ : Plane → Y) : Nonempty (ConnSum e₁ e₂ ≃ₜ TauCeti.ConnectedSum e₁ e₂) := by
  let h₁ : {x : X // x ≠ e₁ 0} ≃ₜ TauCeti.ConnectedSum.puncture e₁ :=
    Homeomorph.setCongr (TauCeti.ConnectedSum.coe_puncture e₁).symm
  let h₂ : {y : Y // y ≠ e₂ 0} ≃ₜ TauCeti.ConnectedSum.puncture e₂ :=
    Homeomorph.setCongr (TauCeti.ConnectedSum.coe_puncture e₂).symm
  have inv (v : Plane) : inversion 0 1 v = (‖v‖ ^ 2)⁻¹ • v := by
    simp [inversion, dist_zero_right]
  let F : ConnSum e₁ e₂ → TauCeti.ConnectedSum e₁ e₂ :=
    Quot.lift (TauCeti.ConnectedSum.mk e₁ e₂ ∘ Sum.map h₁ h₂) <| by
      rintro _ _ ⟨v, x, y, -, rfl, rfl, hx, hy⟩
      have hy' : e₂ (inversion 0 1 v) = y.val := by rw [inv]; exact hy
      change TauCeti.ConnectedSum.mk e₁ e₂ (.inl (h₁ x)) =
        TauCeti.ConnectedSum.mk e₁ e₂ (.inr (h₂ y))
      rw [TauCeti.ConnectedSum.mk_inl, TauCeti.ConnectedSum.mk_inr]
      have m₁ : e₁ v ∈ TauCeti.ConnectedSum.puncture e₁ :=
        TauCeti.ConnectedSum.mem_puncture.mpr (hx ▸ x.property)
      have m₂ : e₂ (inversion 0 1 v) ∈ TauCeti.ConnectedSum.puncture e₂ :=
        TauCeti.ConnectedSum.mem_puncture.mpr (hy' ▸ y.property)
      have k₁ : h₁ x = ⟨e₁ v, m₁⟩ := Subtype.ext hx.symm
      have k₂ : h₂ y = ⟨e₂ (inversion 0 1 v), m₂⟩ := Subtype.ext hy'.symm
      rw [k₁, k₂]
      exact TauCeti.ConnectedSum.inl_eq_inr v m₁ m₂
  let G : TauCeti.ConnectedSum e₁ e₂ → ConnSum e₁ e₂ :=
    TauCeti.ConnectedSum.lift (fun x => Quot.mk _ (.inl (h₁.symm x)))
      (fun y => Quot.mk _ (.inr (h₂.symm y)))
      (fun v hv _ _ => Quot.sound ⟨v, _, _, hv, rfl, rfl, rfl, (congrArg e₂ (inv v)).symm⟩)
  have hF : Continuous F := continuous_quot_lift _
    ((TauCeti.ConnectedSum.continuous_mk e₁ e₂).comp (h₁.continuous.sumMap h₂.continuous))
  have hG : Continuous G := TauCeti.ConnectedSum.continuous_lift _ _ _
    (continuous_quot_mk.comp (continuous_inl.comp h₁.symm.continuous))
    (continuous_quot_mk.comp (continuous_inr.comp h₂.symm.continuous))
  have GF : LeftInverse G F := by
    refine Quot.ind fun p => ?_
    rcases p with x | y
    · change G (TauCeti.ConnectedSum.mk e₁ e₂ (.inl (h₁ x))) = _
      rw [TauCeti.ConnectedSum.mk_inl]
      exact TauCeti.ConnectedSum.lift_inl _ _ _ _
    · change G (TauCeti.ConnectedSum.mk e₁ e₂ (.inr (h₂ y))) = _
      rw [TauCeti.ConnectedSum.mk_inr]
      exact TauCeti.ConnectedSum.lift_inr _ _ _ _
  have FG : RightInverse G F := fun z => by
    obtain ⟨p, rfl⟩ := TauCeti.ConnectedSum.mk_surjective e₁ e₂ z
    rcases p with x | y
    · rw [TauCeti.ConnectedSum.mk_inl]
      refine (congrArg F (TauCeti.ConnectedSum.lift_inl _ _ _ x)).trans ?_
      exact TauCeti.ConnectedSum.mk_inl e₁ e₂ x
    · rw [TauCeti.ConnectedSum.mk_inr]
      refine (congrArg F (TauCeti.ConnectedSum.lift_inr _ _ _ y)).trans ?_
      exact TauCeti.ConnectedSum.mk_inr e₁ e₂ y
  exact ⟨{ toFun := F, invFun := G, left_inv := GF, right_inv := FG,
           continuous_toFun := hF, continuous_invFun := hG }⟩

/-! ### Mayer–Vietoris -/

local notation "hm" => homologyHom

/-- Elements of a biproduct of modules from their components. -/
private theorem exists_biprod_elem (M N : ModuleCat.{0} ℚ) (a : M) (b : N) :
    ∃ z : (M ⊞ N : ModuleCat ℚ), (biprod.fst : M ⊞ N ⟶ M) z = a ∧
      (biprod.snd : M ⊞ N ⟶ N) z = b := by
  refine ⟨(biprod.inl : M ⟶ M ⊞ N) a + (biprod.inr : N ⟶ M ⊞ N) b, ?_, ?_⟩
  · simp [← ModuleCat.comp_apply]
  · simp [← ModuleCat.comp_apply]

section Cover

variable {Z : Type} [TopologicalSpace Z] {U V : Set Z} (hU : IsOpen U) (hV : IsOpen V)
  (hUV : U ∪ V = univ)

/-- The connecting map of Mayer–Vietoris, as a linear map. -/
private noncomputable def mvδ (n : ℕ) : Homology Z (n + 1) →ₗ[ℚ] Homology ↥(U ∩ V) n :=
  (TopCat.mayerVietorisδ (ModuleCat.of ℚ ℚ) (X := TopCat.of Z) hU hV hUV (n + 1) n rfl).hom

private theorem biprod_elem_zero (M N : ModuleCat.{0} ℚ) (z : (M ⊞ N : ModuleCat ℚ))
    (h₁ : (biprod.fst : M ⊞ N ⟶ M) z = 0) (h₂ : (biprod.snd : M ⊞ N ⟶ N) z = 0) : z = 0 := by
  have h := ConcreteCategory.congr_hom (biprod.total (X := M) (Y := N)) z
  change (biprod.inl : M ⟶ M ⊞ N) ((biprod.fst : M ⊞ N ⟶ M) z) +
    (biprod.inr : N ⟶ M ⊞ N) ((biprod.snd : M ⊞ N ⟶ N) z) = z at h
  rw [h₁, h₂, map_zero, map_zero, add_zero] at h
  exact h.symm

local notation "iU" => ContinuousMap.inclusion (inter_subset_left (s := U) (t := V))
local notation "iV" => ContinuousMap.inclusion (inter_subset_right (s := U) (t := V))
local notation "vU" => ContinuousMap.subtypeVal U
local notation "vV" => ContinuousMap.subtypeVal V

private theorem mv_toBiprod_fst (n : ℕ) (x : Homology ↥(U ∩ V) n) :
    (biprod.fst : Homology ↥U n ⊞ Homology ↥V n ⟶ _)
      ((SSet.mayerVietorisToBiprod (ModuleCat.of ℚ ℚ) (TopCat.toSSet.map (TopCat.ofHom iU))
        (TopCat.toSSet.map (TopCat.ofHom iV)) n) x) = hm n iU x := by
  exact ConcreteCategory.congr_hom (SSet.mayerVietorisToBiprod_fst (ModuleCat.of ℚ ℚ) _ _ n) x

private theorem mv_toBiprod_snd (n : ℕ) (x : Homology ↥(U ∩ V) n) :
    (biprod.snd : Homology ↥U n ⊞ Homology ↥V n ⟶ _)
      ((SSet.mayerVietorisToBiprod (ModuleCat.of ℚ ℚ) (TopCat.toSSet.map (TopCat.ofHom iU))
        (TopCat.toSSet.map (TopCat.ofHom iV)) n) x) = -hm n iV x := by
  exact ConcreteCategory.congr_hom (SSet.mayerVietorisToBiprod_snd (ModuleCat.of ℚ ℚ) _ _ n) x

private theorem mv_fromBiprod (n : ℕ) (a : Homology ↥U n) (b : Homology ↥V n)
    (z : (Homology ↥U n ⊞ Homology ↥V n : ModuleCat ℚ))
    (ha : (biprod.fst : Homology ↥U n ⊞ Homology ↥V n ⟶ _) z = a)
    (hb : (biprod.snd : Homology ↥U n ⊞ Homology ↥V n ⟶ _) z = b) :
    SSet.mayerVietorisFromBiprod (ModuleCat.of ℚ ℚ) (TopCat.toSSet.map (TopCat.ofHom vU))
      (TopCat.toSSet.map (TopCat.ofHom vV)) n z = hm n vU a + hm n vV b := by
  rw [TauCeti.mayerVietorisFromBiprod_eq_desc]
  subst ha hb
  have h := ConcreteCategory.congr_hom (biprod.desc_eq
    (f := ((singularHomologyFunctor _ n).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom vU))
    (g := ((singularHomologyFunctor _ n).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom vV))) z
  exact h

include hU hV hUV in
private theorem mv_exact_inter (n : ℕ) (x : Homology ↥(U ∩ V) n) (h₁ : hm n iU x = 0)
    (h₂ : hm n iV x = 0) : ∃ z, mvδ hU hV hUV n z = x := by
  have h := TopCat.mayerVietoris_exact₁ (ModuleCat.of ℚ ℚ) (X := TopCat.of Z) hU hV hUV
    (n + 1) n rfl
  rw [ShortComplex.moduleCat_exact_iff] at h
  refine h x (biprod_elem_zero _ _ _ ?_ ?_)
  · exact (mv_toBiprod_fst n x).trans h₁
  · exact (mv_toBiprod_snd n x).trans (by rw [h₂]; exact neg_zero)

private theorem mv_inter_zero (n : ℕ) (z : Homology Z (n + 1)) :
    hm n iU (mvδ hU hV hUV n z) = 0 ∧ hm n iV (mvδ hU hV hUV n z) = 0 := by
  have h := ConcreteCategory.congr_hom (TopCat.mayerVietorisδ_toBiprod (ModuleCat.of ℚ ℚ)
    (X := TopCat.of Z) hU hV hUV (n + 1) n rfl) z
  refine ⟨?_, ?_⟩
  · rw [← mv_toBiprod_fst]
    exact (congrArg _ h).trans (map_zero _)
  · rw [← neg_eq_zero, ← mv_toBiprod_snd]
    exact (congrArg _ h).trans (map_zero _)

include hU hV hUV in
private theorem mv_exact_total (n : ℕ) (z : Homology Z (n + 1)) (h : mvδ hU hV hUV n z = 0) :
    ∃ a b, hm (n + 1) vU a + hm (n + 1) vV b = z := by
  have e := TopCat.mayerVietoris_exact₃ (ModuleCat.of ℚ ℚ) (X := TopCat.of Z) hU hV hUV
    (n + 1) n rfl
  rw [ShortComplex.moduleCat_exact_iff] at e
  obtain ⟨y, hy⟩ := e z h
  exact ⟨_, _, (mv_fromBiprod (n + 1) _ _ y rfl rfl).symm.trans hy⟩

include hU hV hUV in
private theorem mv_exact_pieces (n : ℕ) (a : Homology ↥U n) (b : Homology ↥V n)
    (h : hm n vU a = hm n vV b) : ∃ x, hm n iU x = a ∧ hm n iV x = b := by
  have e := TopCat.mayerVietoris_exact₂ (ModuleCat.of ℚ ℚ) (X := TopCat.of Z) hU hV hUV n
  rw [ShortComplex.moduleCat_exact_iff] at e
  obtain ⟨y, ha, hb⟩ := exists_biprod_elem _ _ a (-b)
  obtain ⟨x, hx⟩ := e y ((mv_fromBiprod n a (-b) y ha hb).trans (by
    erw [map_neg, h]
    exact add_neg_cancel _))
  refine ⟨x, ?_, neg_injective ?_⟩
  · exact (mv_toBiprod_fst n x).symm.trans ((congrArg _ hx).trans ha)
  · exact (mv_toBiprod_snd n x).symm.trans ((congrArg _ hx).trans hb)

end Cover

/-! ### The sequence for two open embeddings -/

private theorem homology_symm_apply {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    (e : P ≃ₜ Q) (n : ℕ) (x : Homology P n) :
    hm n e.symm.toContinuousMap (hm n e.toContinuousMap x) = x :=
  e.singularHomologyMap_symm_apply_apply x

private theorem homology_apply_symm {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    (e : P ≃ₜ Q) (n : ℕ) (x : Homology Q n) :
    hm n e.toContinuousMap (hm n e.symm.toContinuousMap x) = x :=
  homology_symm_apply e.symm n x

private theorem homology_homeomorph_injective {P Q : Type} [TopologicalSpace P]
    [TopologicalSpace Q] (e : P ≃ₜ Q) (n : ℕ) :
    Injective (hm n e.toContinuousMap) :=
  LeftInverse.injective (homology_symm_apply e n)

private theorem homology_factor {P A Z : Type} [TopologicalSpace P] [TopologicalSpace A]
    [TopologicalSpace Z] (s : C(P, Z)) (e : A ≃ₜ P) (c : C(A, Z))
    (h : s.comp e.toContinuousMap = c) (n : ℕ) (x : Homology P n) :
    hm n c (hm n e.symm.toContinuousMap x) = hm n s x := by
  subst h
  rw [homologyHom_comp_apply, homology_apply_symm]

/-- The Mayer–Vietoris sequence of a space `Z` covered by two open embeddings `i`, `j`, whose
images meet in the image of `i ∘ f = j ∘ g`. -/
private theorem exists_mayerVietoris {A B W Z : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace W] [TopologicalSpace Z] (i : C(A, Z)) (j : C(B, Z)) (f : C(W, A))
    (g : C(W, B)) (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (hij : range i ∪ range j = univ) (hfg : i.comp f = j.comp g)
    (hemb : IsEmbedding (i.comp f)) (hrange : range (i.comp f) = range i ∩ range j) (n : ℕ) :
    ∃ δ : Homology Z (n + 1) →ₗ[ℚ] Homology W n,
      (∀ x, hm n f x = 0 → hm n g x = 0 → ∃ z, δ z = x) ∧
      (∀ z, hm n f (δ z) = 0 ∧ hm n g (δ z) = 0) ∧
      (∀ z, δ z = 0 → ∃ a b, hm (n + 1) i a + hm (n + 1) j b = z) ∧
      (∀ a b, hm n i a = hm n j b → ∃ x, hm n f x = a ∧ hm n g x = b) := by
  let eA : A ≃ₜ range i := hi.isEmbedding.toHomeomorph
  let eB : B ≃ₜ range j := hj.isEmbedding.toHomeomorph
  let eW : W ≃ₜ ↥(range i ∩ range j) := hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have sA : (ContinuousMap.subtypeVal (range i)).comp eA.toContinuousMap = i := rfl
  have sB : (ContinuousMap.subtypeVal (range j)).comp eB.toContinuousMap = j := rfl
  have sU : (ContinuousMap.inclusion inter_subset_left).comp eW.toContinuousMap =
      eA.toContinuousMap.comp f := rfl
  have sV : (ContinuousMap.inclusion inter_subset_right).comp eW.toContinuousMap =
      eB.toContinuousMap.comp g :=
    ContinuousMap.ext fun w => Subtype.ext (DFunLike.congr_fun hfg w)
  have hU := hi.isOpen_range
  have hV := hj.isOpen_range
  have cU (k : ℕ) (x : Homology W k) :
      hm k (ContinuousMap.inclusion inter_subset_left) (hm k eW.toContinuousMap x) =
        hm k eA.toContinuousMap (hm k f x) := by
    rw [← homologyHom_comp_apply, ← homologyHom_comp_apply, sU]
  have cV (k : ℕ) (x : Homology W k) :
      hm k (ContinuousMap.inclusion inter_subset_right) (hm k eW.toContinuousMap x) =
        hm k eB.toContinuousMap (hm k g x) := by
    rw [← homologyHom_comp_apply, ← homologyHom_comp_apply, sV]
  refine ⟨(hm n eW.symm.toContinuousMap).comp (mvδ hU hV hij n), fun x hf hg => ?_,
    fun z => ⟨?_, ?_⟩, fun z hz => ?_, fun a b hab => ?_⟩
  · obtain ⟨z, hz⟩ := mv_exact_inter hU hV hij n (hm n eW.toContinuousMap x)
      (by rw [cU, hf, map_zero]) (by rw [cV, hg, map_zero])
    exact ⟨z, by rw [LinearMap.comp_apply, hz, homology_symm_apply]⟩
  · refine homology_homeomorph_injective eA n ?_
    rw [← cU, LinearMap.comp_apply, homology_apply_symm, map_zero]
    exact (mv_inter_zero hU hV hij n z).1
  · refine homology_homeomorph_injective eB n ?_
    rw [← cV, LinearMap.comp_apply, homology_apply_symm, map_zero]
    exact (mv_inter_zero hU hV hij n z).2
  · have h0 : mvδ hU hV hij n z = 0 := by
      have := congrArg (hm n eW.toContinuousMap) hz
      rwa [LinearMap.comp_apply, homology_apply_symm, map_zero] at this
    obtain ⟨a, b, hab⟩ := mv_exact_total hU hV hij n z h0
    refine ⟨hm (n + 1) eA.symm.toContinuousMap a, hm (n + 1) eB.symm.toContinuousMap b, ?_⟩
    rw [homology_factor _ eA i sA, homology_factor _ eB j sB, hab]
  · obtain ⟨x, h₁, h₂⟩ := mv_exact_pieces hU hV hij n (hm n eA.toContinuousMap a)
      (hm n eB.toContinuousMap b)
      (by rw [← homologyHom_comp_apply, ← homologyHom_comp_apply, sA, sB, hab])
    refine ⟨hm n eW.symm.toContinuousMap x, homology_homeomorph_injective eA n ?_,
      homology_homeomorph_injective eB n ?_⟩
    · rw [← cU, homology_apply_symm, h₁]
    · rw [← cV, homology_apply_symm, h₂]

/-! ### The punctured plane -/

/-- The plane without the origin has the homology of a circle. -/
private theorem hasCircleHomology_punctured :
    HasCircleHomology ↥({0}ᶜ : Set Plane) := by
  have : ContractibleSpace (Ioi (0 : ℝ)) := (convex_Ioi 0).contractibleSpace ⟨1, one_pos⟩
  obtain ⟨u⟩ := ContractibleSpace.hequiv_unit (Ioi (0 : ℝ))
  let L : Plane ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let e₁ : ({0}ᶜ : Set Plane) ≃ₜ ({0}ᶜ : Set ℂ) :=
    L.toHomeomorph.subtype fun v => by simp
  let e : ContinuousMap.HomotopyEquiv Circle ({0}ᶜ : Set Plane) :=
    ((e₁.toHomotopyEquiv.trans (homeomorphUnitSphereProd ℂ).toHomotopyEquiv).trans
      (((ContinuousMap.HomotopyEquiv.refl _).prodCongr u).trans
        (Homeomorph.prodPUnit _).toHomotopyEquiv)).symm
  exact hasCircleHomology_circle.of_homotopyEquiv e

/-- A contractible space has no homology in positive degrees. -/
private theorem subsingleton_homology_of_contractible (P : Type) [TopologicalSpace P]
    [ContractibleSpace P] (n : ℕ) : Subsingleton (Homology P (n + 1)) := by
  obtain ⟨u⟩ := ContractibleSpace.hequiv_unit P
  have h : IsZero (Homology Unit (n + 1)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ _ _ (by omega)
  exact ModuleCat.subsingleton_of_isZero
    (h.of_iso (u.singularHomologyIso (ModuleCat.of ℚ ℚ) (n + 1)))

/-- A map out of a space with vanishing `H̃_0` is injective on `H_0`. -/
private theorem homology_zero_injective {W A : Type} [TopologicalSpace W] [TopologicalSpace A]
    (f : C(W, A)) (h : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) 0).obj
      (TopCat.of W))) : Injective (hm 0 f) := by
  rw [reducedSingularHomologyFunctor_zero_obj] at h
  have : Mono ((TopCat.of W).singularHomology₀ε (ModuleCat.of ℚ ℚ)) :=
    Preadditive.mono_of_isZero_kernel _ h
  have e := singularHomologyMap_singularHomology₀ε (ModuleCat.of ℚ ℚ) (TopCat.ofHom f)
  rw [← e] at this
  have := mono_of_mono (((singularHomologyFunctor (ModuleCat ℚ) 0).obj (ModuleCat.of ℚ ℚ)).map
    (TopCat.ofHom f)) ((TopCat.of A).singularHomology₀ε (ModuleCat.of ℚ ℚ))
  exact (ModuleCat.mono_iff_injective _).mp this

/-! ### A surface and a disc -/

private theorem subsingleton_two_of_hasBetti {P : Type} [TopologicalSpace P] {b : ℕ}
    (h : HasBetti P b 0) : Subsingleton (Homology P 2) :=
  have := h.finite_two
  Module.finrank_zero_iff.mp h.two

/-- If `H_2(Z) = 0`, the punctured disc is injective in `H_1` of the punctured surface. -/
private theorem injective_punctured_disc {Z : Type} [TopologicalSpace Z] [T2Space Z] {b : ℕ}
    (hZ : HasBetti Z b 0)
    {e : Plane → Z} (he : IsOpenEmbedding e) (f : C(({0}ᶜ : Set Plane), ({e 0}ᶜ : Set Z)))
    (hf : ∀ v, (f v : Z) = e v) : Injective (hm 1 f) := by
  let i : C(({e 0}ᶜ : Set Z), Z) := ContinuousMap.subtypeVal _
  let j : C(Plane, Z) := ⟨e, he.continuous⟩
  have hi : IsOpenEmbedding i := isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have hcomp : i.comp f = j.comp (ContinuousMap.subtypeVal _) := ContinuousMap.ext hf
  have hemb : IsEmbedding (i.comp f) := by
    rw [hcomp]
    exact he.isEmbedding.comp IsEmbedding.subtypeVal
  have hri : range i = {e 0}ᶜ := Subtype.range_coe
  have hij : range i ∪ range j = univ := by
    rw [hri]
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z = e 0
    exacts [Or.inr ⟨0, hz.symm⟩, Or.inl hz]
  have hrange : range (i.comp f) = range i ∩ range j := by
    rw [hcomp, hri]
    change range (e ∘ Subtype.val) = {e 0}ᶜ ∩ range e
    rw [range_comp, Subtype.range_coe, image_compl_eq_range_sdiff_image he.injective,
      image_singleton, sdiff_eq, inter_comm]
  obtain ⟨δ, hδ, -, -, -⟩ := exists_mayerVietoris i j f (ContinuousMap.subtypeVal _) hi he hij
    hcomp hemb hrange 1
  have hZ2 := subsingleton_two_of_hasBetti hZ
  have : Subsingleton (Homology Plane 1) := subsingleton_homology_of_contractible Plane 0
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨z, rfl⟩ := hδ x hx (Subsingleton.elim _ _)
  rw [Subsingleton.elim z 0, map_zero]

/-! ### The count -/

/-- Dimension count in Mayer–Vietoris for two open pieces without `H_2`, whose intersection has the
homology of a circle and is injective in `H_1` of the second piece. -/
private theorem hasBetti_of_cover {A B W Z : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace W] [TopologicalSpace Z] (i : C(A, Z)) (j : C(B, Z)) (f : C(W, A))
    (g : C(W, B)) (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (hij : range i ∪ range j = univ) (hfg : i.comp f = j.comp g)
    (hemb : IsEmbedding (i.comp f)) (hrange : range (i.comp f) = range i ∩ range j)
    (hW : HasCircleHomology W) (hg : Injective (hm 1 g)) [Module.Finite ℚ (Homology A 1)]
    [Module.Finite ℚ (Homology B 1)] [Subsingleton (Homology A 2)]
    [Subsingleton (Homology B 2)] {b : ℕ}
    (hb : b + 1 = finrank ℚ (Homology A 1) + finrank ℚ (Homology B 1)) : HasBetti Z b 0 := by
  obtain ⟨δ₁, -, h₁δ, h₁t, -⟩ := exists_mayerVietoris i j f g hi hj hij hfg hemb hrange 1
  obtain ⟨δ₀, -, h₀δ, h₀t, -⟩ := exists_mayerVietoris i j f g hi hj hij hfg hemb hrange 0
  obtain ⟨-, -, -, -, hp⟩ := exists_mayerVietoris i j f g hi hj hij hfg hemb hrange 1
  have h2 : Subsingleton (Homology Z 2) := by
    refine subsingleton_of_forall_eq 0 fun z => ?_
    have hz : δ₁ z = 0 := hg (by rw [(h₁δ z).2, map_zero])
    obtain ⟨a, c, rfl⟩ := h₁t z hz
    rw [Subsingleton.elim a 0, Subsingleton.elim c 0, map_zero, map_zero, add_zero]
  let ψ := (hm 1 i).coprod (hm 1 j)
  let φ := (hm 1 f).prod (-hm 1 g)
  have hsurj : Surjective ψ := fun z => by
    have hz : δ₀ z = 0 :=
      homology_zero_injective f (hW.isZero 0 zero_ne_one) (by rw [(h₀δ z).1, map_zero])
    obtain ⟨a, c, h⟩ := h₀t z hz
    exact ⟨(a, c), h⟩
  have hker : LinearMap.ker ψ = LinearMap.range φ := by
    refine le_antisymm (fun p hp0 => ?_) ?_
    · obtain ⟨x, h₁, h₂⟩ := hp p.1 (-p.2) (by
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_left hp0)
      exact ⟨x, Prod.ext h₁ (neg_eq_iff_eq_neg.mpr h₂)⟩
    · rintro _ ⟨x, rfl⟩
      change hm 1 i (hm 1 f x) + hm 1 j (-hm 1 g x) = 0
      rw [map_neg, ← homologyHom_comp_apply, ← homologyHom_comp_apply, hfg, add_neg_cancel]
  have hφ : Injective φ := fun x y h => hg (neg_injective (congrArg Prod.snd h))
  have : Module.Finite ℚ (Homology Z 1) := Module.Finite.of_surjective ψ hsurj
  refine ⟨this, inferInstance, ?_, Module.finrank_zero_of_subsingleton⟩
  have h := ψ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
    LinearMap.finrank_range_of_inj hφ, hW.finrank_one, Module.finrank_prod] at h
  omega

/-! ### The connected sum -/

/-- The inversion in the unit circle, on the plane without the origin. -/
private noncomputable def inversionCompl : ({0}ᶜ : Set Plane) ≃ₜ ({0}ᶜ : Set Plane) where
  toFun v := ⟨inversion 0 1 v.val, (inversion_eq_center one_ne_zero).not.mpr v.property⟩
  invFun v := ⟨inversion 0 1 v.val, (inversion_eq_center one_ne_zero).not.mpr v.property⟩
  left_inv _ := Subtype.ext (inversion_inversion 0 one_ne_zero _)
  right_inv _ := Subtype.ext (inversion_inversion 0 one_ne_zero _)
  continuous_toFun := (continuous_const.continuousOn.inversion continuous_const.continuousOn
    continuousOn_id fun _ h => h).domRestrict.subtype_mk _
  continuous_invFun := (continuous_const.continuousOn.inversion continuous_const.continuousOn
    continuousOn_id fun _ h => h).domRestrict.subtype_mk _

private theorem hasBetti_sum_cover {e₁ : Plane → X} {e₂ : Plane → Y} [T1Space X] [T1Space Y]
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (f : C(({0}ᶜ : Set Plane), TauCeti.ConnectedSum.puncture e₁))
    (g : C(({0}ᶜ : Set Plane), TauCeti.ConnectedSum.puncture e₂))
    (hf : ∀ v, (f v : X) = e₁ v) (hg : ∀ v, (g v : Y) = e₂ (inversion 0 1 v.val))
    (hinj : Injective (hm 1 g)) {a b c : ℕ}
    (hU : HasBetti (TauCeti.ConnectedSum.puncture e₁) a 0)
    (hV : HasBetti (TauCeti.ConnectedSum.puncture e₂) b 0) (habc : c + 1 = a + b) :
    HasBetti (TauCeti.ConnectedSum e₁ e₂) c 0 := by
  let i : C(TauCeti.ConnectedSum.puncture e₁, TauCeti.ConnectedSum e₁ e₂) :=
    ⟨_, TauCeti.ConnectedSum.continuous_inl e₁ e₂⟩
  let j : C(TauCeti.ConnectedSum.puncture e₂, TauCeti.ConnectedSum e₁ e₂) :=
    ⟨_, TauCeti.ConnectedSum.continuous_inr e₁ e₂⟩
  have hi : IsOpenEmbedding i := TauCeti.ConnectedSum.isOpenEmbedding_inl h₁ h₂
  have hfg : i.comp f = j.comp g := ContinuousMap.ext fun v =>
    (TauCeti.ConnectedSum.inl_eq_inr_iff h₁.injective).mpr ⟨v, v.property, (hf v).symm, (hg v).symm⟩
  have hfemb : IsEmbedding f := by
    refine (IsEmbedding.subtypeVal.of_comp_iff).mp ?_
    have : Subtype.val ∘ f = e₁ ∘ Subtype.val := funext hf
    rw [this]
    exact h₁.isEmbedding.comp IsEmbedding.subtypeVal
  have hrange : range (i.comp f) = range i ∩ range j := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨mem_range_self _, g v, (DFunLike.congr_fun hfg v).symm⟩
    · rintro _ ⟨⟨x, rfl⟩, y, hy⟩
      obtain ⟨v, hv, hx, -⟩ :=
        (TauCeti.ConnectedSum.inl_eq_inr_iff h₁.injective).mp hy.symm
      exact ⟨⟨v, hv⟩, congrArg i (Subtype.ext ((hf _).trans hx))⟩
  have := hU.finite_one
  have := hV.finite_one
  have := subsingleton_two_of_hasBetti hU
  have := subsingleton_two_of_hasBetti hV
  exact hasBetti_of_cover i j f g hi (TauCeti.ConnectedSum.isOpenEmbedding_inr h₁ h₂)
    (TauCeti.ConnectedSum.range_inl_union_range_inr e₁ e₂) hfg (hi.isEmbedding.comp hfemb) hrange
    hasCircleHomology_punctured hinj (by rw [hU.one, hV.one, habc])

private theorem hasBetti_connectedSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [T2Space X] [T2Space Y] [ConnectedSpace X]
    [ConnectedSpace Y] [ChartedSpace E X] [ChartedSpace E Y] {e₁ : Plane → X} {e₂ : Plane → Y}
    (hE : finrank ℝ E = 2) {a b c : ℕ} (hX : HasBetti X a c) (hY : HasBetti Y b 0)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    HasBetti (TauCeti.ConnectedSum e₁ e₂) (a + b + 1 - c) 0 := by
  have hc : c ≤ 1 := (finrank_compl_singleton hE hX (e₁ 0)).2.2
  have hU : HasBetti (TauCeti.ConnectedSum.puncture e₁) (a + 1 - c) 0 :=
    (hX.compl_singleton hE (e₁ 0)).of_homotopyEquiv
      (Homeomorph.setCongr (TauCeti.ConnectedSum.coe_puncture e₁).symm).toHomotopyEquiv
  let eV : ({e₂ 0}ᶜ : Set Y) ≃ₜ TauCeti.ConnectedSum.puncture e₂ :=
    Homeomorph.setCongr (TauCeti.ConnectedSum.coe_puncture e₂).symm
  have hV : HasBetti (TauCeti.ConnectedSum.puncture e₂) (b + 1 - 0) 0 :=
    (hY.compl_singleton hE (e₂ 0)).of_homotopyEquiv eV.toHomotopyEquiv
  have m₁ (v : ({0}ᶜ : Set Plane)) : e₁ v ∈ TauCeti.ConnectedSum.puncture e₁ :=
    TauCeti.ConnectedSum.mem_puncture.mpr (h₁.injective.ne v.property)
  have m₂ (v : ({0}ᶜ : Set Plane)) : e₂ v ∈ ({e₂ 0}ᶜ : Set Y) := h₂.injective.ne v.property
  let f : C(({0}ᶜ : Set Plane), TauCeti.ConnectedSum.puncture e₁) :=
    ⟨fun v => ⟨e₁ v, m₁ v⟩, (h₁.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let fY : C(({0}ᶜ : Set Plane), ({e₂ 0}ᶜ : Set Y)) :=
    ⟨fun v => ⟨e₂ v, m₂ v⟩, (h₂.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let g := eV.toContinuousMap.comp (fY.comp inversionCompl.toContinuousMap)
  have hg : Injective (hm 1 g) := fun x y h => by
    simp only [g, homologyHom_comp_apply] at h
    exact homology_homeomorph_injective inversionCompl 1
      (injective_punctured_disc hY h₂ fY (fun _ => rfl)
        (homology_homeomorph_injective eV 1 h))
  exact hasBetti_sum_cover h₁ h₂ f g (fun _ => rfl) (fun _ => rfl) hg hU hV (by omega)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [T2Space X] [T2Space Y]
  [ConnectedSpace X] [ConnectedSpace Y] [ChartedSpace E X] [ChartedSpace E Y]
  {e₁ : Plane → X} {e₂ : Plane → Y}

omit [NormedSpace ℝ E] in
/-- The connected sum of two connected surfaces is a connected surface. -/
theorem isSurface_connSum (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    T2Space (ConnSum e₁ e₂) ∧ ConnectedSpace (ConnSum e₁ e₂) ∧
      Nonempty (ChartedSpace E (ConnSum e₁ e₂)) := by
  obtain ⟨h⟩ := nonempty_homeomorph_connectedSum e₁ e₂
  have hrank : 1 < Module.rank ℝ Plane :=
    Module.lt_rank_of_lt_finrank (by rw [finrank_euclideanSpace_fin]; exact one_lt_two)
  have := TauCeti.ConnectedSum.t2Space h₁ h₂
  have := TauCeti.ConnectedSum.connectedSpace hrank h₁ h₂
  let := TauCeti.ConnectedSum.chartedSpace (H := E) h₁ h₂
  exact ⟨h.symm.t2Space, h.symm.surjective.connectedSpace h.symm.continuous,
    ⟨h.symm.isLocalHomeomorph.chartedSpace h.symm.surjective⟩⟩

/-- The homology of the connected sum of two surfaces, if `H_2` of the second one is zero. -/
theorem HasBetti.connSum (hE : finrank ℝ E = 2) {a b c : ℕ} (hX : HasBetti X a c)
    (hY : HasBetti Y b 0) (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    HasBetti (ConnSum e₁ e₂) (a + b + 1 - c) 0 := by
  obtain ⟨h⟩ := nonempty_homeomorph_connectedSum e₁ e₂
  exact (hasBetti_connectedSum hE hX hY h₁ h₂).of_homotopyEquiv h.symm.toHomotopyEquiv

end TP
