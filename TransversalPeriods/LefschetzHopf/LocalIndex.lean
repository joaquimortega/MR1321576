/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint

/-!
# The fixed point index of a map with nondegenerate fixed points in the interior

Let `M` be a compact manifold, possibly with boundary and corners, and `f : M → M` a continuous map
whose fixed points are nondegenerate and lie in the interior of `M`.  If `M` is a Euclidean
neighbourhood retract (always true: `TP.isEuclideanNeighborhoodRetract_of_compactSpace`), then the
fixed point index of `f` is `∑_{f x = x} sign det (1 - df(x))`
(`TP.globalFixedPointIndex_eq_finsum_sign`).

This follows `TauCeti/Geometry/Manifold/FixedPointIndex/Basic.lean`, where `M` has no boundary.
Near an interior point the chart is a homeomorphism onto an open subset of the vector space `E`
(`TP.interiorChart`), and that is all that the computation of the local index needs.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
-/

public section

noncomputable section

open Function Set Topology TopologicalSpace Manifold

namespace TP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The extended chart at `x`, restricted to the points that go to the interior of the range of the
model: a homeomorphism between open subsets of `M` and of `E`. -/
@[expose] def interiorChart (x : M) : OpenPartialHomeomorph M E :=
  (chartAt H x).trans
    { toFun := I
      invFun := I.symm
      source := I ⁻¹' interior (range I)
      target := interior (range I)
      map_source' := fun _ h ↦ h
      map_target' := fun y hy ↦ by rwa [mem_preimage, I.right_inv (interior_subset hy)]
      left_inv' := fun y _ ↦ I.left_inv y
      right_inv' := fun y hy ↦ I.right_inv (interior_subset hy)
      open_source := isOpen_interior.preimage I.continuous
      open_target := isOpen_interior
      continuousOn_toFun := I.continuous.continuousOn
      continuousOn_invFun := I.continuous_symm.continuousOn }

theorem coe_interiorChart (x : M) : ⇑(interiorChart I x) = extChartAt I x := by
  ext y; simp [interiorChart]

theorem coe_interiorChart_symm (x : M) : ⇑(interiorChart I x).symm = (extChartAt I x).symm := by
  ext y; simp [interiorChart]

variable {I}

theorem mem_interiorChart_source {x : M} (hx : I.IsInteriorPoint x) :
    x ∈ (interiorChart I x).source := by
  have h : extChartAt I x x ∈ interior (range I) := hx
  simpa [interiorChart] using h

variable [FiniteDimensional ℝ E] [TauCeti.IsEuclideanNeighborhoodRetract M]

/-- **The local index.**  Let `f : U → M` be the restriction of a continuous map `F : M → M` to an
open set `U`, with a single fixed point `x`.  If `x` is in the interior of `M` and `F` is
differentiable at `x` with `det (1 - dF(x)) ≠ 0`, then the index of `f` is
`sign det (1 - dF(x))`. -/
theorem retractFixedPointIndex_eq_sign {U : Opens M} {f : C(U, M)} {F : C(M, M)}
    (hf : ∀ y : U, f y = F y) {x : M} (hxU : x ∈ U) (hx : F x = x)
    (hfix : ∀ y : U, f y = y → (y : M) = x) (hint : I.IsInteriorPoint x)
    (hF : MDifferentiableAt I I F x) (hdet : TauCeti.fixedPointDet I F x ≠ 0) :
    f.retractFixedPointIndex = SignType.sign (TauCeti.fixedPointDet I F x) := by
  set e := interiorChart I x
  have hxe : x ∈ e.source := mem_interiorChart_source hint
  -- The coordinate expression `g` of `F`, on the open set where it is defined.
  set V : Opens E := ⟨e.target ∩ e.symm ⁻¹' ((U : Set M) ∩ F ⁻¹' e.source),
    e.isOpen_inter_preimage_symm (U.isOpen.inter (e.open_source.preimage F.continuous))⟩
  have hgc : ContinuousOn (fun z ↦ e (F (e.symm z))) V :=
    e.continuousOn.comp (F.continuous.comp_continuousOn (e.continuousOn_symm.mono fun _ h ↦ h.1))
      fun z hz ↦ hz.2.2
  let g : C(V, E) := ⟨fun z ↦ e (F (e.symm z)), hgc.domRestrict⟩
  have hxV : e x ∈ V := by
    refine ⟨e.map_source hxe, ?_, ?_⟩ <;>
      simp only [mem_preimage, e.left_inv hxe, hx, hxe, SetLike.mem_coe, hxU]
  have hgx : g ⟨e x, hxV⟩ = e x := by
    change e (F (e.symm (e x))) = e x
    rw [e.left_inv hxe, hx]
  -- The only fixed point of `g` is the coordinate of `x`.
  have hgfix : {z : V | g z = z} = {⟨e x, hxV⟩} := by
    ext z
    refine ⟨fun hz ↦ Subtype.ext ?_, fun hz ↦ ?_⟩
    · have hz' : e (F (e.symm z)) = z := hz
      have hFz : F (e.symm z) = e.symm z := by
        rw [← e.left_inv z.property.2.2, hz']
      have hzx : e.symm z = x := hfix ⟨_, z.property.2.1⟩ (by rw [hf]; exact hFz)
      rw [← e.right_inv z.property.1, hzx]
    · rw [mem_singleton_iff.1 hz]; exact hgx
  rw [← ContinuousMap.retractFixedPointIndex_eq_of_openPartialHomeomorph hf (e := e)
      (fun y hy ↦ hfix y hy ▸ hxe) (V := V) rfl (g := g) fun z ↦ rfl,
    ContinuousMap.retractFixedPointIndex_eq_fixedPointIndex,
    g.fixedPointIndex_eq_localFixedPointIndex hgfix]
  -- The derivative of the coordinate expression is `dF(x)`.
  let D : E →L[ℝ] E := mfderiv I I F x
  have hnhds : range I ∈ 𝓝 (extChartAt I x x) := mem_interior_iff_mem_nhds.1 hint
  have hd : HasFDerivAt (fun z ↦ e (F (e.symm z))) D (e x) := by
    have h := hF.hasMFDerivAt.2.hasFDerivAt hnhds
    simp only [writtenInExtChartAt, hx] at h
    simp only [e, coe_interiorChart, coe_interiorChart_symm]
    -- The identification of the tangent spaces with `E` is the identity.
    exact h
  have hD : (1 - D).det = TauCeti.fixedPointDet I F x :=
    (hF.hasMFDerivAt.fixedPointDet_eq_det_one_sub (D := D)).symm
  rw [ContinuousMap.localFixedPointIndex_eq_sign_det hgx (.of_forall fun z ↦ rfl) hd (hD ▸ hdet),
    hD]

/-- The index is the sum of the local indices, for finitely many fixed points in `U`. -/
theorem retractFixedPointIndex_eq_sum_sign {U : Opens M} {f : C(U, M)} {F : C(M, M)}
    (hf : ∀ y : U, f y = F y) {s : Finset M} (hs : ∀ x, x ∈ s ↔ x ∈ U ∧ F x = x)
    (hint : ∀ x ∈ s, I.IsInteriorPoint x) (hF : ∀ x ∈ s, MDifferentiableAt I I F x)
    (hdet : ∀ x ∈ s, TauCeti.fixedPointDet I F x ≠ 0) :
    f.retractFixedPointIndex = ∑ x ∈ s, (SignType.sign (TauCeti.fixedPointDet I F x) : ℤ) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    refine f.retractFixedPointIndex_eq_zero_of_forall_ne fun y hy ↦ ?_
    simpa using (hs y).2 ⟨y.property, by rw [← hf, hy]⟩
  | insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hint hF hdet
    -- Split `U` into a neighbourhood `V` of `a` free of `s` and a neighbourhood `W` of `s` free of
    -- `a`.
    obtain ⟨V, hV⟩ : ∃ V : Opens M, (V : Set M) = (U : Set M) ∩ (s : Set M)ᶜ :=
      ⟨⟨_, U.isOpen.inter s.finite_toSet.isClosed.isOpen_compl⟩, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : Opens M, (W : Set M) = (U : Set M) ∩ {a}ᶜ :=
      ⟨⟨_, U.isOpen.inter isClosed_singleton.isOpen_compl⟩, rfl⟩
    have hVU : V ≤ U := fun y hy ↦ (hV.subset hy).1
    have hWU : W ≤ U := fun y hy ↦ (hW.subset hy).1
    have hmem (y : U) (hy : f y = y) : (y : M) ∈ insert a s :=
      (hs y).2 ⟨y.property, by rw [← hf, hy]⟩
    have hfin : {y : U | f y = y}.Finite := ((insert a s).finite_toSet.preimage
      Subtype.val_injective.injOn).subset fun y hy ↦ hmem y hy
    have haU := (hs a).1 (Finset.mem_insert_self a s)
    have haV : a ∈ V := hV.superset ⟨haU.1, ha⟩
    rw [f.retractFixedPointIndex_eq_add hVU hWU hfin.isCompact (fun y hy ↦ ?_) (fun y hy hyV ↦ ?_),
      Finset.sum_insert ha]
    · congr 1
      · refine retractFixedPointIndex_eq_sign (U := V) (fun y ↦ hf _) haV haU.2 (fun y hy ↦ ?_)
          hint.1 hF.1 hdet.1
        exact (Finset.mem_insert.1 (hmem _ hy)).resolve_right (hV.subset y.property).2
      · refine ih (fun y ↦ hf _) (fun x ↦ ⟨fun hx ↦ ?_, fun ⟨hxW, hFx⟩ ↦ ?_⟩) hint.2 hF.2 hdet.2
        · obtain ⟨hxU, hFx⟩ := (hs x).1 (Finset.mem_insert_of_mem hx)
          exact ⟨hW.superset ⟨hxU, fun h ↦ ha (mem_singleton_iff.1 h ▸ hx)⟩, hFx⟩
        · have hxW' := hW.subset hxW
          exact (Finset.mem_insert.1 ((hs x).2 ⟨hxW'.1, hFx⟩)).resolve_left hxW'.2
    · rcases Finset.mem_insert.1 (hmem y hy) with h | h
      · exact .inl (hV.superset ⟨y.property, h ▸ ha⟩)
      · exact .inr (hW.superset ⟨y.property, fun h' ↦ ha (mem_singleton_iff.1 h' ▸ h)⟩)
    · intro hyW
      exact (hV.subset hyV).2 ((Finset.mem_insert.1 (hmem y hy)).resolve_left (hW.subset hyW).2)

/-- **The index of a map with nondegenerate fixed points in the interior** of a compact manifold is
the sum of the signs of `det (1 - dF(x))` over the fixed points. -/
theorem globalFixedPointIndex_eq_finsum_sign [CompactSpace M] {F : C(M, M)}
    (hint : ∀ x, F x = x → I.IsInteriorPoint x) (hF : ∀ x, F x = x → MDifferentiableAt I I F x)
    (hdet : ∀ x, F x = x → TauCeti.fixedPointDet I F x ≠ 0) :
    F.globalFixedPointIndex =
      ∑ᶠ x ∈ fixedPoints F, (SignType.sign (TauCeti.fixedPointDet I F x) : ℤ) := by
  have hfin : (fixedPoints F).Finite :=
    TauCeti.finite_fixedPoints_of_isNondegenerateFixedPt F.continuous fun x hx ↦
      (TauCeti.fixedPointDet_ne_zero_iff hx (hF x hx)).1 (hdet x hx)
  have hmem (x : M) : x ∈ hfin.toFinset ↔ F x = x := by simp [IsFixedPt]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ContinuousMap.globalFixedPointIndex_def,
    retractFixedPointIndex_eq_sum_sign (I := I) (U := ⊤) (F := F) (s := hfin.toFinset) (fun _ ↦ rfl)
      (fun x ↦ by simp [IsFixedPt]) (fun x hx ↦ hint x ((hmem x).1 hx))
      (fun x hx ↦ hF x ((hmem x).1 hx)) fun x hx ↦ hdet x ((hmem x).1 hx)]

end TP
