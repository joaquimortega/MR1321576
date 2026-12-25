/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Topology.EuclideanNeighborhoodRetract

/-!
# Compact manifolds with corners are Euclidean neighbourhood retracts

Let `I : ModelWithCorners ℝ E H` with `E` finite dimensional, and let `M` be a compact Hausdorff
space with charts in `H`.  Then `M` is a Euclidean neighbourhood retract
(`TP.isEuclideanNeighborhoodRetract_of_compactSpace`).  The charts need not be compatible in any
sense, and `M` may have boundary and corners.

## The proof

* The model `H` is a retract of the vector space `E`, by the maps `I` and `I.symm`.
* For a normal space `Z` let `ExtendsNear Z U` say that every map from a closed subset of `Z` to
  the open set `U` extends to an open neighbourhood, with values in `U`.  By Tietze's theorem and
  the first remark this holds for open subsets of `H`, hence for chart domains.
* If it holds for `U₁` and `U₂` it holds for `U₁ ∪ U₂` (`ExtendsNear.union`; Hanner's theorem).
  So it holds for the compact space `M`.
* `M` embeds in a finite dimensional space `F` (`exists_embedding_of_compactSpace`), and extending
  the inverse of the embedding to a neighbourhood of the image gives the retraction.

## References

* O. Hanner, *Some theorems on absolute neighborhood retracts*, Ark. Mat. 1 (1951), 389–408.
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter IV, §8.
-/

public section

open Set Topology TopologicalSpace Manifold

namespace TP

/-- Every map `f` from a closed subset `A` of `Z` into `U ⊆ X` extends to an open neighbourhood of
`A`, with values in `U`. -/
@[expose] def ExtendsNear (Z : Type*) [TopologicalSpace Z] {X : Type*} [TopologicalSpace X]
    (U : Set X) : Prop :=
  ∀ (A : Set Z) (f : Z → X), IsClosed A → ContinuousOn f A → MapsTo f A U →
    ∃ (V : Set Z) (g : Z → X), IsOpen V ∧ A ⊆ V ∧ ContinuousOn g V ∧ MapsTo g V U ∧ EqOn g f A

namespace ExtendsNear

variable {Z X Y : Type*} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]

theorem empty : ExtendsNear Z (∅ : Set X) := by
  intro A f _ _ hf
  have hA : A = ∅ := eq_empty_of_forall_notMem fun x hx ↦ hf hx
  exact ⟨∅, f, isOpen_empty, hA.subset, continuousOn_empty f, mapsTo_empty f ∅, fun x _ ↦ rfl⟩

/-- The extension property passes to open subsets. -/
theorem mono {U W : Set X} (h : ExtendsNear Z U) (hW : IsOpen W) (hWU : W ⊆ U) :
    ExtendsNear Z W := by
  intro A f hA hf hfW
  obtain ⟨V, g, hV, hAV, hg, -, hgf⟩ := h A f hA hf (hfW.mono_right hWU)
  exact ⟨V ∩ g ⁻¹' W, g, hg.isOpen_inter_preimage hV hW,
    fun x hx ↦ ⟨hAV hx, by rw [mem_preimage, hgf hx]; exact hfW hx⟩, hg.mono inter_subset_left,
    fun x hx ↦ hx.2, hgf⟩

/-- The extension property for the target of a chart gives it for the source. -/
theorem source (e : OpenPartialHomeomorph X Y) (h : ExtendsNear Z e.target) :
    ExtendsNear Z e.source := by
  intro A f hA hf hfe
  obtain ⟨V, g, hV, hAV, hg, hgt, hgf⟩ := h A (e ∘ f) hA (e.continuousOn.comp hf hfe)
    fun x hx ↦ e.map_source (hfe hx)
  refine ⟨V, e.symm ∘ g, hV, hAV, e.continuousOn_symm.comp hg hgt,
    fun x hx ↦ e.map_target (hgt hx), fun x hx ↦ ?_⟩
  rw [Function.comp_apply, hgf hx]
  exact e.left_inv (hfe hx)

/-- **Hanner's theorem** for two open sets. -/
theorem union [NormalSpace Z] {U₁ U₂ : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (h₁ : ExtendsNear Z U₁) (h₂ : ExtendsNear Z U₂) : ExtendsNear Z (U₁ ∪ U₂) := by
  intro A f hA hf hfU
  -- The closed sets of the points of `A` that `f` maps outside `U₂`, resp. outside `U₁`.
  have hcl {U : Set X} (hU : IsOpen U) : IsClosed (A ∩ f ⁻¹' Uᶜ) :=
    hf.preimage_isClosed_of_isClosed hA hU.isClosed_compl
  have hdisj : Disjoint (A ∩ f ⁻¹' U₂ᶜ) (A ∩ f ⁻¹' U₁ᶜ) :=
    disjoint_left.2 fun x hx hx' ↦ (hfU hx.1).elim hx'.2 hx.2
  obtain ⟨φ, hφ0, hφ1, -⟩ := exists_continuous_zero_one_of_isClosed (hcl hU₂) (hcl hU₁) hdisj
  have hf₁ {x : Z} (hx : x ∈ A) (h : φ x ≤ 1 / 2) : f x ∈ U₁ := by
    by_contra hU
    have := hφ1 ⟨hx, hU⟩
    norm_num [this] at h
  have hf₂ {x : Z} (hx : x ∈ A) (h : 1 / 2 ≤ φ x) : f x ∈ U₂ := by
    by_contra hU
    have := hφ0 ⟨hx, hU⟩
    norm_num [this] at h
  have hle : IsClosed {x | φ x ≤ 1 / 2} := isClosed_le φ.continuous continuous_const
  have hge : IsClosed {x | 1 / 2 ≤ φ x} := isClosed_le continuous_const φ.continuous
  have heq : IsClosed {x | φ x = 1 / 2} := isClosed_eq φ.continuous continuous_const
  -- Extend `f` from the slice `φ = 1/2` of `A`, with values in `U₁ ∩ U₂`.
  obtain ⟨V₀, g₀, hV₀, hAV₀, hg₀, hg₀U, hg₀f⟩ :=
    h₁.mono (hU₁.inter hU₂) inter_subset_left (A ∩ {x | φ x = 1 / 2}) f (hA.inter heq)
      (hf.mono inter_subset_left) fun x hx ↦ ⟨hf₁ hx.1 (le_of_eq hx.2), hf₂ hx.1 (ge_of_eq hx.2)⟩
  obtain ⟨W, hW, hAW, hWV⟩ := normal_exists_closure_subset (hA.inter heq) hV₀ hAV₀
  set D := closure W ∩ {x | φ x = 1 / 2}
  have hDcl : IsClosed D := isClosed_closure.inter heq
  classical
  -- `h` is `f` on `A` and `g₀` on `D`.
  let h : Z → X := D.piecewise g₀ f
  have hhD {x : Z} (hx : x ∈ D) : h x = g₀ x := piecewise_eq_of_mem _ _ _ hx
  have hhA {x : Z} (hx : x ∈ A) : h x = f x := by
    by_cases hxD : x ∈ D
    · rw [hhD hxD, hg₀f ⟨hx, hxD.2⟩]
    · exact piecewise_eq_of_notMem _ _ _ hxD
  have hh : ContinuousOn h (A ∪ D) :=
    (hf.congr fun x hx ↦ hhA hx).union_of_isClosed
      ((hg₀.mono fun x (hx : x ∈ D) ↦ hWV hx.1).congr fun x hx ↦ hhD hx) hA hDcl
  -- Extend `h` on each side of the slice.
  obtain ⟨V₁, g₁, hV₁, hBV₁, hg₁, hg₁U, hg₁h⟩ := h₁ (A ∩ {x | φ x ≤ 1 / 2} ∪ D) h
    ((hA.inter hle).union hDcl) (hh.mono (union_subset_union_left _ inter_subset_left)) (by
      rintro x (hx | hx)
      · rw [hhA hx.1]; exact hf₁ hx.1 hx.2
      · rw [hhD hx]; exact (hg₀U (hWV hx.1)).1)
  obtain ⟨V₂, g₂, hV₂, hBV₂, hg₂, hg₂U, hg₂h⟩ := h₂ (A ∩ {x | 1 / 2 ≤ φ x} ∪ D) h
    ((hA.inter hge).union hDcl) (hh.mono (union_subset_union_left _ inter_subset_left)) (by
      rintro x (hx | hx)
      · rw [hhA hx.1]; exact hf₂ hx.1 hx.2
      · rw [hhD hx]; exact (hg₀U (hWV hx.1)).2)
  -- The neighbourhood of `A` on which the two extensions fit together.
  let V : Set Z := ({x | φ x ≤ 1 / 2} ∩ V₁ᶜ ∪ {x | 1 / 2 ≤ φ x} ∩ V₂ᶜ ∪ {x | φ x = 1 / 2} ∩ Wᶜ)ᶜ
  have hVo : IsOpen V := (((hle.inter hV₁.isClosed_compl).union
    (hge.inter hV₂.isClosed_compl)).union (heq.inter hW.isClosed_compl)).isOpen_compl
  have hVV₁ {x : Z} (hx : x ∈ V) (h : φ x ≤ 1 / 2) : x ∈ V₁ := by
    by_contra hn; exact hx (Or.inl (Or.inl ⟨h, hn⟩))
  have hVV₂ {x : Z} (hx : x ∈ V) (h : 1 / 2 ≤ φ x) : x ∈ V₂ := by
    by_contra hn; exact hx (Or.inl (Or.inr ⟨h, hn⟩))
  have hVD {x : Z} (hx : x ∈ V) (h : φ x = 1 / 2) : x ∈ D := by
    refine ⟨subset_closure ?_, h⟩
    by_contra hn; exact hx (Or.inr ⟨h, hn⟩)
  let g : Z → X := {x | φ x ≤ 1 / 2}.piecewise g₁ g₂
  have hgle {x : Z} (hx : φ x ≤ 1 / 2) : g x = g₁ x := piecewise_eq_of_mem _ _ _ hx
  have hgge {x : Z} (hxV : x ∈ V) (hx : 1 / 2 ≤ φ x) : g x = g₂ x := by
    rcases hx.eq_or_lt with h' | h'
    · have hxD := hVD hxV h'.symm
      rw [hgle h'.ge, hg₁h (Or.inr hxD), hg₂h (Or.inr hxD)]
    · exact piecewise_eq_of_notMem _ _ _ (not_le.2 h')
  refine ⟨V, g, hVo, fun x hx ↦ ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rintro ((⟨h', hn⟩ | ⟨h', hn⟩) | ⟨h', hn⟩)
    · exact hn (hBV₁ (Or.inl ⟨hx, h'⟩))
    · exact hn (hBV₂ (Or.inl ⟨hx, h'⟩))
    · exact hn (hAW ⟨hx, h'⟩)
  · have key : ContinuousOn g (V ∩ {x | φ x ≤ 1 / 2} ∪ V ∩ {x | 1 / 2 ≤ φ x}) := by
      have h₁' : ContinuousOn g (V ∩ {x | φ x ≤ 1 / 2}) :=
        (hg₁.mono fun x (hx : x ∈ V ∩ {x | φ x ≤ 1 / 2}) ↦ hVV₁ hx.1 hx.2).congr
          fun x hx ↦ hgle hx.2
      have h₂' : ContinuousOn g (V ∩ {x | 1 / 2 ≤ φ x}) :=
        (hg₂.mono fun x (hx : x ∈ V ∩ {x | 1 / 2 ≤ φ x}) ↦ hVV₂ hx.1 hx.2).congr
          fun x hx ↦ hgge hx.1 hx.2
      intro x hx
      refine continuousWithinAt_union.2 ⟨?_, ?_⟩
      · by_cases h : φ x ≤ 1 / 2
        · exact h₁' x ⟨hx.elim And.left And.left, h⟩
        · exact continuousWithinAt_of_notMem_closure fun hc ↦
            h (hle.closure_subset_iff.2 inter_subset_right hc)
      · by_cases h : 1 / 2 ≤ φ x
        · exact h₂' x ⟨hx.elim And.left And.left, h⟩
        · exact continuousWithinAt_of_notMem_closure fun hc ↦
            h (hge.closure_subset_iff.2 inter_subset_right hc)
    exact key.mono fun x hx ↦ (le_total (φ x) (1 / 2)).imp (fun h ↦ ⟨hx, h⟩) fun h ↦ ⟨hx, h⟩
  · rcases le_total (φ x) (1 / 2) with h' | h'
    · rw [hgle h']; exact Or.inl (hg₁U (hVV₁ hx h'))
    · rw [hgge hx h']; exact Or.inr (hg₂U (hVV₂ hx h'))
  · rcases le_total (φ x) (1 / 2) with h' | h'
    · rw [hgle h', hg₁h (Or.inl ⟨hx, h'⟩), hhA hx]
    · rw [← hhA hx, ← hg₂h (Or.inl ⟨hx, h'⟩)]
      refine hgge ?_ h'
      rintro ((⟨h'', hn⟩ | ⟨h'', hn⟩) | ⟨h'', hn⟩)
      · exact hn (hBV₁ (Or.inl ⟨hx, h''⟩))
      · exact hn (hBV₂ (Or.inl ⟨hx, h''⟩))
      · exact hn (hAW ⟨hx, h''⟩)

/-- Hanner's theorem for finitely many open sets. -/
theorem biUnion [NormalSpace Z] {ι : Type*} (s : Finset ι) {U : ι → Set X}
    (hU : ∀ i ∈ s, IsOpen (U i)) (h : ∀ i ∈ s, ExtendsNear Z (U i)) :
    ExtendsNear Z (⋃ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using empty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    simp only [Finset.mem_insert, forall_eq_or_imp] at hU h
    exact union hU.1 (isOpen_biUnion hU.2) h.1 (ih hU.2 h.2)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]

/-- The model space of a model with corners is a retract of `E`, so it has the extension property,
by Tietze's theorem. -/
theorem univ_of_modelWithCorners [NormalSpace Z] (I : ModelWithCorners ℝ E H) :
    ExtendsNear Z (univ : Set H) := by
  intro A f hA hf _
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hA
    (⟨A.domRestrict (I ∘ f), (I.continuous.comp_continuousOn hf).domRestrict⟩ : C(A, E))
  refine ⟨univ, I.symm ∘ F, isOpen_univ, subset_univ A,
    (I.continuous_symm.comp F.continuous).continuousOn, mapsTo_univ _ _, fun x hx ↦ ?_⟩
  have h : F x = I (f x) := congrArg (fun G : C(A, E) ↦ G ⟨x, hx⟩) hF
  rw [Function.comp_apply, h, I.left_inv]

end ExtendsNear

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]

/-- A compact Hausdorff space with charts in `H` is covered by finitely many chart domains. -/
theorem exists_finset_iUnion_chartAt_source (H : Type*) [TopologicalSpace H] (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] :
    ∃ s : Finset M, ⋃ x ∈ s, (chartAt H x).source = univ := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ (chartAt H x).source)
    (fun x ↦ (chartAt H x).open_source) fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source H x⟩
  exact ⟨s, univ_subset_iff.1 hs⟩

/-- A compact Hausdorff space with charts in `H` has a topological embedding in a finite power of
`ℝ × E`, given by the charts and a partition of unity. -/
theorem exists_embedding_of_compactSpace (I : ModelWithCorners ℝ E H) :
    ∃ (s : Finset M) (Φ : M → s → ℝ × E), IsClosedEmbedding Φ := by
  obtain ⟨s, hs⟩ := exists_finset_iUnion_chartAt_source H M
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (s := univ) isClosed_univ
    (fun i : s ↦ (chartAt H (i : M)).source) (fun i ↦ (chartAt H (i : M)).open_source) (by
      intro x _
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (hs.symm.subset (mem_univ x))
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩)
  refine ⟨s, fun x i ↦ (ρ i x, ρ i x • I (chartAt H (i : M) x)), ?_⟩
  have hcont : Continuous fun x (i : s) ↦ (ρ i x, ρ i x • I (chartAt H (i : M) x)) := by
    refine continuous_pi fun i ↦ (ρ i).continuous.prodMk ?_
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases hx : x ∈ tsupport (ρ i)
    · exact (ρ i).continuous.continuousAt.smul
        (I.continuousAt.comp ((chartAt H (i : M)).continuousAt (hρ i hx)))
    · have h0 : (fun y ↦ ρ i y • I (chartAt H (i : M) y)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [(notMem_tsupport_iff_eventuallyEq).1 hx] with y hy
        rw [hy, Pi.zero_apply, zero_smul]
      exact continuousAt_const.congr h0.symm
  refine hcont.isClosedEmbedding fun x y hxy ↦ ?_
  obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ x)
  have h1 : ρ i x = ρ i y := congrArg Prod.fst (congrFun hxy i)
  have h2 : ρ i x • I (chartAt H (i : M) x) = ρ i y • I (chartAt H (i : M) y) :=
    congrArg Prod.snd (congrFun hxy i)
  rw [← h1] at h2
  have hmem {z : M} (hz : 0 < ρ i z) : z ∈ (chartAt H (i : M)).source :=
    hρ i (subset_tsupport _ hz.ne')
  exact (chartAt H (i : M)).injOn (hmem hi) (hmem (h1 ▸ hi))
    (I.injective (smul_right_injective E hi.ne' h2))

variable [FiniteDimensional ℝ E]

/-- **A compact manifold with corners is a Euclidean neighbourhood retract.**  Only the charts are
used: no compatibility between them is assumed. -/
theorem isEuclideanNeighborhoodRetract_of_compactSpace (I : ModelWithCorners ℝ E H) :
    TauCeti.IsEuclideanNeighborhoodRetract M := by
  obtain ⟨s, Φ, hΦ⟩ := exists_embedding_of_compactSpace (M := M) I
  rcases isEmpty_or_nonempty M with hM | hM
  · infer_instance
  have hext : ExtendsNear (s → ℝ × E) (univ : Set M) := by
    obtain ⟨t, ht⟩ := exists_finset_iUnion_chartAt_source H M
    rw [← ht]
    exact ExtendsNear.biUnion t (fun x _ ↦ (chartAt H x).open_source) fun x _ ↦
      .source _ ((ExtendsNear.univ_of_modelWithCorners I).mono (chartAt H x).open_target
        (subset_univ _))
  -- The inverse of the embedding extends to a neighbourhood `V` of the image.
  have hinv : Function.LeftInverse (Function.invFun Φ) Φ := Function.leftInverse_invFun hΦ.injective
  have hcont : ContinuousOn (Function.invFun Φ) (range Φ) := by
    refine continuousOn_iff_continuous_domRestrict.2
      (hΦ.isEmbedding.toHomeomorph.symm.continuous.congr ?_)
    rintro ⟨_, x, rfl⟩
    exact (hΦ.isEmbedding.toHomeomorph.symm_apply_eq.2 rfl).trans (hinv x).symm
  obtain ⟨V, g, hV, hΦV, hg, -, hgΦ⟩ :=
    hext (range Φ) (Function.invFun Φ) hΦ.isClosed_range hcont (mapsTo_univ _ _)
  exact TauCeti.NeighborhoodRetraction.isEuclideanNeighborhoodRetract
    { nhd := ⟨V, hV⟩
      incl := ⟨fun x ↦ ⟨Φ x, hΦV (mem_range_self x)⟩, hΦ.continuous.subtype_mk _⟩
      retract := ⟨V.domRestrict g, hg.domRestrict⟩
      retract_incl := fun x ↦ (hgΦ (mem_range_self x)).trans (hinv x) }

end TP
