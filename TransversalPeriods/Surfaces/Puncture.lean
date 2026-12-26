/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.HomologyOne
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
public import TauCeti.Geometry.Manifold.ConnectedSum.Topology

/-!
# The rational homology of a surface without finitely many points

See `blueprint/M16_Surfaces.md`, (S1) and (S2).
-/

public section

namespace TP

open Module Set CategoryTheory Limits TauCeti

/-- `H_1(X; ℚ)` and `H_2(X; ℚ)` are finite dimensional, of dimensions `b₁` and `b₂`. -/
structure HasBetti (X : Type) [TopologicalSpace X] (b₁ b₂ : ℕ) : Prop where
  /-- `H_1(X; ℚ)` is finite dimensional. -/
  finite_one : Module.Finite ℚ (Homology X 1)
  /-- `H_2(X; ℚ)` is finite dimensional. -/
  finite_two : Module.Finite ℚ (Homology X 2)
  /-- The dimension of `H_1(X; ℚ)`. -/
  one : finrank ℚ (Homology X 1) = b₁
  /-- The dimension of `H_2(X; ℚ)`. -/
  two : finrank ℚ (Homology X 2) = b₂

theorem HasBetti.of_homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {b₁ b₂ : ℕ} (h : HasBetti X b₁ b₂) (e : ContinuousMap.HomotopyEquiv X Y) :
    HasBetti Y b₁ b₂ := by
  have F : ∀ k, Homology X k ≃ₗ[ℚ] Homology Y k := fun k =>
    (e.singularHomologyIso (ModuleCat.of ℚ ℚ) k).toLinearEquiv
  have := h.finite_one
  have := h.finite_two
  exact ⟨Module.Finite.equiv (F 1), Module.Finite.equiv (F 2),
    (F 1).finrank_eq.symm.trans h.one, (F 2).finrank_eq.symm.trans h.two⟩

/-- Around every point of a manifold modelled on `E` there is an open disc: an open embedding of
the whole of `E` that takes `0` to the point. -/
theorem exists_isOpenEmbedding_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] (x : X) :
    ∃ g : E → X, Topology.IsOpenEmbedding g ∧ g 0 = x := by
  let φ := chartAt E x
  have hx : x ∈ φ.source := mem_chart_source E x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ x) (φ.map_source hx)
  let β := OpenPartialHomeomorph.univBall (φ x) r
  have hsrc : (β.trans φ.symm).source = univ := by
    refine eq_univ_of_forall fun v => ⟨by simp [β], hball ?_⟩
    rw [← OpenPartialHomeomorph.univBall_target (φ x) hr]
    exact β.map_source (by simp [β])
  refine ⟨β.trans φ.symm, (β.trans φ.symm).isOpenEmbedding hsrc, ?_⟩
  simp [β, OpenPartialHomeomorph.univBall_apply_zero, φ.left_inv hx]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [T2Space X] [ConnectedSpace X] [ChartedSpace E X]

/-- A connected surface with `b₁ = 2` and `b₂ = 0` has the rational homology (1). -/
theorem HasBetti.hasHomologyOne (hE : finrank ℝ E = 2) (h : HasBetti X 2 0) :
    HasHomologyOne X := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ hE
  have := ChartedSpace.locallyPathConnectedSpace E X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine ⟨finrank_singularHomology₀_eq_one (TopCat.of X), h.one, fun k hk => ?_⟩
  rcases hk.eq_or_lt with rfl | hk
  · have := h.finite_two
    exact Module.finrank_zero_iff.1 h.two
  · exact ModuleCat.subsingleton_of_isZero
      (isZero_singularHomology_of_lt (M := X) (ModuleCat.of ℚ ℚ) hE hk)

theorem connectedSpace_compl_singleton (hE : finrank ℝ E = 2) (x : X) :
    ConnectedSpace ↥({x}ᶜ : Set X) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ hE
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  obtain ⟨g, he, h0⟩ := exists_isOpenEmbedding_zero (E := E) x
  have hrank : 1 < Module.rank ℝ E :=
    Module.lt_rank_of_lt_finrank (by rw [hE]; exact one_lt_two)
  have hpre := ConnectedSum.isPreconnected_puncture hrank he
  have hset : (ConnectedSum.puncture g : Set X) = {x}ᶜ := by
    ext y
    rw [SetLike.mem_coe, ConnectedSum.mem_puncture, h0, mem_compl_singleton_iff]
  rw [hset] at hpre
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine isConnected_iff_connectedSpace.1 ⟨⟨g v, fun hc => hv ?_⟩, hpre⟩
  exact he.injective (hc.trans h0.symm)

/-- Dimension count in the exact sequence `0 → V₂ → Q → W → V₁ → 0` with `dim Q = 1`. -/
private theorem finrank_of_exact {V₂ Q W V₁ : Type} [AddCommGroup V₂] [Module ℚ V₂]
    [AddCommGroup Q] [Module ℚ Q] [AddCommGroup W] [Module ℚ W] [AddCommGroup V₁] [Module ℚ V₁]
    [Module.Finite ℚ V₁] (p : V₂ →ₗ[ℚ] Q) (d : Q →ₗ[ℚ] W) (i : W →ₗ[ℚ] V₁)
    (hp : Function.Injective p) (hpd : LinearMap.range p = LinearMap.ker d)
    (hdi : LinearMap.range d = LinearMap.ker i) (hi : Function.Surjective i)
    (hQ : finrank ℚ Q = 1) :
    Module.Finite ℚ W ∧ finrank ℚ W + finrank ℚ V₂ = finrank ℚ V₁ + 1 := by
  have : Module.Finite ℚ Q := Module.finite_of_finrank_eq_succ hQ
  have : Module.Finite ℚ (LinearMap.ker i) := hdi ▸ inferInstance
  have : Module.Finite ℚ (W ⧸ LinearMap.ker i) :=
    Module.Finite.equiv (i.quotKerEquivOfSurjective hi).symm
  have hW : Module.Finite ℚ W := Module.Finite.of_submodule_quotient (LinearMap.ker i)
  refine ⟨hW, ?_⟩
  have h1 := i.finrank_range_add_finrank_ker
  have h2 := d.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hi, finrank_top, ← hdi] at h1
  rw [← hpd, LinearMap.finrank_range_of_inj hp, hQ] at h2
  omega

/-- The exact sequence of the pair `(X, X ∖ x)` of a surface, counted: `b₂ ≤ 1` and
`dim H_1(X ∖ x) = b₁ + 1 - b₂`. -/
theorem finrank_compl_singleton (hE : finrank ℝ E = 2) {b₁ b₂ : ℕ}
    (h : HasBetti X b₁ b₂) (x : X) :
    Module.Finite ℚ (Homology ↥({x}ᶜ : Set X) 1) ∧
      finrank ℚ (Homology ↥({x}ᶜ : Set X) 1) + b₂ = b₁ + 1 ∧ b₂ ≤ 1 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ hE
  have := h.finite_one
  have := h.finite_two
  let R := ModuleCat.of ℚ ℚ
  let P := TopPair.ofSubset ({x}ᶜ : Set (TopCat.of X))
  have hA : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 2).obj R).obj
      (TopCat.of ↥({x}ᶜ : Set X))) :=
    isZero_singularHomology_of_isOpen_ne_univ (M := X) R hE isOpen_compl_singleton
      (fun hc => (hc ▸ mem_univ x : x ∈ ({x}ᶜ : Set X)) rfl) le_rfl
  have hrel : IsZero (P.singularHomology R 1) :=
    isZero_singularHomology_complSingleton_of_ne R (chartAt E x) (mem_chart_source E x) hE
      (by omega)
  let q := (singularHomologyComplSingletonIsoOfFinrankEq R (chartAt E x)
    (mem_chart_source E x) (n := 1) hE).toLinearEquiv
  let Q : ModuleCat ℚ := P.singularHomology R 2
  have hQ : finrank ℚ Q = 1 := q.finrank_eq.trans (Module.finrank_self ℚ)
  have hp : Function.Injective (P.singularHomologyπ R 2).hom :=
    (ModuleCat.mono_iff_injective _).1
      ((P.singularHomology_exact_space R 2).mono_g (hA.eq_of_src _ _))
  have hi := (ModuleCat.epi_iff_surjective _).1
    ((P.singularHomology_exact_space R 1).epi_f (hrel.eq_of_tgt _ _))
  have key := finrank_of_exact (V₁ := Homology X 1) (W := Homology ↥({x}ᶜ : Set X) 1)
    (V₂ := Homology X 2) (P.singularHomologyπ R 2).hom (P.singularHomologyδ R 2 1).hom _ hp
    (P.singularHomology_exact_relative R 2 1).moduleCat_range_eq_ker
    (P.singularHomology_exact_subspace R 2 1).moduleCat_range_eq_ker hi hQ
  refine ⟨key.1, h.two ▸ h.one ▸ key.2, ?_⟩
  have : Module.Finite ℚ Q := Module.finite_of_finrank_eq_succ hQ
  exact h.two ▸ hQ ▸ LinearMap.finrank_le_finrank_of_injective
    (f := (P.singularHomologyπ R 2).hom) hp

/-- The homology of a surface without a point. -/
theorem HasBetti.compl_singleton (hE : finrank ℝ E = 2) {b₁ b₂ : ℕ} (h : HasBetti X b₁ b₂)
    (x : X) : HasBetti ↥({x}ᶜ : Set X) (b₁ + 1 - b₂) 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ hE
  have key := finrank_compl_singleton hE h x
  have hz : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 2).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥({x}ᶜ : Set X))) :=
    isZero_singularHomology_of_isOpen_ne_univ (M := X) _ hE isOpen_compl_singleton
      (fun hc => (hc ▸ mem_univ x : x ∈ ({x}ᶜ : Set X)) rfl) le_rfl
  have : Subsingleton (Homology ↥({x}ᶜ : Set X) 2) := ModuleCat.subsingleton_of_isZero hz
  exact ⟨key.1, inferInstance, by omega, Module.finrank_zero_of_subsingleton⟩

/-- The homology of a surface without `k ≥ 1` points. -/
theorem HasBetti.compl_finset (hE : finrank ℝ E = 2) {b₁ b₂ : ℕ} (h : HasBetti X b₁ b₂)
    (t : Finset X) (ht : t.Nonempty) :
    ConnectedSpace ↥((t : Set X)ᶜ) ∧ HasBetti ↥((t : Set X)ᶜ) (b₁ + t.card - b₂) 0 := by
  have hb : b₂ ≤ 1 := (finrank_compl_singleton hE h (Classical.arbitrary X)).2.2
  induction ht using Finset.Nonempty.cons_induction with
  | singleton x =>
    let f : ({x}ᶜ : Set X) ≃ₜ ((({x} : Finset X) : Set X)ᶜ : Set X) :=
      Homeomorph.setCongr (by rw [Finset.coe_singleton])
    have := connectedSpace_compl_singleton hE x
    rw [Finset.card_singleton]
    exact ⟨f.surjective.connectedSpace f.continuous,
      (h.compl_singleton hE x).of_homotopyEquiv f.toHomotopyEquiv⟩
  | cons y t hy ht ih =>
    let U : TopologicalSpace.Opens X := ⟨(t : Set X)ᶜ, t.finite_toSet.isClosed.isOpen_compl⟩
    have : ConnectedSpace U := ih.1
    have hU : HasBetti U (b₁ + t.card - b₂) 0 := ih.2
    let y' : U := ⟨y, hy⟩
    have hmem : ∀ z : X, z ∈ ((t.cons y hy : Finset X) : Set X)ᶜ ↔ z ≠ y ∧ z ∉ t :=
      fun z => by simp
    let f : ({y'}ᶜ : Set U) ≃ₜ (((t.cons y hy : Finset X) : Set X)ᶜ : Set X) :=
      { toFun := fun z =>
          ⟨z.val.val, (hmem _).2 ⟨fun hc => z.property (Subtype.ext hc), z.val.property⟩⟩
        invFun := fun w => ⟨⟨w.val, ((hmem _).1 w.property).2⟩,
          fun hc => ((hmem _).1 w.property).1 (congrArg Subtype.val hc)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have := connectedSpace_compl_singleton (X := U) hE y'
    refine ⟨f.surjective.connectedSpace f.continuous, ?_⟩
    have hcard : b₁ + (t.cons y hy).card - b₂ = b₁ + t.card - b₂ + 1 - 0 := by
      have := ht.card_pos
      rw [Finset.card_cons]
      omega
    rw [hcard]
    exact (hU.compl_singleton hE y').of_homotopyEquiv f.toHomotopyEquiv

end TP
