/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Surfaces.Puncture
public import TransversalPeriods.Topology.OpenCover
public import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Surfaces with holes

See `blueprint/M16_Surfaces.md`, (S2).
-/

public section

namespace TP

open Function Metric Module Set Topology

/-- The plane, as a Euclidean space. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The maps `e i : ℝ² → X` are open embeddings with pairwise disjoint images. -/
structure DisjointDiscs {X : Type} [TopologicalSpace X] {k : ℕ} (e : Fin k → Plane → X) : Prop where
  /-- Every `e i` is an open embedding. -/
  isOpenEmbedding : ∀ i, IsOpenEmbedding (e i)
  /-- The images are pairwise disjoint. -/
  disjoint : Pairwise (Disjoint on fun i => range (e i))

/-- The space `X` with `k` holes: `X` without the images of the open unit disc by the maps `e i`. -/
@[expose] noncomputable def withHoles {X : Type} {k : ℕ} (e : Fin k → Plane → X) : Set X :=
  (⋃ i, e i '' ball 0 1)ᶜ

/-- One open embedding of the plane into a nonempty surface. -/
private lemma exists_isOpenEmbedding_plane {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : finrank ℝ E = 2) (X : Type) [TopologicalSpace X] [ChartedSpace E X] [Nonempty X] :
    ∃ g : Plane → X, IsOpenEmbedding g := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  obtain ⟨x⟩ := ‹Nonempty X›
  let L : Plane ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  obtain ⟨g, hg, -⟩ := exists_isOpenEmbedding_zero (E := E) x
  exact ⟨g ∘ L, hg.comp L.toHomeomorph.isOpenEmbedding⟩

/-- Holes exist: every nonempty surface contains `k` disjoint discs, for every `k`. -/
theorem exists_disjointDiscs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : finrank ℝ E = 2) (X : Type) [TopologicalSpace X] [ChartedSpace E X] [Nonempty X]
    (k : ℕ) : ∃ e : Fin k → Plane → X, DisjointDiscs e := by
  obtain ⟨g, hg⟩ := exists_isOpenEmbedding_plane hE X
  let c : Fin k → Plane := fun i => EuclideanSpace.single 0 (3 * (i : ℝ))
  let u : Fin k → Plane → Plane := fun i => OpenPartialHomeomorph.univBall (c i) 1
  have hu : ∀ i, IsOpenEmbedding (u i) := fun i =>
    (OpenPartialHomeomorph.univBall (c i) 1).isOpenEmbedding (by simp)
  have hrange : ∀ i, range (u i) = ball (c i) 1 := fun i => by
    rw [← image_univ, ← OpenPartialHomeomorph.univBall_source (c i) 1,
      OpenPartialHomeomorph.image_source_eq_target,
      OpenPartialHomeomorph.univBall_target _ one_pos]
  refine ⟨fun i => g ∘ u i, fun i => hg.comp (hu i), fun i j hij => ?_⟩
  simp only [onFun, range_comp, hrange]
  refine (disjoint_image_iff hg.injective).2 (ball_disjoint_ball ?_)
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by
      have := Fin.val_ne_of_ne hij
      omega
    exact_mod_cast Int.one_le_abs this
  have h2 : dist (c i) (c j) = 3 * |(i : ℝ) - j| := by
    simp only [c, PiLp.dist_single_same, Real.dist_eq, ← mul_sub, abs_mul, Nat.abs_ofNat]
  linarith

namespace DisjointDiscs

variable {X : Type} [TopologicalSpace X] {k : ℕ} {e : Fin k → Plane → X}

private lemma injective_center (he : DisjointDiscs e) : Injective fun i => e i 0 := by
  intro i j (hij : e i 0 = e j 0)
  by_contra h
  exact disjoint_left.1 (he.disjoint h) (mem_range_self 0) (hij ▸ mem_range_self 0)

private lemma isOpenEmbedding_uncurry (he : DisjointDiscs e) :
    IsOpenEmbedding fun y : Fin k × Plane => e y.1 y.2 := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_prod_of_discrete_left.2 fun i => (he.isOpenEmbedding i).continuous
  · rintro ⟨i, v⟩ ⟨j, w⟩ (h : e i v = e j w)
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (he.disjoint hij) (mem_range_self v) (h ▸ mem_range_self w)
    rw [(he.isOpenEmbedding i).injective h]
  · exact isOpenMap_prod_of_discrete_left.2 fun i => (he.isOpenEmbedding i).isOpenMap

end DisjointDiscs

/-- The radial factor which pushes a nonzero vector out of the open unit disc. -/
private noncomputable def push (τ : ℝ) (v : Plane) : ℝ := (1 - τ) * max 1 ‖v‖⁻¹ + τ

private lemma one_le_push {τ : ℝ} (h1 : τ ≤ 1) (v : Plane) : 1 ≤ push τ v := by
  have := mul_le_mul_of_nonneg_left (le_max_left 1 ‖v‖⁻¹) (sub_nonneg.2 h1)
  unfold push
  linarith

private lemma push_of_one_le (τ : ℝ) {v : Plane} (hv : 1 ≤ ‖v‖) : push τ v = 1 := by
  rw [push, max_eq_left (inv_le_one_of_one_le₀ hv)]
  ring

private lemma push_smul_ne_zero {τ : ℝ} (h1 : τ ≤ 1) {v : Plane} (hv : v ≠ 0) :
    push τ v • v ≠ 0 :=
  smul_ne_zero (zero_lt_one.trans_le (one_le_push h1 v)).ne' hv

private lemma one_le_norm_push_zero {v : Plane} (hv : v ≠ 0) : 1 ≤ ‖push 0 v • v‖ := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h : push 0 v = max 1 ‖v‖⁻¹ := by simp [push]
  rw [h, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
  calc (1 : ℝ) = ‖v‖⁻¹ * ‖v‖ := (inv_mul_cancel₀ hn.ne').symm
    _ ≤ max 1 ‖v‖⁻¹ * ‖v‖ := by gcongr; exact le_max_right _ _

/-- The radial deformation retraction of the punctured planes onto the complements of the open
unit discs. -/
private lemma exists_radial (k : ℕ) :
    ∃ (hts : {y : Fin k × Plane | 1 ≤ ‖y.2‖} ⊆ {y | y.2 ≠ 0})
      (r : C({y : Fin k × Plane | y.2 ≠ 0}, {y : Fin k × Plane | 1 ≤ ‖y.2‖})),
      Nonempty (((ContinuousMap.inclusion hts).comp r).HomotopyRel
        (.id _) {y | (y : Fin k × Plane) ∈ {y : Fin k × Plane | 1 ≤ ‖y.2‖}}) := by
  have hts : {y : Fin k × Plane | 1 ≤ ‖y.2‖} ⊆ {y | y.2 ≠ 0} := fun y (hy : 1 ≤ ‖y.2‖) =>
    norm_pos_iff.1 (zero_lt_one.trans_le hy)
  have hc : Continuous fun p : unitInterval × {y : Fin k × Plane | y.2 ≠ 0} =>
      push p.1 p.2.val.2 := by
    have hv : Continuous fun p : unitInterval × {y : Fin k × Plane | y.2 ≠ 0} => p.2.val.2 := by
      fun_prop
    have hinv := hv.norm.inv₀ fun p => norm_ne_zero_iff.2 p.2.property
    unfold push
    exact ((continuous_const.sub (by fun_prop)).mul (continuous_const.max hinv)).add
      (by fun_prop)
  let G : C(unitInterval × {y : Fin k × Plane | y.2 ≠ 0}, {y : Fin k × Plane | y.2 ≠ 0}) :=
    ⟨fun p => ⟨(p.2.val.1, push p.1 p.2.val.2 • p.2.val.2),
      push_smul_ne_zero p.1.property.2 p.2.property⟩,
      ((by fun_prop : Continuous _).prodMk (hc.smul (by fun_prop))).subtype_mk _⟩
  let r : C({y : Fin k × Plane | y.2 ≠ 0}, {y : Fin k × Plane | 1 ≤ ‖y.2‖}) :=
    ⟨fun y => ⟨(G (0, y)).val, one_le_norm_push_zero y.property⟩,
      (continuous_subtypeVal.comp
        (G.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  refine ⟨hts, r, ⟨{ toFun := G, map_zero_left := fun _ => rfl, map_one_left := ?_, prop' := ?_ }⟩⟩
  · intro y
    refine Subtype.ext (Prod.ext rfl ?_)
    simp [G, push]
  · intro τ y (hy : 1 ≤ ‖y.val.2‖)
    refine Subtype.ext (Prod.ext rfl ?_)
    change push τ y.val.2 • y.val.2 = push 0 y.val.2 • y.val.2
    rw [push_of_one_le _ hy, push_of_one_le _ hy]

/-- A surface with holes is a deformation retract of the surface without the centres. -/
theorem DisjointDiscs.nonempty_homotopyEquiv {X : Type} [TopologicalSpace X] [T2Space X] {k : ℕ}
    {e : Fin k → Plane → X} (he : DisjointDiscs e) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥((range fun i => e i 0)ᶜ) (withHoles e)) := by
  let j : Fin k × Plane → X := fun y => e y.1 y.2
  have hj : IsOpenEmbedding j := he.isOpenEmbedding_uncurry
  have hA : (⋃ i, e i '' ball 0 1) = j '' {y | 1 ≤ ‖y.2‖}ᶜ := by
    ext x
    simp [j]
  have hB : (range fun i => e i 0) = j '' {y | y.2 ≠ 0}ᶜ := by
    ext x
    simp [j]
  have hTS : withHoles e ⊆ (range fun i => e i 0)ᶜ := by
    refine compl_subset_compl.2 (range_subset_iff.2 fun i => ?_)
    exact mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_ball_self one_pos)⟩
  let C : Set X := ⋃ i, e i '' closedBall 0 1
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall _ _).image (he.isOpenEmbedding i).continuous).isClosed
  have hSV : (range fun i => e i 0)ᶜ \ range j ⊆ Cᶜ := by
    rintro x ⟨-, hx⟩ hxC
    obtain ⟨i, v, -, rfl⟩ := mem_iUnion.1 hxC
    exact hx ⟨(i, v), rfl⟩
  have hVT : (range fun i => e i 0)ᶜ ∩ Cᶜ ⊆ withHoles e := fun x hx =>
    compl_subset_compl.2 (iUnion_mono fun i => image_mono ball_subset_closedBall) hx.2
  obtain ⟨hts, r, ⟨H⟩⟩ := exists_radial k
  obtain ⟨R, hR, ⟨G⟩⟩ := hj.exists_deformation_of_preimage hTS hts
    (by rw [hB, preimage_compl, preimage_image_eq _ hj.injective, compl_compl])
    (by rw [withHoles, hA, preimage_compl, preimage_image_eq _ hj.injective, compl_compl])
    hC.isOpen_compl hSV hVT r H
  have hR' : R.comp (ContinuousMap.inclusion hTS) = .id _ := ContinuousMap.ext hR
  exact ⟨{ toFun := R
           invFun := ContinuousMap.inclusion hTS
           left_inv := ⟨G.toHomotopy⟩
           right_inv := hR' ▸ .refl _ }⟩

/-- The homology of a surface without the centres of the holes. -/
private lemma HasBetti.compl_centers {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : finrank ℝ E = 2) {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace E X] {b₁ b₂ k : ℕ} (h : HasBetti X b₁ b₂) (hk : 0 < k)
    {e : Fin k → Plane → X} (he : DisjointDiscs e) :
    ConnectedSpace ↥((range fun i => e i 0)ᶜ) ∧
      HasBetti ↥((range fun i => e i 0)ᶜ) (b₁ + k - b₂) 0 := by
  classical
  let t : Finset X := Finset.univ.image fun i => e i 0
  have ht : (t : Set X) = range fun i => e i 0 := by simp [t]
  have hcard : t.card = k := by
    rw [Finset.card_image_of_injective _ he.injective_center, Finset.card_univ, Fintype.card_fin]
  have := h.compl_finset hE t (Finset.card_pos.1 (hcard ▸ hk))
  rwa [ht, hcard] at this

/-- A connected surface with `k ≥ 1` holes has the rational homology (1) if
`b₁ + k = b₂ + 2`. -/
theorem HasBetti.hasHomologyOne_withHoles {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : finrank ℝ E = 2) {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace E X] {b₁ b₂ k : ℕ} (h : HasBetti X b₁ b₂) (hk : 0 < k)
    (hb : b₁ + k = b₂ + 2) {e : Fin k → Plane → X} (he : DisjointDiscs e) :
    HasHomologyOne (withHoles e) := by
  obtain ⟨hconn, hbetti⟩ := h.compl_centers hE hk he
  let U : TopologicalSpace.Opens X :=
    ⟨(range fun i => e i 0)ᶜ, (finite_range _).isClosed.isOpen_compl⟩
  have : ChartedSpace E ↥((range fun i => e i 0)ᶜ) := inferInstanceAs (ChartedSpace E U)
  rw [show b₁ + k - b₂ = 2 by omega] at hbetti
  obtain ⟨f⟩ := he.nonempty_homotopyEquiv
  exact (hbetti.hasHomologyOne hE).of_homotopyEquiv f

/-- The first Betti number of a connected surface with `k ≥ 1` holes. -/
theorem HasBetti.withHoles {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : finrank ℝ E = 2) {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace E X] {b₁ b₂ k : ℕ} (h : HasBetti X b₁ b₂) (hk : 0 < k)
    {e : Fin k → Plane → X} (he : DisjointDiscs e) :
    HasBetti (TP.withHoles e) (b₁ + k - b₂) 0 := by
  obtain ⟨f⟩ := he.nonempty_homotopyEquiv
  exact (h.compl_centers hE hk he).2.of_homotopyEquiv f

end TP
