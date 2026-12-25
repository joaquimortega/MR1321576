/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Defs
import TransversalPeriods.LefschetzHopf.ManifoldENR
import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Retract
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

/-!
# The rational homology of a compact manifold is finite

Let `M` be a compact Hausdorff manifold, possibly with boundary and corners.  Then `H_k(M; ℚ)` is
finite dimensional for every `k` (`TP.finite_homology`) and `0` for large `k`
(`TP.exists_subsingleton_homology`).  So the hypotheses of `TP.lefschetzZeta_mul_prod`, the rational
form of the Lefschetz zeta function, hold for the manifolds of the paper.

`M` is a compact Euclidean neighbourhood retract, hence a retract of a finite polyhedron, and its
homology embeds in that of the polyhedron.
-/

public section

open AbstractSimplicialComplex

namespace TP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]

include I

/-- The homology of a compact manifold embeds in that of a finite polyhedron. -/
private theorem exists_injective_homology : ∃ (κ : Type) (L : AbstractSimplicialComplex κ),
    L.faces.Finite ∧ ∀ k, ∃ φ : Homology M k →ₗ[ℚ] Homology (Realization L) k,
      Function.Injective φ := by
  have : TauCeti.IsEuclideanNeighborhoodRetract M :=
    isEuclideanNeighborhoodRetract_of_compactSpace I
  obtain ⟨κ, L, hfin, i, r, hri⟩ :=
    TauCeti.IsEuclideanNeighborhoodRetract.exists_realization_retract.{0} M
  refine ⟨κ, L, hfin, fun k ↦ ⟨ContinuousMap.singularHomologyMap ℚ k i, ?_⟩⟩
  have hid := congrArg (ContinuousMap.singularHomologyMap ℚ k) hri
  rw [ContinuousMap.singularHomologyMap_comp', ContinuousMap.singularHomologyMap_id'] at hid
  exact Function.LeftInverse.injective (g := ContinuousMap.singularHomologyMap ℚ k r)
    (LinearMap.congr_fun hid)

/-- The rational homology of a compact manifold is finite dimensional in every degree. -/
theorem finite_homology (k : ℕ) : Module.Finite ℚ (Homology M k) := by
  obtain ⟨κ, L, hfin, h⟩ := exists_injective_homology I M
  have : Finite (TauCeti.SetLike.Face L) := hfin.to_subtype
  obtain ⟨φ, hφ⟩ := h k
  have : FiniteDimensional ℚ (Homology (Realization L) k) :=
    inferInstanceAs (FiniteDimensional ℚ
      (((TauCeti.singularChains ℚ).obj (TopCat.of (Realization L))).homology k))
  exact Module.Finite.of_injective φ hφ

/-- The rational homology of a compact manifold vanishes in large degrees. -/
theorem exists_subsingleton_homology : ∃ N, ∀ k, N ≤ k → Subsingleton (Homology M k) := by
  obtain ⟨κ, L, hfin, h⟩ := exists_injective_homology I M
  have : Finite (TauCeti.SetLike.Face L) := hfin.to_subtype
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (TauCeti.eventually_isZero_singularHomology_of_finiteCWType (Realization L) (ModuleCat.of ℚ ℚ))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := h k
  have : Subsingleton (Homology (Realization L) k) := ModuleCat.isZero_iff_subsingleton.1 (hN k hk)
  exact hφ.subsingleton

end TP
