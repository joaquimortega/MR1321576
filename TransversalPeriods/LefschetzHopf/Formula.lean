/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Defs
public import TransversalPeriods.LefschetzHopf.LocalIndex
public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Basic
import TransversalPeriods.LefschetzHopf.ManifoldENR
import TransversalPeriods.LefschetzHopf.PolyhedraENR

/-!
# The Lefschetz–Hopf formula

`TP.lefschetzHopf`: for a continuous self-map `g` of a compact Hausdorff manifold `M`, with or
without boundary and corners, whose fixed points are in the interior of `M` and satisfy
`det (1 - dg(x)) ≠ 0`,

`L(g) = ∑_{g x = x} sign det (1 - dg(x))`.

`TP.IsTransversal.lefschetzHopf` is the case of the iterates of a transversal map, which is the one
that the paper uses.  See `blueprint/M12_LefschetzHopf.md`.

## The proof

`M` is a compact Euclidean neighbourhood retract (`ManifoldENR.lean`), so `L(g)` is the fixed point
index of `g` (`PolyhedraENR.lean`, from Tau Ceti); and the index is the sum of the signs
(`LocalIndex.lean`).  The formula is applied to `g` itself, also when `M` has a boundary.
-/

public section

open Function Manifold

namespace TP

/-- The Lefschetz number of the paper is that of Tau Ceti, over `ℚ`. -/
theorem lefschetzNumber_eq_tauCeti {M : Type} [TopologicalSpace M] (f : C(M, M)) :
    lefschetzNumber f = f.lefschetzNumber ℚ :=
  (ContinuousMap.lefschetzNumber_def f).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- The determinant `det (1 - df(x))` of the paper is that of Tau Ceti. -/
theorem fixedPointDet_eq (f : M → M) (x : M) : TauCeti.fixedPointDet I f x = detOneSub I f x :=
  TauCeti.fixedPointDet_def f x

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- **The Lefschetz–Hopf formula.**  Let `M` be a compact Hausdorff manifold, possibly with boundary
and corners, and let `g : M → M` be continuous.  Suppose that every fixed point `x` of `g` is in the
interior of `M`, and that `g` is differentiable at `x` with `det (1 - dg(x)) ≠ 0`.  Then
`L(g) = ∑_{g x = x} sign det (1 - dg(x))`.  (No compatibility of the charts is needed: the
derivative is read in the preferred chart at `x`.) -/
theorem lefschetzHopf {g : C(M, M)} (hint : ∀ x, g x = x → I.IsInteriorPoint x)
    (hg : ∀ x, g x = x → MDifferentiableAt I I g x) (hdet : ∀ x, g x = x → detOneSub I g x ≠ 0) :
    LefschetzHopf I g := by
  have : TauCeti.IsEuclideanNeighborhoodRetract M :=
    isEuclideanNeighborhoodRetract_of_compactSpace I
  simp only [← fixedPointDet_eq] at hdet
  have hindex := globalFixedPointIndex_eq_finsum_sign hint hg hdet
  have hfin : (fixedPoints g).Finite :=
    TauCeti.finite_fixedPoints_of_isNondegenerateFixedPt g.continuous fun x hx ↦
      (TauCeti.fixedPointDet_ne_zero_iff hx (hg x hx)).1 (hdet x hx)
  rw [LefschetzHopf, lefschetzNumber_eq_tauCeti,
    ← g.intCast_globalFixedPointIndex_eq_lefschetzNumber_of_isEuclideanNeighborhoodRetract ℚ,
    hindex, finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Int.cast_sum]
  simp only [fixedPointDet_eq]

/-- The Lefschetz–Hopf formula holds for the iterates of a transversal map. -/
theorem IsTransversal.lefschetzHopf {f : C(M, M)} (hf : IsTransversal I f) {m : ℕ} (hm : 0 < m) :
    LefschetzHopf I (iter f m) := by
  have hsmooth : ContMDiff I I 1 f^[m] := by
    clear hm
    induction m with
    | zero => exact contMDiff_id
    | succ m ih => rw [iterate_succ']; exact hf.contMDiff.comp ih
  refine TP.lefschetzHopf (fun x hx ↦ ?_) (fun x _ ↦ (hsmooth x).mdifferentiableAt one_ne_zero)
    fun x hx ↦ hf.det_ne_zero m hm x hx
  -- `x = f (f^[m-1] x)` is in the interior.
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hx' : f (f^[n] x) = x := (iterate_succ_apply' f n x).symm.trans hx
  exact hf.range_subset ⟨_, hx'⟩

end TP
