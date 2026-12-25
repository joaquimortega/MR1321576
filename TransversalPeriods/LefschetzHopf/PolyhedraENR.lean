/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Hopf
public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Retract
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Orientation

/-!
# The Lefschetz–Hopf theorem for compact Euclidean neighbourhood retracts

This file is taken from Tau Ceti, commit `faa3720d8` (see `VENDORED.md`): it has the parts, among
those needed here, of
`TauCeti/AlgebraicTopology/Singular/LefschetzNumber/Hopf.lean` and `Retract.lean` that the version
of Tau Ceti used by this project does not have yet.  Delete it when that version is updated.

The fixed-point index of a continuous self-map `φ` of a compact Euclidean neighbourhood retract is
its Lefschetz number over every field
(`ContinuousMap.`
`intCast_globalFixedPointIndex_eq_lefschetzNumber_of_isEuclideanNeighborhoodRetract`).

The proof is Hopf's.  On a finite polyhedron `|K|`, a self-map `φ` is homotopic to `|a| ∘ b_r⁻¹`,
for a simplicial approximation `a : sd^r K → K` of `φ ∘ b_r`.  The index of the Hopf modification
of this map on the open simplex of an `n`-cell `c` is `(-1) ^ n` times the diagonal entry at `c` of
the chain map `a_# ∘ Sd^r`, and the alternating sum of the traces of that chain map is the
Lefschetz number of `φ`.  A compact Euclidean neighbourhood retract is a retract of a finite
polyhedron, and the index and the Lefschetz number are both commutative.

## References

* H. Hopf, *Über die algebraische Anzahl von Fixpunkten*, Math. Z. 29 (1929), 493–524.
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §6.
-/

public section

noncomputable section

universe u

open Set Topology TopologicalSpace

namespace AbstractSimplicialComplex

section LinearHomeomorph

variable {ι β : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex β}
  {h : Realization L ≃ₜ Realization K}
  (hh : ∀ x : Realization L, (h x : ι →₀ ℝ) =
    Finsupp.linearCombination ℝ (fun w ↦ (h (vertex L w) : ι →₀ ℝ)) x.val)

include hh

/-- A homeomorphism linear on simplices is the linear extension of its values at the vertices. -/
private theorem linearExtension_eq_apply (x : Realization L) :
    L.linearExtension (fun w ↦ (h (vertex L w) : ι →₀ ℝ)) x = h x := by
  rw [linearExtension_apply, hh]

private theorem injective_linearExtension :
    Function.Injective (L.linearExtension fun w ↦ (h (vertex L w) : ι →₀ ℝ)) := fun x y hxy ↦
  h.injective <| Subtype.ext <| by
    rwa [linearExtension_eq_apply hh, linearExtension_eq_apply hh] at hxy

/-- A homeomorphism linear on simplices does not lower the number of barycentric coordinates. -/
private theorem card_support_le_card_support_apply (x : Realization L) :
    x.val.support.card ≤ (h x).val.support.card := by
  simpa only [linearExtension_eq_apply hh] using
    card_support_le_card_support_linearExtension (injective_linearExtension hh) x

variable [DecidableEq ι]
  (a : PreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex)

/-- The composite `|a| ∘ h⁻¹` preserves the skeleta. -/
private theorem card_support_realizationMap_symm_le (y : Realization K) :
    (a.realizationMap (h.symm y)).val.support.card ≤ y.val.support.card :=
  (a.card_support_realizationMap_le _).trans <|
    (card_support_le_card_support_apply hh _).trans_eq (by rw [h.apply_symm_apply])

end LinearHomeomorph

section IteratedSubdivision

variable {ι : Type*} [LinearOrder ι] [Finite ι] {K : AbstractSimplicialComplex ι} {r : ℕ}
  (a : PreAbstractSimplicialComplex.SimplicialMap
    (K.orderedIteratedBarycentricSubdivision r).2.toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex)
  {ε : ℝ} (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1)

/-- **The interior index of a subdivided simplicial map is a diagonal chain entry.** Let
`a : sd^r K → K` be a simplicial map, with `K` on a finite vertex type, and let
`b_r : |sd^r K| ≃ₜ |K|` be the canonical homeomorphism. For every `q`-cell `c` of `K`, the
fixed-point index of the Hopf modification of `|a| ∘ b_r⁻¹` on the open simplex of `c` is, over any
ring `R`, `(-1) ^ q` times the coefficient of `c` in the image of `c` under the chain map
`a_# ∘ Sd^r`:

`i_c(ψ) = (-1) ^ q (a_# ∘ Sd^r)_(c, c)`.

This is `AbstractSimplicialComplex.intCast_hopfSimplexIndex_realizationMap_comp_symm` for
`h = b_r`, since `Sd^r c = ∑_d sign (det H_d) • d` over the `q`-cells `d` of `sd^r K` which `b_r`
maps into the closed simplex of `c`
(`TauCeti.OrderedSimplicialChain.iteratedSubdivision_single_eq_sum`). -/
theorem intCast_hopfSimplexIndex_realizationMap_comp_symm_iteratedSubdivision {R : Type*} [Ring R]
    {q : ℕ} (c : RealizationCell K q) :
    (hopfSimplexIndex hε₀ hε (a.realizationMap.comp
        (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r).symm.toContinuousMap)
        c.val.val : R) =
      (-1) ^ q * TauCeti.OrderedSimplicialChain.map R a q
        (TauCeti.OrderedSimplicialChain.iteratedSubdivision K R q r (Finsupp.single c 1)) c := by
  classical
  set b := K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
  -- `sd^r K` has finitely many vertices, since its realization `|K|` is compact.
  have : Finite (K.orderedIteratedBarycentricSubdivision r).1 :=
    (compactSpace_realization_iff_finite _).1 b.symm.compactSpace
  have := Fintype.ofFinite (RealizationCell (K.orderedIteratedBarycentricSubdivision r).2 q)
  rw [intCast_hopfSimplexIndex_realizationMap_comp_symm
      (orderedIteratedBarycentricSubdivisionRealizationHomeomorph_apply K r) a hε₀ hε c,
    TauCeti.OrderedSimplicialChain.iteratedSubdivision_single_eq_sum, map_sum,
    Finsupp.finsetSum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun d _ ↦ ?_)
  rw [← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

end IteratedSubdivision

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex.SimplicialMap

open AbstractSimplicialComplex CategoryTheory

variable {ι : Type*} [LinearOrder ι] [Finite ι] {K : AbstractSimplicialComplex ι}

/-- The fixed-point index of a skeleton-preserving self-map `g` of `|K|`, for `K` on a finite vertex
type, is the alternating sum of the traces of a chain endomorphism `T` of the ordered chains of `K`
whose diagonal entry at every `n`-cell `c` is `(-1) ^ n` times the index of the Hopf modification of
`g` on the open simplex of `c`. -/
private theorem intCast_globalFixedPointIndex_eq_finsum_neg_one_pow_trace_of_hopfSimplexIndex
    (R : Type*) [CommRing R] {g : C(Realization K, Realization K)}
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card)
    (T : TauCeti.orderedSimplicialChainComplex K R ⟶ TauCeti.orderedSimplicialChainComplex K R)
    (hT : ∀ {ε : ℝ} (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1) {n : ℕ}
      (c : RealizationCell K n), (hopfSimplexIndex hε₀ hε g c.val.val : R) = (-1) ^ n *
        (eqToHom (TauCeti.orderedSimplicialChainComplex_X R n).symm ≫ T.f n ≫
          eqToHom (TauCeti.orderedSimplicialChainComplex_X R n)).hom (Finsupp.single c 1) c) :
    (g.globalFixedPointIndex : R) = ∑ᶠ n : ℕ, (-1 : R) ^ n * LinearMap.trace R _ (T.f n).hom := by
  classical
  have := Fintype.ofFinite ι
  -- A Hopf modification of `g`, for `ε = (#ι + 1)⁻¹`.
  set ε : ℝ := ((Fintype.card ι : ℝ) + 1)⁻¹
  have hε₀ : 0 < ε := by positivity
  have hε : ∀ σ ∈ K, ε * σ.card < 1 := fun σ _ ↦ by
    have h : (σ.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ σ
    rw [← div_eq_inv_mul, div_lt_one (by positivity)]
    linarith
  rw [ContinuousMap.globalFixedPointIndex_eq_of_homotopic
      ⟨hopfModificationHomotopy hε₀ hε g⟩,
    globalFixedPointIndex_hopfModification_eq_sum_hopfSimplexIndex hε₀ hε hg, Int.cast_sum,
    sum_finset_eq_sum_range_sum_realizationCell _ fun σ hσ ↦ by
      rw [hopfSimplexIndex_eq_zero_of_notMem hε₀ hε hσ, Int.cast_zero]]
  -- Above the number of vertices there are no cells, and both sides vanish.
  have hempty (n : ℕ) (hn : Fintype.card ι ≤ n) : IsEmpty (RealizationCell K n) :=
    ⟨fun c ↦ by have := c.property; have := Finset.card_le_univ c.val.val; omega⟩
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (Fintype.card ι)) fun n hn ↦ ?_]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [TauCeti.trace_hom_orderedSimplicialChainComplex_X_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ hT hε₀ hε c
  · rw [Function.mem_support] at hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    have := hempty n (not_lt.1 h)
    exact hn (by rw [TauCeti.trace_hom_orderedSimplicialChainComplex_X_eq_sum]; simp)

end PreAbstractSimplicialComplex.SimplicialMap

/-! ### Continuous self-maps of finite polyhedra -/

namespace ContinuousMap

open AbstractSimplicialComplex PreAbstractSimplicialComplex CategoryTheory TauCeti

/-- The Lefschetz–Hopf theorem `i(φ) = L(φ)` for a self-map `φ` of the realization of a complex on
a finite, linearly ordered vertex type. -/
private theorem intCast_globalFixedPointIndex_realization_eq_lefschetzNumber {ι : Type u}
    [LinearOrder ι] [Finite ι] {K : AbstractSimplicialComplex ι} (k : Type u) [Field k]
    (φ : C(Realization K, Realization K)) :
    (φ.globalFixedPointIndex : k) = φ.lefschetzNumber k := by
  have hfin : K.faces.Finite := Set.toFinite _
  have : Finite (TauCeti.SetLike.Face K) := hfin.to_subtype
  obtain ⟨r, a, ha⟩ :=
    (eventually_exists_isSimplicialApproximation_orderedIterated K hfin φ.continuous).exists
  set b := K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
  -- `φ` is homotopic to `|a| ∘ b_r⁻¹`.
  have hφ : (a.realizationMap.comp b.symm.toContinuousMap).Homotopic φ := by
    have h := (ha.homotopic (φ := φ.comp b.toContinuousMap)).comp
      (Homotopic.refl b.symm.toContinuousMap)
    rwa [comp_assoc, Homeomorph.toContinuousMap_comp_symm, comp_id] at h
  -- Its index is the alternating trace of `a_# ∘ Sd^r`, which is the Lefschetz number of `φ`.
  rw [← globalFixedPointIndex_eq_of_homotopic hφ,
    ← ha.finsum_neg_one_pow_trace_iteratedSubdivision_eq_lefschetzNumber k]
  refine SimplicialMap.intCast_globalFixedPointIndex_eq_finsum_neg_one_pow_trace_of_hopfSimplexIndex
    k (card_support_realizationMap_symm_le
      (orderedIteratedBarycentricSubdivisionRealizationHomeomorph_apply K r) a) _
    fun hε₀ hε n c ↦ ?_
  rw [intCast_hopfSimplexIndex_realizationMap_comp_symm_iteratedSubdivision a hε₀ hε c]
  simp [iteratedSubdivisionHomotopyEquiv_hom_f, orderedSimplicialChainComplexMap_f]

variable (k : Type u) [Field k] {X : Type u} [TopologicalSpace X] {ι : Type u}
  {K : AbstractSimplicialComplex ι}

/-- **The Lefschetz–Hopf theorem for finite polyhedra.** Let `X` be homeomorphic to the realization
of a simplicial complex `K` with finitely many faces. The fixed-point index of every continuous
self-map `φ` of `X` is its Lefschetz number over every field `k`:

`i(φ) = L(φ)`.

Conjugating by the homeomorphism changes neither side
(`ContinuousMap.globalFixedPointIndex_homeomorph_conj`,
`ContinuousMap.lefschetzNumber_homeomorph_conj`). On `|K|`, the index of `φ` is that of the Hopf
modification of `|a| ∘ b_r⁻¹`, for a simplicial approximation `a : sd^r K → K` of `φ ∘ b_r` and the
canonical homeomorphism `b_r : |sd^r K| ≃ₜ |K|`. Its index on the open simplex of an `n`-cell `c`
is `(-1) ^ n` times the diagonal entry at `c` of the chain map `a_# ∘ Sd^r`, and the alternating
sum of the traces of `a_# ∘ Sd^r` is the Lefschetz number of `φ`. -/
theorem intCast_globalFixedPointIndex_eq_lefschetzNumber (hfin : K.faces.Finite)
    (e : Realization K ≃ₜ X) (φ : C(X, X)) :
    (φ.globalFixedPointIndex : k) = φ.lefschetzNumber k := by
  -- Order the vertices, to compute with ordered simplicial chains.
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have : Finite ι :=
    (compactSpace_realization_iff_finite K).1 (K.compactSpace_realization_of_finite_faces hfin)
  have hφ : φ = e.toContinuousMap.comp
      ((e.symm.toContinuousMap.comp (φ.comp e.toContinuousMap)).comp e.symm.toContinuousMap) := by
    ext; simp
  rw [hφ, globalFixedPointIndex_homeomorph_conj, lefschetzNumber_homeomorph_conj]
  exact intCast_globalFixedPointIndex_realization_eq_lefschetzNumber k _

/-- **The Lefschetz number of a self-map of a retract of a finite polyhedron.** Let `X` be a retract
of the realization of a simplicial complex `K` with finitely many faces, by maps `i : X → |K|` and
`r : |K| → X` with `r ∘ i = id`. For every continuous map `φ : X → X`, the self-map `i ∘ φ ∘ r` of
`|K|` has the Lefschetz number of `φ` over every field `k`. The homology of `X` embeds in that of
`|K|` by `i_*`, since `r_* i_* = id`, so it is finite-dimensional, and the trace identity gives
`L(i ∘ φ ∘ r) = L(φ ∘ r ∘ i) = L(φ)`. -/
theorem lefschetzNumber_comp_comp_of_comp_eq_id {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) (i : C(X, Realization K)) (r : C(Realization K, X))
    (hri : r.comp i = ContinuousMap.id X) (φ : C(X, X)) :
    (i.comp (φ.comp r)).lefschetzNumber k = φ.lefschetzNumber k := by
  have : Finite (TauCeti.SetLike.Face K) := hfin.to_subtype
  have (n : ℕ) : FiniteDimensional k (((singularChains k).obj (TopCat.of X)).homology n) := by
    have hid := congrArg (singularHomologyMap k n) hri
    rw [singularHomologyMap_comp', singularHomologyMap_id'] at hid
    exact Module.Finite.of_injective (singularHomologyMap k n i)
      (Function.LeftInverse.injective (g := singularHomologyMap k n r) (LinearMap.congr_fun hid))
  rw [lefschetzNumber_comp_comm (φ.comp r) i, comp_assoc, hri, comp_id]

variable [CompactSpace X] [IsEuclideanNeighborhoodRetract X]

/-- **The Lefschetz–Hopf theorem for compact Euclidean neighbourhood retracts.** The fixed-point
index of every continuous self-map `φ` of a compact Euclidean neighbourhood retract `X`, such as a
compact Hausdorff boundaryless smooth manifold, is its Lefschetz number over every field `k`:

`i(φ) = L(φ)`.

The space `X` is a retract of a finite polyhedron `|L|`, by maps `i : X → |L|` and `r : |L| → X`
with `r ∘ i = id` (`TauCeti.IsEuclideanNeighborhoodRetract.exists_realization_retract`). The
self-map `i ∘ φ ∘ r` of `|L|` has the fixed-point index of `φ ∘ r ∘ i = φ`, by commutativity of the
index (`ContinuousMap.globalFixedPointIndex_comp_comm`), and the Lefschetz number of `φ`
(`ContinuousMap.lefschetzNumber_comp_comp_of_comp_eq_id`), and the theorem holds on `|L|`
(`ContinuousMap.intCast_globalFixedPointIndex_eq_lefschetzNumber`). -/
theorem intCast_globalFixedPointIndex_eq_lefschetzNumber_of_isEuclideanNeighborhoodRetract
    (φ : C(X, X)) : (φ.globalFixedPointIndex : k) = φ.lefschetzNumber k := by
  obtain ⟨κ, L, hfin, i, r, hri⟩ := IsEuclideanNeighborhoodRetract.exists_realization_retract.{u} X
  have : Finite κ :=
    (compactSpace_realization_iff_finite L).1 (L.compactSpace_realization_of_finite_faces hfin)
  have hi : (i.comp (φ.comp r)).globalFixedPointIndex = φ.globalFixedPointIndex := by
    rw [← globalFixedPointIndex_comp_comm i (φ.comp r), comp_assoc, hri, comp_id]
  rw [← hi, ← lefschetzNumber_comp_comp_of_comp_eq_id k hfin i r hri φ]
  exact intCast_globalFixedPointIndex_eq_lefschetzNumber k hfin (Homeomorph.refl _) _

end ContinuousMap
