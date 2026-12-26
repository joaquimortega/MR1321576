/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Main
public import TransversalPeriods.Realization.Action
public import TransversalPeriods.Realization.Planar

/-!
# Every integer matrix is the action on `H_1` of a transversal map

So the statements with `TP.ForcesPeriod` are not vacuous, for any `(t, d)`.
See `blueprint/M15_Realization.md`.
-/

public section

namespace TP

open Manifold Set
open scoped ContDiff

private lemma figureEight_subset_holedDisc : figureEight ⊆ holedDisc := by
  intro z hz
  rw [← setOf_holedDiscFn_le]
  have h := figureEight_subset_setOf_holedDiscFn_lt hz
  rw [mem_ofPred_eq] at h ⊢
  exact h.le

private lemma iterate_planarMap_mem (A : Matrix (Fin 2) (Fin 2) ℤ) {z : ℂ} (hz : z ∈ holedDisc) :
    ∀ n, (planarMap A)^[n] z ∈ holedDisc
  | 0 => hz
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact figureEight_subset_holedDisc (planarMap_mem_figureEight A _)

open Finset in
private lemma hasFDeriv_iterate_planarMap (A : Matrix (Fin 2) (Fin 2) ℤ) {z : ℂ}
    (hz : z ∈ holedDisc) (n : ℕ) :
    DifferentiableAt ℝ (planarMap A)^[n + 1] z ∧ ∀ v, fderiv ℝ (planarMap A)^[n + 1] z v =
      v.im * (((∏ k ∈ range n, (slope A ((planarMap A)^[k] z)).im : ℝ) : ℂ) *
        slope A ((planarMap A)^[n] z)) := by
  induction n with
  | zero =>
    refine ⟨(contDiffAt_planarMap A hz).differentiableAt one_ne_zero, fun v => ?_⟩
    simpa using fderiv_planarMap_apply A hz v
  | succ n ih =>
    have hw := iterate_planarMap_mem A hz (n + 1)
    have hF := (contDiffAt_planarMap A hw).differentiableAt one_ne_zero
    rw [Function.iterate_succ' (planarMap A) (n + 1)]
    refine ⟨hF.comp z ih.1, fun v => ?_⟩
    rw [fderiv_comp z hF ih.1, ContinuousLinearMap.comp_apply,
      fderiv_planarMap_apply A hw, ih.2, prod_range_succ]
    simp only [Complex.im_ofReal_mul, Complex.ofReal_mul]
    ring

open Finset in
private lemma prod_im_slope_ne_one (A : Matrix (Fin 2) (Fin 2) ℤ) {z : ℂ}
    (hz : z ∈ holedDisc) {m : ℕ} (hm : 0 < m) (hfix : (planarMap A)^[m] z = z) :
    ∏ k ∈ range m, (slope A ((planarMap A)^[k] z)).im ≠ 1 := by
  intro h
  have h0 : ∀ k ∈ range m, (slope A ((planarMap A)^[k] z)).im ≠ 0 := fun k hk h0 => by
    rw [prod_eq_zero hk h0] at h
    exact zero_ne_one h
  have hslope : ∀ k < m, slope A ((planarMap A)^[k] z) ≠ 0 := fun k hk hs =>
    h0 k (mem_range.2 hk) (by rw [hs, Complex.zero_im])
  have h1 : ∀ k ∈ range m, 1 < |(slope A ((planarMap A)^[k] z)).im| := by
    intro k hk
    refine (im_slope_eq_zero_or A (iterate_planarMap_mem A hz k) ?_).resolve_left (h0 k hk)
    rw [← Function.iterate_succ_apply' (planarMap A)]
    rcases (Nat.succ_le_of_lt (mem_range.1 hk)).lt_or_eq with hlt | heq
    · exact hslope _ hlt
    · rw [heq, hfix]
      exact hslope 0 hm
  have h2 : ∏ _k ∈ range m, (1 : ℝ) < ∏ k ∈ range m, |(slope A ((planarMap A)^[k] z)).im| :=
    prod_lt_prod₀ (fun _ _ => one_pos) (fun k hk => (h1 k hk).le)
      ⟨0, mem_range.2 hm, h1 0 (mem_range.2 hm)⟩
  rw [← abs_prod, h, prod_const_one, abs_one] at h2
  exact lt_irrefl _ h2

open Finset in
/-- A vector fixed by the derivative of an iterate of `planarMap A` at a periodic point is zero. -/
private lemma eq_zero_of_fderiv_iterate_planarMap (A : Matrix (Fin 2) (Fin 2) ℤ) {z : ℂ}
    (hz : z ∈ holedDisc) {m : ℕ} (hm : 0 < m) (hfix : (planarMap A)^[m] z = z) {w : ℂ}
    (hw : fderiv ℝ (planarMap A)^[m] z w = w) : w = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hm
  rw [(hasFDeriv_iterate_planarMap A hz n).2] at hw
  have him := congrArg Complex.im hw
  rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul, ← prod_range_succ
    (fun k => (slope A ((planarMap A)^[k] z)).im)] at him
  have : w.im * (∏ k ∈ range (n + 1), (slope A ((planarMap A)^[k] z)).im - 1) = 0 := by
    rw [mul_sub, him, mul_one, sub_self]
  have h0 := (mul_eq_zero.1 this).resolve_right
    (sub_ne_zero.2 (prod_im_slope_ne_one A hz hm hfix))
  rw [← hw, h0, Complex.ofReal_zero, zero_mul]

/-- A continuous self-map of `holedDisc` that is `planarMap A`. -/
private lemma exists_eq_planarMap (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ∃ f : C(holedDisc, holedDisc), ∀ x, (f x : ℂ) = planarMap A x := by
  have h : ContinuousOn (planarMap A) holedDisc := fun z hz =>
    (contDiffAt_planarMap A hz).continuousAt.continuousWithinAt
  exact ⟨⟨fun x => ⟨planarMap A x, figureEight_subset_holedDisc (planarMap_mem_figureEight A x)⟩,
    h.domRestrict.subtype_mk _⟩, fun _ => rfl⟩

/-- For the manifold structures of `TP.exists_isManifold_holedDisc`, the explicit map `planarMap A`
is transversal. -/
theorem isTransversal_of_eq_planarMap (_ : ChartedSpace (EuclideanHalfSpace 2) holedDisc)
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (Subtype.val : holedDisc → ℂ))
    (hd : ∀ x, (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : holedDisc → ℂ) x).IsInvertible)
    (hint : (𝓡∂ 2).interior holedDisc = {x | holedDiscFn x < 0})
    (hlift : ∀ f : holedDisc → holedDisc,
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 (fun x => (f x : ℂ)) → ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 f)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (f : C(holedDisc, holedDisc))
    (hf : ∀ x, (f x : ℂ) = planarMap A x) : IsTransversal (𝓡∂ 2) f := by
  have h1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 f := by
    refine hlift f fun x => ?_
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (planarMap A) (x : ℂ) :=
      (contDiffAt_planarMap A x.property).contMDiffAt
    rw [show (fun y => (f y : ℂ)) = planarMap A ∘ Subtype.val from funext hf]
    exact h2.comp x ((hι x).of_le (by exact_mod_cast le_top))
  refine ⟨h1, ?_, fun m hm x hx => ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine Subtype.val_injective.mem_set_image.1 ?_
    rw [hint]
    exact figureEight_subset_setOf_holedDiscFn_lt
      (show (f x : ℂ) ∈ figureEight from hf x ▸ planarMap_mem_figureEight A x)
  · have hsemi : Function.Semiconj (Subtype.val : holedDisc → ℂ) f (planarMap A) := hf
    have hfix : (planarMap A)^[m] x = x := by rw [← (hsemi.iterate_right m) x, hx]
    have hF : DifferentiableAt ℝ (planarMap A)^[m] (x : ℂ) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hm
      exact (hasFDeriv_iterate_planarMap A x.property n).1
    exact detOneSub_ne_zero_of_semiconj (hsemi.iterate_right m) (hι.mdifferentiable (by simp))
      ((h1.iterate m).mdifferentiable one_ne_zero x) hF hx (hd x).injective
      fun _ => eq_zero_of_fderiv_iterate_planarMap A x.property hm hfix

/-- **Realization.**  The disc with two holes `P = holedDisc` has the homology (1), and it has a
structure of `C^∞` manifold with boundary, for which the inclusion in `ℂ` is smooth with injective
derivative, and a basis of `H_1(P; ℚ)`, such that **every** integer matrix `A` is the action on
`H_1` of a transversal map `f : P → P`.  The structure and the basis are the same for all `A`.  The
basis is given by the circles about the two holes and a class `g` of `H_1(S¹; ℚ)`; another `g`
multiplies both vectors by the same number, so the matrix is the one in the integral basis. -/
theorem exists_isTransversal_toMatrix :
    HasHomologyOne holedDisc ∧
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) holedDisc) (_ : IsManifold (𝓡∂ 2) ∞ holedDisc)
      (g : Homology Circle 1) (b : Module.Basis (Fin 2) ℚ (Homology holedDisc 1)),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (Subtype.val : holedDisc → ℂ) ∧
      (∀ x, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : holedDisc → ℂ) x)) ∧
      (∀ i, b i = holeCircleMap i g) ∧
      ∀ A : Matrix (Fin 2) (Fin 2) ℤ, ∃ f : C(holedDisc, holedDisc),
        IsTransversal (𝓡∂ 2) f ∧
          LinearMap.toMatrix b b (homologyMap f 1) = A.map (Int.cast : ℤ → ℚ) := by
  refine ⟨hasHomologyOne_holedDisc, ?_⟩
  obtain ⟨i1, i2, hι, hd, hint, hlift⟩ := exists_isManifold_holedDisc
  have : Nontrivial (Homology Circle 1) :=
    Module.nontrivial_of_finrank_eq_succ finrank_homology_circle
  obtain ⟨g, hg⟩ := exists_ne (0 : Homology Circle 1)
  obtain ⟨b, hb⟩ := exists_basis_holeCircle hg
  refine ⟨i1, i2, g, b, hι, fun x => (hd x).injective, hb, fun A => ?_⟩
  obtain ⟨f, hf⟩ := exists_eq_planarMap A
  exact ⟨f, isTransversal_of_eq_planarMap i1 hι hd hint hlift A f hf,
    toMatrix_homologyMap_of_eq_planarMap A f hf hg b hb⟩

/-- Every pair `(t, d)` of integers is the trace and the determinant of `f_{*1}` for a transversal
map `f` of the disc with two holes. -/
theorem exists_isTransversal_trace_det (t d : ℤ) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) holedDisc) (_ : IsManifold (𝓡∂ 2) ∞ holedDisc)
      (f : C(holedDisc, holedDisc)), HasHomologyOne holedDisc ∧ IsTransversal (𝓡∂ 2) f ∧
        LinearMap.trace ℚ (Homology holedDisc 1) (homologyMap f 1) = t ∧
        LinearMap.det (homologyMap f 1) = d := by
  obtain ⟨h1, i1, i2, _, b, -, -, -, h⟩ := exists_isTransversal_toMatrix
  obtain ⟨f, hf, hA⟩ := h !![0, -d; 1, t]
  refine ⟨i1, i2, f, h1, hf, ?_, ?_⟩
  · rw [LinearMap.trace_eq_matrix_trace ℚ b, hA, Matrix.trace_fin_two]
    simp
  · rw [← LinearMap.det_toMatrix b, hA, Matrix.det_fin_two]
    simp

/-- `ForcesPeriod` is not vacuous: a set of periods that is forced is not empty.  For `A = ∅` this
says that there is a transversal map for every `(t, d)`. -/
theorem ForcesPeriod.nonempty {t d : ℤ} {A : Set ℕ} (h : ForcesPeriod t d A) : A.Nonempty := by
  obtain ⟨i1, i2, f, h1, hf, ht, hd⟩ := exists_isTransversal_trace_det t d
  have : IsManifold (𝓡∂ 2) 1 holedDisc := .of_le (n := ∞) (by exact_mod_cast le_top)
  have : CompactSpace holedDisc := isCompact_iff_compactSpace.1 isCompact_holedDisc
  exact (h (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 2) (𝓡∂ 2) holedDisc f h1 hf ht hd).mono
    inter_subset_left

end TP
