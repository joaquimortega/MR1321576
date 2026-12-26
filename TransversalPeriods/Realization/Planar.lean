/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Planar.Gauge
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic

/-!
# The disc with two holes as a manifold with boundary

See `blueprint/M15_Realization.md`, (i).
-/

public section

namespace TP

open Manifold Set
open scoped ContDiff

/-- A polynomial with `holedDisc = {holedDiscFn ≤ 0}` and with the regular value `0`. -/
@[expose] noncomputable def holedDiscFn (z : ℂ) : ℝ :=
  (‖z‖ ^ 2 - 9) * (‖z - 1‖ ^ 2 - 1 / 4) * (‖z + 1‖ ^ 2 - 1 / 4)

/-- The signs of the three factors of `holedDiscFn`: at most one of them has the "wrong" sign,
since the two small discs are disjoint and lie inside the disc of radius `3`. -/
private theorem holedDiscFn_factors (z : ℂ) :
    (0 ≤ ‖z‖ ^ 2 - 9 → 0 < ‖z - 1‖ ^ 2 - 1 / 4 ∧ 0 < ‖z + 1‖ ^ 2 - 1 / 4) ∧
    (‖z - 1‖ ^ 2 - 1 / 4 ≤ 0 → ‖z‖ ^ 2 - 9 < 0 ∧ 0 < ‖z + 1‖ ^ 2 - 1 / 4) ∧
    (‖z + 1‖ ^ 2 - 1 / 4 ≤ 0 → ‖z‖ ^ 2 - 9 < 0 ∧ 0 < ‖z - 1‖ ^ 2 - 1 / 4) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, sub_zero, add_zero]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;>
    nlinarith [sq_nonneg (z.re - 2), sq_nonneg (z.re + 2), sq_nonneg z.re, sq_nonneg z.im]

theorem setOf_holedDiscFn_le : {z | holedDiscFn z ≤ 0} = holedDisc := by
  ext z
  have h3 : ‖z‖ ≤ 3 ↔ ‖z‖ ^ 2 - 9 ≤ 0 := by
    rw [sub_nonpos, show (9 : ℝ) = 3 ^ 2 by norm_num, sq_le_sq₀ (norm_nonneg _) (by norm_num)]
  have h2 (w : ℂ) : 1 / 2 ≤ ‖w‖ ↔ 0 ≤ ‖w‖ ^ 2 - 1 / 4 := by
    rw [sub_nonneg, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      sq_le_sq₀ (by norm_num) (norm_nonneg _)]
  simp only [holedDisc, mem_ofPred_eq, holedDiscFn, h3, h2]
  obtain ⟨ha, hb, hc⟩ := holedDiscFn_factors z
  constructor
  · intro h
    refine ⟨le_of_not_gt fun hn => ?_, le_of_not_gt fun hn => ?_, le_of_not_gt fun hn => ?_⟩
    · exact h.not_gt (mul_pos (mul_pos hn (ha hn.le).1) (ha hn.le).2)
    · exact h.not_gt (mul_pos (mul_pos_of_neg_of_neg (hb hn.le).1 hn) (hb hn.le).2)
    · exact h.not_gt (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (hc hn.le).1 (hc hn.le).2) hn)
  · rintro ⟨h1, h4, h5⟩
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h4) h5

/-- `holedDiscFn` is negative on a circle of radius `1` about `p = ±1`. -/
private theorem holedDiscFn_neg_of_norm_sub {z p q : ℂ} (hp : ‖p‖ = 1) (hpq : ‖p - q‖ = 2)
    (hz : ‖z - p‖ = 1) :
    (‖z‖ ^ 2 - 9) * (‖z - p‖ ^ 2 - 1 / 4) * (‖z - q‖ ^ 2 - 1 / 4) < 0 := by
  have h1 : ‖z‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' z p
    linarith
  have h2 : 1 ≤ ‖z - q‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub p z q
    rw [norm_sub_rev p z] at this
    linarith
  have ha : ‖z‖ ^ 2 - 9 < 0 := by nlinarith [norm_nonneg z]
  have hc : 0 < ‖z - q‖ ^ 2 - 1 / 4 := by nlinarith
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha (by rw [hz]; norm_num)) hc

theorem figureEight_subset_setOf_holedDiscFn_lt : figureEight ⊆ {z | holedDiscFn z < 0} := by
  intro z hz
  simp only [mem_ofPred_eq, holedDiscFn]
  have e : z + 1 = z - (-1) := (sub_neg_eq_add z 1).symm
  rcases hz with hz | hz
  · rw [e]
    exact holedDiscFn_neg_of_norm_sub (by simp) (by norm_num) hz
  · rw [e] at hz ⊢
    rw [mul_right_comm]
    exact holedDiscFn_neg_of_norm_sub (by simp) (by norm_num) hz

private theorem contDiff_holedDiscFn : ContDiff ℝ ∞ holedDiscFn :=
  have h (p : ℂ) : ContDiff ℝ ∞ fun z : ℂ => ‖z - p‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  (((contDiff_norm_sq ℝ).sub contDiff_const).mul ((h 1).sub contDiff_const)).mul
    (((contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const)).sub contDiff_const)

/-- At a zero of `holedDiscFn` the derivative does not vanish. -/
private theorem fderiv_holedDiscFn_ne_zero {z : ℂ} (hz : holedDiscFn z = 0) :
    fderiv ℝ holedDiscFn z ≠ 0 := by
  have h (p : ℂ) (r : ℝ) := (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const p).norm_sq).sub_const r
  have hd := ((h 0 9).mul (h 1 (1 / 4))).mul (h (-1) (1 / 4))
  simp only [id_eq, sub_zero, sub_neg_eq_add] at hd
  have hd' : HasFDerivAt holedDiscFn _ z := hd
  rw [hd'.fderiv]
  intro h0
  have key (v : ℂ) := DFunLike.congr_fun h0 v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, Pi.mul_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, zero_apply] at key
  obtain ⟨ha, hb, hc⟩ := holedDiscFn_factors z
  have hne (w : ℂ) (r : ℝ) (hr : 0 < r) (hw : ‖w‖ ^ 2 - r = 0) : inner ℝ w w ≠ (0 : ℝ) := by
    rw [real_inner_self_eq_norm_sq]
    linarith
  rcases mul_eq_zero.1 hz with h' | h'
  · rcases mul_eq_zero.1 h' with h1 | h1
    · have k := key z
      rw [h1] at k
      simp only [zero_mul, zero_add] at k
      have := hne z 9 (by norm_num) h1
      have := (ha h1.ge).1.ne'
      have := (ha h1.ge).2.ne'
      simp_all
    · have k := key (z - 1)
      rw [h1] at k
      simp only [zero_mul, zero_add, mul_zero, add_zero] at k
      have := hne (z - 1) (1 / 4) (by norm_num) h1
      have := (hb h1.le).1.ne
      have := (hb h1.le).2.ne'
      simp_all
  · have k := key (z + 1)
    rw [h'] at k
    simp only [zero_mul] at k
    have := hne (z + 1) (1 / 4) (by norm_num) h'
    have := (hc h'.le).1.ne
    have := (hc h'.le).2.ne'
    simp_all

private theorem isRegularValue_holedDiscFn :
    TauCeti.IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) holedDiscFn 0 := by
  rw [TauCeti.isRegularValue_iff]
  intro z hz
  rw [TauCeti.isRegularPoint_iff, mfderiv_eq_fderiv]
  exact LinearMap.surjective (f := (fderiv ℝ holedDiscFn z).toLinearMap)
    fun h => fderiv_holedDiscFn_ne_zero hz (ContinuousLinearMap.coe_injective h)

/-- `exists_isManifold_holedDisc` for any set which is equal to the sublevel of `holedDiscFn`. -/
private theorem exists_isManifold_of_setOf_eq (S : Set ℂ) (hS : {z | holedDiscFn z ≤ 0} = S) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (Subtype.val : S → ℂ) ∧
      (∀ x, (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : S → ℂ) x).IsInvertible) ∧
      (𝓡∂ 2).interior S = {x | holedDiscFn x < 0} ∧
      ∀ f : S → S, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 (fun x => (f x : ℂ)) →
        ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 f := by
  subst hS
  have hm : (1 : ℕ∞ω) ≤ ∞ := mod_cast le_top
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ holedDiscFn := contDiff_holedDiscFn.contMDiff
  have hreg := isRegularValue_holedDiscFn
  have hn : Module.finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  let := TauCeti.scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  have := TauCeti.isManifold_scalarRegularSublevel hreg hn hm hf
  refine ⟨inferInstance, this,
    TauCeti.contMDiff_subtypeVal_scalarRegularSublevel hreg hn hm hf,
    TauCeti.isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (hf.of_le hm) hreg hn,
    ?_, fun f h => ?_⟩
  · rw [TauCeti.interior_scalarRegularSublevel hreg hn hm hf]
    ext z
    exact ⟨fun ⟨_, hx, e⟩ => e ▸ hx, fun hz => ⟨⟨z, (show holedDiscFn z < 0 from hz).le⟩, hz, rfl⟩⟩
  exact contMDiffOn_univ.1
    ((TauCeti.contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff hreg hn hm hf hm).1
      (contMDiffOn_univ.2 h))

/-- The disc with two holes is a `C^∞` manifold with boundary, such that the inclusion in `ℂ` is
`C^∞` with invertible derivative, the interior is `{holedDiscFn < 0}`, and a map into it is `C¹` if
it is `C¹` as a map into `ℂ`. -/
theorem exists_isManifold_holedDisc :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) holedDisc) (_ : IsManifold (𝓡∂ 2) ∞ holedDisc),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (Subtype.val : holedDisc → ℂ) ∧
      (∀ x, (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : holedDisc → ℂ) x).IsInvertible) ∧
      (𝓡∂ 2).interior holedDisc = {x | holedDiscFn x < 0} ∧
      ∀ f : holedDisc → holedDisc, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 (fun x => (f x : ℂ)) →
        ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 f :=
  exists_isManifold_of_setOf_eq holedDisc setOf_holedDiscFn_le

end TP
