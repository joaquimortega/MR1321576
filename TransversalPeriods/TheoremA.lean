/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.Tau

/-!
# Theorem A: Lefschetz numbers of period `m` and periodic points

The proof goes directly from the Lefschetz–Hopf formula for the iterates to a formula for
`l(f^m)`, without zeta functions.  See `blueprint/M09_TheoremA.md`.

## Implementation notes

* `det_aeval_nonneg`: a real root `a` of a nonnegative `q` is double because `a` is a local minimum
  of `q`, so `q'(a) = 0` (the blueprint uses a sign change argument).  The determinant of
  `(A - b)² + c²` needs no separate case `c = 0`.
* `sign_det_one_sub_pow_of_even` needs no special case `k = 0`.
* `finite_fixedPoints_iterate` uses a finite subcover of isolating neighbourhoods.
* `mem_periods_iff` and `dvd_finsum_perPts` use no topology on `M`; they come before the
  manifold variables.
-/

namespace TP

open Function Manifold

section LinearAlgebra

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- `det ((A - b)² + c²) ≥ 0`: over `ℂ` it is the product of a determinant and its conjugate. -/
private theorem det_aeval_quadratic_nonneg (A : E →ₗ[ℝ] E) (b c : ℝ) :
    0 ≤ LinearMap.det (Polynomial.aeval A
      ((Polynomial.X - Polynomial.C b) ^ 2 + Polynomial.C c ^ 2)) := by
  set bas := Module.finBasis ℝ E
  set B := LinearMap.toMatrix bas bas (A - algebraMap ℝ (Module.End ℝ E) b) with hB
  have h1 : LinearMap.toMatrix bas bas (Polynomial.aeval A
      ((Polynomial.X - Polynomial.C b) ^ 2 + Polynomial.C c ^ 2)) = B ^ 2 + (c ^ 2) • 1 := by
    have : Polynomial.aeval A ((Polynomial.X - Polynomial.C b) ^ 2 + Polynomial.C c ^ 2)
        = (A - algebraMap ℝ (Module.End ℝ E) b) ^ 2 + (c ^ 2) • (1 : Module.End ℝ E) := by
      simp [Algebra.algebraMap_eq_smul_one, pow_two, smul_smul]
    rw [this, map_add, map_smul, LinearMap.toMatrix_one, pow_two, Module.End.mul_eq_comp,
      LinearMap.toMatrix_comp bas bas bas, ← hB, ← pow_two]
  rw [← LinearMap.det_toMatrix bas, h1]
  set BC := B.map Complex.ofRealHom with hBC
  set P := BC + (c * Complex.I) • 1
  set Q := BC - (c * Complex.I) • 1
  have hPQ : (B ^ 2 + (c ^ 2) • 1).map Complex.ofRealHom = P * Q := by
    have hc : (c * Complex.I) * (c * Complex.I) = -(c : ℂ) ^ 2 := by
      linear_combination (c : ℂ) ^ 2 * Complex.I_mul_I
    have : P * Q = BC ^ 2 + ((c : ℂ) ^ 2) • 1 := by
      have hcom : Commute BC (((c : ℂ) * Complex.I) • 1) := (Commute.one_right BC).smul_right _
      rw [← hcom.sq_sub_sq, sq (((c : ℂ) * Complex.I) • 1), smul_mul_smul_comm, hc, one_mul,
        neg_smul, sub_neg_eq_add]
    rw [this, hBC]
    ext i j
    simp [pow_two, Matrix.mul_apply, Matrix.one_apply, apply_ite Complex.ofReal]
  have hQ : Q = P.map (starRingEnd ℂ) := by
    ext i j
    simp [P, Q, BC, Matrix.one_apply, apply_ite (starRingEnd ℂ), sub_eq_add_neg]
    split <;> simp
  have hdet : ((B ^ 2 + (c ^ 2) • 1).det : ℂ) = Complex.normSq P.det := by
    have e1 := RingHom.map_det Complex.ofRealHom (B ^ 2 + (c ^ 2) • 1)
    have e2 := RingHom.map_det (starRingEnd ℂ) P
    rw [RingHom.mapMatrix_apply] at e1 e2
    rw [← Complex.ofRealHom_eq_coe, e1, hPQ, Matrix.det_mul, hQ, ← e2, Complex.mul_conj]
  rw [Complex.ofReal_inj.mp hdet]
  exact Complex.normSq_nonneg _

/-- A nonnegative polynomial of positive degree has a quadratic factor whose determinant at `A`
is nonnegative and whose cofactor is again nonnegative. -/
private theorem exists_factor_of_nonneg {q : Polynomial ℝ} (hq : ∀ x : ℝ, 0 ≤ q.eval x)
    (hdeg : 0 < q.natDegree) (A : E →ₗ[ℝ] E) :
    ∃ d r : Polynomial ℝ, q = d * r ∧ d.natDegree = 2 ∧ (∀ x : ℝ, 0 ≤ r.eval x) ∧
      0 ≤ LinearMap.det (Polynomial.aeval A d) := by
  have hq0 : q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map (algebraMap ℝ ℂ))
    (by rw [Polynomial.degree_map]; exact (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg).ne')
  rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hz
  by_cases him : z.im = 0
  · set a := z.re
    have ha : q.IsRoot a := by
      have hza : z = algebraMap ℝ ℂ a := Complex.ext (by simp [a]) (by simp [him])
      rw [hza, Polynomial.aeval_algebraMap_apply] at hz
      exact (map_eq_zero _).mp hz
    have hmin : IsLocalMin (fun x => q.eval x) a :=
      Filter.Eventually.of_forall fun x => by
        change q.eval a ≤ q.eval x
        rw [ha.eq_zero]
        exact hq x
    have hder : q.derivative.IsRoot a := by
      rw [Polynomial.IsRoot.def, ← Polynomial.deriv]
      exact hmin.deriv_eq_zero
    have hmult := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hq0).mpr ⟨ha, hder⟩
    obtain ⟨r, hr⟩ := (Polynomial.le_rootMultiplicity_iff hq0).mp (Nat.succ_le_of_lt hmult)
    refine ⟨(Polynomial.X - Polynomial.C a) ^ 2, r, hr, by simp, ?_, ?_⟩
    · have hsub : ({a}ᶜ : Set ℝ) ⊆ {x | 0 ≤ r.eval x} := by
        intro x hx
        have h := hq x
        rw [hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] at h
        exact nonneg_of_mul_nonneg_right h (pow_two_pos_of_ne_zero (sub_ne_zero.mpr hx))
      intro x
      exact (isClosed_le continuous_const r.continuous).closure_subset_iff.mpr hsub
        (dense_compl_singleton a x)
    · rw [map_pow, map_pow, pow_two]
      exact mul_self_nonneg _
  · set d := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C z.im ^ 2 with hd
    have hdvd : d ∣ q := by
      have h := Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero q hz him
      have : d = Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X
          + Polynomial.C (‖z‖ ^ 2) := by
        rw [hd, Complex.sq_norm, Complex.normSq_apply]
        simp only [map_add, map_mul, map_ofNat]
        ring
      rwa [this]
    obtain ⟨r, hr⟩ := hdvd
    refine ⟨d, r, hr, ?_, fun x => ?_, det_aeval_quadratic_nonneg A _ _⟩
    · rw [hd, ← map_pow, Polynomial.natDegree_add_C, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C]
    · have h := hq x
      rw [hr, Polynomial.eval_mul] at h
      refine nonneg_of_mul_nonneg_right h ?_
      simp only [hd, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      positivity

/-- `det q(A) ≥ 0` for a real polynomial `q` that is nonnegative on `ℝ`. -/
theorem det_aeval_nonneg {q : Polynomial ℝ} (hq : ∀ x : ℝ, 0 ≤ q.eval x) (A : E →ₗ[ℝ] E) :
    0 ≤ LinearMap.det (Polynomial.aeval A q) := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos q.natDegree with h0 | hpos
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0
      have hc : 0 ≤ c := by simpa using hq 0
      rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.det_smul, map_one,
        mul_one]
      exact pow_nonneg hc _
    · obtain ⟨d, r, hqdr, hd, hr, hdet⟩ := exists_factor_of_nonneg hq hpos A
      have hq0 : q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hpos
      have hmul := Polynomial.natDegree_mul (left_ne_zero_of_mul (hqdr ▸ hq0))
        (right_ne_zero_of_mul (hqdr ▸ hq0))
      rw [← hqdr, hd] at hmul
      rw [hqdr, map_mul, map_mul]
      exact mul_nonneg hdet (ih r.natDegree (by omega) hr rfl)

/-- Multiplying by `q(A)` with `q ≥ 0` does not change the sign of a nonzero determinant. -/
private theorem sign_det_mul_aeval {q : Polynomial ℝ} (hq : ∀ x : ℝ, 0 ≤ q.eval x)
    (A B : E →ₗ[ℝ] E) (h : LinearMap.det (B * Polynomial.aeval A q) ≠ 0) :
    SignType.sign (LinearMap.det (B * Polynomial.aeval A q)) =
      SignType.sign (LinearMap.det B) := by
  rw [map_mul] at h ⊢
  have hpos := (det_aeval_nonneg hq A).lt_of_ne' (right_ne_zero_of_mul h)
  rw [sign_mul, sign_pos hpos, mul_one]

/-- `sign det (1 - A^k) = sign det (1 - A)` for `k` odd, if `det (1 - A^k) ≠ 0`. -/
theorem sign_det_one_sub_pow_of_odd (A : E →ₗ[ℝ] E) {k : ℕ} (hk : Odd k)
    (h : LinearMap.det (1 - A ^ k) ≠ 0) :
    SignType.sign (LinearMap.det (1 - A ^ k)) = SignType.sign (LinearMap.det (1 - A)) := by
  have hfac : 1 - A ^ k =
      (1 - A) * Polynomial.aeval A (∑ i ∈ Finset.range k, (Polynomial.X : Polynomial ℝ) ^ i) := by
    simp only [map_sum, map_pow, Polynomial.aeval_X, mul_neg_geom_sum]
  rw [hfac] at h ⊢
  refine sign_det_mul_aeval (fun x => ?_) A _ h
  simpa [Polynomial.eval_finsetSum] using (hk.geom_sum_pos (x := x)).le

/-- `sign det (1 - A^k) = sign det (1 - A²)` for `k` even, if `det (1 - A^k) ≠ 0`. -/
theorem sign_det_one_sub_pow_of_even (A : E →ₗ[ℝ] E) {k : ℕ} (hk : Even k)
    (h : LinearMap.det (1 - A ^ k) ≠ 0) :
    SignType.sign (LinearMap.det (1 - A ^ k)) = SignType.sign (LinearMap.det (1 - A ^ 2)) := by
  obtain ⟨s, rfl⟩ := hk.exists_two_nsmul k
  have hfac : 1 - A ^ (2 • s) = (1 - A ^ 2) *
      Polynomial.aeval A (∑ i ∈ Finset.range s, ((Polynomial.X : Polynomial ℝ) ^ 2) ^ i) := by
    simp only [map_sum, map_pow, Polynomial.aeval_X, mul_neg_geom_sum, smul_eq_mul, pow_mul]
  rw [hfac] at h ⊢
  refine sign_det_mul_aeval (fun x => ?_) A _ h
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X]
  positivity

end LinearAlgebra

section PeriodicPoints

variable {M : Type}

/-- The points of minimal period `m`. -/
def perPts (f : M → M) (m : ℕ) : Set M := {x | minimalPeriod f x = m}

/-- `Per(f)` in terms of `minimalPeriod`. -/
theorem mem_periods_iff {f : M → M} {m : ℕ} : m ∈ periods f ↔ 0 < m ∧ (perPts f m).Nonempty := by
  refine and_congr_right fun hm => exists_congr fun x => ?_
  constructor
  · rintro ⟨hx, hmin⟩
    have hper : IsPeriodicPt f m x := hx
    refine le_antisymm (hper.minimalPeriod_le hm) (not_lt.mp fun hlt => ?_)
    exact hmin _ (hper.minimalPeriod_pos hm) hlt (isPeriodicPt_minimalPeriod f x)
  · rintro (rfl : minimalPeriod f x = m)
    exact ⟨isPeriodicPt_minimalPeriod f x, fun k hk hlt =>
      not_isPeriodicPt_of_pos_of_lt_minimalPeriod hk.ne' hlt⟩

/-- The sum over the points of period `p` of a function that is constant along the orbits is
divisible by `p`. -/
theorem dvd_finsum_perPts {f : M → M} {p : ℕ} (hp : 0 < p) (hfin : (perPts f p).Finite)
    {s : M → ℤ} (hs : ∀ x ∈ perPts f p, s (f x) = s x) : (p : ℤ) ∣ ∑ᶠ x ∈ perPts f p, s x := by
  classical
  have key : ∀ T : Finset M, (∀ x ∈ T, x ∈ perPts f p) → (∀ x ∈ T, f x ∈ T) →
      (p : ℤ) ∣ ∑ x ∈ T, s x := by
    intro T
    induction T using Finset.strongInduction with
    | _ T ih =>
      intro hT hfT
      rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      have hxp : minimalPeriod f x = p := hT x hx
      have hper : IsPeriodicPt f p x := hxp ▸ isPeriodicPt_minimalPeriod f x
      set O := (Finset.range p).image fun k => f^[k] x with hO
      have hmemO : ∀ k, f^[k] x ∈ O := fun k => Finset.mem_image.mpr
        ⟨k % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), hper.iterate_mod_apply k⟩
      have hiT : ∀ k, f^[k] x ∈ T := by
        intro k
        induction k with
        | zero => exact hx
        | succ k ihk => rw [iterate_succ_apply']; exact hfT _ ihk
      have hOT : O ⊆ T := Finset.image_subset_iff.mpr fun k _ => hiT k
      have hcard : O.card = p := by
        rw [hO, Finset.card_image_of_injOn, Finset.card_range]
        rw [Finset.coe_range, ← hxp]
        exact iterate_injOn_Iio_minimalPeriod
      have hsO : ∀ y ∈ O, s y = s x := by
        intro y hy
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
        clear hy
        induction k with
        | zero => rfl
        | succ k ihk => rw [iterate_succ_apply', hs _ (hT _ (hiT k)), ihk]
      have hrest : (p : ℤ) ∣ ∑ y ∈ T \ O, s y := by
        refine ih _ (Finset.sdiff_ssubset hOT ⟨x, hmemO 0⟩)
          (fun y hy => hT y (Finset.mem_sdiff.mp hy).1) fun y hy => ?_
        obtain ⟨hyT, hyO⟩ := Finset.mem_sdiff.mp hy
        refine Finset.mem_sdiff.mpr ⟨hfT y hyT, fun hfy => hyO ?_⟩
        obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hfy
        have hy' : f^[p] y = y := by
          have h := isPeriodicPt_minimalPeriod f y
          rwa [show minimalPeriod f y = p from hT y hyT] at h
        have : y = f^[p - 1 + k] x := by
          rw [iterate_add_apply, hk, ← iterate_succ_apply, Nat.succ_eq_add_one,
            Nat.sub_add_cancel hp, hy']
        rw [this]
        exact hmemO _
      rw [← Finset.sum_sdiff hOT, Finset.sum_congr rfl hsO, Finset.sum_const, hcard,
        nsmul_eq_mul]
      exact dvd_add hrest (dvd_mul_right _ _)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine key _ (fun x hx => hfin.mem_toFinset.mp hx) fun x hx => hfin.mem_toFinset.mpr ?_
  have hx' : minimalPeriod f x = p := hfin.mem_toFinset.mp hx
  have hxper : x ∈ periodicPts f :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (by rw [hx']; exact hp)
  exact (minimalPeriod_apply hxper).trans hx'

end PeriodicPoints

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- Chain rule for `derivAt`; it holds at every point, fixed or not. -/
theorem derivAt_comp {g f : M → M} (hg : ContMDiff I I 1 g) (hf : ContMDiff I I 1 f) (x : M) :
    derivAt I (g ∘ f) x = derivAt I g (f x) * derivAt I f x := by
  unfold derivAt
  rw [mfderiv_comp x (hg.mdifferentiable one_ne_zero _) (hf.mdifferentiable one_ne_zero _)]
  rfl

/-- The derivative of the identity is the identity. -/
private theorem derivAt_id (x : M) : derivAt I id x = 1 := by
  unfold derivAt
  rw [mfderiv_id]
  rfl

/-- Chain rule at a periodic point: `d(f^{pj})(x) = (d(f^p)(x))^j` if `f^p(x) = x`. -/
theorem derivAt_iterate_mul {f : M → M} (hf : ContMDiff I I 1 f) {p : ℕ}
    {x : M} (hx : f^[p] x = x) (j : ℕ) :
    derivAt I f^[p * j] x = derivAt I f^[p] x ^ j := by
  induction j with
  | zero => rw [mul_zero, iterate_zero, derivAt_id, pow_zero]
  | succ j ih =>
    rw [mul_add, mul_one, iterate_add, derivAt_comp (hf.iterate _) (hf.iterate _), hx, ih,
      pow_succ]

/-- `det (1 - BC) = det (1 - CB)`. -/
private theorem det_one_sub_mul_comm' [FiniteDimensional ℝ E] (B C : E →ₗ[ℝ] E) :
    LinearMap.det (1 - B * C) = LinearMap.det (1 - C * B) := by
  set bas := Module.finBasis ℝ E
  simp only [← LinearMap.det_toMatrix bas, map_sub, LinearMap.toMatrix_one,
    Module.End.mul_eq_comp, LinearMap.toMatrix_comp bas bas bas]
  exact Matrix.det_one_sub_mul_comm _ _

/-- At a point of period `p`, the derivatives of `f^p` at `x` and at `f x` are the two products
`B C` and `C B` of the same pair of linear maps. -/
theorem exists_derivAt_iterate_comm {f : M → M} (hf : ContMDiff I I 1 f) {p : ℕ} {x : M}
    (hx : f^[p] x = x) :
    ∃ B C : E →ₗ[ℝ] E, derivAt I f^[p] x = B * C ∧ derivAt I f^[p] (f x) = C * B := by
  cases p with
  | zero => exact ⟨1, 1, by simp [derivAt_id], by simp [derivAt_id]⟩
  | succ q =>
    have hq : f^[q] (f x) = x := hx
    refine ⟨derivAt I f^[q] (f x), derivAt I f x, ?_, ?_⟩
    · rw [iterate_succ, derivAt_comp (hf.iterate _) hf]
    · rw [iterate_succ', derivAt_comp hf (hf.iterate _), hq]

/-- `det (1 - d(f^p))` is constant along a periodic orbit. -/
theorem detOneSub_apply [FiniteDimensional ℝ E] {f : M → M}
    (hf : ContMDiff I I 1 f) {p : ℕ} {x : M} (hx : f^[p] x = x) :
    detOneSub I f^[p] (f x) = detOneSub I f^[p] x := by
  obtain ⟨B, C, h1, h2⟩ := exists_derivAt_iterate_comm (I := I) hf hx
  rw [detOneSub, detOneSub, h1, h2, det_one_sub_mul_comm']

/-- A nondegenerate fixed point is isolated in the set of fixed points. -/
theorem eventually_ne_of_detOneSub_ne_zero [FiniteDimensional ℝ E]
    {g : M → M} (hg : ContMDiff I I 1 g) {x : M} (hx : g x = x) (hd : detOneSub I g x ≠ 0) :
    ∀ᶠ y in nhdsWithin x {x}ᶜ, g y ≠ y := by
  set φ := extChartAt I x with hφ
  set A : E →L[ℝ] E := mfderiv I I g x
  have hG : HasFDerivWithinAt (writtenInExtChartAt I I x g) A (Set.range I) (φ x) :=
    (hg.mdifferentiable one_ne_zero x).hasMFDerivAt.2
  have hF := hG.sub (hasFDerivWithinAt_id (𝕜 := ℝ) (φ x) (Set.range I))
  have hker : LinearMap.ker (A - ContinuousLinearMap.id ℝ E).toLinearMap = ⊥ := by
    have hunit : IsUnit (1 - derivAt I g x) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have h0 : (1 - derivAt I g x) v = 0 := by
      have hv' : A v - v = 0 := hv
      exact sub_eq_zero.mpr (sub_eq_zero.mp hv').symm
    exact ((Module.End.isUnit_iff _).mp hunit).injective (h0.trans (map_zero _).symm)
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith _ hker
  have hev := hF.eventually_ne (c := 0) ⟨K, hK⟩
  have htend : Filter.Tendsto φ (nhdsWithin x {x}ᶜ) (nhdsWithin (φ x) (Set.range I \ {φ x})) := by
    have hsrc : ∀ᶠ y in nhdsWithin x {x}ᶜ, y ∈ φ.source :=
      nhdsWithin_le_nhds (extChartAt_source_mem_nhds x)
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(continuousAt_extChartAt x).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hsrc, self_mem_nhdsWithin] with y hy hne
    refine ⟨?_, fun h => hne (φ.injOn hy (mem_extChartAt_source x) h)⟩
    rw [hφ, extChartAt_coe]
    exact Set.mem_range_self _
  have hsrc : ∀ᶠ y in nhdsWithin x {x}ᶜ, y ∈ φ.source :=
    nhdsWithin_le_nhds (extChartAt_source_mem_nhds x)
  filter_upwards [htend.eventually hev, hsrc] with y hy hys hgy
  apply hy
  have h1 : writtenInExtChartAt I I x g (φ y) = φ y := by
    simp only [writtenInExtChartAt, comp_apply, hx, ← hφ, φ.left_inv hys, hgy]
  simp only [Pi.sub_apply, id_eq, h1, sub_self]

/-- "Since `M` is compact, the cardinal of `Fix(f^m)` is finite" (p. 4780). -/
theorem finite_fixedPoints_iterate [FiniteDimensional ℝ E] [CompactSpace M]
    [T2Space M] {f : M → M} (hf : IsTransversal I f) {m : ℕ} (hm : 0 < m) :
    (fixedPoints f^[m]).Finite := by
  have hg : ContMDiff I I 1 f^[m] := hf.contMDiff.iterate m
  have hcpt : IsCompact (fixedPoints f^[m]) := (isClosed_fixedPoints hg.continuous).isCompact
  obtain ⟨t, -, ht⟩ := hcpt.elim_nhds_subcover (fun x => {y | y ≠ x → f^[m] y ≠ y})
    fun x hx => eventually_nhdsWithin_iff.mp
      (eventually_ne_of_detOneSub_ne_zero hg hx (hf.det_ne_zero m hm x hx))
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.mp (ht hy)
  by_contra hyt
  exact hxy (fun h => hyt (h ▸ hxt)) hy

open scoped Classical in
/-- `sign det (1 - d(f^r)(x))` in terms of the minimal period `p` of `x`, for `p ∣ r`. -/
private theorem sign_detOneSub_iterate [FiniteDimensional ℝ E] {f : M → M}
    (hf : IsTransversal I f) {r : ℕ} (hr : 0 < r) (x : M) :
    (if x ∈ fixedPoints f^[r] then (SignType.sign (detOneSub I f^[r] x) : ℤ) else 0) =
      (SignType.sign (LinearMap.det (1 - derivAt I f^[minimalPeriod f x] x)) : ℤ) *
        (if minimalPeriod f x ∣ r then 1 else 0) +
      ((SignType.sign (LinearMap.det (1 - derivAt I f^[minimalPeriod f x] x ^ 2)) : ℤ) -
          (SignType.sign (LinearMap.det (1 - derivAt I f^[minimalPeriod f x] x)) : ℤ)) *
        (if 2 * minimalPeriod f x ∣ r then 1 else 0) := by
  set p := minimalPeriod f x
  have hiff : x ∈ fixedPoints f^[r] ↔ p ∣ r := isPeriodicPt_iff_minimalPeriod_dvd
  by_cases hpr : p ∣ r
  swap
  · have h2 : ¬ 2 * p ∣ r := fun h => hpr (dvd_of_mul_left_dvd h)
    have h3 : x ∉ fixedPoints f^[r] := mt hiff.mp hpr
    rw [ite_eq_right h3, ite_eq_right hpr, ite_eq_right h2]
    ring
  have hfix : f^[r] x = x := hiff.mpr hpr
  obtain ⟨k, hk⟩ := hpr
  have hp0 : 0 < p := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_mul] at hk
    omega
  have h2 : 2 * p ∣ r ↔ Even k := by
    rw [hk, mul_comm 2 p, Nat.mul_dvd_mul_iff_left hp0, even_iff_two_dvd]
  have hpx : f^[p] x = x := isPeriodicPt_minimalPeriod f x
  have hder : derivAt I f^[r] x = derivAt I f^[p] x ^ k := by
    rw [hk, derivAt_iterate_mul hf.contMDiff hpx]
  have hne : LinearMap.det (1 - derivAt I f^[p] x ^ k) ≠ 0 := by
    rw [← hder]
    exact hf.det_ne_zero r hr x hfix
  rw [ite_eq_left (hiff.mpr ⟨k, hk⟩), ite_eq_left ⟨k, hk⟩, detOneSub, hder]
  rcases Nat.even_or_odd k with he | ho
  · rw [ite_eq_left (h2.mpr he), sign_det_one_sub_pow_of_even _ he hne]
    ring
  · rw [ite_eq_right (fun h => Nat.not_even_iff_odd.mpr ho (h2.mp h)),
      sign_det_one_sub_pow_of_odd _ ho hne]
    ring

/-- `l(f^m)` as a sum over `Fix(f^m)`, sorted by the minimal period. -/
private theorem lefschetzPeriod_eq_sum_fix [FiniteDimensional ℝ E] {f : C(M, M)}
    (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) {m : ℕ} (hm : 0 < m)
    (S : Finset M) (hS : ∀ x, x ∈ S ↔ x ∈ fixedPoints f^[m]) :
    lefschetzPeriod f m = ((∑ x ∈ S,
      ((SignType.sign (LinearMap.det (1 - derivAt I f^[minimalPeriod f x] x)) : ℤ) *
        (if m = minimalPeriod f x then 1 else 0) +
      ((SignType.sign (LinearMap.det (1 - derivAt I f^[minimalPeriod f x] x ^ 2)) : ℤ) -
          (SignType.sign (LinearMap.det (1 - derivAt I f^[minimalPeriod f x] x)) : ℤ)) *
        (if m = 2 * minimalPeriod f x then 1 else 0)) : ℤ) : ℚ) := by
  classical
  have hL : ∀ r ∈ m.divisors, lefschetzNumber (iter f r) = ((∑ x ∈ S,
      if x ∈ fixedPoints f^[r] then (SignType.sign (detOneSub I f^[r] x) : ℤ) else 0 : ℤ) : ℚ) := by
    intro r hr
    have hr0 := Nat.pos_of_mem_divisors hr
    have hset : fixedPoints (iter f r) = ↑(S.filter fun x => x ∈ fixedPoints f^[r]) := by
      ext x
      rw [Finset.coe_filter]
      refine ⟨fun h => ⟨(hS x).mpr ?_, h⟩, fun h => h.2⟩
      exact IsPeriodicPt.trans_dvd (f := f) h (Nat.dvd_of_mem_divisors hr)
    rw [hLH r hr0, hset, finsum_mem_coe_finset, ← Finset.sum_filter, Int.cast_sum]
    rfl
  unfold lefschetzPeriod
  rw [← Nat.sum_div_divisors]
  have hstep : ∀ r ∈ m.divisors,
      (ArithmeticFunction.moebius (m / r) : ℚ) * lefschetzNumber (iter f (m / (m / r))) =
      ((∑ x ∈ S, ArithmeticFunction.moebius (m / r) *
        (if x ∈ fixedPoints f^[r] then (SignType.sign (detOneSub I f^[r] x) : ℤ) else 0)
          : ℤ) : ℚ) := by
    intro r hr
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hr) hm.ne', hL r hr, ← Int.cast_mul,
      Finset.mul_sum]
  rw [Finset.sum_congr rfl hstep, ← Int.cast_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have hp0 : minimalPeriod f x ≠ 0 :=
    (IsPeriodicPt.minimalPeriod_pos hm ((hS x).mp hx)).ne'
  rw [← sum_moebius_dvd hm.ne' hp0, ← sum_moebius_dvd hm.ne' (mul_ne_zero two_ne_zero hp0),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [sign_detOneSub_iterate hf (Nat.pos_of_mem_divisors hr) x]
  ring

/-- The formula for `l(f^m)`: only the points of period `m`, and of period `m/2` if `m` is even,
contribute. -/
theorem lefschetzPeriod_eq_sum [FiniteDimensional ℝ E] [CompactSpace M]
    [T2Space M] {f : C(M, M)} (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) {m : ℕ} (hm : 0 < m) :
    lefschetzPeriod f m =
      ((∑ᶠ x ∈ perPts f m, (SignType.sign (detOneSub I f^[m] x) : ℤ) +
        if Even m then ∑ᶠ x ∈ perPts f (m / 2), ((SignType.sign (detOneSub I f^[m] x) : ℤ) -
          (SignType.sign (detOneSub I f^[m / 2] x) : ℤ)) else 0 : ℤ) : ℚ) := by
  classical
  set S := (finite_fixedPoints_iterate hf hm).toFinset
  have hS : ∀ x, x ∈ S ↔ x ∈ fixedPoints f^[m] := fun x => Set.Finite.mem_toFinset _
  have hper : ∀ k, k ∣ m → ∀ g : M → ℤ,
      ∑ᶠ x ∈ perPts f k, g x = ∑ x ∈ S with minimalPeriod f x = k, g x := by
    intro k hk g
    rw [← finsum_mem_coe_finset]
    refine finsum_mem_congr ?_ fun _ _ => rfl
    ext x
    rw [Finset.coe_filter]
    refine ⟨fun h => ⟨(hS x).mpr ?_, h⟩, fun h => h.2⟩
    exact isPeriodicPt_iff_minimalPeriod_dvd.mpr ((dvd_of_eq h).trans hk)
  have hpow : ∀ x j, minimalPeriod f x * j = m →
      derivAt I f^[m] x = derivAt I f^[minimalPeriod f x] x ^ j := by
    intro x j h
    rw [← derivAt_iterate_mul hf.contMDiff (isPeriodicPt_minimalPeriod f x), h]
  rw [lefschetzPeriod_eq_sum_fix hf hLH hm S hS, Finset.sum_add_distrib]
  congr 2
  · rw [hper m dvd_rfl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_ite, mul_one, mul_zero]
    refine if_ctx_congr eq_comm (fun h => ?_) fun _ => rfl
    rw [h, detOneSub]
  · split_ifs with he
    · have h2 : 2 * (m / 2) = m := Nat.two_mul_div_two_of_even he
      rw [hper (m / 2) (Nat.div_dvd_of_dvd he.two_dvd), Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_ite, mul_one, mul_zero]
      refine if_ctx_congr (by omega) (fun h => ?_) fun _ => rfl
      have h' : minimalPeriod f x * 2 = m := by rw [h]; omega
      rw [detOneSub, detOneSub, hpow x 2 h', h]
    · refine Finset.sum_eq_zero fun x _ => ?_
      rw [ite_eq_right (fun h => he (by rw [h]; exact even_two_mul _)), mul_zero]

/-- **Theorem A**, both parts. -/
theorem mem_periods_of_lefschetzPeriod_ne_zero [FiniteDimensional ℝ E]
    [CompactSpace M] [T2Space M] {f : C(M, M)} (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) {m : ℕ} (hm : 0 < m)
    (h : lefschetzPeriod f m ≠ 0) :
    (Odd m → m ∈ periods f) ∧ (Even m → (({m / 2, m} : Set ℕ) ∩ periods f).Nonempty) := by
  rw [lefschetzPeriod_eq_sum hf hLH hm] at h
  have hzero : ∀ k, 0 < k → k ∉ periods f → perPts f k = ∅ := fun k hk hn =>
    Set.not_nonempty_iff_eq_empty.mp fun hne => hn (mem_periods_iff.mpr ⟨hk, hne⟩)
  constructor
  · intro ho
    by_contra hn
    apply h
    rw [hzero m hm hn, ite_eq_right (Nat.not_even_iff_odd.mpr ho), finsum_mem_empty, add_zero,
      Int.cast_zero]
  · intro he
    by_contra hn
    have hm2 : 0 < m / 2 := by
      obtain ⟨k, hk⟩ := he
      omega
    apply h
    rw [hzero m hm fun hp => hn ⟨m, by simp, hp⟩,
      hzero (m / 2) hm2 fun hp => hn ⟨m / 2, by simp, hp⟩, finsum_mem_empty, finsum_mem_empty,
      ite_eq_left he, add_zero, Int.cast_zero]

/-- Dold's congruence for transversal maps (quoted on p. 4780): `m` divides `l(f^m)`. -/
theorem dold_dvd [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    {f : C(M, M)} (hf : IsTransversal I f) (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m))
    {m : ℕ} (hm : 0 < m) : ∃ z : ℤ, lefschetzPeriod f m = (m * z : ℤ) := by
  suffices h : (m : ℤ) ∣ ∑ᶠ x ∈ perPts f m, (SignType.sign (detOneSub I f^[m] x) : ℤ) +
      if Even m then ∑ᶠ x ∈ perPts f (m / 2), ((SignType.sign (detOneSub I f^[m] x) : ℤ) -
        (SignType.sign (detOneSub I f^[m / 2] x) : ℤ)) else 0 by
    obtain ⟨z, hz⟩ := h
    exact ⟨z, by rw [lefschetzPeriod_eq_sum hf hLH hm, hz]⟩
  have hfix : ∀ k, k ∣ m → ∀ x ∈ perPts f k, f^[m] x = x := fun k hk x hx =>
    isPeriodicPt_iff_minimalPeriod_dvd.mpr ((dvd_of_eq hx).trans hk)
  have hfin : ∀ k, k ∣ m → (perPts f k).Finite := fun k hk =>
    (finite_fixedPoints_iterate hf hm).subset (hfix k hk)
  refine dvd_add (dvd_finsum_perPts hm (hfin m dvd_rfl) fun x hx => ?_) ?_
  · rw [detOneSub_apply hf.contMDiff (hfix m dvd_rfl x hx)]
  split_ifs with he
  swap
  · exact dvd_zero _
  have h2 : 2 * (m / 2) = m := Nat.two_mul_div_two_of_even he
  have hn : m / 2 ∣ m := Nat.div_dvd_of_dvd he.two_dvd
  have hn0 : 0 < m / 2 := by omega
  set s : M → ℤ := fun x => ((SignType.sign (detOneSub I f^[m] x) : ℤ) -
    (SignType.sign (detOneSub I f^[m / 2] x) : ℤ)) / 2 with hs
  have hfixn : ∀ x ∈ perPts f (m / 2), f^[m / 2] x = x := fun x hx => by
    have h := isPeriodicPt_minimalPeriod f x
    rwa [show minimalPeriod f x = m / 2 from hx] at h
  have htwo : ∀ x ∈ perPts f (m / 2), (SignType.sign (detOneSub I f^[m] x) : ℤ) -
      (SignType.sign (detOneSub I f^[m / 2] x) : ℤ) = 2 * s x := by
    intro x hx
    have hsign : ∀ a : ℝ, a ≠ 0 →
        (SignType.sign a : ℤ) = 1 ∨ (SignType.sign a : ℤ) = -1 := by
      intro a ha
      rcases ha.lt_or_gt with h | h
      · right; simp [sign_neg h]
      · left; simp [sign_pos h]
    refine (Int.mul_ediv_cancel' ?_).symm
    rcases hsign _ (hf.det_ne_zero m hm x (hfix _ hn x hx)) with h1 | h1 <;>
      rcases hsign _ (hf.det_ne_zero _ hn0 x (hfixn x hx)) with h3 | h3 <;>
      rw [h1, h3] <;> decide
  rw [finsum_mem_congr rfl htwo, ← mul_finsum_mem' _ _ (hfin _ hn)]
  have hdvd : ((m / 2 : ℕ) : ℤ) ∣ ∑ᶠ x ∈ perPts f (m / 2), s x := by
    refine dvd_finsum_perPts hn0 (hfin _ hn) fun x hx => ?_
    simp only [hs, detOneSub_apply hf.contMDiff (hfix _ hn x hx),
      detOneSub_apply hf.contMDiff (hfixn x hx)]
  have := mul_dvd_mul_left (2 : ℤ) hdvd
  rwa [show (2 : ℤ) * ((m / 2 : ℕ) : ℤ) = m by exact_mod_cast h2] at this

/-- The Lefschetz numbers of the iterates of a transversal map are integers. -/
theorem exists_int_lefschetzNumber [FiniteDimensional ℝ E] [CompactSpace M]
    [T2Space M] {f : C(M, M)} (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) {m : ℕ} (hm : 0 < m) :
    ∃ z : ℤ, lefschetzNumber (iter f m) = z := by
  have hfin : (fixedPoints (iter f m)).Finite := finite_fixedPoints_iterate hf hm
  refine ⟨∑ x ∈ hfin.toFinset, (SignType.sign (detOneSub I (iter f m) x) : ℤ), ?_⟩
  rw [hLH m hm, finsum_mem_eq_finite_toFinset_sum _ hfin, Int.cast_sum]

end TP
