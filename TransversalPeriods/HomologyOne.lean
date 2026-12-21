/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.Tau

/-!
# Lefschetz numbers of maps of spaces with the homology (1)

`L(f^m) = 1 - (λ₁^m + λ₂^m)`, hence `l(f^m) = P_m(t, d)`; integrality of `t` and `d`.
See `blueprint/M08_HomologyOne.md`.
-/

namespace TP

open CategoryTheory

variable {M : Type} [TopologicalSpace M]

/-- The singular homology functor with coefficients `ℚ` in degree `k`. -/
private noncomputable abbrev homologyFunctor (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)

private theorem homologyMap_id (k : ℕ) : homologyMap (ContinuousMap.id M) k = 1 :=
  congrArg ModuleCat.Hom.hom ((homologyFunctor k).map_id (TopCat.of M))

private theorem homologyMap_comp (g f : C(M, M)) (k : ℕ) :
    homologyMap (g.comp f) k = homologyMap g k * homologyMap f k :=
  congrArg ModuleCat.Hom.hom
    ((homologyFunctor k).map_comp (TopCat.ofHom f) (TopCat.ofHom g))

/-- Functoriality of homology: iterates. -/
theorem homologyMap_iter (f : C(M, M)) (m k : ℕ) :
    homologyMap (iter f m) k = homologyMap f k ^ m := by
  induction m with
  | zero =>
    have h : iter f 0 = ContinuousMap.id M := ContinuousMap.ext fun _ => rfl
    rw [h, homologyMap_id, pow_zero]
  | succ m ih =>
    have h : iter f (m + 1) = (iter f m).comp f :=
      ContinuousMap.ext fun x => Function.iterate_succ_apply f m x
    rw [h, homologyMap_comp, ih, pow_succ]

/-- `iter (iter f a) b = iter f (a * b)`. -/
theorem iter_iter (f : C(M, M)) (a b : ℕ) : iter (iter f a) b = iter f (a * b) := by
  refine ContinuousMap.ext fun x => ?_
  change (f^[a])^[b] x = f^[a * b] x
  rw [Function.iterate_mul]

/-- A space with `H_0(M; ℚ) ≈ ℚ` is nonempty. -/
private theorem nonempty_of_finrank_homology (h : Module.finrank ℚ (Homology M 0) = 1) :
    Nonempty M := by
  by_contra hM
  rw [not_nonempty_iff] at hM
  have : IsEmpty (ZerothHomotopy (TopCat.of M)) :=
    inferInstanceAs (IsEmpty (Quotient (pathSetoid M)))
  have hz : CategoryTheory.Limits.IsZero (Homology M 0) := by
    refine CategoryTheory.Limits.IsZero.of_iso ?_
      (TopCat.singularHomology₀Iso (TopCat.of M) (ModuleCat.of ℚ ℚ))
    rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero]
    exact CategoryTheory.Limits.Sigma.hom_ext _ _ fun x => isEmptyElim x
  have := ModuleCat.subsingleton_of_isZero hz
  rw [Module.finrank_zero_of_subsingleton] at h
  exact zero_ne_one h

/-- If `H_0(M; ℚ) ≈ ℚ` then `f_{*0}` is the identity. -/
theorem homologyMap_zero (h : Module.finrank ℚ (Homology M 0) = 1) (f : C(M, M)) :
    homologyMap f 0 = 1 := by
  have := nonempty_of_finrank_homology h
  obtain ⟨x⟩ := this
  let F := homologyFunctor 0
  let π : TopCat.of M ⟶ TopCat.of PUnit.{1} :=
    TopCat.ofHom (ContinuousMap.const M PUnit.unit)
  let s₀ : TopCat.of PUnit.{1} ⟶ TopCat.of M := TopCat.ofHom (ContinuousMap.const _ x)
  have hsec : s₀ ≫ π = 𝟙 _ := rfl
  have hπ : TopCat.ofHom f ≫ π = π := rfl
  let e := CategoryTheory.asIso
    ((TopCat.of PUnit.{1}).singularHomology₀ε (ModuleCat.of ℚ ℚ))
  have hpt : Module.finrank ℚ (F.obj (TopCat.of PUnit.{1})) = 1 := by
    rw [e.toLinearEquiv.finrank_eq]
    exact Module.finrank_self ℚ
  have : Module.Finite ℚ (Homology M 0) := Module.finite_of_finrank_eq_succ h
  have : Module.Finite ℚ (F.obj (TopCat.of PUnit.{1})) := Module.finite_of_finrank_eq_succ hpt
  have hsurj : Function.Surjective (F.map π).hom := by
    intro y
    refine ⟨(F.map s₀).hom y, ?_⟩
    have := congrArg (fun g => g.hom y) ((F.map_comp s₀ π).symm.trans
      ((congrArg F.map hsec).trans (F.map_id _)))
    exact this
  have hinj : Function.Injective (F.map π).hom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h.trans hpt.symm)).2 hsurj
  refine LinearMap.ext fun y => hinj ?_
  exact congrArg (fun g => g.hom y)
    ((F.map_comp (TopCat.ofHom f) π).symm.trans (congrArg F.map hπ))

/-- `L(f) = 1 - trace f_{*1}` for spaces with the homology (1). -/
theorem lefschetzNumber_eq (h : HasHomologyOne M) (f : C(M, M)) :
    lefschetzNumber f = 1 - LinearMap.trace ℚ (Homology M 1) (homologyMap f 1) := by
  have hs : (Function.support fun k : ℕ =>
      (-1) ^ k * LinearMap.trace ℚ (Homology M k) (homologyMap f k)) ⊆
      (Finset.range 2 : Set ℕ) := by
    intro k hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h2
    have := h.two_le k (not_lt.mp h2)
    apply hk
    have h0 : homologyMap f k = 0 := Subsingleton.elim _ _
    simp [h0]
  have : Module.Finite ℚ (Homology M 0) := Module.finite_of_finrank_eq_succ h.zero
  rw [lefschetzNumber, finsum_eq_sum_of_support_subset _ hs, Finset.sum_range_succ,
    Finset.sum_range_one, homologyMap_zero h.zero, LinearMap.trace_one, h.zero]
  simp [sub_eq_add_neg]

/-- The power sums of the eigenvalues in dimension two: `trace (φ^r) = τ_r(trace φ, det φ)`. -/
theorem trace_pow_eq_tau {V : Type} [AddCommGroup V] [Module ℚ V] (h : Module.finrank ℚ V = 2)
    (φ : V →ₗ[ℚ] V) (r : ℕ) :
    LinearMap.trace ℚ V (φ ^ r) = tau r (LinearMap.trace ℚ V φ) (LinearMap.det φ) := by
  have : Module.Finite ℚ V := Module.finite_of_finrank_eq_succ h
  let b := Module.finBasisOfFinrankEq ℚ V h
  set A := LinearMap.toMatrix b b φ
  have htr : ∀ s, LinearMap.trace ℚ V (φ ^ s) = (A ^ s).trace := fun s => by
    rw [LinearMap.trace_eq_matrix_trace ℚ b, LinearMap.toMatrix_pow]
  have h1 := htr 1
  rw [pow_one, pow_one] at h1
  have hdet : LinearMap.det φ = A.det := (LinearMap.det_toMatrix b φ).symm
  have hCH : A ^ 2 = A.trace • A - A.det • 1 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [htr, h1, hdet]
  induction r using Nat.twoStepInduction with
  | zero => simp [tau]
  | one => simp [tau]
  | more r ih0 ih1 =>
    rw [tau, ← ih0, ← ih1, pow_add, hCH, mul_sub, mul_smul_comm, mul_smul_comm, mul_one,
      ← pow_succ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul]

/-- `l(f^m) = P_m(t, d)`. -/
theorem lefschetzPeriod_eq_P (h : HasHomologyOne M) (f : C(M, M)) {t d : ℤ}
    (ht : LinearMap.trace ℚ (Homology M 1) (homologyMap f 1) = t)
    (hd : LinearMap.det (homologyMap f 1) = d) (m : ℕ) :
    lefschetzPeriod f m = (P m t d : ℤ) := by
  have hL : ∀ r, lefschetzNumber (iter f r) = 1 - tau r (t : ℚ) (d : ℚ) := fun r => by
    rw [lefschetzNumber_eq h, homologyMap_iter, trace_pow_eq_tau h.one, ht, hd]
  have hP := map_P (Int.castRingHom ℚ) m t d
  simp only [eq_intCast] at hP
  rw [hP, P, lefschetzPeriod, ← Nat.sum_div_divisors m (fun r =>
    ((ArithmeticFunction.moebius (m / r) : ℤ) : ℚ) * (1 - tau r (t : ℚ) (d : ℚ)))]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hm := (Nat.mem_divisors.mp hr).2
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hr) hm, hL]

/-- `X² - t X + d` splits over `ℝ` exactly when `4 d ≤ t²`. -/
private theorem splits_quadratic_iff (t d : ℚ) :
    ((Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C d).map
      (algebraMap ℚ ℝ)).Splits ↔ 4 * d ≤ t ^ 2 := by
  set p : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C (t : ℝ) * Polynomial.X +
    Polynomial.C (d : ℝ) with hp
  have hmap : (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C d).map
      (algebraMap ℚ ℝ) = p := by simp [hp]
  have hcast : 4 * d ≤ t ^ 2 ↔ 4 * (d : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast Iff.rfl
  rw [hmap, hcast]
  have hdeg : p.natDegree = 2 := by
    rw [hp]
    compute_degree!
  constructor
  · intro hs
    have h0 : p.degree ≠ 0 := by
      have hp0 : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
      rw [Polynomial.degree_eq_natDegree hp0, hdeg]
      decide
    obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero h0
    have ha' : a ^ 2 - t * a + d = 0 := by simpa [hp] using ha
    nlinarith [sq_nonneg (2 * a - t)]
  · intro hle
    set s := Real.sqrt ((t : ℝ) ^ 2 - 4 * d)
    have hs2 : s ^ 2 = (t : ℝ) ^ 2 - 4 * d := Real.sq_sqrt (by linarith)
    have hfac : p = (Polynomial.X - Polynomial.C (((t : ℝ) + s) / 2)) *
        (Polynomial.X - Polynomial.C (((t : ℝ) - s) / 2)) := by
      have h1 : (t : ℝ) = ((t : ℝ) + s) / 2 + ((t : ℝ) - s) / 2 := by ring
      have h2 : (d : ℝ) = ((t : ℝ) + s) / 2 * (((t : ℝ) - s) / 2) := by
        linear_combination (1 / 4 : ℝ) * hs2
      rw [hp]
      conv_lhs => rw [h2]
      conv_lhs => arg 1; arg 2; arg 1; rw [h1]
      rw [map_add, map_mul]
      ring
    rw [hfac]
    exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)

/-- In dimension two the eigenvalues are real exactly when `4 det φ ≤ (trace φ)²`. -/
theorem realEigenvalues_iff {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (h : Module.finrank ℚ V = 2) (φ : V →ₗ[ℚ] V) :
    RealEigenvalues φ ↔ 4 * LinearMap.det φ ≤ LinearMap.trace ℚ V φ ^ 2 := by
  let b := Module.finBasisOfFinrankEq ℚ V h
  set t := LinearMap.trace ℚ V φ with ht
  set d := LinearMap.det φ with hd
  have hc : φ.charpoly = Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C d := by
    rw [ht, hd, ← LinearMap.charpoly_toMatrix φ b, Matrix.charpoly_fin_two,
      LinearMap.trace_eq_matrix_trace ℚ b, LinearMap.det_toMatrix]
  rw [RealEigenvalues, hc, splits_quadratic_iff]

/-- If the power sums `τ_1`, `τ_2`, `τ_4` of rational `t, d` are integers, then `t` and `d` are
integers. -/
theorem exists_int_of_tau {t d : ℚ} (h1 : ∃ z : ℤ, tau 1 t d = z) (h2 : ∃ z : ℤ, tau 2 t d = z)
    (h4 : ∃ z : ℤ, tau 4 t d = z) : ∃ a b : ℤ, t = a ∧ d = b := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨c, hc⟩ := h4
  simp only [tau] at ha hb hc
  subst ha
  have hk : 2 * d = ((a ^ 2 - b : ℤ) : ℚ) := by
    push_cast
    linear_combination -hb
  set k : ℤ := a ^ 2 - b
  have hk2 : k ^ 2 = 2 * (c - a ^ 4 + 2 * a ^ 2 * k) := by
    have : (k : ℚ) ^ 2 = 2 * ((c : ℚ) - (a : ℚ) ^ 4 + 2 * (a : ℚ) ^ 2 * k) := by
      rw [← hk]
      linear_combination 2 * hc
    exact_mod_cast this
  have heven : (2 : ℤ) ∣ k := Int.prime_two.dvd_of_dvd_pow ⟨_, hk2⟩
  obtain ⟨e, he⟩ := heven
  refine ⟨a, e, rfl, ?_⟩
  rw [he] at hk
  push_cast at hk
  linarith

/-- If all Lefschetz numbers `L(f^m)` are integers, then so are the trace and the determinant of
`f_{*1}` (in the paper `f_{*1}` "corresponds to some `2 × 2` integral matrix"). -/
theorem exists_int_trace_det (h : HasHomologyOne M) (f : C(M, M))
    (hL : ∀ m, 0 < m → ∃ z : ℤ, lefschetzNumber (iter f m) = z) :
    ∃ t d : ℤ, LinearMap.trace ℚ (Homology M 1) (homologyMap f 1) = t ∧
      LinearMap.det (homologyMap f 1) = d := by
  have key : ∀ m, 0 < m → ∃ z : ℤ, tau m (LinearMap.trace ℚ (Homology M 1) (homologyMap f 1))
      (LinearMap.det (homologyMap f 1)) = z := fun m hm => by
    obtain ⟨z, hz⟩ := hL m hm
    rw [lefschetzNumber_eq h, homologyMap_iter, trace_pow_eq_tau h.one] at hz
    refine ⟨1 - z, ?_⟩
    push_cast
    linarith
  exact exists_int_of_tau (key 1 one_pos) (key 2 two_pos) (key 4 four_pos)

end TP
