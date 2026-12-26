/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Topology.CircleDegree
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop.Basic

/-!
# Transversal maps of the circle: a criterion, and the powers

See `blueprint/M17_CircleMaps.md`.
-/

public section

namespace TP

open Function Manifold

/-- The inclusion of the circle in `ℂ` is smooth. -/
private lemma contMDiff_circle_coe {n : WithTop ℕ∞} :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) n (fun z : Circle => (z : ℂ)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact contMDiff_coe_sphere

/-- The derivative of the inclusion of the circle in `ℂ` is injective. -/
private lemma injective_mfderiv_circle_coe (x : Circle) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) x) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) x

private lemma contMDiff_of_coe_eq {g : C(Circle, Circle)} {G : ℂ → ℂ}
    (hG : ∀ z : Circle, (g z : ℂ) = G z) (hd : ∀ z : Circle, ContDiffAt ℂ 1 G z) :
    ContMDiff (𝓡 1) (𝓡 1) 1 g := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 (fun z : Circle => (g z : ℂ)) := by
    intro z
    rw [show (fun z : Circle => (g z : ℂ)) = G ∘ (fun z : Circle => (z : ℂ)) from funext hG]
    exact ((hd z).restrict_scalars ℝ).contMDiffAt.comp z (contMDiff_circle_coe z)
  exact h.codRestrict_sphere fun z => (g z).property

private lemma differentiableAt_iterate_of_coe_eq {g : C(Circle, Circle)} {G : ℂ → ℂ}
    (hG : ∀ z : Circle, (g z : ℂ) = G z) (hd : ∀ z : Circle, ContDiffAt ℂ 1 G z)
    (z : Circle) (n : ℕ) : DifferentiableAt ℂ G^[n] z := by
  have hsemi : Semiconj (fun z : Circle => (z : ℂ)) g G := hG
  induction n with
  | zero => exact differentiableAt_id
  | succ n ih =>
    rw [iterate_succ' G n]
    refine DifferentiableAt.comp (z : ℂ) ?_ ih
    rw [← (hsemi.iterate_right n) z]
    exact (hd _).differentiableAt one_ne_zero

/-- A criterion for transversality with complex derivatives: `g` is the restriction to the circle of
a map `G` that is holomorphic near the circle. -/
theorem isTransversal_circle {g : C(Circle, Circle)} {G : ℂ → ℂ}
    (hG : ∀ z : Circle, (g z : ℂ) = G z) (hd : ∀ z : Circle, ContDiffAt ℂ 1 G z)
    (h : ∀ m, 0 < m → ∀ z : Circle, g^[m] z = z → deriv G^[m] (z : ℂ) ≠ 1) :
    IsTransversal (𝓡 1) g := by
  refine ⟨contMDiff_of_coe_eq hG hd, ?_, fun m hm x hx => ?_⟩
  · rw [ModelWithCorners.interior_eq_univ]
    exact Set.subset_univ _
  · have hC := differentiableAt_iterate_of_coe_eq hG hd x m
    refine detOneSub_ne_zero_of_semiconj (G := G^[m]) (Semiconj.iterate_right hG m)
      ((contMDiff_circle_coe (n := 1)).mdifferentiable one_ne_zero)
      (((contMDiff_of_coe_eq hG hd).iterate m).mdifferentiable one_ne_zero x)
      (hC.restrictScalars ℝ) hx (injective_mfderiv_circle_coe x) fun w hw => ?_
    rw [hC.hasDerivAt.complexToReal_fderiv.fderiv] at hw
    have hw' : deriv G^[m] (x : ℂ) * w = w := hw
    have : (deriv G^[m] (x : ℂ) - 1) * w = 0 := by rw [sub_mul, one_mul, hw', sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (h m hm x hx))

/-- The map `z ↦ z ^ D` of the circle. -/
@[expose] noncomputable def circlePow (D : ℤ) : C(Circle, Circle) where
  toFun z := z ^ D
  continuous_toFun := by fun_prop

private lemma iterate_zpow_eq {G : Type*} [DivisionMonoid G] (D : ℤ) (m : ℕ) :
    (fun x : G => x ^ D)^[m] = fun x => x ^ (D ^ m) := by
  induction m with
  | zero => simp only [iterate_zero, pow_zero, zpow_one]; rfl
  | succ m ih =>
    funext x
    rw [iterate_succ_apply', ih, pow_succ, zpow_mul]

private lemma zpow_natPow_ne_one {D : ℤ} (hD : 2 ≤ |D|) {m : ℕ} (hm : 0 < m) : D ^ m ≠ 1 := by
  intro h
  have h1 : 1 < |D| ^ m := one_lt_pow₀ (by lia) hm.ne'
  rw [← abs_pow, h, abs_one] at h1
  exact lt_irrefl _ h1

theorem isTransversal_circlePow {D : ℤ} (hD : 2 ≤ |D|) : IsTransversal (𝓡 1) (circlePow D) := by
  refine isTransversal_circle (G := fun z => z ^ D) (fun z => Circle.coe_zpow z D)
    (fun z => (analyticAt_id.zpow z.coe_ne_zero).contDiffAt) fun m hm z hz h => ?_
  have hz' : (z : ℂ) ^ (D ^ m) = z := by
    have : z ^ (D ^ m) = z := (congrFun (iterate_zpow_eq D m) z).symm.trans hz
    rw [← Circle.coe_zpow, this]
  rw [iterate_zpow_eq, deriv_zpow, zpow_sub_one₀ z.coe_ne_zero, hz',
    mul_inv_cancel₀ z.coe_ne_zero, mul_one] at h
  exact zpow_natPow_ne_one hD hm (by exact_mod_cast h)

theorem homologyMap_circlePow (D : ℤ) :
    homologyMap (circlePow D) 1 = (D : ℚ) • LinearMap.id := by
  have h : (circlePow D).circleDegree = D := ContinuousMap.circleDegree_zpow D
  rw [homologyMap_circle, h]

/-- `D ^ m - 1` divides no earlier `D ^ k - 1`, except for `D = -2`, `m = 2`. -/
private lemma not_pow_sub_one_dvd {D : ℤ} (hD : 2 ≤ |D|) {k m : ℕ} (hk : 0 < k) (hkm : k < m)
    (hex : ¬(D = -2 ∧ m = 2)) : ¬ D ^ m - 1 ∣ D ^ k - 1 := by
  intro h
  have hle : |D ^ m - 1| ≤ |D ^ k - 1| :=
    Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 (zpow_natPow_ne_one hD hk)))
      ((abs_dvd_abs _ _).2 h)
  have h1 : |D| ^ m - 1 ≤ |D ^ m - 1| := by
    simpa [abs_pow] using abs_sub_abs_le_abs_sub (D ^ m) 1
  have h2 : |D ^ k - 1| ≤ |D| ^ k + 1 := by
    simpa [abs_pow] using abs_sub (D ^ k) 1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by lia⟩
  have h3 : |D| ^ k ≤ |D| ^ n := pow_le_pow_right₀ (by lia) (by lia)
  have h4 : |D| ≤ |D| ^ n := le_self_pow₀ (by lia) (by lia)
  rw [pow_succ] at h1
  have h5 : (|D| - 1) * |D| ^ n ≤ 2 := by linear_combination h1 + hle + h2 + h3
  have h6 : |D| = 2 := by
    by_contra hne
    have : 3 ≤ |D| := by lia
    nlinarith
  rw [h6] at h4 h5
  have hn : n = 1 := by
    by_contra hne
    have : (2 : ℤ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by lia)
    lia
  have hk1 : k = 1 := by lia
  subst hn hk1
  rcases (abs_eq zero_le_two).1 h6 with rfl | rfl
  · norm_num at h
  · exact hex ⟨rfl, rfl⟩

private lemma iterate_circlePow_eq_self_iff (D : ℤ) (m : ℕ) (z : Circle) :
    (circlePow D)^[m] z = z ↔ z ^ (D ^ m - 1) = 1 := by
  rw [show (circlePow D)^[m] z = z ^ (D ^ m) from congrFun (iterate_zpow_eq D m) z,
    zpow_sub_one, mul_inv_eq_one]

private lemma exists_isPrimitiveRoot_circle {N : ℕ} (hN : N ≠ 0) :
    ∃ z : Circle, IsPrimitiveRoot z N := by
  refine ⟨Circle.exp (2 * Real.pi / N),
    IsPrimitiveRoot.of_map_of_injective (f := Circle.coeHom) ?_ Circle.coe_injective⟩
  have h : Circle.coeHom (Circle.exp (2 * Real.pi / N)) =
      Complex.exp (2 * Real.pi * Complex.I / N) := by
    change (Circle.exp (2 * Real.pi / N) : ℂ) = _
    rw [Circle.coe_exp]
    congr 1
    push_cast
    ring
  rw [h]
  exact Complex.isPrimitiveRoot_exp N hN

/-- The periods of `z ↦ z ^ D`, `|D| ≥ 2`: all the positive integers, except `2` for `D = -2`. -/
theorem periods_circlePow {D : ℤ} (hD : 2 ≤ |D|) :
    periods (circlePow D) = {m | 0 < m ∧ ¬(D = -2 ∧ m = 2)} := by
  ext m
  refine and_congr_right fun hm => ⟨?_, fun hex => ?_⟩
  · rintro ⟨x, hx, hmin⟩ ⟨rfl, rfl⟩
    rw [iterate_circlePow_eq_self_iff] at hx
    refine hmin 1 one_pos one_lt_two ((iterate_circlePow_eq_self_iff _ _ _).2 ?_)
    rw [show ((-2 : ℤ) ^ 1 - 1) = -((-2) ^ 2 - 1) by norm_num, zpow_neg, hx, inv_one]
  · have hN : (D ^ m - 1).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.2 (sub_ne_zero.2 (zpow_natPow_ne_one hD hm))
    obtain ⟨z, hz⟩ := exists_isPrimitiveRoot_circle hN
    refine ⟨z, ?_, fun k hk hkm h => ?_⟩
    · rw [iterate_circlePow_eq_self_iff, hz.zpow_eq_one_iff_dvd]
      exact Int.natAbs_dvd.2 dvd_rfl
    · rw [iterate_circlePow_eq_self_iff, hz.zpow_eq_one_iff_dvd, Int.natAbs_dvd] at h
      exact not_pow_sub_one_dvd hD hk hkm hex h

end TP
