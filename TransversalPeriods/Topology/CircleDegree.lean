/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Defs
public import TransversalPeriods.Topology.OpenCover
public import TauCeti.Topology.Circle.FreeLoop
import TauCeti.AlgebraicTopology.Cohomology.Shriek.Circle
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FlatCoefficients
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop.Basic
import TauCeti.Geometry.Manifold.DeRham.Circle
import TauCeti.Geometry.Manifold.Degree.Circle

/-!
# The action of a circle map on rational homology

The file also has the criterion for transversality at a fixed point that the maps of the circle
and of the disc with two holes share.

See `blueprint/M15_Realization.md`, (v).
-/

public section

namespace TP

open TauCeti Manifold

/-- The counterclockwise homological orientation of the circle. -/
private noncomputable def circleHomologicalOrientation :
    HomologicalOrientation Circle (EuclideanSpace ℝ (Fin 1)) 1 :=
  circleOrientation.toHomologicalOrientation (E := EuclideanSpace ℝ (Fin 1))
    finrank_euclideanSpace_fin

/-- `H_1(S¹; ℚ) ≈ ℚ`. -/
theorem finrank_homology_circle : Module.finrank ℚ (Homology Circle 1) = 1 :=
  circleHomologicalOrientation.finrank_singularChains_homology_eq_one
    finrank_euclideanSpace_fin ℚ

/-- The circle has the reduced homology of a circle. -/
theorem hasCircleHomology_circle : HasCircleHomology Circle :=
  ⟨fun _ hk => isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℚ ℚ)
    (E := ℂ) (n := 1) Complex.finrank_real_complex hk, finrank_homology_circle⟩

/-- A map of the circle of degree `n` acts on `H_1(S¹; ℚ)` as the multiplication by `n`. -/
theorem homologyMap_circle (f : C(Circle, Circle)) :
    homologyMap f 1 = (f.circleDegree : ℚ) • LinearMap.id := by
  have h : f.Homotopic ⟨(· ^ f.circleDegree), continuous_zpow _⟩ := by
    rw [ContinuousMap.homotopic_iff_joined]
    exact Circle.joined_iff_circleDegree_eq.2 (ContinuousMap.circleDegree_zpow _).symm
  change ContinuousMap.singularHomologyMap ℚ 1 f = _
  rw [ContinuousMap.singularHomologyMap_eq_of_homotopic ℚ 1 h,
    circleHomologicalOrientation.singularHomologyMap_eq_degree_smul_id
      finrank_euclideanSpace_fin ℚ]
  congr 2
  exact degree_toHomologicalOrientation_zpow_circle circleOrientation _

open ComplexConjugate in
open scoped unitInterval in
/-- Two circle maps whose values are everywhere less than a right angle apart have the same
degree. -/
theorem circleDegree_eq_of_re_pos (g h : C(Circle, Circle))
    (hp : ∀ ζ, 0 < ((g ζ : ℂ) * conj (h ζ : ℂ)).re) : g.circleDegree = h.circleDegree := by
  have hk : (g * h⁻¹).circleDegree = 0 := by
    have val : ∀ ζ, ((g * h⁻¹) ζ : ℂ) = (g ζ : ℂ) * conj (h ζ : ℂ) := fun ζ => by
      change (g ζ : ℂ) * (((h ζ)⁻¹ : Circle) : ℂ) = _
      rw [Circle.coe_inv_eq_conj]
    have cont : Continuous fun t : I => Complex.arg ((g * h⁻¹) (unitToCircle t) : ℂ) := by
      refine continuous_iff_continuousAt.2 fun t => ?_
      refine (Complex.continuousAt_arg (Or.inl ?_)).comp
        (f := fun t : I => ((g * h⁻¹) (unitToCircle t) : ℂ)) (by fun_prop)
      rw [val]
      exact hp _
    have := (g * h⁻¹).sub_eq_circleDegree_mul cont fun t => Circle.exp_arg _
    have e : unitToCircle 1 = unitToCircle 0 := by
      refine Circle.ext ?_
      simp [unitToCircle_apply]
    rw [e, sub_self, zero_eq_mul] at this
    exact_mod_cast this.resolve_right (by positivity)
  have e : g = g * h⁻¹ * h := (inv_mul_cancel_right g h).symm
  conv_lhs => rw [e]
  rw [ContinuousMap.circleDegree_mul, hk, zero_add]

/-- A criterion for `det (1 - dg(x)) ≠ 0` at a fixed point `x` of `g`: `g` is a map `G` of `ℂ` read
through `ι`, the derivative of `ι` at `x` is injective, and `dG` fixes no nonzero vector. -/
theorem detOneSub_ne_zero_of_semiconj {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {g : M → M} {x : M} {ι : M → ℂ} {G : ℂ → ℂ}
    (hsemi : Function.Semiconj ι g G) (hι : MDifferentiable I 𝓘(ℝ, ℂ) ι)
    (hg : MDifferentiableAt I I g x) (hG : DifferentiableAt ℝ G (ι x)) (hx : g x = x)
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, ℂ) ι x))
    (hfix : ∀ w, fderiv ℝ G (ι x) w = w → w = 0) : detOneSub I g x ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hv
  let D : M → (E →L[ℝ] ℂ) := fun y => mfderiv I 𝓘(ℝ, ℂ) ι y
  have key : D (g x) (derivAt I g x v) = fderiv ℝ G (ι x) (D x v) := by
    have e1 := mfderiv_comp x (hι (g x)) hg
    have e2 := mfderiv_comp x hG.mdifferentiableAt (hι x)
    rw [hsemi.comp_eq, e2, mfderiv_eq_fderiv] at e1
    exact (DFunLike.congr_fun e1 v).symm
  rw [← hv, congrArg D hx] at key
  have h : D x v = 0 := hfix _ key.symm
  exact hv0 (hinj (h.trans (map_zero (D x)).symm))

end TP
