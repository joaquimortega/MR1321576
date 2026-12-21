/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

A. Guillamon, X. Jarque, J. Llibre, J. Ortega, J. Torregrosa, *Periods for transversal maps via
Lefschetz numbers for periodic points*, Trans. Amer. Math. Soc. **347** (1995), 4779–4806
(MR1321576).

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems.  It is copied verbatim into `TPChallenge.lean` (the self-contained file checked
by `lake comparator`), so it must stay free of project imports.

## Conventions (see `blueprint/README.md` §2)

* `H_k(M; ℚ)` is Mathlib's singular homology with coefficients `ℚ` (`TP.Homology`).
* The Lefschetz number is `L(f) = ∑ (-1)^k trace (f_{*k})`, a `finsum` over all `k : ℕ`; for a
  compact manifold of dimension `n` the terms with `k > n` vanish.
* `TP.lefschetzPeriod f m` is the paper's `l(f^m) = ∑_{r ∣ m} μ(r) L(f^{m/r})`.
* `TP.P m t d` is the paper's `P_m(t, d)`: `l(f^m)` as a polynomial in the trace `t` and the
  determinant `d` of `f_{*1}`, for `M` with the homology (1).  It is defined over every commutative
  ring, so that it can be evaluated at integers and at the variables of a polynomial ring.
* The Lefschetz–Hopf trace formula, which the paper uses through Franks' Proposition 2.1, is not in
  Mathlib.  It is the hypothesis `TP.LefschetzHopf`, stated for one map; the results on periods
  assume it for the iterates of the map under study.
-/

@[expose] public noncomputable section

namespace TP

open Function Manifold

/-! ### Homology and Lefschetz numbers -/

section Homology

variable {M : Type} [TopologicalSpace M]

/-- `H_k(M; ℚ)`: singular homology with rational coefficients. -/
abbrev Homology (M : Type) [TopologicalSpace M] (k : ℕ) : ModuleCat.{0} ℚ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj
    (TopCat.of M)

/-- The endomorphism `f_{*k}` of `H_k(M; ℚ)` induced by a continuous map `f : M → M`. -/
def homologyMap (f : C(M, M)) (k : ℕ) : Homology M k →ₗ[ℚ] Homology M k :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map
    (TopCat.ofHom f)).hom

/-- The `m`-th iterate of a continuous self-map, as a continuous map. -/
def iter (f : C(M, M)) (m : ℕ) : C(M, M) := ⟨f^[m], f.continuous.iterate m⟩

/-- The Lefschetz number `L(f) = ∑_k (-1)^k trace (f_{*k})`. -/
def lefschetzNumber (f : C(M, M)) : ℚ :=
  ∑ᶠ k : ℕ, (-1) ^ k * LinearMap.trace ℚ (Homology M k) (homologyMap f k)

/-- The Lefschetz number of period `m`: `l(f^m) = ∑_{r ∣ m} μ(r) L(f^{m/r})`. -/
def lefschetzPeriod (f : C(M, M)) (m : ℕ) : ℚ :=
  ∑ r ∈ m.divisors, (ArithmeticFunction.moebius r : ℚ) * lefschetzNumber (iter f (m / r))

/-- The rational homology (1) of the paper: `H_0 ≈ ℚ`, `H_1 ≈ ℚ ⊕ ℚ`, `H_k ≈ 0` for `k ≥ 2`. -/
structure HasHomologyOne (M : Type) [TopologicalSpace M] : Prop where
  /-- `H_0(M; ℚ) ≈ ℚ`. -/
  zero : Module.finrank ℚ (Homology M 0) = 1
  /-- `H_1(M; ℚ) ≈ ℚ ⊕ ℚ`. -/
  one : Module.finrank ℚ (Homology M 1) = 2
  /-- `H_k(M; ℚ) ≈ 0` for `k ≥ 2`. -/
  two_le : ∀ k, 2 ≤ k → Subsingleton (Homology M k)

/-- All the eigenvalues of a rational endomorphism are real. -/
def RealEigenvalues {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (φ : V →ₗ[ℚ] V) : Prop :=
  (φ.charpoly.map (algebraMap ℚ ℝ)).Splits

/-- The set `Per(f)` of the periods of the periodic points of `f`: `m ∈ Per(f)` if some `x` is a
fixed point of `f^m` and of no `f^k` with `1 ≤ k < m`. -/
def periods {X : Type} (f : X → X) : Set ℕ :=
  {m | 0 < m ∧ ∃ x, f^[m] x = x ∧ ∀ k, 0 < k → k < m → f^[k] x ≠ x}

end Homology

/-! ### Transversal maps -/

section Transversal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative `df(x)`, read as an endomorphism of the model space `E`.  It is used only at
fixed points `x` of `f`, where source and target are both the tangent space at `x`. -/
def derivAt (f : M → M) (x : M) : E →ₗ[ℝ] E :=
  ContinuousLinearMap.toLinearMap (show E →L[ℝ] E from mfderiv I I f x)

/-- `det (1 - df(x))`. -/
def detOneSub (f : M → M) (x : M) : ℝ := LinearMap.det (1 - derivAt I f x)

/-- A *transversal map* (p. 4780): `f` is `C¹`, `f(M) ⊆ Int M`, and for all `m ≥ 1`, `1` is not an
eigenvalue of `df^m(x)` at any fixed point `x` of `f^m`. -/
structure IsTransversal (f : M → M) : Prop where
  /-- `f` is of class `C¹`. -/
  contMDiff : ContMDiff I I 1 f
  /-- `f(M) ⊆ Int M`. -/
  range_subset : Set.range f ⊆ I.interior M
  /-- `det (1 - df^m(x)) ≠ 0` at the fixed points of `f^m`. -/
  det_ne_zero : ∀ m, 0 < m → ∀ x, f^[m] x = x → detOneSub I f^[m] x ≠ 0

/-- The **Lefschetz–Hopf trace formula** for one map `g`: `L(g) = ∑_{g x = x} sign det (1 - dg(x))`.
It holds for every `C¹` map `g` of a compact manifold into its interior with
`det (1 - dg(x)) ≠ 0` at all fixed points.  Mathlib has no fixed point theory; this is the only
result that the formalization assumes.  (That the charts of `M` are `C¹` compatible is needed for
the truth of the formula, not for the deductions from it; see NOTEBOOK N-30.) -/
def LefschetzHopf (g : C(M, M)) : Prop :=
  lefschetzNumber g = ∑ᶠ x ∈ fixedPoints g, ((SignType.sign (detOneSub I g x) : ℤ) : ℚ)

end Transversal

/-! ### The polynomials `Q_m`, `τ_r` and `P_m` -/

section Polynomials

variable {R : Type*} [CommRing R]

/-- The polynomial `Q_m(x) = ∑_{r ∣ m} μ(r) x^{m/r}` (p. 4786). -/
def Q (m : ℕ) (x : R) : R :=
  ∑ r ∈ m.divisors, ((ArithmeticFunction.moebius r : ℤ) : R) * x ^ (m / r)

/-- `τ_r = λ₁^r + λ₂^r` as a polynomial in `t = λ₁ + λ₂` and `d = λ₁ λ₂`, by the recurrence (9):
`τ_0 = 2`, `τ_1 = t`, `τ_{r+2} = t τ_{r+1} - d τ_r`. -/
def tau : ℕ → R → R → R
  | 0, _, _ => 2
  | 1, t, _ => t
  | r + 2, t, d => t * tau (r + 1) t d - d * tau r t d

/-- `P_m(t, d)`: the Lefschetz number of period `m` as a polynomial in the trace and the
determinant, `P_m = ∑_{r ∣ m} μ(m/r) (1 - τ_r)`. -/
def P (m : ℕ) (t d : R) : R :=
  ∑ r ∈ m.divisors, ((ArithmeticFunction.moebius (m / r) : ℤ) : R) * (1 - tau r t d)

end Polynomials

/-- `Z_m`: the integer zeros `(t, d)` of `P_m`. -/
def Z (m : ℕ) : Set (ℤ × ℤ) := {x | P m x.1 x.2 = 0}

/-- `T = {(t, d) ∈ ℤ² : t = 0}`. -/
def T : Set (ℤ × ℤ) := {x | x.1 = 0}

/-- `V = {(3k, 3k²) : k ∈ ℤ}`. -/
def V : Set (ℤ × ℤ) := {x | ∃ k : ℤ, x = (3 * k, 3 * k ^ 2)}

/-- The set conjectured on p. 4784 of the paper to be `Z_m` for `m > 6`.  The conjecture is false:
see `TP.conjecture_printed_false`. -/
def conjecturedZ (m : ℕ) : Set (ℤ × ℤ) :=
  {x | (Odd m ∧ x ∈ T) ∨ (9 ∣ m ∧ x ∈ V) ∨ (Even m ∧ (x = (0, -1) ∨ x = (0, 0))) ∨
    x ∈ ({(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} : Set (ℤ × ℤ))}

/-! ### Forced periods -/

/-- `ForcesPeriod t d A`: every transversal map `f : M → M` of a compact `C¹` manifold `M` with the
rational homology (1), for whose iterates the Lefschetz–Hopf formula holds and such that `f_{*1}`
has trace `t` and determinant `d`, has a periodic point with period in `A`. -/
def ForcesPeriod (t d : ℤ) (A : Set ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
    [T2Space M] (f : C(M, M)),
    HasHomologyOne M → IsTransversal I f → (∀ m, 0 < m → LefschetzHopf I (iter f m)) →
    LinearMap.trace ℚ (Homology M 1) (homologyMap f 1) = t →
    LinearMap.det (homologyMap f 1) = d →
    (A ∩ periods f).Nonempty

/-! ### Eigenvalues at periodic orbits -/

/-- `u₊`: the number of real eigenvalues `> 1` of `A`, counted with multiplicity. -/
def uPlus {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) : ℕ :=
  open scoped Classical in (A.charpoly.roots.filter fun a => 1 < a).card

/-- `u₋`: the number of real eigenvalues `< -1` of `A`, counted with multiplicity. -/
def uMinus {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) : ℕ :=
  open scoped Classical in (A.charpoly.roots.filter fun a => a < -1).card

/-- The periodic orbits of `f`, as subsets of `X`; the period of an orbit is its cardinality. -/
def orbits {X : Type} (f : X → X) : Set (Set X) :=
  {γ | ∃ x ∈ periodicPts f, γ = {y | ∃ k : ℕ, y = f^[k] x}}

/-! ### Thue forms and the zeta function -/

/-- The homogenization `∑ a_i x^i y^{n-i}` of `h = ∑ a_i X^i`, `n = deg h`, at integers. -/
def homEval (h : Polynomial ℤ) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (h.natDegree + 1), h.coeff i * x ^ i * y ^ (h.natDegree - i)

/-- The formal power series `exp (∑_{m ≥ 1} (L m / m) X^m)`. -/
def zetaSeries (L : ℕ → ℚ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst (PowerSeries.mk fun m => L m / m)

/-- Integer powers of a formal power series (meaningful for `a` with constant term `≠ 0`). -/
def powInt (a : PowerSeries ℚ) (z : ℤ) : PowerSeries ℚ :=
  if 0 ≤ z then a ^ z.toNat else a⁻¹ ^ (-z).toNat

/-- The Lefschetz zeta function `Z_f(t) = exp (∑_{m ≥ 1} L(f^m) t^m / m)`. -/
def lefschetzZeta {M : Type} [TopologicalSpace M] (f : C(M, M)) : PowerSeries ℚ :=
  zetaSeries fun m => lefschetzNumber (iter f m)

end TP
