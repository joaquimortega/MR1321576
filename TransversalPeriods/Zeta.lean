/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.HomologyOne
import TransversalPeriods.TheoremA

/-!
# The Lefschetz zeta function (Section 2)

Franks' Proposition 2.1, the product formula (2) and the rational expression of `Z_f`.
See `blueprint/M10_Zeta.md`.

## Implementation notes

* `zetaSeries L` is characterized by `X E' = (∑_{m ≥ 1} L m X^m) E` and `E(0) = 1`; the same
  recursion (`coeff_eq_of_deriv`) shows that its coefficients of index `≤ d` depend only on
  `L 1, …, L d`, which gives the convergence of the infinite products.
* `zetaSeries_trace_mul` uses no eigenvalues: Jacobi's formula is obtained from
  `det (1 - (t + h) A) = det (1 - t A) det (1 - h N A)`, `N = ∑_k A^k t^k`.
* `sign det (1 + A) = (-1)^{u₋(A)}` needs no parity argument: the factor without real roots is
  reflected, `(-1)^{deg q} q(-X)` being again monic without roots.
-/

namespace TP

open Function Manifold PowerSeries
open scoped PowerSeries.WithPiTopology

/-- The series `∑_{m ≥ 1} L m X^m`; the value `L 0` is discarded. -/
private def genSeries (L : ℕ → ℚ) : ℚ⟦X⟧ := mk fun m => if m = 0 then 0 else L m

private theorem coeff_genSeries (L : ℕ → ℚ) (m : ℕ) :
    coeff m (genSeries L) = if m = 0 then 0 else L m := coeff_mk _ _

/-- The exponent of `zetaSeries L`. -/
private theorem hasSubst_exponent (L : ℕ → ℚ) : HasSubst (mk fun m => L m / m : ℚ⟦X⟧) :=
  HasSubst.of_constantCoeff_zero' (by simp [← coeff_zero_eq_constantCoeff_apply])

/-- The constant term of `zetaSeries L` is `1`. -/
theorem constantCoeff_zetaSeries (L : ℕ → ℚ) : constantCoeff (zetaSeries L) = 1 := by
  have h0 : constantCoeff (mk fun m => L m / m : ℚ⟦X⟧) = 0 := by
    simp [← coeff_zero_eq_constantCoeff_apply]
  refine (constantCoeff_subst (hasSubst_exponent L) _).trans ?_
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    change _ • (MvPowerSeries.constantCoeff ((mk fun m => L m / m : ℚ⟦X⟧) ^ d)) = 0
    rw [← constantCoeff, map_pow, h0, zero_pow hd, smul_zero]

/-- The differential equation `X E' = (∑ L m X^m) E` of `E = zetaSeries L`. -/
private theorem X_mul_derivative_zetaSeries (L : ℕ → ℚ) :
    X * d⁄dX (zetaSeries L) = genSeries L * zetaSeries L := by
  have h : X * d⁄dX (mk fun m => L m / m : ℚ⟦X⟧) = genSeries L := by
    ext n
    cases n with
    | zero => simp [coeff_genSeries]
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, coeff_genSeries,
        ite_eq_right n.succ_ne_zero]
      push_cast
      field_simp
  rw [zetaSeries, derivative_subst (hg := hasSubst_exponent L), derivative_exp, ← h]
  ring

/-- Solutions of `X E' = A E` with constant term `1` and `A(0) = 0`: the coefficients of index
`≤ d` of `E` depend only on those of `A`. -/
private theorem coeff_eq_of_deriv {A B E F : ℚ⟦X⟧} (hA : constantCoeff A = 0)
    (hE : constantCoeff E = 1) (hF : constantCoeff F = 1) (hAE : X * d⁄dX E = A * E)
    (hBF : X * d⁄dX F = B * F) {d : ℕ} (hAB : ∀ k ≤ d, coeff k A = coeff k B) :
    ∀ n ≤ d, coeff n E = coeff n F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hE, hF]
    | succ n =>
      have key : ∀ G : ℚ⟦X⟧, coeff (n + 1) (X * d⁄dX G) = coeff (n + 1) G * (n + 1) :=
        fun G => by rw [coeff_succ_X_mul, coeff_derivative]
      have h : coeff (n + 1) (A * E) = coeff (n + 1) (B * F) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ij hij => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        rcases Nat.eq_zero_or_pos ij.1 with h0 | h0
        · have hB : coeff 0 B = 0 := by
            rw [← hAB 0 (Nat.zero_le _), coeff_zero_eq_constantCoeff_apply, hA]
          rw [h0, hB, coeff_zero_eq_constantCoeff_apply, hA, zero_mul, zero_mul]
        · rw [hAB _ (by omega), ih ij.2 (by omega) (by omega)]
      rw [← hAE, ← hBF, key, key] at h
      exact mul_right_cancel₀ (by positivity) h

private theorem constantCoeff_genSeries (L : ℕ → ℚ) : constantCoeff (genSeries L) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_genSeries, ite_eq_left rfl]

/-- `zetaSeries L` is the only series with constant term `1` and `X E' = (∑ L m X^m) E`. -/
private theorem eq_zetaSeries_of_deriv {E : ℚ⟦X⟧} {L : ℕ → ℚ} (hc : constantCoeff E = 1)
    (h : X * d⁄dX E = genSeries L * E) : E = zetaSeries L := by
  ext n
  exact coeff_eq_of_deriv (constantCoeff_genSeries L) hc (constantCoeff_zetaSeries L) h
    (X_mul_derivative_zetaSeries L) (fun _ _ => rfl) n le_rfl

/-- The coefficients of index `≤ d` of `zetaSeries L` depend only on `L 1, …, L d`. -/
private theorem coeff_zetaSeries_congr {L L' : ℕ → ℚ} {d : ℕ}
    (h : ∀ r, 1 ≤ r → r ≤ d → L r = L' r) : coeff d (zetaSeries L) = coeff d (zetaSeries L') := by
  refine coeff_eq_of_deriv (constantCoeff_genSeries L) (constantCoeff_zetaSeries L)
    (constantCoeff_zetaSeries L') (X_mul_derivative_zetaSeries L)
    (X_mul_derivative_zetaSeries L') (fun k hk => ?_) d le_rfl
  rw [coeff_genSeries, coeff_genSeries]
  split_ifs with h0
  · rfl
  · exact h k (Nat.pos_of_ne_zero h0) hk

/-- `zetaSeries L` does not depend on `L 0`. -/
private theorem zetaSeries_congr {L L' : ℕ → ℚ} (h : ∀ r, 0 < r → L r = L' r) :
    zetaSeries L = zetaSeries L' := by
  ext d
  exact coeff_zetaSeries_congr fun r hr _ => h r hr

/-- `zetaSeries` turns sums into products. -/
theorem zetaSeries_add (L L' : ℕ → ℚ) :
    zetaSeries (fun m => L m + L' m) = zetaSeries L * zetaSeries L' := by
  refine (eq_zetaSeries_of_deriv (by simp [constantCoeff_zetaSeries]) ?_).symm
  have h : genSeries (fun m => L m + L' m) = genSeries L + genSeries L' := by
    ext n
    simp only [map_add, coeff_genSeries]
    split <;> simp
  rw [Derivation.leibniz, h, smul_eq_mul, smul_eq_mul]
  linear_combination zetaSeries L * X_mul_derivative_zetaSeries L' +
    zetaSeries L' * X_mul_derivative_zetaSeries L

/-- `(∑_j p ε^j X^{pj}) (1 - ε X^p) = p ε X^p`. -/
private theorem genSeries_basic_mul (ε : ℚ) {p : ℕ} (hp : 0 < p) :
    genSeries (fun m => if p ∣ m then p * ε ^ (m / p) else 0) * (1 - C ε * X ^ p) =
      C (p * ε) * X ^ p := by
  ext n
  rw [mul_sub, mul_one, map_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_C_mul,
    coeff_X_pow, coeff_genSeries]
  rcases lt_trichotomy n p with h | rfl | h
  · rw [ite_eq_right (not_le.mpr h), ite_eq_right h.ne, mul_zero, sub_zero, mul_zero]
    split_ifs with h0 hd
    · rfl
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) (not_le.mpr h)
    · rfl
  · simp [hp.ne', Nat.div_self hp, coeff_genSeries]
  · rw [ite_eq_right (by omega : n ≠ 0), ite_eq_left h.le, ite_eq_right h.ne',
      coeff_genSeries, ite_eq_right (by omega : n - p ≠ 0), mul_zero]
    by_cases hd : p ∣ n
    · have hd' : p ∣ n - p := Nat.dvd_sub hd dvd_rfl
      have hq : n / p = (n - p) / p + 1 := Nat.div_eq_sub_div hp h.le
      rw [ite_eq_left hd, ite_eq_left hd', hq, pow_succ]
      ring
    · have hd' : ¬ p ∣ n - p := fun h' => hd ((Nat.dvd_sub_iff_left h.le dvd_rfl).mp h')
      rw [ite_eq_right hd, ite_eq_right hd', mul_zero, sub_zero]

private theorem constantCoeff_one_sub (ε : ℚ) {p : ℕ} (hp : 0 < p) :
    constantCoeff (1 - C ε * (X : ℚ⟦X⟧) ^ p) = 1 := by
  simp [hp.ne']

/-- The basic factor: `exp (∑_j ε^j t^{pj} / j) = (1 - ε t^p)⁻¹`. -/
theorem zetaSeries_basic (ε : ℚ) {p : ℕ} (hp : 0 < p) :
    zetaSeries (fun m => if p ∣ m then p * ε ^ (m / p) else 0) =
      (1 - C ε * (X : ℚ⟦X⟧) ^ p)⁻¹ := by
  set F : ℚ⟦X⟧ := 1 - C ε * X ^ p with hF
  have hF0 : constantCoeff F = 1 := constantCoeff_one_sub ε hp
  have hinv : F⁻¹ * F = 1 := PowerSeries.inv_mul_cancel _ (by rw [hF0]; exact one_ne_zero)
  refine (eq_zetaSeries_of_deriv (by simp [hF0]) ?_).symm
  have hd : X * d⁄dX F = -(C (p * ε) * X ^ p) := by
    have hX : (X : ℚ⟦X⟧) * X ^ (p - 1) = X ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp]
    rw [hF, map_sub, Derivation.map_one_eq_zero, zero_sub, Derivation.leibniz, derivative_C,
      smul_zero, add_zero, derivative_pow, derivative_X, smul_eq_mul, map_mul, map_natCast, ← hX]
    ring
  have h := congrArg d⁄dX hinv
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  have hA := genSeries_basic_mul ε hp
  rw [← hF] at hA
  linear_combination (X * F⁻¹) * h - (X * d⁄dX F⁻¹) * hinv - (F⁻¹ * F⁻¹) * hd
    - (F⁻¹ * F⁻¹) * hA + (genSeries (fun m => if p ∣ m then p * ε ^ (m / p) else 0) * F⁻¹) * hinv

/-- The inversion formula (p. 4780): `L(f^m) = ∑_{r ∣ m} l(f^r)`. -/
theorem lefschetzNumber_eq_sum {M : Type} [TopologicalSpace M] (f : C(M, M)) {m : ℕ}
    (hm : 0 < m) : lefschetzNumber (iter f m) = ∑ r ∈ m.divisors, lefschetzPeriod f r := by
  exact ((ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (f := lefschetzPeriod f)
    (g := fun n => lefschetzNumber (iter f n))).mpr (fun n _ => by
      rw [lefschetzPeriod, Nat.sum_divisorsAntidiagonal
        (fun a b => ArithmeticFunction.moebius a • lefschetzNumber (iter f b))]
      simp only [zsmul_eq_mul]) m hm).symm

private theorem zetaSeries_zero : zetaSeries (fun _ => 0) = 1 := by
  refine (eq_zetaSeries_of_deriv (map_one _) ?_).symm
  have h : genSeries (fun _ => 0) = 0 := by
    ext n
    simp [coeff_genSeries]
  rw [h, Derivation.map_one_eq_zero, mul_zero, zero_mul]

private theorem zetaSeries_sum {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℚ) :
    zetaSeries (fun m => ∑ i ∈ s, u i m) = ∏ i ∈ s, zetaSeries (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zetaSeries_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    rw [zetaSeries_add, ih]

private theorem zetaSeries_neg_mul (L : ℕ → ℚ) :
    zetaSeries (fun m => -L m) * zetaSeries L = 1 := by
  rw [← zetaSeries_add]
  simpa using zetaSeries_zero

private theorem zetaSeries_nat_mul (n : ℕ) (L : ℕ → ℚ) :
    zetaSeries (fun m => n * L m) = zetaSeries L ^ n := by
  have h := zetaSeries_sum (Finset.range n) fun _ => L
  simpa using h

/-- Multiplying the exponent by an integer. -/
private theorem zetaSeries_int_mul (z : ℤ) (L : ℕ → ℚ) :
    zetaSeries (fun m => z * L m) = powInt (zetaSeries L) z := by
  unfold powInt
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]
    exact_mod_cast zetaSeries_nat_mul n L
  · have h1 : zetaSeries (fun m => -L m) = (zetaSeries L)⁻¹ :=
      (PowerSeries.eq_inv_iff_mul_eq_one (by simp [constantCoeff_zetaSeries])).mpr
        (zetaSeries_neg_mul L)
    have h2 : zetaSeries (fun m => ((-n : ℤ) : ℚ) * L m) = (zetaSeries L)⁻¹ ^ n := by
      rw [← h1, ← zetaSeries_nat_mul]
      congr 1
      funext m
      push_cast
      ring
    rw [h2]
    split_ifs with h
    · obtain rfl : n = 0 := by omega
      simp
    · rw [neg_neg, Int.toNat_natCast]

private theorem powInt_inv {a : ℚ⟦X⟧} (ha : constantCoeff a ≠ 0) (z : ℤ) :
    powInt a⁻¹ z = powInt a (-z) := by
  have h : a⁻¹⁻¹ = a :=
    ((PowerSeries.eq_inv_iff_mul_eq_one (by simpa using ha)).mpr
      (PowerSeries.mul_inv_cancel _ ha)).symm
  unfold powInt
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [ite_eq_right (not_le.mpr hz), ite_eq_left (by omega : (0 : ℤ) ≤ -z), h]
  · simp
  · rw [ite_eq_left hz.le, ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -z), neg_neg]

/-- A locally finite family of exponents gives a convergent product. -/
private theorem hasProd_zetaSeries_family {ι : Type*} (u : ι → ℕ → ℚ)
    (h : ∀ m, {i | ∃ r, 1 ≤ r ∧ r ≤ m ∧ u i r ≠ 0}.Finite) :
    HasProd (fun i => zetaSeries (u i)) (zetaSeries fun r => ∑ᶠ i, u i r) := by
  refine (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr fun d => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (h d).toFinset] with s hs
  rw [← zetaSeries_sum]
  refine coeff_zetaSeries_congr fun r hr hrd => finsum_eq_sum_of_support_subset _ fun i hi => ?_
  exact hs ((h d).mem_toFinset.mpr ⟨r, hr, hrd, hi⟩)

/-- `∑_{M ∣ r} l_M`, written as a `finsum` over `M = m + 1`. -/
private theorem finsum_dvd_succ (l : ℕ → ℚ) {r : ℕ} (hr : 0 < r) :
    ∑ᶠ m, (if m + 1 ∣ r then l (m + 1) else 0) = ∑ d ∈ r.divisors, l d := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range r), ← Nat.filter_dvd_eq_divisors hr.ne',
    Finset.sum_filter, Finset.sum_range_succ', ite_eq_right (by simpa using hr.ne'), add_zero]
  intro m hm
  have h : m + 1 ∣ r := by
    by_contra h
    exact hm (ite_eq_right h)
  exact Finset.mem_range.mpr (Nat.le_of_dvd hr h)

/-- The factor of index `M` of the product (2). -/
private theorem zetaSeries_factor {M : ℕ} (hM : 0 < M) {c z : ℤ} (hc : c = M * z) :
    zetaSeries (fun r => if M ∣ r then (c : ℚ) else 0) = powInt (1 - (X : ℚ⟦X⟧) ^ M) (-z) := by
  have hb := zetaSeries_basic 1 hM
  rw [map_one, one_mul] at hb
  have h0 : constantCoeff (1 - (X : ℚ⟦X⟧) ^ M) ≠ 0 := by simp [hM.ne']
  rw [← powInt_inv h0, ← hb, ← zetaSeries_int_mul]
  congr 1
  funext r
  split_ifs
  · rw [hc, one_pow]
    push_cast
    ring
  · rw [mul_zero]

/-- The formal relation (2): `Z(t) = ∏_{m ≥ 1} (1 - t^m)^{-l_m / m}`, for integers `l_m` divisible
by `m` and `L_m = ∑_{r ∣ m} l_r`. -/
theorem hasProd_zetaSeries {l : ℕ → ℤ} (hl : ∀ m : ℕ, 0 < m → (m : ℤ) ∣ l m) {L : ℕ → ℚ}
    (hL : ∀ m : ℕ, 0 < m → L m = ∑ r ∈ m.divisors, (l r : ℚ)) :
    HasProd (fun m : ℕ => powInt (1 - (X : ℚ⟦X⟧) ^ (m + 1)) (-(l (m + 1) / (m + 1 : ℕ))))
      (zetaSeries L) := by
  set u : ℕ → ℕ → ℚ := fun m r => if m + 1 ∣ r then (l (m + 1) : ℚ) else 0
  have hfac : (fun m : ℕ => powInt (1 - (X : ℚ⟦X⟧) ^ (m + 1)) (-(l (m + 1) / (m + 1 : ℕ)))) =
      fun m => zetaSeries (u m) := by
    funext m
    exact (zetaSeries_factor m.succ_pos (Int.mul_ediv_cancel' (hl _ m.succ_pos)).symm).symm
  have hsum : zetaSeries L = zetaSeries fun r => ∑ᶠ m, u m r :=
    zetaSeries_congr fun r hr => by
      rw [hL r hr, ← finsum_dvd_succ (fun d => (l d : ℚ)) hr]
  rw [hfac, hsum]
  refine hasProd_zetaSeries_family u fun d => (Set.finite_Iio d).subset ?_
  rintro m ⟨r, hr, hrd, h⟩
  have hdvd : m + 1 ∣ r := by
    by_contra h'
    exact h (ite_eq_right h')
  have := Nat.le_of_dvd hr hdvd
  exact Set.mem_Iio.mpr (by omega)

/-- Jacobi's formula for `det (1 - t A)`, in the ring of power series. -/
private theorem derivative_charpolyRev {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    d⁄dX (A.charpolyRev : ℚ⟦X⟧) =
      -((Matrix.of (fun i j => mk fun k => (A ^ k) i j) * A.map C).trace *
        (A.charpolyRev : ℚ⟦X⟧)) := by
  set N : Matrix (Fin n) (Fin n) ℚ⟦X⟧ := Matrix.of fun i j => mk fun k => (A ^ k) i j with hN
  set A' : Matrix (Fin n) (Fin n) ℚ⟦X⟧ := A.map C with hA'
  have hBN : (1 - (X : ℚ⟦X⟧) • A') * N = 1 := by
    have hrec : N = 1 + (X : ℚ⟦X⟧) • (A' * N) := by
      ext i j (_ | k)
      · simp [hN, Matrix.one_apply]
      · simp [hN, hA', Matrix.one_apply, apply_ite (coeff (R := ℚ) (k + 1)), pow_succ',
          Matrix.mul_apply, coeff_succ_X_mul]
    rw [sub_mul, one_mul, Matrix.smul_mul]
    exact sub_eq_of_eq_add hrec
  have hR : (A.charpolyRev : ℚ⟦X⟧) = (1 - (X : ℚ⟦X⟧) • A').det := by
    rw [Matrix.charpolyRev, ← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det]
    congr 1
    ext1 i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Polynomial.X_mul_C, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, hA',
      Matrix.one_apply, apply_ite (Polynomial.toPowerSeries (R := ℚ)), Polynomial.coe_one,
      Polynomial.coe_zero]
    rw [mul_comm]
  have htaylor : Polynomial.taylor (X : ℚ⟦X⟧) (A.charpolyRev.map C) =
      Polynomial.C (1 - (X : ℚ⟦X⟧) • A').det *
        (1 + (Polynomial.X : Polynomial ℚ⟦X⟧) • (-(N * A')).map Polynomial.C).det := by
    have hBNA : (1 - (X : ℚ⟦X⟧) • A') * (-(N * A')) = -A' := by
      rw [mul_neg, ← Matrix.mul_assoc, hBN, one_mul]
    rw [RingHom.map_det, ← Matrix.det_mul, ← Polynomial.taylorAlgHom_apply,
      ← Polynomial.coe_mapRingHom, Matrix.charpolyRev]
    erw [RingHom.map_det, AlgHom.map_det]
    congr 1
    rw [mul_add, mul_one, Matrix.mul_smul, RingHom.mapMatrix_apply Polynomial.C, ← Matrix.map_mul,
      hBNA]
    ext1 i j
    simp [hA', Matrix.one_apply, apply_ite (Polynomial.map (C (R := ℚ))),
      apply_ite (Polynomial.taylor (X : ℚ⟦X⟧))]
    ring
  have h := congrArg (fun q => (Polynomial.derivative q).eval 0) htaylor
  simp only [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Matrix.derivative_det_one_add_X_smul, Matrix.trace_neg] at h
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at h
  simp only [Nat.cast_zero, zero_add, mul_one] at h
  rw [Polynomial.taylor_coeff_one, Polynomial.derivative_map,
    Polynomial.eval_map, ← hR] at h
  have heval : ∀ q : Polynomial ℚ, q.eval₂ C (X : ℚ⟦X⟧) = q := fun q => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.eval₂_add, ha, hb, Polynomial.coe_add]
    | monomial k a => simp [← Polynomial.C_mul_X_pow_eq_monomial]
  rw [heval] at h
  rw [derivative_coe, h]
  ring

private theorem zetaSeries_trace_mul_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    zetaSeries (fun m => (A ^ m).trace) * (A.charpolyRev : ℚ⟦X⟧) = 1 := by
  set R : ℚ⟦X⟧ := (A.charpolyRev : ℚ⟦X⟧) with hR
  set T := (Matrix.of (fun i j => mk fun k => (A ^ k) i j) * A.map C).trace with hT
  have hR0 : constantCoeff R = 1 := by
    rw [hR, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
      Matrix.eval_charpolyRev]
  have hinv : R⁻¹ * R = 1 := PowerSeries.inv_mul_cancel _ (by rw [hR0]; exact one_ne_zero)
  have hXT : X * T = genSeries fun m => (A ^ m).trace := by
    ext k
    cases k with
    | zero => simp [coeff_genSeries]
    | succ k =>
      rw [coeff_succ_X_mul, coeff_genSeries, ite_eq_right k.succ_ne_zero, pow_succ, hT]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, Matrix.of_apply,
        Matrix.map_apply, coeff_mul_C, coeff_mk]
  have hE : R⁻¹ = zetaSeries fun m => (A ^ m).trace := by
    refine eq_zetaSeries_of_deriv (by simp [hR0]) ?_
    have hd : d⁄dX R = -(T * R) := derivative_charpolyRev A
    have h := congrArg d⁄dX hinv
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul, hd] at h
    rw [← hXT]
    linear_combination (X * R⁻¹) * h - (X * d⁄dX R⁻¹ - X * T * R⁻¹) * hinv
  rw [← hE, hinv]

/-- The rational expression for one endomorphism:
`exp (∑ trace (φ^m) t^m / m) · det (1 - tφ) = 1`. -/
theorem zetaSeries_trace_mul {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (φ : V →ₗ[ℚ] V) :
    zetaSeries (fun m => LinearMap.trace ℚ V (φ ^ m)) * (φ.charpoly.reverse : ℚ⟦X⟧) = 1 := by
  set bas := Module.finBasis ℚ V
  set A := LinearMap.toMatrix bas bas φ with hA
  have htr : (fun m => LinearMap.trace ℚ V (φ ^ m)) = fun m => (A ^ m).trace := by
    funext m
    rw [LinearMap.trace_eq_matrix_trace ℚ bas, hA, LinearMap.toMatrix_pow]
  have hrev : φ.charpoly.reverse = A.charpolyRev := by
    rw [← LinearMap.charpoly_toMatrix φ bas, Matrix.reverse_charpoly]
  rw [htr, hrev]
  exact zetaSeries_trace_mul_matrix A

/-- The rational expression of the zeta function (p. 4785), for a space whose homology is finite
dimensional and vanishes in degrees `≥ N`; `det (1 - t f_{*k})` is the reverse of the
characteristic polynomial. -/
theorem lefschetzZeta_mul_prod {M : Type} [TopologicalSpace M] [∀ k, Module.Finite ℚ (Homology M k)]
    {N : ℕ} (hN : ∀ k, N ≤ k → Subsingleton (Homology M k)) (f : C(M, M)) :
    lefschetzZeta f *
        ∏ k ∈ (Finset.range N).filter Even, ((homologyMap f k).charpoly.reverse : ℚ⟦X⟧) =
      ∏ k ∈ (Finset.range N).filter Odd, ((homologyMap f k).charpoly.reverse : ℚ⟦X⟧) := by
  set t : ℕ → ℕ → ℚ := fun k m => LinearMap.trace ℚ (Homology M k) (homologyMap f k ^ m)
  have hL : ∀ m, lefschetzNumber (iter f m) = ∑ k ∈ Finset.range N, (-1) ^ k * t k m := by
    intro m
    have h : ∀ k, LinearMap.trace ℚ (Homology M k) (homologyMap (iter f m) k) = t k m :=
      fun k => by rw [homologyMap_iter]
    simp only [lefschetzNumber, h]
    refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hkN
    have := hN k (not_lt.mp hkN)
    apply hk
    have h0 : homologyMap f k ^ m = 0 := Subsingleton.elim _ _
    simp [t, h0]
  have hZ : lefschetzZeta f =
      ∏ k ∈ Finset.range N, zetaSeries (fun m => (-1) ^ k * t k m) := by
    rw [lefschetzZeta, ← zetaSeries_sum]
    simp only [hL]
  have heven : ∀ k ∈ (Finset.range N).filter Even,
      zetaSeries (fun m => (-1) ^ k * t k m) *
        ((homologyMap f k).charpoly.reverse : ℚ⟦X⟧) = 1 := by
    intro k hk
    simp only [(Finset.mem_filter.mp hk).2.neg_one_pow, one_mul]
    exact zetaSeries_trace_mul _
  have hodd : ∀ k ∈ (Finset.range N).filter Odd,
      zetaSeries (fun m => (-1) ^ k * t k m) =
        ((homologyMap f k).charpoly.reverse : ℚ⟦X⟧) := by
    intro k hk
    simp only [(Finset.mem_filter.mp hk).2.neg_one_pow, neg_one_mul]
    have h1 := zetaSeries_neg_mul (t k)
    have h2 : zetaSeries (t k) * ((homologyMap f k).charpoly.reverse : ℚ⟦X⟧) = 1 :=
      zetaSeries_trace_mul _
    linear_combination ((homologyMap f k).charpoly.reverse : ℚ⟦X⟧) * h1 -
      zetaSeries (fun m => -t k m) * h2
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.range N) Even
    (fun k => zetaSeries (fun m => (-1) ^ k * t k m))
  simp only [Nat.not_even_iff_odd] at hsplit
  rw [hZ, ← hsplit, mul_right_comm, ← Finset.prod_mul_distrib, Finset.prod_eq_one heven, one_mul,
    Finset.prod_congr rfl hodd]

section EigenvalueSigns

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- A monic real polynomial without roots is positive everywhere. -/
private theorem eval_pos_of_monic_of_roots_eq_zero {q : Polynomial ℝ} (hq : q.Monic)
    (hr : q.roots = 0) (x : ℝ) : 0 < q.eval x := by
  have hno : ∀ y, q.eval y ≠ 0 := fun y hy => by
    have h : y ∈ q.roots := (Polynomial.mem_roots hq.ne_zero).mpr hy
    rw [hr] at h
    exact Multiset.notMem_zero _ h
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
  · rw [hq.natDegree_eq_zero.mp h0]
    simp
  by_contra hx
  have htop := q.tendsto_atTop_of_leadingCoeff_nonneg
    (Polynomial.natDegree_pos_iff_degree_pos.mp h0) (by simp [hq.leadingCoeff])
  obtain ⟨y, hy, hxy⟩ := ((htop.eventually_ge_atTop 0).and (Filter.eventually_ge_atTop x)).exists
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc hxy q.continuous.continuousOn ⟨not_lt.mp hx, hy⟩
  exact hno z hz

open scoped Classical in
private theorem sign_prod_sub (c : ℝ) (s : Multiset ℝ) (hc : c ∉ s) :
    SignType.sign (s.map fun a => c - a).prod = (-1) ^ (s.filter fun a => c < a).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.mem_cons, not_or] at hc
    rw [Multiset.map_cons, Multiset.prod_cons, sign_mul, ih hc.2, Multiset.filter_cons]
    rcases lt_or_gt_of_ne hc.1 with h | h
    · rw [ite_eq_left h, sign_neg (sub_neg.mpr h), Multiset.card_add, Multiset.card_singleton,
        pow_add, pow_one]
    · rw [ite_eq_right h.asymm, sign_pos (sub_pos.mpr h), one_mul, zero_add]

/-- The characteristic polynomial as linear factors times a factor without real roots. -/
private theorem exists_charpoly_factor (A : E →ₗ[ℝ] E) :
    ∃ q : Polynomial ℝ, q.Monic ∧ q.roots = 0 ∧
      A.charpoly.roots.card + q.natDegree = Module.finrank ℝ E ∧
      ∀ x, LinearMap.det (algebraMap ℝ (Module.End ℝ E) x - A) =
        (A.charpoly.roots.map fun a => x - a).prod * q.eval x := by
  obtain ⟨q, hq, hdeg, hr⟩ := Polynomial.exists_prod_multiset_X_sub_C_mul A.charpoly
  refine ⟨q, ?_, hr, hdeg.trans A.charpoly_natDegree, fun x => ?_⟩
  · refine (Polynomial.monic_multisetProd_X_sub_C A.charpoly.roots).of_mul_monic_left ?_
    rw [hq]
    exact A.charpoly_monic
  · rw [← LinearMap.eval_charpoly]
    conv_lhs => rw [← hq]
    rw [Polynomial.eval_mul, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp

/-- `sign det (1 - A) = (-1)^{u₊(A)}`. -/
theorem sign_det_one_sub (A : E →ₗ[ℝ] E) (h : LinearMap.det (1 - A) ≠ 0) :
    (SignType.sign (LinearMap.det (1 - A)) : ℤ) = (-1) ^ uPlus A := by
  classical
  obtain ⟨q, hq, hr, -, hdet⟩ := exists_charpoly_factor A
  have h1 := hdet 1
  rw [map_one] at h1
  have hmem : (1 : ℝ) ∉ A.charpoly.roots := fun hm => by
    apply h
    rw [h1, Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨1, hm, sub_self 1⟩), zero_mul]
  rw [h1, sign_mul, sign_pos (eval_pos_of_monic_of_roots_eq_zero hq hr 1), mul_one,
    sign_prod_sub 1 _ hmem, uPlus]
  simp

/-- `sign det (1 + A) = (-1)^{u₋(A)}`. -/
private theorem sign_det_one_add (A : E →ₗ[ℝ] E) (h : LinearMap.det (1 + A) ≠ 0) :
    (SignType.sign (LinearMap.det (1 + A)) : ℤ) = (-1) ^ uMinus A := by
  classical
  obtain ⟨q, hq, hr, hdeg, hdet⟩ := exists_charpoly_factor A
  set s := A.charpoly.roots with hs
  have hq' : 0 < (-1) ^ q.natDegree * q.eval (-1) := by
    set q' : Polynomial ℝ := (-1) ^ q.natDegree * q.comp (-Polynomial.X) with hq'
    have hm : q'.Monic := hq.neg_one_pow_natDegree_mul_comp_neg_X
    have hroots : q'.roots = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun y hy => ?_
      have h0 := (Polynomial.mem_roots hm.ne_zero).mp hy
      simp only [hq', Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_X] at h0
      have h1 : -y ∈ q.roots := (Polynomial.mem_roots hq.ne_zero).mpr
        ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num)))
      rw [hr] at h1
      exact Multiset.notMem_zero _ h1
    have := eval_pos_of_monic_of_roots_eq_zero hm hroots 1
    simpa [hq'] using this
  have hprod : (s.map fun a => -1 - a).prod = (-1) ^ s.card * (s.map fun a => 1 + a).prod := by
    have : (s.map fun a => -1 - a) = (s.map fun a => 1 + a).map Neg.neg := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun a _ => by simp [sub_eq_add_neg, add_comm]
    rw [this, Multiset.prod_map_neg, Multiset.card_map]
  have h1 : LinearMap.det (1 + A) =
      (s.map fun a => 1 + a).prod * ((-1) ^ q.natDegree * q.eval (-1)) := by
    have hneg : 1 + A = (-1 : ℝ) • (algebraMap ℝ (Module.End ℝ E) (-1) - A) := by
      rw [map_neg, map_one, neg_one_smul]
      abel
    rw [hneg, LinearMap.det_smul, ← hdeg, hdet, hprod, pow_add]
    have h2 : ((-1 : ℝ) ^ s.card) * (-1) ^ s.card = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination ((-1) ^ q.natDegree * (s.map fun a => 1 + a).prod * q.eval (-1)) * h2
  have hmap : (s.map fun a => 1 + a) = (s.map Neg.neg).map fun a => 1 - a := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => by simp
  have hmem : (1 : ℝ) ∉ s.map Neg.neg := fun hm => by
    apply h
    have h0 : (0 : ℝ) ∈ s.map fun a => 1 + a := by
      rw [hmap]
      exact Multiset.mem_map.mpr ⟨1, hm, sub_self 1⟩
    rw [h1, Multiset.prod_eq_zero h0, zero_mul]
  have hcard : ((s.map Neg.neg).filter fun a => 1 < a).card = uMinus A := by
    rw [uMinus, Multiset.filter_map, Multiset.card_map, ← hs]
    congr 1
    exact Multiset.filter_congr fun a _ => lt_neg
  rw [h1, sign_mul, sign_pos hq', mul_one, hmap, sign_prod_sub 1 _ hmem, hcard]
  simp

/-- `sign det (1 - A²) = (-1)^{u₊(A) + u₋(A)}`. -/
theorem sign_det_one_sub_sq (A : E →ₗ[ℝ] E) (h : LinearMap.det (1 - A ^ 2) ≠ 0) :
    (SignType.sign (LinearMap.det (1 - A ^ 2)) : ℤ) = (-1) ^ (uPlus A + uMinus A) := by
  have hfac : 1 - A ^ 2 = (1 - A) * (1 + A) := by
    rw [sq, sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one]
    abel
  rw [hfac, map_mul] at h ⊢
  rw [sign_mul, SignType.coe_mul, sign_det_one_sub A (left_ne_zero_of_mul h),
    sign_det_one_add A (right_ne_zero_of_mul h), pow_add]

end EigenvalueSigns

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- `BC` and `CB` have the same characteristic polynomial. -/
private theorem charpoly_mul_comm' (B C : E →ₗ[ℝ] E) :
    (B * C).charpoly = (C * B).charpoly := by
  set bas := Module.finBasis ℝ E
  simp only [← LinearMap.charpoly_toMatrix _ bas, Module.End.mul_eq_comp,
    LinearMap.toMatrix_comp bas bas bas]
  exact Matrix.charpoly_mul_comm _ _

/-- `u₊` and `u₋` are well defined on periodic orbits: the characteristic polynomial of `d(f^p)` is
constant along an orbit of period `p`. -/
theorem charpoly_derivAt_apply {f : M → M} (hf : ContMDiff I I 1 f) {p : ℕ} {x : M}
    (hx : f^[p] x = x) :
    (derivAt I f^[p] (f x)).charpoly = (derivAt I f^[p] x).charpoly := by
  cases p with
  | zero =>
    have h : ∀ y : M, derivAt I f^[0] y = 1 := fun y =>
      (derivAt_iterate_mul hf (p := 0) (x := y) rfl 0).trans (pow_zero _)
    rw [h, h]
  | succ q =>
    have hq : f^[q] (f x) = x := hx
    have h1 : derivAt I f^[q + 1] x = derivAt I f^[q] (f x) * derivAt I f x := by
      rw [iterate_succ, derivAt_comp (hf.iterate _) hf]
    have h2 : derivAt I f^[q + 1] (f x) = derivAt I f x * derivAt I f^[q] (f x) := by
      rw [iterate_succ', derivAt_comp hf (hf.iterate _), hq]
    rw [h1, h2, charpoly_mul_comm']

/-- A point of a periodic orbit is periodic, generates the orbit, and its minimal period is the
cardinality of the orbit. -/
private theorem orbit_spec {X : Type} {f : X → X} {γ : Set X} (hγ : γ ∈ orbits f) {x : X}
    (hx : x ∈ γ) :
    x ∈ periodicPts f ∧ γ = {y | ∃ k : ℕ, y = f^[k] x} ∧ γ.ncard = minimalPeriod f x := by
  obtain ⟨z, hz, rfl⟩ := hγ
  obtain ⟨i, rfl⟩ := hx
  set p := minimalPeriod f z
  have hp0 : 0 < p := minimalPeriod_pos_of_mem_periodicPts hz
  have hper : IsPeriodicPt f p z := isPeriodicPt_minimalPeriod f z
  have hxp : minimalPeriod f (f^[i] z) = p := minimalPeriod_apply_iterate hz i
  have hxmem : f^[i] z ∈ periodicPts f := mk_mem_periodicPts hp0 (hper.apply_iterate i)
  have hset : {y | ∃ k : ℕ, y = f^[k] z} = {y | ∃ k : ℕ, y = f^[k] (f^[i] z)} := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k + (p * i - i), ?_⟩
      have h : k + (p * i - i) + i = k + p * i := by
        have := Nat.le_mul_of_pos_left i hp0
        omega
      rw [← iterate_add_apply, h, iterate_add_apply, (hper.mul_const i).eq]
    · rintro ⟨k, rfl⟩
      exact ⟨k + i, (iterate_add_apply f k i z).symm⟩
  refine ⟨hxmem, hset, ?_⟩
  have himage : {y | ∃ k : ℕ, y = f^[k] z} = (fun k => f^[k] z) '' Set.Iio p := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k % p, Nat.mod_lt _ hp0, hper.iterate_mod_apply k⟩
    · rintro ⟨k, -, rfl⟩
      exact ⟨k, rfl⟩
  rw [himage, iterate_injOn_Iio_minimalPeriod.ncard_image, ← Finset.coe_range,
    Set.ncard_coe_finset, Finset.card_range, hxp]

/-- The points of an orbit of period `p` are the fixed points of `f^m` for the multiples `m`
of `p`. -/
private theorem orbit_isPeriodicPt_iff {X : Type} {f : X → X} {γ : Set X} (hγ : γ ∈ orbits f)
    {x : X} (hx : x ∈ γ) (m : ℕ) : IsPeriodicPt f m x ↔ γ.ncard ∣ m := by
  rw [(orbit_spec hγ hx).2.2]
  exact isPeriodicPt_iff_minimalPeriod_dvd

private theorem orbit_ncard_pos {X : Type} {f : X → X} {γ : Set X} (hγ : γ ∈ orbits f)
    {x : X} (hx : x ∈ γ) : 0 < γ.ncard := by
  rw [(orbit_spec hγ hx).2.2]
  exact minimalPeriod_pos_of_mem_periodicPts (orbit_spec hγ hx).1

private theorem charpoly_derivAt_iterate {f : M → M} (hf : ContMDiff I I 1 f) {p : ℕ}
    {x : M} (hx : f^[p] x = x) (k : ℕ) :
    (derivAt I f^[p] (f^[k] x)).charpoly = (derivAt I f^[p] x).charpoly := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', charpoly_derivAt_apply hf (IsPeriodicPt.apply_iterate hx k), ih]

/-- The index of `f^{pj}` at a point of an orbit of period `p`: it is `σ ε^j`, with
`σ = (-1)^{u₊+u₋}` and `ε = (-1)^{u₋}` computed at any point of the orbit. -/
private theorem sign_detOneSub_orbit {f : M → M} (hf : IsTransversal I f) {γ : Set M}
    (hγ : γ ∈ orbits f) {x y : M} (hx : x ∈ γ) (hy : y ∈ γ) {j : ℕ} (hj : 0 < j) :
    (SignType.sign (detOneSub I f^[γ.ncard * j] y) : ℤ) =
      (-1) ^ (uPlus (derivAt I f^[γ.ncard] x) + uMinus (derivAt I f^[γ.ncard] x)) *
        ((-1) ^ uMinus (derivAt I f^[γ.ncard] x)) ^ j := by
  set p := γ.ncard
  have hp0 : 0 < p := orbit_ncard_pos hγ hx
  have hpx : f^[p] x = x := (orbit_isPeriodicPt_iff hγ hx p).mpr dvd_rfl
  have hpy : f^[p] y = y := (orbit_isPeriodicPt_iff hγ hy p).mpr dvd_rfl
  have hchar : (derivAt I f^[p] y).charpoly = (derivAt I f^[p] x).charpoly := by
    have hy' := hy
    rw [(orbit_spec hγ hx).2.1] at hy'
    obtain ⟨k, rfl⟩ := hy'
    exact charpoly_derivAt_iterate hf.contMDiff hpx k
  have hplus : uPlus (derivAt I f^[p] y) = uPlus (derivAt I f^[p] x) := by
    simp only [uPlus, hchar]
  have hminus : uMinus (derivAt I f^[p] y) = uMinus (derivAt I f^[p] x) := by
    simp only [uMinus, hchar]
  rw [← hplus, ← hminus]
  set A := derivAt I f^[p] y with hA
  have hne : ∀ k, 0 < k → LinearMap.det (1 - A ^ k) ≠ 0 := by
    intro k hk
    rw [hA, ← derivAt_iterate_mul hf.contMDiff hpy]
    exact hf.det_ne_zero _ (Nat.mul_pos hp0 hk) y
      ((orbit_isPeriodicPt_iff hγ hy _).mpr (dvd_mul_right _ _))
  rw [detOneSub, derivAt_iterate_mul hf.contMDiff hpy, ← hA]
  rcases Nat.even_or_odd j with he | ho
  · rw [sign_det_one_sub_pow_of_even A he (hne j hj),
      sign_det_one_sub_sq A (hne 2 two_pos), ← pow_mul, mul_comm (uMinus A),
      (he.mul_right _).neg_one_pow, mul_one]
  · have h1 : LinearMap.det (1 - A) ≠ 0 := by simpa using hne 1 one_pos
    rw [sign_det_one_sub_pow_of_odd A ho (hne j hj), sign_det_one_sub A h1, ← pow_mul,
      mul_comm (uMinus A), pow_mul (-1 : ℤ) j, ho.neg_one_pow, pow_add, mul_assoc,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]

/-- The Lefschetz–Hopf formula sorted by orbits. -/
private theorem lefschetzNumber_eq_finsum_orbits [CompactSpace M] [T2Space M] {f : C(M, M)}
    (hf : IsTransversal I f) (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) {m : ℕ}
    (hm : 0 < m) (v : orbits f → ℚ)
    (hv : ∀ γ : orbits f, ¬ γ.1.ncard ∣ m → v γ = 0)
    (hv' : ∀ γ : orbits f, γ.1.ncard ∣ m → ∀ y ∈ γ.1,
      v γ = γ.1.ncard * ((SignType.sign (detOneSub I f^[m] y) : ℤ) : ℚ)) :
    lefschetzNumber (iter f m) = ∑ᶠ γ, v γ := by
  have hfin : (fixedPoints f^[m]).Finite := finite_fixedPoints_iterate hf hm
  set T : Set (orbits f) := {γ | γ.1.ncard ∣ m}
  have hsub : ∀ γ ∈ T, γ.1 ⊆ fixedPoints f^[m] := fun γ hγ y hy =>
    (orbit_isPeriodicPt_iff γ.2 hy m).mpr hγ
  have hT : T.Finite :=
    Set.Finite.of_finite_image (f := Subtype.val)
      (hfin.finite_subsets.subset (Set.image_subset_iff.mpr hsub)) Subtype.val_injective.injOn
  have hunion : fixedPoints f^[m] = ⋃ γ ∈ T, γ.1 := by
    refine Set.Subset.antisymm (fun y hy => ?_) (Set.iUnion₂_subset hsub)
    have hγ : {z | ∃ k : ℕ, z = f^[k] y} ∈ orbits f :=
      ⟨y, mk_mem_periodicPts hm hy, rfl⟩
    have hyγ : y ∈ {z | ∃ k : ℕ, z = f^[k] y} := ⟨0, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨⟨_, hγ⟩, (orbit_isPeriodicPt_iff hγ hyγ m).mp hy, hyγ⟩
  have hdisj : T.PairwiseDisjoint fun γ => γ.1 := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr fun y hya hyb => hab (Subtype.ext ?_)
    rw [(orbit_spec a.2 hya).2.1, (orbit_spec b.2 hyb).2.1]
  have hfix : fixedPoints (iter f m) = fixedPoints f^[m] := rfl
  rw [hLH m hm, hfix, hunion,
    finsum_mem_biUnion hdisj hT fun γ hγ => hfin.subset (hsub γ hγ)]
  have hsupp : Function.support v ⊆ T := fun γ hγ => by
    by_contra h
    exact hγ (hv γ h)
  rw [← finsum_mem_univ v, finsum_mem_inter_support_eq' v Set.univ T
    fun γ hγ => iff_of_true (Set.mem_univ _) (hsupp hγ)]
  refine finsum_mem_congr rfl fun γ hγ => ?_
  have hfinγ : γ.1.Finite := hfin.subset (hsub γ hγ)
  obtain ⟨x, -, hx⟩ := γ.2
  have hxγ : x ∈ γ.1 := by
    rw [hx]
    exact ⟨0, rfl⟩
  have hconst : ∀ y ∈ γ.1, ((SignType.sign (detOneSub I (iter f m) y) : ℤ) : ℚ) =
      ((SignType.sign (detOneSub I f^[m] x) : ℤ) : ℚ) := by
    intro y hy
    obtain ⟨j, hj⟩ := id hγ
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => by
      rw [h, mul_zero] at hj
      omega
    change ((SignType.sign (detOneSub I f^[m] y) : ℤ) : ℚ) = _
    rw [hj, sign_detOneSub_orbit hf γ.2 hxγ hy hj0, sign_detOneSub_orbit hf γ.2 hxγ hxγ hj0]
  rw [finsum_mem_congr rfl hconst, hv' γ hγ x hxγ, finsum_mem_eq_finite_toFinset_sum _ hfinγ,
    Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfinγ]

/-- The exponent of the factor of one orbit. -/
private theorem zetaSeries_orbit_factor {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    zetaSeries (fun m => if p ∣ m then
        (-1) ^ (a + b) * ((p : ℚ) * ((-1) ^ b) ^ (m / p)) else 0) =
      powInt (1 - C ((-1) ^ b) * (X : ℚ⟦X⟧) ^ p) ((-1) ^ (a + b + 1)) := by
  set F : ℚ⟦X⟧ := 1 - C ((-1) ^ b) * X ^ p with hF
  have h0 : constantCoeff F ≠ 0 := by
    rw [hF, constantCoeff_one_sub _ hp]
    exact one_ne_zero
  have hexp : (-1 : ℤ) ^ (a + b + 1) = -(-1) ^ (a + b) := by rw [pow_succ, mul_neg_one]
  rw [hexp, ← powInt_inv h0, hF, ← zetaSeries_basic _ hp, ← zetaSeries_int_mul]
  congr 1
  funext m
  push_cast
  rw [mul_ite, mul_zero]

/-- **Proposition 2.1** (Franks): `Z_f(t) = ∏_γ (1 - (-1)^{u₋(γ)} t^{p(γ)})^{(-1)^{u₊(γ)+u₋(γ)+1}}`,
the product over the periodic orbits `γ`, with `x γ` any choice of a point in each orbit.
The convergence is that of the product topology; as the coefficients are integers, every coefficient
of the partial products is eventually constant. -/
theorem hasProd_lefschetzZeta [CompactSpace M] [T2Space M] {f : C(M, M)} (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) (x : orbits f → M) (hx : ∀ γ, x γ ∈ γ.1) :
    HasProd (fun γ : orbits f =>
      powInt (1 - C ((-1) ^ uMinus (derivAt I f^[γ.1.ncard] (x γ))) * (X : ℚ⟦X⟧) ^ γ.1.ncard)
        ((-1) ^ (uPlus (derivAt I f^[γ.1.ncard] (x γ)) +
          uMinus (derivAt I f^[γ.1.ncard] (x γ)) + 1)))
      (lefschetzZeta f) := by
  set u : orbits f → ℕ → ℚ := fun γ m => if γ.1.ncard ∣ m then
    (-1) ^ (uPlus (derivAt I f^[γ.1.ncard] (x γ)) + uMinus (derivAt I f^[γ.1.ncard] (x γ))) *
      ((γ.1.ncard : ℚ) * ((-1) ^ uMinus (derivAt I f^[γ.1.ncard] (x γ))) ^ (m / γ.1.ncard))
    else 0
  have hfac : ∀ γ : orbits f,
      powInt (1 - C ((-1) ^ uMinus (derivAt I f^[γ.1.ncard] (x γ))) * (X : ℚ⟦X⟧) ^ γ.1.ncard)
        ((-1) ^ (uPlus (derivAt I f^[γ.1.ncard] (x γ)) +
          uMinus (derivAt I f^[γ.1.ncard] (x γ)) + 1)) = zetaSeries (u γ) := fun γ =>
    (zetaSeries_orbit_factor (orbit_ncard_pos γ.2 (hx γ)) _ _).symm
  have hsum : lefschetzZeta f = zetaSeries fun m => ∑ᶠ γ, u γ m := by
    refine zetaSeries_congr fun m hm => ?_
    refine lefschetzNumber_eq_finsum_orbits hf hLH hm (fun γ => u γ m)
      (fun γ h => ite_eq_right h) fun γ h y hy => ?_
    obtain ⟨j, hj⟩ := id h
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hj
      omega
    have hdiv : m / γ.1.ncard = j := by
      rw [hj, Nat.mul_div_cancel_left _ (orbit_ncard_pos γ.2 (hx γ))]
    have hs := sign_detOneSub_orbit hf γ.2 (hx γ) hy hj0
    rw [← hj] at hs
    simp only [u]
    rw [ite_eq_left h, hs, hdiv]
    push_cast
    ring
  simp only [hfac, hsum]
  refine hasProd_zetaSeries_family u fun d => ?_
  have hfin : (⋃ r ∈ Set.Icc 1 d, fixedPoints f^[r]).Finite :=
    (Set.finite_Icc 1 d).biUnion fun r hr => finite_fixedPoints_iterate hf hr.1
  refine Set.Finite.of_finite_image (f := Subtype.val) (hfin.finite_subsets.subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨γ, ⟨r, hr, hrd, h⟩, rfl⟩ y hy
  have hdvd : γ.1.ncard ∣ r := by
    by_contra h'
    exact h (ite_eq_right h')
  exact Set.mem_biUnion ⟨hr, hrd⟩ ((orbit_isPeriodicPt_iff γ.2 hy r).mpr hdvd)

end TP
