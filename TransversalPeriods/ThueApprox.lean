/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Defs

/-!
# Thue's theorem on the approximation of algebraic integers

If `α` is a root of a monic irreducible `h ∈ ℤ[X]` of degree `n ≥ 3`, then for every `C` only
finitely many coprime pairs `(p, q)`, `q > 0`, satisfy `|p - α q| ≤ C / q^{n-1}`.
See `blueprint/M05_Thue.md`.
-/

public section

namespace TP

open Polynomial

/-- The complex roots of a monic irreducible integer polynomial are simple. -/
theorem nodup_roots_of_monic_irreducible {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) :
    (h.map (Int.castRingHom ℂ)).roots.Nodup := by
  have hq : Irreducible (h.map (Int.castRingHom ℚ)) :=
    (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirr
  have hsep : ((h.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).Separable := hq.separable.map
  rw [map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ))
    (Int.castRingHom ℂ)] at hsep
  exact nodup_roots hsep

/-- `(X - a)^k` divides `W` iff the first `k` divided derivatives of `W` vanish at `a`. -/
private lemma X_sub_C_pow_dvd_iff_hasseDeriv {R : Type*} [CommRing R] (W : R[X]) (a : R) (k : ℕ) :
    (X - C a) ^ k ∣ W ↔ ∀ j < k, (hasseDeriv j W).eval a = 0 := by
  rw [X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]
  simp only [taylor_coeff]

/-- A monic irreducible `h` with root `α` divides every integer polynomial vanishing at `α`. -/
private lemma dvd_of_aeval_eq_zero {h G : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) {α : ℂ}
    (hα : aeval α h = 0) (hG : aeval α G = 0) : h ∣ G := by
  have hq : Irreducible (h.map (Int.castRingHom ℚ)) :=
    (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirr
  have hc : Int.castRingHom ℚ = algebraMap ℤ ℚ := RingHom.ext_int _ _
  have hmin : h.map (Int.castRingHom ℚ) = minpoly ℚ α :=
    minpoly.eq_of_irreducible_of_monic hq (by rw [hc, aeval_map_algebraMap, hα]) (hm.map _)
  refine (map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _) hm).mp ?_
  rw [hmin]
  exact minpoly.dvd ℚ α (by rw [hc, aeval_map_algebraMap, hG])

/-- An integer polynomial `G ≠ 0` divisible in `ℂ[X]` by `(X - α)^k`, `α` a root of the monic
irreducible `h`, has degree at least `k · deg h`. -/
theorem mul_natDegree_le_of_pow_dvd {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) {α : ℂ}
    (hα : aeval α h = 0) {G : ℤ[X]} (hG : G ≠ 0) {k : ℕ}
    (hdvd : (X - C α) ^ k ∣ G.map (Int.castRingHom ℂ)) : k * h.natDegree ≤ G.natDegree := by
  induction k generalizing G with
  | zero => simp
  | succ k ih =>
    have hev : ∀ F : ℤ[X], (F.map (Int.castRingHom ℂ)).eval α = aeval α F := fun F => by
      rw [eval_map, aeval_def, RingHom.ext_int (algebraMap ℤ ℂ) (Int.castRingHom ℂ)]
    have hroot : aeval α G = 0 := by
      rw [← hev, ← IsRoot.def, ← dvd_iff_isRoot]
      exact (dvd_pow_self _ k.succ_ne_zero).trans hdvd
    obtain ⟨G₁, rfl⟩ := dvd_of_aeval_eq_zero hm hirr hα hroot
    have hG₁ : G₁ ≠ 0 := right_ne_zero_of_mul hG
    have hmap : ∀ F : ℤ[X], F ≠ 0 → F.map (Int.castRingHom ℂ) ≠ 0 := fun F hF =>
      (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hF
    have hne : h.map (Int.castRingHom ℂ) * G₁.map (Int.castRingHom ℂ) ≠ 0 :=
      mul_ne_zero (hmap h hm.ne_zero) (hmap G₁ hG₁)
    have h1 : rootMultiplicity α (h.map (Int.castRingHom ℂ)) ≤ 1 := by
      rw [← count_roots]
      exact Multiset.nodup_iff_count_le_one.mp (nodup_roots_of_monic_irreducible hm hirr) α
    have h2 : k + 1 ≤ rootMultiplicity α
        (h.map (Int.castRingHom ℂ) * G₁.map (Int.castRingHom ℂ)) := by
      rw [le_rootMultiplicity_iff hne, ← Polynomial.map_mul]
      exact hdvd
    rw [rootMultiplicity_mul hne] at h2
    have h3 : (X - C α) ^ k ∣ G₁.map (Int.castRingHom ℂ) :=
      (le_rootMultiplicity_iff (hmap G₁ hG₁)).mp (by omega)
    have h4 := ih hG₁ h3
    rw [hm.natDegree_mul' hG₁, Nat.add_mul, one_mul]
    omega

/-- The coefficients of `X^e` modulo the monic `h` grow at most geometrically. -/
private lemma abs_coeff_X_pow_modByMonic_le {h : ℤ[X]} (hm : h.Monic) (h0 : h.natDegree ≠ 0)
    {H : ℤ} (hH : ∀ v, |h.coeff v| + 1 ≤ H) (e v : ℕ) : |(X ^ e %ₘ h).coeff v| ≤ H ^ e := by
  have hH1 : 1 ≤ H := le_trans (by simp) (hH 0)
  induction e generalizing v with
  | zero =>
    have h1 : (1 : ℤ[X]) %ₘ h = 1 := by
      rw [modByMonic_eq_self_iff hm, degree_one, degree_eq_natDegree hm.ne_zero]
      exact_mod_cast Nat.pos_of_ne_zero h0
    rw [pow_zero, pow_zero, h1, coeff_one]
    split_ifs <;> simp
  | succ e ih =>
    set R : ℤ[X] := X ^ e %ₘ h with hR
    set c : ℤ := R.coeff (h.natDegree - 1) with hc
    have hRdeg : R.natDegree < h.natDegree :=
      natDegree_modByMonic_lt _ hm fun h1 => h0 (h1 ▸ natDegree_one)
    have hlt : (X * R - C c * h).degree < h.degree := by
      rw [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
      intro d hd
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [coeff_sub, coeff_X_mul, coeff_C_mul]
      rcases hd.eq_or_lt with hd | hd
      · rw [← hd, hm.coeff_natDegree, mul_one, hc, show h.natDegree - 1 = d' by omega, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (show R.natDegree < d' by omega),
          coeff_eq_zero_of_natDegree_lt hd, mul_zero, sub_zero]
    have hrec : X ^ (e + 1) %ₘ h = X * R - C c * h := by
      refine (div_modByMonic_unique (X * (X ^ e /ₘ h) + C c) _ hm ⟨?_, hlt⟩).2
      have h1 := modByMonic_add_div (X ^ e) h
      rw [← hR] at h1
      rw [pow_succ']
      linear_combination X * h1
    have hX : |(X * R).coeff v| ≤ H ^ e := by
      cases v with
      | zero =>
        rw [coeff_X_mul_zero, abs_zero]
        positivity
      | succ v => rw [coeff_X_mul]; exact ih v
    have hcb : |c| ≤ H ^ e := ih _
    rw [hrec, coeff_sub, coeff_C_mul]
    calc |(X * R).coeff v - c * h.coeff v| ≤ |(X * R).coeff v| + |c| * |h.coeff v| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ H ^ e + H ^ e * (H - 1) := by
          gcongr
          have := hH v
          omega
      _ = H ^ (e + 1) := by ring

/-- The matrix of the linear system for the auxiliary polynomials. -/
private noncomputable def auxMatrix (h : ℤ[X]) (l N : ℕ) :
    Matrix (Fin (5 * l) × Fin h.natDegree) (Fin N ⊕ Fin N) ℤ :=
  Matrix.of fun e => Sum.elim
    (fun i => (Nat.choose i e.1 : ℤ) * (X ^ ((i : ℕ) - e.1) %ₘ h).coeff e.2)
    (fun i => -((Nat.choose i e.1 : ℤ) * (X ^ ((i : ℕ) - e.1 + 1) %ₘ h).coeff e.2))

attribute [local instance] Matrix.seminormedAddCommGroup in
/-- The sup norm of `auxMatrix` is at most `(2H)^N`. -/
private lemma norm_auxMatrix_le {h : ℤ[X]} (hm : h.Monic) (h0 : h.natDegree ≠ 0) {H : ℤ}
    (hH : ∀ v, |h.coeff v| + 1 ≤ H) (l N : ℕ) : ‖auxMatrix h l N‖ ≤ (2 * (H : ℝ)) ^ N := by
  have hH1 : 1 ≤ H := le_trans (by simp) (hH 0)
  have key : ∀ (i j e v : ℕ), i < N → e ≤ N →
      |(Nat.choose i j : ℤ) * (X ^ e %ₘ h).coeff v| ≤ (2 * H) ^ N := by
    intro i j e v hi he
    rw [abs_mul, Nat.abs_cast, mul_pow]
    have h1 : (Nat.choose i j : ℤ) ≤ 2 ^ N := by
      exact_mod_cast (Nat.choose_le_two_pow i j).trans (Nat.pow_le_pow_right two_pos hi.le)
    exact mul_le_mul h1 ((abs_coeff_X_pow_modByMonic_le hm h0 hH e v).trans
      (pow_le_pow_right₀ hH1 he)) (abs_nonneg _) (by positivity)
  have hpos : (0 : ℝ) ≤ (2 * (H : ℝ)) ^ N := by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    positivity
  rw [Matrix.norm_le_iff hpos]
  intro e s
  have hz : |auxMatrix h l N e s| ≤ (2 * H) ^ N := by
    rcases s with i | i
    · exact key i e.1 _ _ i.isLt (by omega)
    · simp only [auxMatrix, Matrix.of_apply, Sum.elim_inr, abs_neg]
      exact key i e.1 _ _ i.isLt (by omega)
  rw [Int.norm_eq_abs]
  exact_mod_cast hz

/-- The value of the divided derivative of `∑_{i<N} a_i X^i`. -/
private lemma eval_hasseDeriv_sum_monomial {R : Type*} [CommSemiring R] (N j : ℕ) (a : ℕ → R)
    (x : R) : (hasseDeriv j (∑ i ∈ Finset.range N, monomial i (a i))).eval x =
      ∑ i ∈ Finset.range N, (Nat.choose i j : R) * a i * x ^ (i - j) := by
  rw [map_sum, eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by rw [hasseDeriv_monomial, eval_monomial]

/-- A solution of the integer system gives the divisibility of `A - α B`. -/
private lemma dvd_of_auxMatrix_mulVec_eq_zero {h : ℤ[X]} (hm : h.Monic) (h0 : h.natDegree ≠ 0)
    {α : ℂ} (hα : aeval α h = 0) {l N : ℕ} {a b : ℕ → ℤ}
    (ht : (auxMatrix h l N).mulVec (Sum.elim (fun i : Fin N => a i) fun i : Fin N => b i) = 0) :
    (X - C α) ^ (5 * l) ∣
      (∑ i ∈ Finset.range N, monomial i (a i)).map (Int.castRingHom ℂ) -
        C α * (∑ i ∈ Finset.range N, monomial i (b i)).map (Int.castRingHom ℂ) := by
  have hpow : ∀ e : ℕ, α ^ e =
      ∑ v ∈ Finset.range h.natDegree, ((X ^ e %ₘ h).coeff v : ℂ) * α ^ v := by
    intro e
    have h1 := aeval_modByMonic_eq_self_of_root (p := X ^ e) (q := h) hα
    rw [aeval_X_pow, aeval_eq_sum_range' (natDegree_modByMonic_lt _ hm fun h1 =>
      h0 (h1 ▸ natDegree_one))] at h1
    simpa only [zsmul_eq_mul] using h1.symm
  rw [X_sub_C_pow_dvd_iff_hasseDeriv]
  intro j hj
  have heq : ∀ v ∈ Finset.range h.natDegree, ∑ i ∈ Finset.range N,
      ((Nat.choose i j : ℤ) * (X ^ (i - j) %ₘ h).coeff v * a i -
        (Nat.choose i j : ℤ) * (X ^ (i - j + 1) %ₘ h).coeff v * b i) = 0 := by
    intro v hv
    have h1 := congrFun ht (⟨j, hj⟩, ⟨v, Finset.mem_range.mp hv⟩)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, auxMatrix, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, neg_mul, Finset.sum_neg_distrib,
      ← sub_eq_add_neg] at h1
    rw [Finset.sum_sub_distrib, Finset.sum_range, Finset.sum_range]
    exact h1
  have hmap : ∀ c : ℕ → ℤ, (∑ i ∈ Finset.range N, monomial i (c i)).map (Int.castRingHom ℂ) =
      ∑ i ∈ Finset.range N, monomial i (c i : ℂ) := fun c => by
    rw [Polynomial.map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_monomial, eq_intCast]
  rw [hmap, hmap, map_sub, C_mul', map_smul, eval_sub, eval_smul,
    eval_hasseDeriv_sum_monomial, eval_hasseDeriv_sum_monomial, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range N,
      (Nat.choose i j : ℂ) * a i * α ^ (i - j) - α * ((Nat.choose i j : ℂ) * b i * α ^ (i - j)) =
      ∑ v ∈ Finset.range h.natDegree, α ^ v *
        (((Nat.choose i j : ℤ) * (X ^ (i - j) %ₘ h).coeff v * a i -
          (Nat.choose i j : ℤ) * (X ^ (i - j + 1) %ₘ h).coeff v * b i : ℤ) : ℂ) := by
    intro i _
    rw [show α * ((Nat.choose i j : ℂ) * b i * α ^ (i - j)) =
      (Nat.choose i j : ℂ) * b i * α ^ (i - j + 1) by ring, hpow (i - j), hpow (i - j + 1),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [← Finset.mul_sum, ← Int.cast_sum, heq v hv, Int.cast_zero, mul_zero]

attribute [local instance] Matrix.seminormedAddCommGroup in
/-- Siegel's lemma applied to `auxMatrix` with `6nl` unknowns and `5nl` equations. -/
private lemma exists_small_solution {h : ℤ[X]} (hm : h.Monic) (h0 : h.natDegree ≠ 0) {H : ℤ}
    (hH : ∀ v, |h.coeff v| + 1 ≤ H) {l : ℕ} (hl : l ≠ 0) :
    ∃ t : Fin (3 * h.natDegree * l) ⊕ Fin (3 * h.natDegree * l) → ℤ, t ≠ 0 ∧
      (auxMatrix h l (3 * h.natDegree * l)).mulVec t = 0 ∧
      ∀ s, |(t s : ℝ)| ≤
        ((12 * h.natDegree * (2 * (H : ℝ)) ^ (3 * h.natDegree)) ^ 5) ^ l := by
  set n := h.natDegree
  set N := 3 * n * l with hN
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast le_trans (by simp) (hH 0)
  have hnpos : 0 < n := Nat.pos_of_ne_zero h0
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl
  have hcardα : Fintype.card (Fin (5 * l) × Fin n) = 5 * l * n := by simp
  have hcardβ : Fintype.card (Fin N ⊕ Fin N) = N + N := by simp
  have e1 : N + N = 5 * l * n + l * n := by rw [hN]; ring
  have hln : 0 < l * n := Nat.mul_pos hlpos hnpos
  obtain ⟨t, ht0, ht, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le (auxMatrix h l N)
    (by rw [hcardα, hcardβ]; omega)
    (by rw [hcardα]; exact Nat.mul_pos (by omega) hnpos)
  refine ⟨t, ht0, ht, fun s => ?_⟩
  have hexp : ((Fintype.card (Fin (5 * l) × Fin n) : ℕ) : ℝ) /
      ((Fintype.card (Fin N ⊕ Fin N) : ℕ) - (Fintype.card (Fin (5 * l) × Fin n) : ℕ)) =
      ((5 : ℕ) : ℝ) := by
    rw [hcardα, hcardβ, e1]
    have : ((l * n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hln.ne'
    rw [Nat.cast_add, add_sub_cancel_left, div_eq_iff this]
    push_cast
    ring
  rw [hexp, Real.rpow_natCast, hcardβ] at hnorm
  have hA : max 1 ‖auxMatrix h l N‖ ≤ (2 * (H : ℝ)) ^ N :=
    max_le (one_le_pow₀ (by linarith)) (norm_auxMatrix_le hm h0 hH l N)
  have hnl : ((N + N : ℕ) : ℝ) ≤ (12 * (n : ℝ)) ^ l := by
    have h1 : N + N ≤ (12 * n) ^ l := by
      have h2 : l ≤ 2 ^ l := Nat.lt_two_pow_self.le
      have h3 : n ≤ n ^ l := Nat.le_self_pow hl n
      have h4 : 6 ≤ 6 ^ l := Nat.le_self_pow hl 6
      calc N + N = 6 * n * l := by rw [hN]; ring
        _ ≤ 6 ^ l * n ^ l * 2 ^ l := Nat.mul_le_mul (Nat.mul_le_mul h4 h3) h2
        _ = (12 * n) ^ l := by rw [← mul_pow, ← mul_pow]; ring
    exact_mod_cast h1
  have hfin : ‖t‖ ≤ ((12 * (n : ℝ) * (2 * (H : ℝ)) ^ (3 * n)) ^ 5) ^ l := by
    refine hnorm.trans ?_
    rw [pow_right_comm (12 * (n : ℝ) * (2 * (H : ℝ)) ^ (3 * n)) 5 l]
    refine pow_le_pow_left₀ (by positivity) ?_ 5
    rw [mul_pow, ← pow_mul (2 * (H : ℝ))]
    exact mul_le_mul hnl hA (by positivity) (by positivity)
  have h5 := (norm_le_pi_norm t s).trans hfin
  rwa [Int.norm_eq_abs] at h5

/-- Siegel's lemma for the auxiliary polynomials: with `n = deg h` there is `c ≥ 1` such that for
every `l ≥ 1` there are `A, B ∈ ℤ[X]`, not both zero, of degree `< 3nl`, with coefficients bounded
by `c^l`, such that `(X - α)^{5l}` divides `A - α B` in `ℂ[X]`. -/
theorem exists_aux_polynomials {h : ℤ[X]} (hm : h.Monic) (h0 : h.natDegree ≠ 0) {α : ℂ}
    (hα : aeval α h = 0) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ l : ℕ, l ≠ 0 → ∃ A B : ℤ[X], (A ≠ 0 ∨ B ≠ 0) ∧
      A.natDegree < 3 * h.natDegree * l ∧ B.natDegree < 3 * h.natDegree * l ∧
      (∀ i, |(A.coeff i : ℝ)| ≤ c ^ l) ∧ (∀ i, |(B.coeff i : ℝ)| ≤ c ^ l) ∧
      (X - C α) ^ (5 * l) ∣
        A.map (Int.castRingHom ℂ) - C α * B.map (Int.castRingHom ℂ) := by
  set n := h.natDegree
  set H : ℤ := 1 + ∑ v ∈ Finset.range (n + 1), |h.coeff v| with hHdef
  have hH : ∀ v, |h.coeff v| + 1 ≤ H := by
    intro v
    rw [hHdef, add_comm 1]
    gcongr
    by_cases hv : v < n + 1
    · exact Finset.single_le_sum (f := fun v => |h.coeff v|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr hv)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
      positivity
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast le_trans (by simp) (hH 0)
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero h0
  refine ⟨(12 * n * (2 * (H : ℝ)) ^ (3 * n)) ^ 5, ?_, fun l hl => ?_⟩
  · refine one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) ?_)
    exact one_le_pow₀ (by linarith)
  set N := 3 * n * l
  obtain ⟨t, ht0, ht, hbound⟩ := exists_small_solution hm h0 hH hl
  set a : ℕ → ℤ := fun i => if hi : i < N then t (Sum.inl ⟨i, hi⟩) else 0
  set b : ℕ → ℤ := fun i => if hi : i < N then t (Sum.inr ⟨i, hi⟩) else 0
  set A : ℤ[X] := ∑ i ∈ Finset.range N, monomial i (a i)
  set B : ℤ[X] := ∑ i ∈ Finset.range N, monomial i (b i)
  have hcoeff : ∀ (c : ℕ → ℤ) (i : ℕ),
      (∑ i ∈ Finset.range N, monomial i (c i)).coeff i = if i < N then c i else 0 := by
    intro c i
    simp [coeff_monomial, Finsupp.single_apply]
  have ht' : (Sum.elim (fun i : Fin N => a i) fun i : Fin N => b i) = t := by
    funext s
    rcases s with i | i
    · exact dite_eq_left i.isLt
    · exact dite_eq_left i.isLt
  have hNpos : 0 < N := Nat.mul_pos (Nat.mul_pos three_pos (Nat.pos_of_ne_zero h0))
    (Nat.pos_of_ne_zero hl)
  have hdeg : ∀ c : ℕ → ℤ, (∑ i ∈ Finset.range N, monomial i (c i)).natDegree < N := by
    intro c
    have : (∑ i ∈ Finset.range N, monomial i (c i)).natDegree ≤ N - 1 :=
      natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
        rw [hcoeff, ite_eq_right (by omega)]
    omega
  have hcb : ∀ (c : ℕ → ℤ), (∀ i, i < N → ∃ s, c i = t s) → ∀ i,
      |((∑ i ∈ Finset.range N, monomial i (c i)).coeff i : ℝ)| ≤
        ((12 * n * (2 * (H : ℝ)) ^ (3 * n)) ^ 5) ^ l := by
    intro c hc i
    rw [hcoeff]
    split_ifs with hi
    · obtain ⟨s, hs⟩ := hc i hi
      rw [hs]
      exact hbound s
    · rw [Int.cast_zero, abs_zero]
      positivity
  refine ⟨A, B, ?_, hdeg a, hdeg b, hcb a fun i hi => ⟨_, dite_eq_left hi⟩,
    hcb b fun i hi => ⟨_, dite_eq_left hi⟩,
    dvd_of_auxMatrix_mulVec_eq_zero hm h0 hα (ht'.symm ▸ ht)⟩
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  apply ht0
  rw [← ht']
  funext s
  have key : ∀ (c : ℕ → ℤ), (∑ i ∈ Finset.range N, monomial i (c i)) = 0 →
      ∀ i : Fin N, c i = 0 := by
    intro c hc i
    have := hcoeff c i
    rwa [hc, coeff_zero, ite_eq_left i.isLt, eq_comm] at this
  rcases s with i | i
  · exact key a hcon.1 i
  · exact key b hcon.2 i

/-- Two rational polynomials with vanishing Wronskian are proportional. -/
private lemma exists_eq_C_mul_of_wronskian_eq_zero {a b : ℚ[X]} (hb : b ≠ 0)
    (hw : wronskian a b = 0) : ∃ lam : ℚ, a = C lam * b := by
  classical
  set g := GCDMonoid.gcd a b with hg
  have hg0 : g ≠ 0 := fun h => hb ((gcd_eq_zero_iff a b).mp h).2
  obtain ⟨a₁, ha₁⟩ := gcd_dvd_left a b
  obtain ⟨b₁, hb₁⟩ := gcd_dvd_right a b
  rw [← hg] at ha₁ hb₁
  have hco : IsCoprime a₁ b₁ := by
    have h1 := isCoprime_div_gcd_div_gcd (p := a) hb
    have e1 : a / g = a₁ := by rw [ha₁, mul_div_cancel_left₀ _ hg0]
    have e2 : b / g = b₁ := by rw [hb₁, mul_div_cancel_left₀ _ hg0]
    rwa [← hg, e1, e2] at h1
  have hw₁ : wronskian a₁ b₁ = 0 := by
    have : wronskian a b = g ^ 2 * wronskian a₁ b₁ := by
      rw [ha₁, hb₁]
      simp only [wronskian, derivative_mul]
      ring
    rw [this] at hw
    exact (mul_eq_zero.mp hw).resolve_left (pow_ne_zero 2 hg0)
  obtain ⟨hda, hdb⟩ := hco.wronskian_eq_zero_iff.mp hw₁
  obtain ⟨u, hu⟩ := natDegree_eq_zero.mp (derivative_eq_zero.mp hda)
  obtain ⟨v, hv⟩ := natDegree_eq_zero.mp (derivative_eq_zero.mp hdb)
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [map_zero] at hv
    rw [← hv, mul_zero] at hb₁
    exact hb hb₁
  refine ⟨u / v, ?_⟩
  rw [ha₁, hb₁, ← hu, ← hv, mul_left_comm, ← C_mul, div_mul_cancel₀ _ hv0]

/-- The Wronskian of the auxiliary polynomials is not zero. -/
theorem wronskian_ne_zero {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) (h2 : 2 ≤ h.natDegree)
    {α : ℂ} (hα : aeval α h = 0) {A B : ℤ[X]} (hAB : A ≠ 0 ∨ B ≠ 0) {k : ℕ}
    (hA : A.natDegree < k * h.natDegree) (hB : B.natDegree < k * h.natDegree)
    (hdvd : (X - C α) ^ k ∣ A.map (Int.castRingHom ℂ) - C α * B.map (Int.castRingHom ℂ)) :
    wronskian A B ≠ 0 := by
  intro hw
  have hmap : ∀ F : ℤ[X], F.map (Int.castRingHom ℂ) =
      (F.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := fun F => by
    rw [map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ))
      (Int.castRingHom ℂ)]
  have hcontra : ∀ G : ℤ[X], G ≠ 0 → G.natDegree < k * h.natDegree →
      ¬(X - C α) ^ k ∣ G.map (Int.castRingHom ℂ) := fun G hG hGd hd =>
    (mul_natDegree_le_of_pow_dvd hm hirr hα hG hd).not_gt hGd
  by_cases hB0 : B = 0
  · subst hB0
    rw [Polynomial.map_zero, mul_zero, sub_zero] at hdvd
    exact hcontra A (hAB.resolve_right fun h => h rfl) hA hdvd
  have hinj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  set a := A.map (Int.castRingHom ℚ) with ha
  set b := B.map (Int.castRingHom ℚ) with hb
  have hb0 : b ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hB0
  have hwq : wronskian a b = 0 := by
    have : wronskian a b = (wronskian A B).map (Int.castRingHom ℚ) := by
      simp only [wronskian, ha, hb, Polynomial.map_sub, Polynomial.map_mul, derivative_map]
    rw [this, hw, Polynomial.map_zero]
  obtain ⟨lam, hlam⟩ := exists_eq_C_mul_of_wronskian_eq_zero hb0 hwq
  have hne : (lam : ℂ) - α ≠ 0 := by
    intro h0
    have h1 : aeval (lam : ℚ) (h.map (Int.castRingHom ℚ)) = 0 := by
      have h2 : ((h.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).eval (algebraMap ℚ ℂ lam)
          = 0 := by
        rw [← hmap, eq_ratCast, sub_eq_zero.mp h0, eval_map, ← hα, aeval_def,
          RingHom.ext_int (algebraMap ℤ ℂ) (Int.castRingHom ℂ)]
      rw [eval_map_apply, map_eq_zero] at h2
      rwa [coe_aeval_eq_eval]
    have hq : Irreducible (h.map (Int.castRingHom ℚ)) :=
      (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirr
    have h3 := natDegree_eq_of_degree_eq_some
      (degree_eq_one_of_irreducible_of_root hq (x := lam) h1)
    rw [hm.natDegree_map] at h3
    exact absurd (h2.trans_eq h3) (by decide)
  have hW : A.map (Int.castRingHom ℂ) - C α * B.map (Int.castRingHom ℂ) =
      C ((lam : ℂ) - α) * B.map (Int.castRingHom ℂ) := by
    rw [hmap A, ← ha, hlam, Polynomial.map_mul, map_C, ← hmap B, eq_ratCast, C_sub, sub_mul]
  rw [hW] at hdvd
  exact hcontra B hB0 hB ((isUnit_C.mpr hne.isUnit).dvd_mul_left.mp hdvd)

/-- The powers of `q X - p`, `p/q` reduced, are primitive. -/
private lemma isPrimitive_linear_pow {p q : ℤ} (hco : IsCoprime p q) (J : ℕ) :
    ((C q * X - C p : ℤ[X]) ^ J).IsPrimitive := by
  have h1 : (C q * X - C p : ℤ[X]).IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro d hd
    rw [C_dvd_iff_dvd_coeff] at hd
    have h0 := hd 0
    have h1 := hd 1
    simp only [coeff_sub, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero, zero_sub,
      dvd_neg] at h0
    simp only [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, sub_zero] at h1
    exact hco.isUnit_of_dvd' h0 h1
  induction J with
  | zero => simp
  | succ J ih => rw [pow_succ]; exact ih.mul h1

/-- Non-vanishing: if the first `J + 1` divided derivatives of `q₂ A - p₂ B` vanish at the reduced
fraction `p₁/q₁`, then `q₁^J` divides the leading coefficient of the Wronskian of `A` and `B`. -/
theorem pow_dvd_leadingCoeff_wronskian {A B : ℤ[X]} {p₁ q₁ p₂ q₂ : ℤ} (hq₁ : q₁ ≠ 0)
    (hq₂ : q₂ ≠ 0) (hco : IsCoprime p₁ q₁) {J : ℕ}
    (hz : ∀ j ≤ J, aeval ((p₁ : ℚ) / q₁) (hasseDeriv j (C q₂ * A - C p₂ * B)) = 0) :
    q₁ ^ J ∣ (wronskian A B).leadingCoeff := by
  set φ := Int.castRingHom ℚ with hφ
  set r : ℚ := (p₁ : ℚ) / q₁ with hr
  set U : ℚ[X] := C (q₂ : ℚ) * A.map φ - C (p₂ : ℚ) * B.map φ with hU
  have hUmap : (C q₂ * A - C p₂ * B).map φ = U := by
    rw [hU, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C]
    rfl
  have hUdvd : (X - C r) ^ (J + 1) ∣ U := by
    rw [X_sub_C_pow_dvd_iff_hasseDeriv]
    intro j hj
    rw [← hUmap, hasseDeriv_map, eval_map, RingHom.ext_int φ (algebraMap ℤ ℚ),
      ← aeval_def]
    exact hz j (by omega)
  have hwr : (X - C r) ^ J ∣ C (q₂ : ℚ) * (wronskian A B).map φ := by
    have e : C (q₂ : ℚ) * (wronskian A B).map φ =
        U * derivative (B.map φ) - derivative U * B.map φ := by
      simp only [wronskian, hU, Polynomial.map_sub, Polynomial.map_mul, derivative_map,
        derivative_sub, derivative_C_mul]
      ring
    rw [e]
    exact dvd_sub (((pow_dvd_pow _ J.le_succ).trans hUdvd).mul_right _)
      ((pow_sub_one_dvd_derivative_of_pow_dvd hUdvd).mul_right _)
  have hq₂' : (q₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq₂
  rw [(isUnit_C.mpr hq₂'.isUnit).dvd_mul_left] at hwr
  set P : ℤ[X] := C q₁ * X - C p₁ with hP
  have hPmap : (P ^ J).map φ = C ((q₁ : ℚ) ^ J) * (X - C r) ^ J := by
    have h1 : P.map φ = C (q₁ : ℚ) * (X - C r) := by
      rw [mul_sub, ← C_mul, hr, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hq₁)]
      simp [hP, hφ]
    rw [Polynomial.map_pow, h1, mul_pow, C_pow]
  have hdvd : P ^ J ∣ wronskian A B := by
    refine (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      (isPrimitive_linear_pow hco J)).mpr ?_
    rw [← hφ, hPmap]
    exact (isUnit_C.mpr (pow_ne_zero J (Int.cast_ne_zero.mpr hq₁)).isUnit).mul_left_dvd.mpr hwr
  obtain ⟨Q, hQ⟩ := hdvd
  have hlead : P.leadingCoeff = q₁ := by
    rw [hP, sub_eq_add_neg, ← C_neg, leadingCoeff_linear hq₁]
  rw [hQ, leadingCoeff_mul, leadingCoeff_pow, hlead]
  exact dvd_mul_right _ _

/-- A crude bound for the divided derivatives of a polynomial with bounded coefficients. -/
private lemma norm_eval_hasseDeriv_le_of_coeff {P : ℂ[X]} {N : ℕ} {M R : ℝ} (hP : P.natDegree < N)
    (hc : ∀ i, ‖P.coeff i‖ ≤ M) (j : ℕ) {x : ℂ} (hx : ‖x‖ ≤ R) (hR : 1 ≤ R) :
    ‖(hasseDeriv j P).eval x‖ ≤ N * (2 ^ N * M * R ^ N) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hc 0)
  conv_lhs => rw [P.as_sum_range' N hP]
  rw [eval_hasseDeriv_sum_monomial]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ N * M * R ^ N) fun i hi => ?_).trans_eq (by simp)
  rw [Finset.mem_range] at hi
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have h1 : (Nat.choose i j : ℝ) ≤ 2 ^ N := by
    exact_mod_cast (Nat.choose_le_two_pow i j).trans (Nat.pow_le_pow_right two_pos hi.le)
  have h2 : ‖x‖ ^ (i - j) ≤ R ^ N :=
    (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (pow_le_pow_right₀ hR (by omega))
  exact mul_le_mul (mul_le_mul h1 (hc i) (norm_nonneg _) (by positivity)) h2 (by positivity)
    (by positivity)

/-- The Taylor expansion at `α` of the divided derivative of a polynomial divisible by
`(X - α)^k`. -/
private lemma norm_eval_hasseDeriv_le_of_taylor {W : ℂ[X]} {α x : ℂ} {N k : ℕ} {M : ℝ}
    (hW : W.natDegree < N) (hc : ∀ i, ‖W.coeff i‖ ≤ M) (hdvd : (X - C α) ^ k ∣ W) (j : ℕ)
    (hx : ‖x - α‖ ≤ 1) :
    ‖(hasseDeriv j W).eval x‖ ≤
      N * (2 ^ N * (N * (2 ^ N * M * (‖α‖ + 1) ^ N))) * ‖x - α‖ ^ (k - j) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hc 0)
  have hdeg : (taylor α (hasseDeriv j W)).natDegree < N := by
    rw [natDegree_taylor]
    exact ((natDegree_hasseDeriv_le _ _).trans (Nat.sub_le _ _)).trans_lt hW
  have hval : (hasseDeriv j W).eval x = (taylor α (hasseDeriv j W)).eval (x - α) := by
    rw [taylor_eval, sub_add_cancel]
  rw [hval, eval_eq_sum_range' hdeg]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _
    (2 ^ N * (N * (2 ^ N * M * (‖α‖ + 1) ^ N)) * ‖x - α‖ ^ (k - j)) fun i _ => ?_).trans_eq
    (by rw [Finset.card_range, nsmul_eq_mul]; ring)
  have hcomp : (hasseDeriv i (hasseDeriv j W)).eval α =
      (Nat.choose (i + j) i : ℂ) * (hasseDeriv (i + j) W).eval α := by
    have := LinearMap.congr_fun (hasseDeriv_comp (R := ℂ) i j) W
    rw [LinearMap.comp_apply, LinearMap.smul_apply] at this
    rw [this, eval_smul, nsmul_eq_mul]
  rw [taylor_coeff, hcomp, norm_mul, norm_mul, norm_pow]
  by_cases h1 : i + j < k
  · rw [(X_sub_C_pow_dvd_iff_hasseDeriv _ _ _).mp hdvd _ h1, norm_zero, mul_zero, zero_mul]
    positivity
  by_cases h2 : i + j < N
  swap
  · rw [hasseDeriv_eq_zero_of_lt_natDegree W _ (by omega), eval_zero, norm_zero, mul_zero,
      zero_mul]
    positivity
  have h3 : ‖(Nat.choose (i + j) i : ℂ)‖ ≤ 2 ^ N := by
    rw [Complex.norm_natCast]
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos h2.le)
  have h4 := norm_eval_hasseDeriv_le_of_coeff hW hc (i + j) (x := α) (R := ‖α‖ + 1)
    (by linarith) (by simp)
  have h5 : ‖x - α‖ ^ i ≤ ‖x - α‖ ^ (k - j) :=
    pow_le_pow_of_le_one (norm_nonneg _) hx (by omega)
  exact mul_le_mul (mul_le_mul h3 h4 (norm_nonneg _) (by positivity)) h5 (by positivity)
    (by positivity)

/-- `N² ≤ 8 · 2^N`. -/
private lemma sq_le_eight_mul_two_pow (N : ℕ) : N ^ 2 ≤ 8 * 2 ^ N := by
  have key : ∀ m, (m + 3) ^ 2 ≤ 8 * 2 ^ (m + 3) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      calc (m + 1 + 3) ^ 2 ≤ 2 * (m + 3) ^ 2 := by ring_nf; omega
        _ ≤ 2 * (8 * 2 ^ (m + 3)) := by omega
        _ = 8 * 2 ^ (m + 1 + 3) := by ring
  match N with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | m + 3 => exact key m

/-- The constants in the upper bound fit into `(8 (a + 2))^(N + 1)`. -/
private lemma pow_estimates (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (N : ℝ) ^ 2 * 4 ^ N * (a + 1) ^ (N + 1) ≤ (8 * (a + 2)) ^ (N + 1) ∧
      (N : ℝ) * 2 ^ N * (a + 1) ^ N ≤ (8 * (a + 2)) ^ (N + 1) := by
  have h1 : (N : ℝ) ^ 2 * 4 ^ N ≤ 8 ^ (N + 1) := by
    have h : (N : ℝ) ^ 2 ≤ 8 * 2 ^ N := by exact_mod_cast sq_le_eight_mul_two_pow N
    calc (N : ℝ) ^ 2 * 4 ^ N ≤ 8 * 2 ^ N * 4 ^ N := by gcongr
      _ = 8 ^ (N + 1) := by rw [mul_assoc, ← mul_pow, pow_succ']; norm_num
  have h2 : (N : ℝ) * 2 ^ N ≤ (N : ℝ) ^ 2 * 4 ^ N := by
    have h : (N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero N
    gcongr
    norm_num
  have h3 : (a + 1) ^ (N + 1) ≤ (a + 2) ^ (N + 1) := by gcongr; norm_num
  have h4 : (a + 1) ^ N ≤ (a + 2) ^ (N + 1) :=
    (pow_le_pow_right₀ (by linarith) N.le_succ).trans h3
  rw [mul_pow]
  exact ⟨mul_le_mul h1 h3 (by positivity) (by positivity),
    mul_le_mul (h2.trans h1) h4 (by positivity) (by positivity)⟩

/-- Upper bound for the divided derivatives of `A - r B` at `x₁` close to `α`, `r` close to `α`. -/
theorem norm_eval_hasseDeriv_le {α : ℂ} {N k : ℕ} {K : ℝ} {A B : ℤ[X]}
    (hA : A.natDegree < N) (hB : B.natDegree < N) (hcA : ∀ i, |(A.coeff i : ℝ)| ≤ K)
    (hcB : ∀ i, |(B.coeff i : ℝ)| ≤ K)
    (hdvd : (X - C α) ^ k ∣ A.map (Int.castRingHom ℂ) - C α * B.map (Int.castRingHom ℂ))
    (j : ℕ) {x r : ℂ} (hx : ‖x - α‖ ≤ 1) :
    ‖(hasseDeriv j (A.map (Int.castRingHom ℂ) - C r * B.map (Int.castRingHom ℂ))).eval x‖ ≤
      K * (8 * (‖α‖ + 2)) ^ (N + 1) * (‖x - α‖ ^ (k - j) + ‖r - α‖) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hcA 0)
  set a := A.map (Int.castRingHom ℂ) with ha
  set b := B.map (Int.castRingHom ℂ) with hb
  set W := a - C α * b with hW
  have hca : ∀ i, ‖a.coeff i‖ ≤ K := fun i => by
    rw [ha, coeff_map, eq_intCast, Complex.norm_intCast]; exact hcA i
  have hcb : ∀ i, ‖b.coeff i‖ ≤ K := fun i => by
    rw [hb, coeff_map, eq_intCast, Complex.norm_intCast]; exact hcB i
  have hbd : b.natDegree < N := natDegree_map_le.trans_lt hB
  have hWd : W.natDegree < N :=
    (natDegree_sub_le _ _).trans_lt
      (max_lt (natDegree_map_le.trans_lt hA) ((natDegree_C_mul_le _ _).trans_lt hbd))
  have hcW : ∀ i, ‖W.coeff i‖ ≤ K * (‖α‖ + 1) := fun i => by
    rw [hW, coeff_sub, coeff_C_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul_of_nonneg_left (hcb i) (norm_nonneg α)
    linarith [hca i]
  have hxn : ‖x‖ ≤ ‖α‖ + 1 := by
    have := norm_le_norm_add_norm_sub α x
    rw [norm_sub_rev] at this
    linarith
  have e : a - C r * b = W - C (r - α) * b := by rw [hW, C_sub]; ring
  rw [e, map_sub, C_mul', map_smul, eval_sub, eval_smul, smul_eq_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h1 := norm_eval_hasseDeriv_le_of_coeff hbd hcb j hxn (by simp)
  have h2 := norm_eval_hasseDeriv_le_of_taylor hWd hcW hdvd j hx
  obtain ⟨g1, g2⟩ := pow_estimates N (norm_nonneg α)
  rw [mul_add]
  refine add_le_add (h2.trans ?_) ?_
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left g1 hK)
    rw [show (4 : ℝ) ^ N = 2 ^ N * 2 ^ N by rw [← mul_pow]; norm_num]
    ring
  · rw [mul_comm (_ * _ ^ _)]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (norm_nonneg _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left g2 hK)
    ring

/-- A bound `T⁵ ≤ D^(5l) / q^m` with `m ≥ 3l` and `q ≥ (2D)²` gives `T ≤ 2^(-l)`. -/
private lemma le_half_pow {T D q : ℝ} {l m : ℕ} (hD : 1 ≤ D) (hq : (2 * D) ^ 2 ≤ q)
    (hm : 3 * l ≤ m) (hT : T ^ 5 ≤ D ^ (5 * l) / q ^ m) : T ≤ (1 / 2) ^ l := by
  have hq1 : 1 ≤ q := le_trans (one_le_pow₀ (by linarith)) hq
  have : 0 < q := by linarith
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) (hT.trans ?_)
  have h1 : (2 * D) ^ (5 * l) ≤ q ^ m :=
    calc (2 * D) ^ (5 * l) ≤ (2 * D) ^ (2 * (3 * l)) :=
          pow_le_pow_right₀ (by linarith) (by omega)
      _ = ((2 * D) ^ 2) ^ (3 * l) := pow_mul _ _ _
      _ ≤ q ^ (3 * l) := pow_le_pow_left₀ (by positivity) hq _
      _ ≤ q ^ m := pow_le_pow_right₀ hq1 hm
  rw [← pow_mul, mul_comm l 5, div_pow, one_pow, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul, ← mul_pow, mul_comm D]
  exact h1

/-- The constants of the two terms fit into `(c₂ C⁵)^(5l)`. -/
private lemma pow_mul_pow_le {c₂ C : ℝ} (hc : 1 ≤ c₂) (hC : 1 ≤ C) {l e : ℕ} (he : e ≤ 25 * l) :
    c₂ ^ (5 * l) * C ^ e ≤ (c₂ * C ^ 5) ^ (5 * l) := by
  rw [mul_pow, ← pow_mul C, show 5 * (5 * l) = 25 * l by ring]
  gcongr

/-- The first term of `numeric_contradiction`. -/
private lemma numeric_term_one {n l j : ℕ} (hn : 3 ≤ n) (hl : 20 ≤ l) (hj : 20 * j ≤ l)
    {c₂ C q₁ q₂ : ℝ} (hc : 1 ≤ c₂) (hC : 1 ≤ C) (hq : (2 * (c₂ * C ^ 5)) ^ 2 ≤ q₁)
    (hq₂ : 0 < q₂) (h2 : q₂ ^ 5 < q₁ ^ (8 * n * (l + 1))) :
    c₂ ^ l * (C / q₁ ^ n) ^ (5 * l - j) * (q₁ ^ (3 * n * l) * q₂) ≤ (1 / 2) ^ l := by
  set D : ℝ := c₂ * C ^ 5
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hC)
  have hq1 : 1 ≤ q₁ := le_trans (one_le_pow₀ (by linarith)) hq
  have : 0 < q₁ := by linarith
  refine le_half_pow hD1 hq (m := 4 * l) (by omega) ?_
  have hexp : 8 * n * (l + 1) + 15 * n * l + 4 * l ≤ 5 * n * (5 * l - j) := by
    have hjl : j ≤ 5 * l := by omega
    zify [hjl]
    have h20 : (20 : ℤ) * j ≤ l := by exact_mod_cast hj
    have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
    have hl' : (20 : ℤ) ≤ l := by exact_mod_cast hl
    nlinarith [mul_le_mul_of_nonneg_left h20 (show (0 : ℤ) ≤ n by positivity),
      mul_le_mul_of_nonneg_left hl' (show (0 : ℤ) ≤ n by positivity),
      mul_le_mul_of_nonneg_right hn' (show (0 : ℤ) ≤ l by positivity)]
  have e : (c₂ ^ l * (C / q₁ ^ n) ^ (5 * l - j) * (q₁ ^ (3 * n * l) * q₂)) ^ 5 =
      c₂ ^ (5 * l) * C ^ ((5 * l - j) * 5) * (q₂ ^ 5 * q₁ ^ (15 * n * l)) /
        q₁ ^ (5 * n * (5 * l - j)) := by
    rw [div_pow, ← pow_mul q₁ n, show 5 * n * (5 * l - j) = n * (5 * l - j) * 5 by ring,
      show 15 * n * l = 3 * n * l * 5 by ring, show 5 * l = l * 5 by ring,
      pow_mul c₂, pow_mul C, pow_mul q₁ (3 * n * l), pow_mul q₁ (n * _)]
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : q₂ ^ 5 * q₁ ^ (15 * n * l) * q₁ ^ (4 * l) ≤ q₁ ^ (5 * n * (5 * l - j)) :=
    calc q₂ ^ 5 * q₁ ^ (15 * n * l) * q₁ ^ (4 * l)
        ≤ q₁ ^ (8 * n * (l + 1)) * q₁ ^ (15 * n * l) * q₁ ^ (4 * l) := by gcongr
      _ = q₁ ^ (8 * n * (l + 1) + 15 * n * l + 4 * l) := by rw [pow_add, pow_add]
      _ ≤ q₁ ^ (5 * n * (5 * l - j)) := pow_le_pow_right₀ hq1 hexp
  rw [mul_assoc]
  exact mul_le_mul (pow_mul_pow_le hc hC (by omega)) h3 (by positivity) (by positivity)

/-- The second term of `numeric_contradiction`. -/
private lemma numeric_term_two {n l : ℕ} (hn : 3 ≤ n) (hl : 20 ≤ l)
    {c₂ C q₁ q₂ : ℝ} (hc : 1 ≤ c₂) (hC : 1 ≤ C) (hq : (2 * (c₂ * C ^ 5)) ^ 2 ≤ q₁)
    (hq₂ : 0 < q₂) (h1 : q₁ ^ (8 * n * l) ≤ q₂ ^ 5) :
    c₂ ^ l * (C / q₂ ^ n) * (q₁ ^ (3 * n * l) * q₂) ≤ (1 / 2) ^ l := by
  set D : ℝ := c₂ * C ^ 5
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hC)
  have hq1 : 1 ≤ q₁ := le_trans (one_le_pow₀ (by linarith)) hq
  have : 0 < q₁ := by linarith
  refine le_half_pow hD1 hq (m := 3 * l) le_rfl ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hexp : 15 * (m + 1) * l + 3 * l ≤ 8 * (m + 1) * l * m := by
    have hm : 2 ≤ m := by omega
    nlinarith [Nat.mul_le_mul_left (8 * (m + 1) * l) hm]
  have e : (c₂ ^ l * (C / q₂ ^ (m + 1)) * (q₁ ^ (3 * (m + 1) * l) * q₂)) ^ 5 =
      c₂ ^ (5 * l) * C ^ 5 * q₁ ^ (15 * (m + 1) * l) / (q₂ ^ 5) ^ m := by
    have h1 : c₂ ^ l * (C / q₂ ^ (m + 1)) * (q₁ ^ (3 * (m + 1) * l) * q₂) =
        c₂ ^ l * C * q₁ ^ (3 * (m + 1) * l) / q₂ ^ m := by
      rw [pow_succ q₂]
      field_simp
    rw [h1, div_pow, ← pow_mul q₂, ← pow_mul q₂, mul_comm m 5,
      show 15 * (m + 1) * l = 3 * (m + 1) * l * 5 by ring, show 5 * l = l * 5 by ring,
      pow_mul c₂, pow_mul q₁ (3 * (m + 1) * l)]
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : q₁ ^ (15 * (m + 1) * l) * q₁ ^ (3 * l) ≤ (q₂ ^ 5) ^ m :=
    calc q₁ ^ (15 * (m + 1) * l) * q₁ ^ (3 * l)
        = q₁ ^ (15 * (m + 1) * l + 3 * l) := (pow_add _ _ _).symm
      _ ≤ q₁ ^ (8 * (m + 1) * l * m) := pow_le_pow_right₀ hq1 hexp
      _ = (q₁ ^ (8 * (m + 1) * l)) ^ m := pow_mul _ _ _
      _ ≤ (q₂ ^ 5) ^ m := pow_le_pow_left₀ (by positivity) h1 _
  rw [mul_assoc]
  exact mul_le_mul (pow_mul_pow_le hc hC (by omega)) h3 (by positivity) (by positivity)

/-- The numerical contradiction at the end of the proof of Thue's theorem. -/
theorem numeric_contradiction {n l j : ℕ} (hn : 3 ≤ n) (hl : 20 ≤ l) (hj : 20 * j ≤ l)
    {c₂ C q₁ q₂ : ℝ} (hc : 1 ≤ c₂) (hC : 1 ≤ C) (hq : (2 * c₂ * C ^ 5) ^ 2 ≤ q₁) (hq₂ : 0 < q₂)
    (h1 : q₁ ^ (8 * n * l) ≤ q₂ ^ 5) (h2 : q₂ ^ 5 < q₁ ^ (8 * n * (l + 1))) :
    c₂ ^ l * ((C / q₁ ^ n) ^ (5 * l - j) + C / q₂ ^ n) * (q₁ ^ (3 * n * l) * q₂) < 1 := by
  have hq' : (2 * (c₂ * C ^ 5)) ^ 2 ≤ q₁ := by rw [← mul_assoc]; exact hq
  have T1 := numeric_term_one hn hl hj hc hC hq' hq₂ h2
  have T2 := numeric_term_two hn hl hc hC hq' hq₂ h1
  have hhalf : ((1 : ℝ) / 2) ^ l < 1 / 2 :=
    calc ((1 : ℝ) / 2) ^ l < (1 / 2) ^ 1 :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  rw [mul_add, add_mul]
  linarith

/-- An infinite set of approximations contains pairs with arbitrarily large denominators. -/
private lemma exists_good_pair {α : ℂ} {C : ℝ} {S : Set (ℤ × ℤ)} (hS : S.Infinite)
    (hpos : ∀ x ∈ S, 0 < x.2) (hle : ∀ x ∈ S, ‖(x.1 : ℂ) - α * x.2‖ ≤ C) (B : ℤ) :
    ∃ x ∈ S, B ≤ x.2 := by
  by_contra hcon
  push Not at hcon
  set M : ℤ := ⌈C + ‖α‖ * B⌉ with hM
  refine hS (((Set.finite_Icc (-M) M).prod (Set.finite_Ioo 0 B)).subset fun x hx => ?_)
  have h2 := hpos x hx
  have h3 := hcon x hx
  refine ⟨?_, h2, h3⟩
  have h4 : ‖α * (x.2 : ℂ)‖ ≤ ‖α‖ * B := by
    rw [norm_mul, Complex.norm_intCast, abs_of_pos (Int.cast_pos.mpr h2)]
    exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr h3.le) (norm_nonneg _)
  have h5 : |(x.1 : ℝ)| ≤ C + ‖α‖ * B := by
    rw [← Complex.norm_intCast]
    have := norm_le_norm_add_norm_sub' (x.1 : ℂ) (α * x.2)
    linarith [hle x hx]
  have h6 : |x.1| ≤ M := by
    have : |(x.1 : ℝ)| ≤ M := h5.trans (by rw [hM]; exact Int.le_ceil _)
    exact_mod_cast this
  exact abs_le.mp h6

/-- The exponent `l` with `q₂⁵ ≈ q₁^(8nl)`. -/
private lemma exists_l {n q₁ q₂ : ℕ} (hn : n ≠ 0) (h1 : 2 ≤ q₁) (h2 : q₁ ^ (32 * n) ≤ q₂) :
    ∃ l : ℕ, 20 ≤ l ∧ q₁ ^ (8 * n * l) ≤ q₂ ^ 5 ∧ q₂ ^ 5 < q₁ ^ (8 * n * (l + 1)) := by
  set b := q₁ ^ (8 * n) with hb
  have hb1 : 1 < b := Nat.one_lt_pow (by omega) (by omega)
  have hq₂ : q₂ ^ 5 ≠ 0 :=
    pow_ne_zero _ ((pow_pos (by omega : 0 < q₁) _).trans_le h2).ne'
  refine ⟨Nat.log b (q₂ ^ 5), ?_, ?_, ?_⟩
  · refine Nat.le_log_of_pow_le hb1 ?_
    calc b ^ 20 = (q₁ ^ (32 * n)) ^ 5 := by
          rw [hb, ← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ q₂ ^ 5 := Nat.pow_le_pow_left h2 5
  · rw [pow_mul]; exact Nat.pow_log_le_self b hq₂
  · rw [pow_mul]; exact Nat.lt_pow_succ_log_self hb1 _

/-- The coefficients of a product of integer polynomials. -/
private lemma abs_coeff_mul_le {P Q : ℤ[X]} {N k : ℕ} {K L : ℝ} (hP : P.natDegree < N)
    (hcP : ∀ i, |(P.coeff i : ℝ)| ≤ K) (hcQ : ∀ i, |(Q.coeff i : ℝ)| ≤ L) :
    |((P * Q).coeff k : ℝ)| ≤ N * (K * L) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hcP 0)
  have hL : 0 ≤ L := (abs_nonneg _).trans (hcQ 0)
  have e : (P * Q).coeff k = ∑ i ∈ Finset.range N, (monomial i (P.coeff i) * Q).coeff k := by
    conv_lhs => rw [P.as_sum_range' N hP]
    rw [Finset.sum_mul, finsetSum_coeff]
  rw [e, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (K * L) fun i _ => ?_).trans_eq (by simp)
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul', Int.cast_mul, abs_mul]
  refine mul_le_mul (hcP i) ?_ (abs_nonneg _) hK
  split_ifs
  · exact hcQ _
  · simpa using hL

/-- The coefficients of the derivative of an integer polynomial of degree `< N`. -/
private lemma abs_coeff_derivative_le {P : ℤ[X]} {N : ℕ} {K : ℝ} (hP : P.natDegree < N)
    (hcP : ∀ i, |(P.coeff i : ℝ)| ≤ K) (i : ℕ) :
    |((derivative P).coeff i : ℝ)| ≤ K * N := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hcP 0)
  rw [coeff_derivative]
  by_cases hi : i + 1 < N
  · have h1 : |(i : ℝ) + 1| ≤ N := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hi.le
    push_cast
    rw [abs_mul]
    exact mul_le_mul (hcP _) h1 (abs_nonneg _) hK
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, Int.cast_zero, abs_zero]
    positivity

/-- The coefficients of the Wronskian of the auxiliary polynomials. -/
private lemma abs_coeff_wronskian_le {A B : ℤ[X]} {N : ℕ} {K : ℝ} (hA : A.natDegree < N)
    (hB : B.natDegree < N) (hcA : ∀ i, |(A.coeff i : ℝ)| ≤ K)
    (hcB : ∀ i, |(B.coeff i : ℝ)| ≤ K) (k : ℕ) :
    |((wronskian A B).coeff k : ℝ)| ≤ 2 * (N : ℝ) ^ 2 * K ^ 2 := by
  have h1 := abs_coeff_mul_le (k := k) hA hcA (abs_coeff_derivative_le hB hcB)
  have h2 := abs_coeff_mul_le (k := k) hB hcB (abs_coeff_derivative_le hA hcA)
  rw [wronskian, mul_comm (derivative A), coeff_sub, Int.cast_sub]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- `18 n² l² ≤ (36 n²)^l` for `l ≥ 2`. -/
private lemma eighteen_mul_le_pow (n : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    18 * n ^ 2 * l ^ 2 ≤ (36 * n ^ 2) ^ l := by
  have h1 : l ^ 2 ≤ 4 ^ l := by
    have := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := l)).le 2
    rwa [← pow_mul, mul_comm, pow_mul] at this
  have h2 : 18 ≤ 9 ^ l :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 9) hl)
  have h3 : n ^ 2 ≤ (n ^ 2) ^ l := Nat.le_self_pow (by omega) _
  calc 18 * n ^ 2 * l ^ 2 ≤ 9 ^ l * (n ^ 2) ^ l * 4 ^ l :=
        Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h1
    _ = (36 * n ^ 2) ^ l := by rw [← mul_pow, ← mul_pow]; congr 1; ring

/-- One of the first `l/20 + 1` divided derivatives of `q₂ A - p₂ B` does not vanish at
`p₁/q₁`. -/
private lemma exists_nonvanishing {A B : ℤ[X]} {n l : ℕ} (hn : n ≠ 0) (hl : 20 ≤ l) {c : ℝ}
    (hc : 1 ≤ c) (hA : A.natDegree < 3 * n * l) (hB : B.natDegree < 3 * n * l)
    (hcA : ∀ i, |(A.coeff i : ℝ)| ≤ c ^ l) (hcB : ∀ i, |(B.coeff i : ℝ)| ≤ c ^ l)
    (hw : wronskian A B ≠ 0) {p₁ q₁ p₂ q₂ : ℤ} (hq₁ : 0 < q₁) (hq₂ : q₂ ≠ 0)
    (hco : IsCoprime p₁ q₁) (hbig : (36 * (n : ℝ) ^ 2 * c ^ 2) ^ 40 < q₁) :
    ∃ j, 20 * j ≤ l ∧
      aeval ((p₁ : ℚ) / q₁) (hasseDeriv j (C q₂ * A - C p₂ * B)) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set J := l / 20
  set c₃ : ℝ := 36 * (n : ℝ) ^ 2 * c ^ 2
  have hdvd := pow_dvd_leadingCoeff_wronskian hq₁.ne' hq₂ hco (J := J) (A := A) (B := B)
    (p₂ := p₂) fun j hj => hcon j (by omega)
  have hlead : (wronskian A B).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hw
  have h1 : q₁ ^ J ≤ |(wronskian A B).leadingCoeff| :=
    Int.le_of_dvd (abs_pos.mpr hlead) ((dvd_abs _ _).mpr hdvd)
  have h2 : |((wronskian A B).leadingCoeff : ℝ)| ≤ c₃ ^ l := by
    refine (abs_coeff_wronskian_le hA hB hcA hcB _).trans ?_
    have h3 : (18 * (n : ℝ) ^ 2 * (l : ℝ) ^ 2) ≤ (36 * (n : ℝ) ^ 2) ^ l := by
      exact_mod_cast eighteen_mul_le_pow n (by omega : 2 ≤ l)
    calc 2 * (((3 * n * l : ℕ)) : ℝ) ^ 2 * (c ^ l) ^ 2
        = (18 * (n : ℝ) ^ 2 * (l : ℝ) ^ 2) * (c ^ 2) ^ l := by
          rw [← pow_mul, ← pow_mul, mul_comm l 2]; push_cast; ring
      _ ≤ (36 * (n : ℝ) ^ 2) ^ l * (c ^ 2) ^ l := by gcongr
      _ = c₃ ^ l := (mul_pow _ _ _).symm
  have hc₃1 : 1 ≤ c₃ := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ this)) (one_le_pow₀ hc)
  have h4 : (q₁ : ℝ) ^ J ≤ (c₃ ^ 40) ^ J := by
    have h5 : (q₁ : ℝ) ^ J ≤ |((wronskian A B).leadingCoeff : ℝ)| := by exact_mod_cast h1
    refine (h5.trans h2).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hc₃1 (by omega)
  have h6 : (q₁ : ℝ) ≤ c₃ ^ 40 :=
    le_of_pow_le_pow_left₀ (by omega) (by positivity) h4
  exact absurd hbig h6.not_gt

/-- A nonzero value of an integer polynomial of degree `≤ N` at `p/q` is at least `q^(-N)`. -/
private lemma lower_bound {F : ℤ[X]} {N : ℕ} (hF : F.natDegree ≤ N) {p q : ℤ} (hq : 0 < q)
    (h : aeval ((p : ℚ) / q) F ≠ 0) :
    1 ≤ ‖(F.map (Int.castRingHom ℂ)).eval ((p : ℂ) / q)‖ * (q : ℝ) ^ N := by
  set z : ℤ := ∑ i ∈ Finset.range (N + 1), F.coeff i * p ^ i * q ^ (N - i) with hz
  have key : ∀ (K : Type) [Field K] [CharZero K],
      (z : K) = (q : K) ^ N * (F.map (Int.castRingHom K)).eval ((p : K) / q) := by
    intro K _ _
    have _ : (q : K) ≠ 0 := Int.cast_ne_zero.mpr hq.ne'
    rw [eval_eq_sum_range' (n := N + 1) (natDegree_map_le.trans_lt (by omega)), Finset.mul_sum,
      hz, Int.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    have e : (q : K) ^ N = q ^ i * q ^ (N - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [e, coeff_map, eq_intCast, div_pow]
    push_cast
    field_simp
  have hz0 : z ≠ 0 := by
    intro h0
    have h1 := key ℚ
    rw [h0, Int.cast_zero, eq_comm, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact pow_ne_zero N (Int.cast_ne_zero.mpr hq.ne') h1
    · rw [eval_map, RingHom.ext_int (Int.castRingHom ℚ) (algebraMap ℤ ℚ), ← aeval_def] at h1
      exact h h1
  have h1 : (1 : ℝ) ≤ ‖(z : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hz0
  rw [key ℂ, norm_mul, norm_pow, Complex.norm_intCast,
    abs_of_pos (Int.cast_pos.mpr hq : (0 : ℝ) < q), mul_comm] at h1
  exact h1

/-- A good approximation `p/q` of `α`, as a distance in `ℂ`. -/
private lemma norm_div_sub_le {α : ℂ} {C : ℝ} {p q : ℤ} {n : ℕ} (hn : n ≠ 0) (hq : 0 < q)
    (h : ‖(p : ℂ) - α * q‖ ≤ C / (q : ℝ) ^ (n - 1)) :
    ‖(p : ℂ) / q - α‖ ≤ C / (q : ℝ) ^ n := by
  have hq' : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq.ne'
  have hqr : (0 : ℝ) < q := Int.cast_pos.mpr hq
  have e : (p : ℂ) / q - α = ((p : ℂ) - α * q) / q := by field_simp
  have e2 : (q : ℝ) ^ n = q ^ (n - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  rw [e, norm_div, Complex.norm_intCast, abs_of_pos hqr, e2, ← div_div]
  exact div_le_div_of_nonneg_right h hqr.le

/-- The two approximations, the auxiliary polynomials and a nonvanishing derivative are
incompatible. -/
private lemma false_of_nonvanishing {α : ℂ} {A B : ℤ[X]} {n l j : ℕ} (hn : 3 ≤ n)
    (hl : 20 ≤ l) (hj : 20 * j ≤ l) {c C : ℝ} (hc : 1 ≤ c) (hC : 1 ≤ C)
    (hA : A.natDegree < 3 * n * l) (hB : B.natDegree < 3 * n * l)
    (hcA : ∀ i, |(A.coeff i : ℝ)| ≤ c ^ l) (hcB : ∀ i, |(B.coeff i : ℝ)| ≤ c ^ l)
    (hdvd : (X - Polynomial.C α) ^ (5 * l) ∣
      A.map (Int.castRingHom ℂ) - Polynomial.C α * B.map (Int.castRingHom ℂ))
    {p₁ q₁ p₂ q₂ : ℤ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hq : (2 * (c * (8 * (‖α‖ + 2)) ^ (3 * n + 1)) * C ^ 5) ^ 2 ≤ (q₁ : ℝ))
    (hCq : C ≤ (q₁ : ℝ))
    (ha₁ : ‖(p₁ : ℂ) / q₁ - α‖ ≤ C / (q₁ : ℝ) ^ n)
    (ha₂ : ‖(p₂ : ℂ) / q₂ - α‖ ≤ C / (q₂ : ℝ) ^ n)
    (h1 : (q₁ : ℝ) ^ (8 * n * l) ≤ (q₂ : ℝ) ^ 5)
    (h2 : (q₂ : ℝ) ^ 5 < (q₁ : ℝ) ^ (8 * n * (l + 1)))
    (hne : aeval ((p₁ : ℚ) / q₁) (hasseDeriv j (Polynomial.C q₂ * A - Polynomial.C p₂ * B)) ≠ 0) :
    False := by
  set F := hasseDeriv j (Polynomial.C q₂ * A - Polynomial.C p₂ * B) with hF
  set N := 3 * n * l with hN
  set x : ℂ := (p₁ : ℂ) / q₁
  set r : ℂ := (p₂ : ℂ) / q₂ with hr
  set c₂ : ℝ := c * (8 * (‖α‖ + 2)) ^ (3 * n + 1) with hc₂
  have : (0 : ℝ) < q₁ := Int.cast_pos.mpr hq₁
  have hq₂r : (0 : ℝ) < q₂ := Int.cast_pos.mpr hq₂
  have h8 : 1 ≤ 8 * (‖α‖ + 2) := by have := norm_nonneg α; linarith
  have hFdeg : F.natDegree ≤ N := by
    refine (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans ?_)
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hA.le)
      ((natDegree_C_mul_le _ _).trans hB.le))
  have hlow := lower_bound hFdeg hq₁ hne
  have hFmap : F.map (Int.castRingHom ℂ) = (q₂ : ℂ) •
      hasseDeriv j (A.map (Int.castRingHom ℂ) - Polynomial.C r * B.map (Int.castRingHom ℂ)) := by
    have hq₂c : (q₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq₂.ne'
    rw [hF, ← hasseDeriv_map, ← map_smul, smul_sub, ← C_mul', ← C_mul', ← mul_assoc,
      ← C_mul, hr, mul_div_cancel₀ _ hq₂c, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_mul, map_C, map_C, eq_intCast, eq_intCast]
  have hxα : ‖x - α‖ ≤ 1 :=
    ha₁.trans (div_le_one_of_le₀ (hCq.trans (le_self_pow₀
      (by exact_mod_cast Int.add_one_le_of_lt hq₁) (by omega))) (by positivity))
  have hup := norm_eval_hasseDeriv_le hA hB hcA hcB hdvd j (x := x) (r := r) hxα
  have hK : c ^ l * (8 * (‖α‖ + 2)) ^ (N + 1) ≤ c₂ ^ l := by
    rw [hc₂, mul_pow c, ← pow_mul]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h8 ?_) (by positivity)
    rw [hN, add_mul, one_mul]
    omega
  have hsum : ‖x - α‖ ^ (5 * l - j) + ‖r - α‖ ≤
      (C / (q₁ : ℝ) ^ n) ^ (5 * l - j) + C / (q₂ : ℝ) ^ n :=
    add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha₁ _) ha₂
  have hD := hup.trans (mul_le_mul hK hsum (by positivity) (by positivity))
  have hfin := numeric_contradiction hn hl hj (c₂ := c₂) (C := C) (q₁ := q₁) (q₂ := q₂)
    (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ h8)) hC hq hq₂r h1 h2
  rw [hFmap, eval_smul, smul_eq_mul, norm_mul, Complex.norm_intCast, abs_of_pos hq₂r] at hlow
  have := mul_le_mul_of_nonneg_right hD (show (0 : ℝ) ≤ (q₁ : ℝ) ^ N * q₂ by positivity)
  refine absurd (hlow.trans (le_trans (le_of_eq ?_) this)) hfin.not_ge
  ring

/-- **Thue's theorem**: rational approximations of an algebraic integer of degree `n ≥ 3`. -/
theorem thue_approx {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) (h3 : 3 ≤ h.natDegree)
    {α : ℂ} (hα : aeval α h = 0) (C : ℝ) :
    {x : ℤ × ℤ | 0 < x.2 ∧ IsCoprime x.1 x.2 ∧
      ‖(x.1 : ℂ) - α * x.2‖ ≤ C / (x.2 : ℝ) ^ (h.natDegree - 1)}.Finite := by
  set n := h.natDegree with hndef
  set C' : ℝ := max C 1
  have hC1 : 1 ≤ C' := le_max_right _ _
  set S : Set (ℤ × ℤ) := {x | 0 < x.2 ∧ IsCoprime x.1 x.2 ∧
    ‖(x.1 : ℂ) - α * x.2‖ ≤ C' / (x.2 : ℝ) ^ (n - 1)}
  have hsub : {x : ℤ × ℤ | 0 < x.2 ∧ IsCoprime x.1 x.2 ∧
      ‖(x.1 : ℂ) - α * x.2‖ ≤ C / (x.2 : ℝ) ^ (n - 1)} ⊆ S := by
    rintro x ⟨h1, h2, h4⟩
    have : (0 : ℝ) < x.2 := Int.cast_pos.mpr h1
    exact ⟨h1, h2, h4.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  refine Set.Finite.subset (Set.not_infinite.mp fun hS => ?_) hsub
  have hle : ∀ x ∈ S, ‖(x.1 : ℂ) - α * x.2‖ ≤ C' := fun x hx =>
    hx.2.2.trans (div_le_self (by positivity)
      (one_le_pow₀ (by exact_mod_cast Int.add_one_le_of_lt hx.1)))
  have hpair := exists_good_pair hS (fun x hx => hx.1) hle
  obtain ⟨c, hc, haux⟩ := exists_aux_polynomials hm (by omega) hα
  set c₂ : ℝ := c * (8 * (‖α‖ + 2)) ^ (3 * n + 1)
  set c₃ : ℝ := 36 * (n : ℝ) ^ 2 * c ^ 2
  set D : ℝ := 2 * c₂ * c₃ * C' ^ 5 with hD
  have hc₂1 : 1 ≤ c₂ := by
    have := norm_nonneg α
    exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (by linarith))
  have hc₃1 : 1 ≤ c₃ := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ this)) (one_le_pow₀ hc)
  have hC5 : C' ≤ C' ^ 5 := le_self_pow₀ hC1 (by norm_num)
  have hC51 : 1 ≤ C' ^ 5 := hC1.trans hC5
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by linarith) hc₃1) hC51
  have hD2 : 2 * c₂ * C' ^ 5 ≤ D := by
    rw [hD]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hc₃1)
      (by positivity)
  have hD3 : c₃ ≤ D := by
    rw [hD, mul_right_comm]
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by linarith) hC51)
  have hD4 : C' ≤ D :=
    hC5.trans (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by linarith) hc₃1))
  obtain ⟨⟨p₁, q₁⟩, hx₁, hq₁big⟩ := hpair (⌈D ^ 40⌉ + 2)
  dsimp only at hq₁big
  have hq₁D : D ^ 40 < (q₁ : ℝ) := by
    have h1 : ((⌈D ^ 40⌉ + 2 : ℤ) : ℝ) ≤ q₁ := Int.cast_le.mpr hq₁big
    push_cast at h1
    linarith [Int.le_ceil (D ^ 40)]
  have hq₁2 : 2 ≤ q₁ := by
    have : 0 ≤ ⌈D ^ 40⌉ := Int.ceil_nonneg (by positivity)
    omega
  obtain ⟨⟨p₂, q₂⟩, hx₂, hq₂big⟩ := hpair (q₁ ^ (32 * n))
  dsimp only at hq₂big
  have hq₁0 : 0 < q₁ := by omega
  have hq₂0 : 0 < q₂ := hx₂.1
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hq₁0.le
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hq₂0.le
  obtain ⟨l, hl, h1, h2⟩ := exists_l (n := n) (q₁ := a) (q₂ := b) (by omega)
    (by exact_mod_cast hq₁2) (by exact_mod_cast hq₂big)
  obtain ⟨A, B, hAB, hA, hB, hcA, hcB, hdvd⟩ := haux l (by omega)
  have hw : wronskian A B ≠ 0 :=
    wronskian_ne_zero hm hirr (by omega) hα hAB (k := 5 * l)
      (hA.trans_le (by rw [← hndef, mul_right_comm]; exact Nat.mul_le_mul_right n (by omega)))
      (hB.trans_le (by rw [← hndef, mul_right_comm]; exact Nat.mul_le_mul_right n (by omega)))
      hdvd
  have hDle : D ≤ D ^ 40 := le_self_pow₀ hD1 (by norm_num)
  obtain ⟨j, hj, hne⟩ := exists_nonvanishing (n := n) (by omega) hl hc hA hB hcA hcB hw
    (p₂ := p₂) hq₁0 hq₂0.ne' hx₁.2.1
    ((pow_le_pow_left₀ (by positivity) hD3 40).trans_lt hq₁D)
  have hq : (2 * c₂ * C' ^ 5) ^ 2 ≤ ((a : ℤ) : ℝ) :=
    ((pow_le_pow_left₀ (by positivity) hD2 2).trans
      (pow_le_pow_right₀ hD1 (by norm_num))).trans hq₁D.le
  exact false_of_nonvanishing h3 hl hj hc hC1 hA hB hcA hcB hdvd hq₁0 hq₂0 hq
    (hD4.trans (hDle.trans hq₁D.le)) (norm_div_sub_le (by omega) hq₁0 hx₁.2.2)
    (norm_div_sub_le (by omega) hq₂0 hx₂.2.2) (by exact_mod_cast h1) (by exact_mod_cast h2) hne

end TP
