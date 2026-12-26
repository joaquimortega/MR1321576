/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField

/-!
# The factor `y + θ` of `y² - θ²` is an `s`-th power, up to finitely many factors

See `blueprint/M18_Mordell.md`.
-/

public section

namespace TP

open NumberField IsDedekindDomain HeightOneSpectrum

section

variable {K : Type} [Field K] [NumberField K]

/-- An algebraic integer has `v`-adic valuation at most `1`. -/
private lemma valuation_le_one_of_isIntegral (v : HeightOneSpectrum (𝓞 K)) {x : K}
    (hx : IsIntegral ℤ x) : v.valuation K x ≤ 1 :=
  v.valuation_le_one (K := K) (⟨x, hx⟩ : 𝓞 K)

/-- The local step: at a prime where `P - Q` and `k` are units, `v P` is an `s`-th power. -/
private lemma exists_valuation_eq_pow (v : HeightOneSpectrum (𝓞 K)) {P Q k D : K} {s : ℕ}
    (hP : IsIntegral ℤ P) (hQ : IsIntegral ℤ Q) (hPQ : v.valuation K (P - Q) = 1)
    (hk : v.valuation K k = 1) (h : P * Q = k * D ^ s) (hD : D ≠ 0) :
    ∃ z : Kˣ, v.valuation K P = v.valuation K (z : K) ^ s := by
  have hP1 := valuation_le_one_of_isIntegral v hP
  have hQ1 := valuation_le_one_of_isIntegral v hQ
  have hmax : 1 ≤ max (v.valuation K P) (v.valuation K Q) :=
    hPQ ▸ Valuation.map_sub (v.valuation K) P Q
  rcases le_max_iff.mp hmax with h1 | h1
  · exact ⟨1, by simp [le_antisymm hP1 h1]⟩
  · refine ⟨Units.mk0 D hD, ?_⟩
    have := congr(v.valuation K $h)
    rwa [map_mul, map_mul, le_antisymm hQ1 h1, hk, mul_one, one_mul, map_pow] at this

/-- Elements whose valuations outside the finite set `S` are `s`-th powers are `s`-th powers
up to finitely many factors. -/
private lemma exists_finset_eq_mul_pow_of_valuation {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) {s : ℕ} (hs : s ≠ 0) :
    ∃ M : Finset K, 0 ∉ M ∧ ∀ P : Kˣ,
      (∀ v ∉ S, ∃ z : Kˣ, v.valuation K (P : K) = v.valuation K (z : K) ^ s) →
        ∃ μ ∈ M, ∃ ξ : K, (P : K) = μ * ξ ^ s := by
  have : NeZero s := ⟨hs⟩
  have := finite_selmerGroup_of_numberField K S s hS
  have hfin := Set.finite_range fun g : selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := s) ↦
    ((g.val.out : Kˣ) : K)
  refine ⟨hfin.toFinset, ?_, fun P hP ↦ ?_⟩
  · rw [Set.Finite.mem_toFinset]
    rintro ⟨g, hg⟩
    exact Units.ne_zero _ hg
  have hmem : (QuotientGroup.mk P : Kˣ ⧸ (powMonoidHom s : Kˣ →* Kˣ).range) ∈
      selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := s) := by
    refine mk_mem_selmerGroup_iff.mpr fun v hv ↦ ?_
    obtain ⟨z, hz⟩ := hP v hv
    rw [← toAdd_valuationOfNeZero_eq_log]
    exact v.dvd_toAdd_valuationOfNeZero hz
  set μ : Kˣ := Quotient.out (QuotientGroup.mk P : Kˣ ⧸ (powMonoidHom s : Kˣ →* Kˣ).range)
    with hμ
  refine ⟨(μ : K), hfin.mem_toFinset.mpr ⟨⟨_, hmem⟩, rfl⟩, ?_⟩
  obtain ⟨ξ, hξ⟩ := QuotientGroup.eq.mp
    (QuotientGroup.out_eq' (QuotientGroup.mk P : Kˣ ⧸ (powMonoidHom s : Kˣ →* Kˣ).range))
  rw [← hμ, powMonoidHom_apply] at hξ
  refine ⟨(ξ : K), ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, hξ, mul_inv_cancel_left]

/-- A common denominator for the inverses of finitely many elements of a number field. -/
private lemma exists_nat_isIntegral_mul_inv (M : Finset K) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ μ ∈ M, IsIntegral ℤ ((N : K) * μ⁻¹) := by
  classical
  have : Algebra.IsAlgebraic ℤ K :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := K)).mpr inferInstance
  obtain ⟨n, hn, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (M.image (·⁻¹))
  refine ⟨n.natAbs, Int.natAbs_ne_zero.mpr hn, fun μ hμ ↦ ?_⟩
  have hint := h _ (Finset.mem_image_of_mem _ hμ)
  rw [zsmul_eq_mul] at hint
  rcases Int.natAbs_eq n with hcase | hcase <;> rw [hcase] at hint
  · simpa using hint
  · simpa using hint.neg

omit [NumberField K] in
/-- Clearing the denominator of the `s`-th root. -/
private lemma exists_isIntegral_pow_mul_eq {x μ ξ : K} {N s : ℕ} (hs : s ≠ 0) (hμ : μ ≠ 0)
    (hx : IsIntegral ℤ x) (hN : IsIntegral ℤ ((N : K) * μ⁻¹)) (h : x = μ * ξ ^ s) :
    ∃ η : K, IsIntegral ℤ η ∧ (N : K) ^ s * x = μ * η ^ s := by
  have heq : (N : K) ^ s * x = μ * (N * ξ) ^ s := by rw [h, mul_pow]; ring
  refine ⟨N * ξ, ?_, heq⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hs
  refine IsIntegral.of_pow n.add_one_pos ?_
  have hpow : ((N : K) * ξ) ^ (n + 1) = (N : K) ^ n * ((N : K) * μ⁻¹) * x := by
    rw [h]
    field_simp
    ring
  rw [hpow]
  exact (((map_natCast (algebraMap ℤ K) N ▸ isIntegral_algebraMap).pow n).mul hN).mul hx

end

/-- Let `θ` be in a number field `K`, with `θ² = a ∈ ℤ`, `a ≠ 0`.  There are finitely many
`μ ∈ K ∖ {0}` and an integer `N ≥ 1` such that, for all integers `y`, `D` with
`y² - a = k D ^ s ≠ 0`, the number `N ^ s (y + θ)` is `μ ξ ^ s` for one of the `μ` and an algebraic
integer `ξ ∈ K`. -/
theorem exists_finset_eq_mul_pow {K : Type} [Field K] [NumberField K] {θ : K} {a k : ℤ}
    (hθ : θ ^ 2 = a) (ha : a ≠ 0) {s : ℕ} (hs : s ≠ 0) :
    ∃ (M : Finset K) (N : ℕ), N ≠ 0 ∧ 0 ∉ M ∧
      ∀ y D : ℤ, y ^ 2 - a = k * D ^ s → y ^ 2 ≠ a →
        ∃ μ ∈ M, ∃ ξ : K, IsIntegral ℤ ξ ∧ (N : K) ^ s * (y + θ) = μ * ξ ^ s := by
  have hint (m : ℤ) : IsIntegral ℤ (m : K) :=
    map_intCast (algebraMap ℤ K) m ▸ isIntegral_algebraMap
  have hθint : IsIntegral ℤ θ := IsIntegral.of_pow two_pos (hθ ▸ hint a)
  have hsq (y D : ℤ) (h : y ^ 2 - a = k * D ^ s) : (y + θ) * (y - θ) = k * (D : K) ^ s := by
    have := congr(($h : K))
    push_cast at this
    linear_combination this - hθ
  by_cases hk : k = 0
  · refine ⟨∅, 1, one_ne_zero, Finset.notMem_empty _, fun y D h hy ↦ ?_⟩
    rw [hk, zero_mul, sub_eq_zero] at h
    exact absurd h hy
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    exact ha (by simpa [eq_comm] using hθ)
  have h2 : (2 * θ * k : K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hθ0) (Int.cast_ne_zero.mpr hk)
  obtain ⟨M, hM0, hM⟩ := exists_finset_eq_mul_pow_of_valuation
    (finite_setOfPred_valuation_ne_one (R := 𝓞 K) h2) hs
  obtain ⟨N, hN0, hN⟩ := exists_nat_isIntegral_mul_inv M
  refine ⟨M, N, hN0, hM0, fun y D h hy ↦ ?_⟩
  have hPint : IsIntegral ℤ (y + θ) := (hint y).add hθint
  have hD : (D : K) ≠ 0 := by
    refine Int.cast_ne_zero.mpr fun hD ↦ hy ?_
    rwa [hD, zero_pow hs, mul_zero, sub_eq_zero] at h
  have hP0 : (y + θ : K) ≠ 0 := by
    refine left_ne_zero_of_mul (b := (y - θ : K)) ?_
    rw [hsq y D h]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hk) (pow_ne_zero _ hD)
  obtain ⟨μ, hμ, ξ, hξ⟩ := hM (Units.mk0 _ hP0) fun v hv ↦ by
    rw [Units.val_mk0]
    have hv1 : v.valuation K (2 * θ * k) = 1 := not_not.mp hv
    have h2θ : IsIntegral ℤ (2 * θ) := by
      rw [two_mul]; exact hθint.add hθint
    have hle1 := valuation_le_one_of_isIntegral v h2θ
    have hle2 := valuation_le_one_of_isIntegral v (hint k)
    rw [map_mul] at hv1
    have h3 : v.valuation K (2 * θ) = 1 :=
      le_antisymm hle1 (hv1 ▸ mul_le_of_le_one_right' hle2)
    have h4 : v.valuation K (k : K) = 1 := by rwa [h3, one_mul] at hv1
    refine exists_valuation_eq_pow v hPint ((hint y).sub hθint) ?_ h4 (hsq y D h) hD
    rwa [show (y + θ : K) - (y - θ) = 2 * θ by ring]
  exact ⟨μ, hμ, exists_isIntegral_pow_mul_eq hs (fun h0 ↦ hM0 (h0 ▸ hμ)) hPint (hN μ hμ) hξ⟩

end TP
