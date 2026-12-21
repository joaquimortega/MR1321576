/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.Defs

/-!
# Thue's theorem on the approximation of algebraic integers

If `α` is a root of a monic irreducible `h ∈ ℤ[X]` of degree `n ≥ 3`, then for every `C` only
finitely many coprime pairs `(p, q)`, `q > 0`, satisfy `|p - α q| ≤ C / q^{n-1}`.
See `blueprint/M05_Thue.md`.
-/

namespace TP

open Polynomial

/-- An integer polynomial `G ≠ 0` divisible in `ℂ[X]` by `(X - α)^k`, `α` a root of the monic
irreducible `h`, has degree at least `k · deg h`. -/
theorem mul_natDegree_le_of_pow_dvd {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) {α : ℂ}
    (hα : aeval α h = 0) {G : ℤ[X]} (hG : G ≠ 0) {k : ℕ}
    (hdvd : (X - C α) ^ k ∣ G.map (Int.castRingHom ℂ)) : k * h.natDegree ≤ G.natDegree := by
  sorry

/-- Siegel's lemma for the auxiliary polynomials: with `n = deg h` there is `c ≥ 1` such that for
every `l ≥ 1` there are `A, B ∈ ℤ[X]`, not both zero, of degree `< 3nl`, with coefficients bounded
by `c^l`, such that `(X - α)^{5l}` divides `A - α B` in `ℂ[X]`. -/
theorem exists_aux_polynomials {h : ℤ[X]} (hm : h.Monic) (h0 : h.natDegree ≠ 0) {α : ℂ}
    (hα : aeval α h = 0) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ l : ℕ, l ≠ 0 → ∃ A B : ℤ[X], (A ≠ 0 ∨ B ≠ 0) ∧
      A.natDegree < 3 * h.natDegree * l ∧ B.natDegree < 3 * h.natDegree * l ∧
      (∀ i, |(A.coeff i : ℝ)| ≤ c ^ l) ∧ (∀ i, |(B.coeff i : ℝ)| ≤ c ^ l) ∧
      (X - C α) ^ (5 * l) ∣
        A.map (Int.castRingHom ℂ) - C α * B.map (Int.castRingHom ℂ) := by sorry

/-- The Wronskian of the auxiliary polynomials is not zero. -/
theorem wronskian_ne_zero {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) (h2 : 2 ≤ h.natDegree)
    {α : ℂ} (hα : aeval α h = 0) {A B : ℤ[X]} (hAB : A ≠ 0 ∨ B ≠ 0) {k : ℕ}
    (hA : A.natDegree < k * h.natDegree) (hB : B.natDegree < k * h.natDegree)
    (hdvd : (X - C α) ^ k ∣ A.map (Int.castRingHom ℂ) - C α * B.map (Int.castRingHom ℂ)) :
    wronskian A B ≠ 0 := by sorry

/-- Non-vanishing: if the first `J + 1` divided derivatives of `q₂ A - p₂ B` vanish at the reduced
fraction `p₁/q₁`, then `q₁^J` divides the leading coefficient of the Wronskian of `A` and `B`. -/
theorem pow_dvd_leadingCoeff_wronskian {A B : ℤ[X]} {p₁ q₁ p₂ q₂ : ℤ} (hq₁ : q₁ ≠ 0)
    (hq₂ : q₂ ≠ 0) (hco : IsCoprime p₁ q₁) {J : ℕ}
    (hz : ∀ j ≤ J, aeval ((p₁ : ℚ) / q₁) (hasseDeriv j (C q₂ * A - C p₂ * B)) = 0) :
    q₁ ^ J ∣ (wronskian A B).leadingCoeff := by sorry

/-- Upper bound for the divided derivatives of `A - r B` at `x₁` close to `α`, `r` close to `α`. -/
theorem norm_eval_hasseDeriv_le {α : ℂ} {N k : ℕ} {K : ℝ} {A B : ℤ[X]}
    (hA : A.natDegree < N) (hB : B.natDegree < N) (hcA : ∀ i, |(A.coeff i : ℝ)| ≤ K)
    (hcB : ∀ i, |(B.coeff i : ℝ)| ≤ K)
    (hdvd : (X - C α) ^ k ∣ A.map (Int.castRingHom ℂ) - C α * B.map (Int.castRingHom ℂ))
    (j : ℕ) {x r : ℂ} (hx : ‖x - α‖ ≤ 1) :
    ‖(hasseDeriv j (A.map (Int.castRingHom ℂ) - C r * B.map (Int.castRingHom ℂ))).eval x‖ ≤
      K * (8 * (‖α‖ + 2)) ^ (N + 1) * (‖x - α‖ ^ (k - j) + ‖r - α‖) := by sorry

/-- The numerical contradiction at the end of the proof of Thue's theorem. -/
theorem numeric_contradiction {n l j : ℕ} (hn : 3 ≤ n) (hl : 20 ≤ l) (hj : 20 * j ≤ l)
    {c₂ C q₁ q₂ : ℝ} (hc : 1 ≤ c₂) (hC : 1 ≤ C) (hq : (2 * c₂ * C ^ 5) ^ 2 ≤ q₁) (hq₂ : 0 < q₂)
    (h1 : q₁ ^ (8 * n * l) ≤ q₂ ^ 5) (h2 : q₂ ^ 5 < q₁ ^ (8 * n * (l + 1))) :
    c₂ ^ l * ((C / q₁ ^ n) ^ (5 * l - j) + C / q₂ ^ n) * (q₁ ^ (3 * n * l) * q₂) < 1 := by sorry

/-- **Thue's theorem**: rational approximations of an algebraic integer of degree `n ≥ 3`. -/
theorem thue_approx {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) (h3 : 3 ≤ h.natDegree)
    {α : ℂ} (hα : aeval α h = 0) (C : ℝ) :
    {x : ℤ × ℤ | 0 < x.2 ∧ IsCoprime x.1 x.2 ∧
      ‖(x.1 : ℂ) - α * x.2‖ ≤ C / (x.2 : ℝ) ^ (h.natDegree - 1)}.Finite := by sorry

end TP
