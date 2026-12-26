/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.Mordell.Square
public import TransversalPeriods.Mordell.Selmer
public import TransversalPeriods.Mordell.QuadraticForm

/-!
# Lemma 4.6 of the paper: the equation `α t² + β t + γ = δ D ^ s`

The paper quotes it from Mordell, *Diophantine equations*, p. 265.  See `blueprint/M18_Mordell.md`.
-/

public section

namespace TP

/-- For an integer `a` that is not a square, `k ≠ 0` and `s ≥ 3`, the equation `y² - a = k D ^ s`
has finitely many integer solutions. -/
theorem finite_sq_sub_eq {a k : ℤ} (ha : ¬ IsSquare a) (hk : k ≠ 0) {s : ℕ} (hs : 3 ≤ s) :
    {p : ℤ × ℤ | p.1 ^ 2 - a = k * p.2 ^ s}.Finite := by
  have : Fact (¬ IsSquare a) := ⟨ha⟩
  have hs0 : s ≠ 0 := by omega
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha IsSquare.zero
  have hθ : (⟨0, 1⟩ : QuadraticAlgebra ℚ (a : ℚ) 0) ^ 2 = (a : QuadraticAlgebra ℚ (a : ℚ) 0) := by
    ext <;> simp [pow_two]
  obtain ⟨M, N, hN, -, h⟩ := exists_finset_eq_mul_pow (k := k) hθ ha0 hs0
  have hm : (N : ℤ) ^ s ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hN)
  have hY := M.finite_toSet.biUnion fun μ _ ↦ finite_mul_add_eq_mul_pow μ hm hs
  refine (finite_sq_sub_eq_of_fst_mem (a := a) hk hs0 hY).subset fun p hp ↦ ⟨?_, hp⟩
  have hne : p.1 ^ 2 ≠ a := fun hpa ↦ ha ⟨p.1, by rw [← hpa, pow_two]⟩
  obtain ⟨μ, hμ, ξ, hξ, heq⟩ := h p.1 p.2 hp hne
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨μ, hμ, ξ, hξ, by exact_mod_cast heq⟩

/-- **Lemma 4.6** (Mordell).  If `α`, `β`, `γ`, `δ` are integers with `α δ ≠ 0` and
`β² - 4 α γ ≠ 0`, and `s ≥ 3`, then the equation `α t² + β t + γ = δ D ^ s` has finitely many
integer solutions `(t, D)`.  The proof rests on the theorems of Thue and Roth, so it gives no bound
for the solutions. -/
theorem finite_quadratic_eq_mul_pow {α β γ δ : ℤ} (hαδ : α * δ ≠ 0)
    (hΔ : β ^ 2 - 4 * α * γ ≠ 0) {s : ℕ} (hs : 3 ≤ s) :
    {p : ℤ × ℤ | α * p.1 ^ 2 + β * p.1 + γ = δ * p.2 ^ s}.Finite := by
  have hα : α ≠ 0 := left_ne_zero_of_mul hαδ
  have hk : 4 * α * δ ≠ 0 := by
    rw [mul_assoc]
    exact mul_ne_zero four_ne_zero hαδ
  -- With `y = 2 α t + β` the equation becomes `y² - (β² - 4 α γ) = 4 α δ D ^ s`.
  have hfin : {p : ℤ × ℤ | p.1 ^ 2 - (β ^ 2 - 4 * α * γ) = 4 * α * δ * p.2 ^ s}.Finite := by
    by_cases ha : IsSquare (β ^ 2 - 4 * α * γ)
    · obtain ⟨c, hc⟩ := ha
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hΔ (by rw [hc, mul_zero])
      rw [hc, ← pow_two]
      exact finite_sq_sub_sq_eq hc0 hk hs
    · exact finite_sq_sub_eq ha hk hs
  have hinj : Function.Injective fun p : ℤ × ℤ ↦ (2 * α * p.1 + β, p.2) := fun p q h ↦ by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ (mul_ne_zero two_ne_zero hα) (add_right_cancel h.1)) h.2
  refine (hfin.preimage hinj.injOn).subset fun p hp ↦ ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp ⊢
  linear_combination 4 * α * hp

end TP
