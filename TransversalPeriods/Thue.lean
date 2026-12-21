/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.ThueApprox

/-!
# Thue's theorem on binary forms

The equation `H(x, y) = m`, `H` the homogenization of a monic irreducible `h ∈ ℤ[X]` of degree at
least `3` and `m ≠ 0`, has finitely many integer solutions.  See `blueprint/M05_Thue.md`.
-/

namespace TP

open Polynomial

/-- `homEval` is homogeneous. -/
theorem homEval_mul (h : ℤ[X]) (g x y : ℤ) :
    homEval h (g * x) (g * y) = g ^ h.natDegree * homEval h x y := by sorry

/-- Factorization over `ℂ`: `H(x, y) = ∏ (x - α y)`, `α` running over the roots of `h`. -/
theorem homEval_eq_prod {h : ℤ[X]} (hm : h.Monic) (x y : ℤ) :
    ((homEval h x y : ℤ) : ℂ) =
      ((h.map (Int.castRingHom ℂ)).roots.map fun α => (x : ℂ) - α * y).prod := by sorry

/-- For fixed `y`, `H(x, y) = m` has finitely many solutions `x`. -/
theorem finite_homEval_left {h : ℤ[X]} (hm : h.Monic) (h0 : h.natDegree ≠ 0) (y m : ℤ) :
    {x : ℤ | homEval h x y = m}.Finite := by sorry

/-- Every solution of `H(x, y) = m`, `y ≠ 0`, is a good approximation of some root of `h`. -/
theorem exists_root_near {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) (h0 : 2 ≤ h.natDegree)
    (m : ℤ) : ∃ C : ℝ, ∀ x y : ℤ, y ≠ 0 → homEval h x y = m →
      ∃ α ∈ (h.map (Int.castRingHom ℂ)).roots,
        ‖(x : ℂ) - α * y‖ ≤ C / |(y : ℝ)| ^ (h.natDegree - 1) := by sorry

/-- **Thue's theorem** on binary forms. -/
theorem thue {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) (h3 : 3 ≤ h.natDegree) {m : ℤ}
    (hm0 : m ≠ 0) : {x : ℤ × ℤ | homEval h x.1 x.2 = m}.Finite := by sorry

/-- The cubic case `x³ - c y³ = m` for `c` such that `X³ - c` is Eisenstein at `3`. -/
theorem thue_cubic {c m : ℤ} (h3 : 3 ∣ c) (h9 : ¬ 9 ∣ c) (hm : m ≠ 0) :
    {x : ℤ × ℤ | x.1 ^ 3 - c * x.2 ^ 3 = m}.Finite := by sorry

end TP
