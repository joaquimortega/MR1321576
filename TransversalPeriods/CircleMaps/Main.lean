/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TransversalPeriods.CircleMaps.Small

/-!
# Circle maps with the sets of periods on p. 4781 of the paper

See `blueprint/M17_CircleMaps.md`, and NOTEBOOK N-04.
-/

public section

namespace TP

open Manifold

/-- The set `L_D` printed on p. 4781 of the paper: `∅` for `D = 1`, `{1}` for `D = 0, -1`, the
positive integers without `2` for `D = -2`, and all the positive integers in the other cases. -/
@[expose] def circlePeriods (D : ℤ) : Set ℕ :=
  {m | 0 < m ∧ D ≠ 1 ∧ (D = 0 ∨ D = -1 → m = 1) ∧ (D = -2 → m ≠ 2)}

/-- **Circle maps, p. 4781.**  For every `D` there is a transversal map `g` of the circle of degree
`D`, that is, with `g_{*1} = D` on `H_1(S¹; ℚ) ≈ ℚ`, such that `Per(g)` is the set `L_D` printed in
the paper.  The paper quotes this existence from the literature.  Other maps of degree `D` can have
more periods.  For `D = -1` and `D = -2` the printed `L_D` is not the set `{m | l(g^m) ≠ 0}`
(`TP.circle_eq_zero_iff`, NOTEBOOK N-04). -/
theorem exists_circle_map (D : ℤ) : ∃ g : C(Circle, Circle), IsTransversal (𝓡 1) g ∧
    homologyMap g 1 = (D : ℚ) • LinearMap.id ∧ periods g = circlePeriods D := by
  have hD : D = 1 ∨ D = 0 ∨ D = -1 ∨ 2 ≤ |D| := by
    rw [le_abs]
    omega
  rcases hD with rfl | rfl | rfl | hD
  · obtain ⟨g, ht, hh, hp⟩ := exists_circle_map_one
    refine ⟨g, ht, by rw [hh, Int.cast_one, one_smul], ?_⟩
    rw [hp]
    ext m
    simp [circlePeriods]
  · obtain ⟨g, ht, hh, hp⟩ := exists_circle_map_zero
    refine ⟨g, ht, by rw [hh, Int.cast_zero, zero_smul], ?_⟩
    rw [hp]
    ext m
    norm_num [circlePeriods]
    omega
  · obtain ⟨g, ht, hh, hp⟩ := exists_circle_map_neg_one
    refine ⟨g, ht, by rw [hh, Int.cast_neg, Int.cast_one, neg_smul, one_smul], ?_⟩
    rw [hp]
    ext m
    norm_num [circlePeriods]
    omega
  · refine ⟨circlePow D, isTransversal_circlePow hD, homologyMap_circlePow D, ?_⟩
    rw [periods_circlePow hD]
    rw [le_abs] at hD
    ext m
    simp only [circlePeriods, Set.mem_ofPred_eq]
    omega

end TP
