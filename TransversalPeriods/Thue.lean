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
    homEval h (g * x) (g * y) = g ^ h.natDegree * homEval h x y := by
  unfold homEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  have e : g ^ h.natDegree = g ^ i * g ^ (h.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [e, mul_pow, mul_pow]
  ring

/-- Factorization over `ℂ`: `H(x, y) = ∏ (x - α y)`, `α` running over the roots of `h`. -/
theorem homEval_eq_prod {h : ℤ[X]} (hm : h.Monic) (x y : ℤ) :
    ((homEval h x y : ℤ) : ℂ) =
      ((h.map (Int.castRingHom ℂ)).roots.map fun α => (x : ℂ) - α * y).prod := by
  set p := h.map (Int.castRingHom ℂ) with hp
  have hpm : p.Monic := hm.map _
  have hdeg : p.natDegree = h.natDegree := hm.natDegree_map _
  have hsp : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = h.natDegree := by rw [← hdeg, hsp.natDegree_eq_card_roots]
  by_cases hy : y = 0
  · subst hy
    have h1 : homEval h x 0 = x ^ h.natDegree := by
      unfold homEval
      rw [Finset.sum_eq_single h.natDegree]
      · simp [hm.coeff_natDegree]
      · intro i hi hne
        rw [Finset.mem_range] at hi
        rw [zero_pow (by omega), mul_zero]
      · simp
    simp [h1, hcard]
  · have hy' : (y : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hy
    have h1 : ((homEval h x y : ℤ) : ℂ) = (y : ℂ) ^ h.natDegree * p.eval ((x : ℂ) / y) := by
      rw [eval_eq_sum_range, hdeg, Finset.mul_sum]
      unfold homEval
      push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      have e : (y : ℂ) ^ h.natDegree = y ^ i * y ^ (h.natDegree - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi]
      rw [e, hp, coeff_map, eq_intCast, div_pow]
      field_simp
    have h2 : (p.roots.map fun α => (x : ℂ) - α * y) =
        p.roots.map fun α => (y : ℂ) * ((x : ℂ) / y - α) :=
      Multiset.map_congr rfl fun α _ => by field_simp
    rw [h1, h2, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard,
      hsp.eval_eq_prod_roots_of_monic hpm]

/-- For fixed `y`, `H(x, y) = m` has finitely many solutions `x`. -/
theorem finite_homEval_left {h : ℤ[X]} (hm : h.Monic) (h0 : h.natDegree ≠ 0) (y m : ℤ) :
    {x : ℤ | homEval h x y = m}.Finite := by
  set P : ℤ[X] := ∑ i ∈ Finset.range (h.natDegree + 1),
    C (h.coeff i * y ^ (h.natDegree - i)) * X ^ i with hP
  have hcoeff : P.coeff h.natDegree = 1 := by
    rw [hP, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.self_mem_range_succ _), hm.coeff_natDegree,
      Nat.sub_self, pow_zero, mul_one]
  have hne : P - C m ≠ 0 := by
    intro h1
    have h2 := congrArg (fun q : ℤ[X] => q.coeff h.natDegree) h1
    rw [coeff_sub, coeff_C_of_ne_zero h0, sub_zero, hcoeff, coeff_zero] at h2
    exact one_ne_zero h2
  refine (finite_setOfPred_isRoot hne).subset fun x hx => ?_
  have he : P.eval x = homEval h x y := by
    rw [hP, eval_finsetSum]
    unfold homEval
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X]
    ring
  change (P - C m).eval x = 0
  rw [eval_sub, eval_C, he, show homEval h x y = m from hx, sub_self]

/-- The complex roots of a monic irreducible integer polynomial are simple. -/
private lemma nodup_roots_of_irreducible {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) :
    (h.map (Int.castRingHom ℂ)).roots.Nodup := by
  have hq : Irreducible (h.map (Int.castRingHom ℚ)) :=
    (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirr
  have hsep : ((h.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).Separable := hq.separable.map
  rw [map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ))
    (Int.castRingHom ℂ)] at hsep
  exact nodup_roots hsep

/-- Finitely many distinct points of `ℂ` are uniformly separated. -/
private lemma exists_separation (R : Finset ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ R, ∀ b ∈ R, a ≠ b → 2 * δ ≤ ‖a - b‖ := by
  set D : Finset ℝ := insert 1 (R.offDiag.image fun z => ‖z.1 - z.2‖ / 2)
  have hne : D.Nonempty := Finset.insert_nonempty _ _
  refine ⟨D.min' hne, ?_, fun a ha b hb hab => ?_⟩
  · rw [Finset.lt_min'_iff]
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact one_pos
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
      rw [Finset.mem_offDiag] at hz
      have : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2.2)
      positivity
  · have : D.min' hne ≤ ‖a - b‖ / 2 := by
      refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩))
      exact Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
    linarith

/-- Every solution of `H(x, y) = m`, `y ≠ 0`, is a good approximation of some root of `h`. -/
theorem exists_root_near {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) (m : ℤ) :
    ∃ C : ℝ, ∀ x y : ℤ, y ≠ 0 → homEval h x y = m →
      ∃ α ∈ (h.map (Int.castRingHom ℂ)).roots,
        ‖(x : ℂ) - α * y‖ ≤ C / |(y : ℝ)| ^ (h.natDegree - 1) := by
  set p := h.map (Int.castRingHom ℂ) with hp
  have hnd : p.roots.Nodup := nodup_roots_of_irreducible hm hirr
  set R : Finset ℂ := ⟨p.roots, hnd⟩
  have hcard : R.card = h.natDegree := by
    change p.roots.card = _
    rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots, hp, hm.natDegree_map]
  have hpos : 0 < h.natDegree := hm.natDegree_pos.mpr fun h1 => hirr.not_isUnit (h1 ▸ isUnit_one)
  obtain ⟨δ, hδ, hsep⟩ := exists_separation R
  refine ⟨|(m : ℝ)| / δ ^ (h.natDegree - 1), fun x y hy hxy => ?_⟩
  obtain ⟨α, hα, hmin⟩ := R.exists_min_image (fun a => ‖(x : ℂ) - a * y‖)
    (Finset.card_pos.mp (hcard ▸ hpos))
  refine ⟨α, hα, ?_⟩
  have hy' : 0 < |(y : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hy)
  have hny : ‖(y : ℂ)‖ = |(y : ℝ)| := Complex.norm_intCast y
  have hfar : ∀ β ∈ R.erase α, δ * |(y : ℝ)| ≤ ‖(x : ℂ) - β * y‖ := by
    intro β hβ
    rw [Finset.mem_erase] at hβ
    have h1 : ‖(α - β) * (y : ℂ)‖ ≤ ‖(x : ℂ) - α * y‖ + ‖(x : ℂ) - β * y‖ := by
      rw [show (α - β) * (y : ℂ) = ((x : ℂ) - β * y) - ((x : ℂ) - α * y) by ring, add_comm]
      exact norm_sub_le _ _
    rw [norm_mul, hny] at h1
    have h2 := mul_le_mul_of_nonneg_right (hsep α hα β hβ.2 hβ.1.symm) hy'.le
    have h3 := hmin β hβ.2
    linarith
  have hprod : ∏ β ∈ R, ‖(x : ℂ) - β * y‖ = |(m : ℝ)| := by
    have h1 := homEval_eq_prod hm x y
    rw [hxy] at h1
    rw [← Complex.norm_intCast m, h1, ← hp]
    exact (norm_prod R fun β => (x : ℂ) - β * y).symm
  rw [← Finset.mul_prod_erase R _ hα] at hprod
  have hle : (δ * |(y : ℝ)|) ^ (h.natDegree - 1) ≤ ∏ β ∈ R.erase α, ‖(x : ℂ) - β * y‖ := by
    rw [← hcard, ← Finset.card_erase_of_mem hα, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hfar
  rw [div_div, ← mul_pow, le_div_iff₀ (by positivity), ← hprod]
  exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

/-- The coprime solutions with `y > 0` are finitely many. -/
private lemma finite_coprime_solutions {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h)
    (h3 : 3 ≤ h.natDegree) (m : ℤ) :
    {x : ℤ × ℤ | 0 < x.2 ∧ IsCoprime x.1 x.2 ∧ homEval h x.1 x.2 = m}.Finite := by
  obtain ⟨C, hC⟩ := exists_root_near hm hirr m
  set R := (h.map (Int.castRingHom ℂ)).roots.toFinset with hR
  have hfin : (⋃ α ∈ R, {x : ℤ × ℤ | 0 < x.2 ∧ IsCoprime x.1 x.2 ∧
      ‖(x.1 : ℂ) - α * x.2‖ ≤ C / (x.2 : ℝ) ^ (h.natDegree - 1)}).Finite := by
    refine R.finite_toSet.biUnion fun α hα => thue_approx hm hirr h3 ?_ C
    rw [Finset.mem_coe, hR, Multiset.mem_toFinset, mem_roots', IsRoot.def, eval_map] at hα
    exact hα.2
  refine hfin.subset fun x ⟨hx, hco, he⟩ => ?_
  obtain ⟨α, hα, hle⟩ := hC x.1 x.2 hx.ne' he
  have hx' : (0 : ℝ) < x.2 := Int.cast_pos.mpr hx
  rw [abs_of_pos hx'] at hle
  exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hα) ⟨hx, hco, hle⟩

/-- The solutions with `y > 0` are finitely many. -/
private lemma finite_pos_solutions {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h)
    (h3 : 3 ≤ h.natDegree) {m : ℤ} (hm0 : m ≠ 0) :
    {x : ℤ × ℤ | 0 < x.2 ∧ homEval h x.1 x.2 = m}.Finite := by
  have hfin : (⋃ g ∈ Set.Icc 1 |m|, ⋃ m' ∈ Set.Icc (-|m|) |m|,
      (fun z : ℤ × ℤ => (g * z.1, g * z.2)) ''
        {x : ℤ × ℤ | 0 < x.2 ∧ IsCoprime x.1 x.2 ∧ homEval h x.1 x.2 = m'}).Finite :=
    (Set.finite_Icc _ _).biUnion fun _ _ => (Set.finite_Icc _ _).biUnion fun m' _ =>
      (finite_coprime_solutions hm hirr h3 m').image _
  refine hfin.subset fun x ⟨hx, he⟩ => ?_
  have hg : 0 < Int.gcd x.1 x.2 := Int.gcd_pos_of_ne_zero_right _ hx.ne'
  obtain ⟨a, b, hab, ha, hb⟩ := Int.exists_gcd_one hg
  set g : ℤ := (Int.gcd x.1 x.2 : ℤ) with hgdef
  have hg' : 0 < g := by rw [hgdef]; exact_mod_cast hg
  have he' : g ^ h.natDegree * homEval h a b = m := by
    rw [← homEval_mul, mul_comm g a, mul_comm g b, ← ha, ← hb, he]
  have hgm : g ∣ m := he' ▸ (dvd_pow_self g (by omega)).mul_right _
  have hm'm : homEval h a b ∣ m := he' ▸ dvd_mul_left _ _
  have hgle : g ≤ |m| := Int.le_of_dvd (abs_pos.mpr hm0) ((dvd_abs _ _).mpr hgm)
  have hm'le : |homEval h a b| ≤ |m| :=
    Int.le_of_dvd (abs_pos.mpr hm0) ((abs_dvd_abs _ _).mpr hm'm)
  have hbpos : 0 < b := pos_of_mul_pos_left (hb ▸ hx) hg'.le
  refine Set.mem_biUnion (x := g) ⟨hg', hgle⟩ ?_
  refine Set.mem_biUnion (x := homEval h a b) (abs_le.mp hm'le) ?_
  refine ⟨(a, b), ⟨hbpos, Int.isCoprime_iff_gcd_eq_one.mpr hab, rfl⟩, ?_⟩
  ext
  · change g * a = x.1
    rw [mul_comm, ← ha]
  · change g * b = x.2
    rw [mul_comm, ← hb]

/-- **Thue's theorem** on binary forms. -/
theorem thue {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) (h3 : 3 ≤ h.natDegree) {m : ℤ}
    (hm0 : m ≠ 0) : {x : ℤ × ℤ | homEval h x.1 x.2 = m}.Finite := by
  have hzero : {x : ℤ × ℤ | x.2 = 0 ∧ homEval h x.1 x.2 = m}.Finite := by
    refine ((finite_homEval_left hm (by omega) 0 m).image fun a => (a, (0 : ℤ))).subset ?_
    rintro ⟨a, b⟩ ⟨hb, he⟩
    change b = 0 at hb
    subst hb
    exact ⟨a, he, rfl⟩
  have hm1 : (-1) ^ h.natDegree * m ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hm0
  refine ((hzero.union (finite_pos_solutions hm hirr h3 hm0)).union
    ((finite_pos_solutions hm hirr h3 hm1).image fun z : ℤ × ℤ => (-z.1, -z.2))).subset ?_
  rintro ⟨a, b⟩ he
  change homEval h a b = m at he
  rcases lt_trichotomy b 0 with hb | hb | hb
  · refine Or.inr ⟨(-a, -b), ⟨neg_pos.mpr hb, ?_⟩, by simp⟩
    change homEval h (-a) (-b) = _
    rw [← neg_one_mul a, ← neg_one_mul b, homEval_mul, he]
  · exact Or.inl (Or.inl ⟨hb, he⟩)
  · exact Or.inl (Or.inr ⟨hb, he⟩)

/-- The cubic case `x³ - c y³ = m` for `c` such that `X³ - c` is Eisenstein at `3`. -/
theorem thue_cubic {c m : ℤ} (h3 : 3 ∣ c) (h9 : ¬ 9 ∣ c) (hm : m ≠ 0) :
    {x : ℤ × ℤ | x.1 ^ 3 - c * x.2 ^ 3 = m}.Finite := by
  have hmon : (X ^ 3 - C c : ℤ[X]).Monic := monic_X_pow_sub_C c three_ne_zero
  have hdeg : (X ^ 3 - C c : ℤ[X]).natDegree = 3 := natDegree_X_pow_sub_C c
  have hprime : (Ideal.span {(3 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime three_ne_zero).mpr Int.prime_three
  have heis : (X ^ 3 - C c : ℤ[X]).IsEisensteinAt (Ideal.span {(3 : ℤ)}) := by
    refine ⟨?_, fun {n} hn => ?_, ?_⟩
    · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · rw [hdeg] at hn
      rw [Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C, ite_eq_right hn.ne]
      split_ifs <;> simp [h3]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simpa using h9
  have hirr : Irreducible (X ^ 3 - C c : ℤ[X]) :=
    heis.irreducible hprime hmon.isPrimitive (by rw [hdeg]; norm_num)
  have hev : ∀ x y : ℤ, homEval (X ^ 3 - C c) x y = x ^ 3 - c * y ^ 3 := by
    intro x y
    unfold homEval
    rw [hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_sub, coeff_X_pow, coeff_C]
    norm_num
    ring
  simpa only [hev] using thue hmon hirr hdeg.ge hm

end TP
