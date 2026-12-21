/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TransversalPeriods.OddPrimePowers
import TransversalPeriods.Zeta

/-!
# Main theorems: Theorems A, B, D and Corollaries C, E

See `blueprint/M11_Main.md`.  Corrected statements: Theorem D(a) (third part: `m` odd).

## Implementation notes

* Theorem B, the Lefschetz numbers of period `m` and Corollaries C, E all pass through `P_m`.
  `lefschetzPeriod_eq_zero_iff` comes before Theorem B, which uses it.
* The helper `forcesPeriod_of_not_mem_Z` is Theorem A in the form used by Corollaries C and E.
  Each part of Corollary E is a separate private lemma.
-/

namespace TP

open Function Manifold

section TheoremA

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [T2Space M]

/-- **Theorem A.** Let `f` be a transversal map of a compact manifold with `l(f^m) ≠ 0`, `m ≥ 1`.
(a) If `m` is odd then `m ∈ Per(f)`.  (b) If `m` is even then `{m/2, m} ∩ Per(f) ≠ ∅`.
The Lefschetz–Hopf formula for the iterates of `f` is assumed. -/
theorem theoremA {f : C(M, M)} (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) {m : ℕ} (hm : 0 < m)
    (h : lefschetzPeriod f m ≠ 0) :
    (Odd m → m ∈ periods f) ∧ (Even m → (({m / 2, m} : Set ℕ) ∩ periods f).Nonempty) := 
  mem_periods_of_lefschetzPeriod_ne_zero hf hLH hm h

/-- For a transversal map of a manifold with the homology (1), the trace and the determinant of
`f_{*1}` are integers; so the hypotheses `trace = t`, `det = d` with `t, d ∈ ℤ` below are no
restriction. -/
theorem trace_det_integers {f : C(M, M)} (hM : HasHomologyOne M) (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) :
    ∃ t d : ℤ, LinearMap.trace ℚ (Homology M 1) (homologyMap f 1) = t ∧
      LinearMap.det (homologyMap f 1) = d := 
  exists_int_trace_det hM f fun _ hm => exists_int_lefschetzNumber hf hLH hm

end TheoremA

/-- `P_m` is the Lefschetz number of period `m`: for `M` with the homology (1),
`l(f^m) = 0 ↔ (t, d) ∈ Z_m`.  This connects Theorem D with maps. -/
theorem lefschetzPeriod_eq_zero_iff {M : Type} [TopologicalSpace M] (hM : HasHomologyOne M)
    (f : C(M, M)) {t d : ℤ} (ht : LinearMap.trace ℚ (Homology M 1) (homologyMap f 1) = t)
    (hd : LinearMap.det (homologyMap f 1) = d) (m : ℕ) :
    lefschetzPeriod f m = 0 ↔ (t, d) ∈ Z m := by
  rw [lefschetzPeriod_eq_P hM f ht hd, Int.cast_eq_zero]
  rfl

/-! ### Forced periods -/

/-- A larger set of periods is forced too. -/
theorem ForcesPeriod.mono {t d : ℤ} {A B : Set ℕ} (h : ForcesPeriod t d A) (hAB : A ⊆ B) :
    ForcesPeriod t d B := by
  intro E _ _ _ H _ I M _ _ _ _ _ f hM hf hLH ht hd
  exact (h E H I M f hM hf hLH ht hd).mono (Set.inter_subset_inter_left _ hAB)

/-- Theorem A for a manifold with the homology (1): `P_m(t, d) ≠ 0` forces `m` or `m/2`. -/
theorem forcesPeriod_of_not_mem_Z {t d : ℤ} {m : ℕ} (hm : 0 < m) (h : (t, d) ∉ Z m) :
    (Odd m → ForcesPeriod t d {m}) ∧ (Even m → ForcesPeriod t d {m / 2, m}) := by
  have key : ∀ (M : Type) [TopologicalSpace M], HasHomologyOne M → ∀ f : C(M, M),
      LinearMap.trace ℚ (Homology M 1) (homologyMap f 1) = t →
      LinearMap.det (homologyMap f 1) = d → lefschetzPeriod f m ≠ 0 := by
    intro M _ hM f ht hd
    rw [lefschetzPeriod_eq_P hM f ht hd, Int.cast_ne_zero]
    exact h
  constructor
  · intro ho E _ _ _ H _ I M _ _ _ _ _ f hM hf hLH ht hd
    exact ⟨m, rfl, (theoremA hf hLH hm (key M hM f ht hd)).1 ho⟩
  · intro he E _ _ _ H _ I M _ _ _ _ _ f hM hf hLH ht hd
    exact (theoremA hf hLH hm (key M hM f ht hd)).2 he

private theorem forcesPeriod_of_odd {t d : ℤ} {m : ℕ} (ho : Odd m) (h : (t, d) ∉ Z m) :
    ForcesPeriod t d {m} :=
  (forcesPeriod_of_not_mem_Z ho.pos h).1 ho

private theorem forcesPeriod_of_even {t d : ℤ} {m : ℕ} (hm : 0 < m) (he : Even m)
    (h : (t, d) ∉ Z m) : ForcesPeriod t d {m / 2, m} :=
  (forcesPeriod_of_not_mem_Z hm h).2 he

/-- Corollary C(d). -/
private theorem forcesPeriod_two_pow_mul {t d : ℤ} (hreal : 4 * d ≤ t ^ 2)
    (hS : (t, d) ∉ ({(1, 0), (-1, 0), (2, 1), (-2, 1), (0, 0), (0, -1)} : Set (ℤ × ℤ)))
    {q : ℕ} (hq : Odd q) (k : ℕ) : ForcesPeriod t d {2 ^ k * q, 2 ^ (k + 1) * q} := by
  set m := 2 ^ (k + 1) * q with hm
  have hm2 : m = 2 * (2 ^ k * q) := by rw [hm, pow_succ]; ring
  have hpos : 0 < 2 ^ k * q := Nat.mul_pos (by positivity) hq.pos
  have hhalf : m / 2 = 2 ^ k * q := by omega
  have hZ : (t, d) ∉ Z m := by
    intro h
    have he : Even m := ⟨2 ^ k * q, by omega⟩
    rcases eq_or_lt_of_le (show 2 ≤ m by omega) with h2 | h2
    · rw [← h2] at h
      have h' := (P_two_eq_zero_iff hreal).mp h
      apply hS
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h' ⊢
      tauto
    · exact hS ((P_eq_zero_iff_of_even he h2 hreal).mp h)
  rw [← hhalf]
  exact forcesPeriod_of_even (by omega) ⟨2 ^ k * q, by omega⟩ hZ

/-- Corollary E(a). -/
private theorem forcesPeriod_one_two {t d : ℤ} (h : 2 * d ≠ t * (t - 1)) :
    ForcesPeriod t d {1, 2} :=
  forcesPeriod_of_even two_pos even_two (by rw [Z_two]; exact h)

/-- Corollary E(b). -/
private theorem forcesPeriod_three {t d : ℤ}
    (h : (t, d) ∉ ({x | 3 * x.2 = x.1 ^ 2 - 1} ∪ T : Set (ℤ × ℤ))) : ForcesPeriod t d {3} :=
  forcesPeriod_of_odd (by decide) (by rwa [Z_three, Set.union_comm])

/-- Corollary E(c). -/
private theorem forcesPeriod_two_four {t d : ℤ}
    (h : (t, d) ∉ ({(1, 1), (-1, 1), (1, 0), (-1, 0), (0, -1), (0, 0), (2, 1), (-2, 1),
      (2, 6), (-2, 6)} : Set (ℤ × ℤ))) : ForcesPeriod t d {2, 4} :=
  forcesPeriod_of_even four_pos (by decide) (by rwa [Z_four])

/-- Corollary E(d). -/
private theorem exists_forcesPeriod_two_pow {n : ℕ} (hn : 3 ≤ n) :
    ∃ S : Set (ℤ × ℤ), S.Finite ∧ ∀ t d, (t, d) ∉ S →
      ForcesPeriod t d {2 ^ (n - 1), 2 ^ n} := by
  refine ⟨Z (2 ^ n), ?_, fun t d h => ?_⟩
  · rw [Z_two_pow hn]
    exact Set.toFinite _
  have h2 : 2 ^ n / 2 = 2 ^ (n - 1) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
    omega
  rw [← h2]
  exact forcesPeriod_of_even (by positivity) ((Nat.even_pow' (by omega)).mpr even_two) h

/-- Corollary E(e). -/
private theorem exists_forcesPeriod_three_pow {n : ℕ} (hn : 2 ≤ n) :
    ∃ S : Set (ℤ × ℤ), S.Finite ∧ ∀ t d, (t, d) ∉ T ∪ V → (t, d) ∉ S →
      ForcesPeriod t d {3 ^ n} :=
  ⟨Z (3 ^ n) \ (T ∪ V), finite_Z_three_pow hn, fun _ _ hTV hS =>
    forcesPeriod_of_odd (Odd.pow (by decide)) fun h => hS ⟨h, hTV⟩⟩

/-- Corollary E(f), first part. -/
private theorem forcesPeriod_five_pow {n : ℕ} (hn : 1 ≤ n) {t d : ℤ}
    (h : (t, d) ∉ T ∪ ({(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1),
      (2, 3), (-2, 3)} : Set (ℤ × ℤ))) : ForcesPeriod t d {5 ^ n} := by
  refine forcesPeriod_of_odd (Odd.pow (by decide)) fun hZ => h (Or.inr ?_)
  have hZT : (t, d) ∈ Z (5 ^ n) \ T := ⟨hZ, fun hT => h (Or.inl hT)⟩
  rcases eq_or_lt_of_le hn with rfl | h2
  · rwa [pow_one, Z_five] at hZT
  · rw [Z_five_pow h2] at hZT
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZT ⊢
    tauto

/-- Corollary E(f), second part. -/
private theorem forcesPeriod_five_pow_two_three {n : ℕ} (hn : 2 ≤ n) :
    ForcesPeriod 2 3 {5 ^ n} ∧ ForcesPeriod (-2) 3 {5 ^ n} := by
  have key : ∀ t : ℤ, t = 2 ∨ t = -2 → ForcesPeriod t 3 {5 ^ n} := fun t ht => by
    refine forcesPeriod_of_odd (Odd.pow (by decide)) fun hZ => ?_
    have hZT : (t, (3 : ℤ)) ∈ Z (5 ^ n) \ T :=
      ⟨hZ, fun hT => by change t = 0 at hT; omega⟩
    rw [Z_five_pow hn] at hZT
    simp at hZT
  exact ⟨key 2 (Or.inl rfl), key (-2) (Or.inr rfl)⟩

/-- Corollary E(g). -/
private theorem exists_forcesPeriod_prime_pow {p n : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hn : 1 ≤ n) : ∃ S : Set (ℤ × ℤ), S.Finite ∧ ∀ t d, (t, d) ∉ T →
      (t, d) ∉ S → ForcesPeriod t d {p ^ n} :=
  ⟨Z (p ^ n) \ T, finite_Z_prime_pow hp h5.le (by omega), fun _ _ hT hS =>
    forcesPeriod_of_odd (hp.odd_of_ne_two (by omega)).pow fun h => hS ⟨h, hT⟩⟩

/-- Corollary E(h). -/
private theorem exists_forcesPeriod_large_prime_pow {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ t d : ℤ,
      (t, d) ∉ T ∪ ({(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} : Set (ℤ × ℤ)) →
      ForcesPeriod t d {p ^ n} := by
  obtain ⟨n₀, h₀⟩ := exists_Z_prime_pow hp h5
  refine ⟨n₀, fun n hn t d h => forcesPeriod_of_odd (hp.odd_of_ne_two (by omega)).pow
    fun hZ => h (Or.inr ?_)⟩
  rw [← h₀ n hn]
  exact ⟨hZ, fun hT => h (Or.inl hT)⟩

/-! ### The conjecture of p. 4784 -/

private theorem one_two_notMem_conjecturedZ : ((1, 2) : ℤ × ℤ) ∉ conjecturedZ 9 := by
  rintro (⟨-, h⟩ | ⟨-, k, h⟩ | ⟨h, -⟩ | h)
  · change (1 : ℤ) = 0 at h
    omega
  · have := congrArg Prod.fst h
    dsimp only at this
    omega
  · exact absurd h (by decide)
  · simp at h

private theorem zero_one_notMem_conjecturedZ {m : ℕ} (he : Even m) :
    ((0, 1) : ℤ × ℤ) ∉ conjecturedZ m := by
  rintro (⟨h, -⟩ | ⟨-, k, h⟩ | ⟨-, h⟩ | h)
  · exact Nat.not_odd_iff_even.mpr he h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl : k = 0 := by omega
    simp at h2
  · simp at h
  · simp at h

/-- **Theorem B.** Let `M` have the rational homology (1) and let `t`, `d` be the trace and the
determinant of `f_{*1}`, whose eigenvalues are assumed real.  (Neither the manifold structure nor
transversality is needed.  The finiteness of `H_1` follows from `hM.one`; it is an instance argument
only because `RealEigenvalues` uses it.) -/
theorem theoremB {M : Type} [TopologicalSpace M] [Module.Finite ℚ (Homology M 1)]
    (hM : HasHomologyOne M) (f : C(M, M)) (hreal : RealEigenvalues (homologyMap f 1)) {t d : ℤ}
    (ht : LinearMap.trace ℚ (Homology M 1) (homologyMap f 1) = t)
    (hd : LinearMap.det (homologyMap f 1) = d) :
    (∀ m, 1 < m → Odd m → (lefschetzPeriod f m = 0 ↔
      (t, d) ∈ ({(1, 0), (-1, 0), (2, 1), (-2, 1)} ∪ {x | x.1 = 0 ∧ x.2 ≤ 0} : Set (ℤ × ℤ)))) ∧
    (lefschetzPeriod f 1 = lefschetzNumber f ∧ (lefschetzNumber f = 0 ↔ t = 1)) ∧
    (∀ m, 2 < m → Even m → (lefschetzPeriod f m = 0 ↔
      (t, d) ∈ ({(1, 0), (-1, 0), (2, 1), (-2, 1), (0, 0), (0, -1)} : Set (ℤ × ℤ)))) ∧
    (lefschetzPeriod f 2 = 0 ↔ (t, d) ∈ ({(1, 0), (2, 1), (0, 0)} : Set (ℤ × ℤ))) := by
  have h4 : 4 * d ≤ t ^ 2 := by
    have := (realEigenvalues_iff hM.one _).mp hreal
    rw [ht, hd] at this
    exact_mod_cast this
  have hP := lefschetzPeriod_eq_zero_iff hM f ht hd
  have h1 : lefschetzPeriod f 1 = lefschetzNumber f := by
    have h : iter f 1 = f := ContinuousMap.ext fun _ => rfl
    simp [lefschetzPeriod, h]
  refine ⟨fun m hm ho => ?_, ⟨h1, ?_⟩, fun m hm he => ?_, ?_⟩
  · exact (hP m).trans (P_eq_zero_iff_of_odd ho (by omega) h4)
  · rw [lefschetzNumber_eq hM, ht, sub_eq_zero, eq_comm]
    exact_mod_cast Iff.rfl
  · exact (hP m).trans (P_eq_zero_iff_of_even he hm h4)
  · exact (hP 2).trans (P_two_eq_zero_iff h4)

/-- **Corollary C.** `4d ≤ t²` says that the eigenvalues of `f_{*1}` are real
(`TP.realEigenvalues_iff`). -/
theorem corollaryC {t d : ℤ} (hreal : 4 * d ≤ t ^ 2) :
    ((t, d) ≠ (1, 0) → ForcesPeriod t d Set.univ) ∧
    ((t, d) ∉ ({(1, 0), (-1, 0), (2, 1), (-2, 1)} ∪ {x | x.1 = 0 ∧ x.2 ≤ 0} : Set (ℤ × ℤ)) →
      ∀ m, 1 < m → Odd m → ForcesPeriod t d {m}) ∧
    (t ≠ 1 → ForcesPeriod t d {1}) ∧
    ((t, d) ∉ ({(1, 0), (-1, 0), (2, 1), (-2, 1), (0, 0), (0, -1)} : Set (ℤ × ℤ)) →
      ∀ q, Odd q → ∀ k : ℕ, ForcesPeriod t d {2 ^ k * q, 2 ^ (k + 1) * q}) := by
  have hC1 : t ≠ 1 → ForcesPeriod t d {1} := fun ht =>
    forcesPeriod_of_odd odd_one (by rw [Z_one]; exact ht)
  refine ⟨fun h10 => ?_, fun hS m hm ho => ?_, hC1, fun hS q hq k => ?_⟩
  · by_cases ht : t = 1
    · subst ht
      have hd : d ≠ 0 := fun h => h10 (by rw [h])
      have h2 : (1, d) ∉ Z 2 := by
        rw [Z_two]
        change ¬ 2 * d = 1 * (1 - 1)
        omega
      exact (forcesPeriod_of_even two_pos even_two h2).mono (Set.subset_univ _)
    · exact (hC1 ht).mono (Set.subset_univ _)
  · exact forcesPeriod_of_odd ho fun h =>
      hS ((P_eq_zero_iff_of_odd ho (by omega) hreal).mp h)
  · exact forcesPeriod_two_pow_mul hreal hS hq k

/-- **Theorem D(a)**, corrected: the third part needs `m` odd. -/
theorem theoremD_a : (∀ m, 1 < m → Odd m → T ⊆ Z m) ∧ Z 1 = {x | x.1 = 1} ∧
    (∀ m, 9 ∣ m → Odd m → V ⊆ Z m) := 
  ⟨fun _ hm ho => T_subset_Z ho (by omega), Z_one, fun _ h9 ho => V_subset_Z h9 ho⟩

/-- The third part of **Theorem D(a)** as printed ("if `m` is a multiple of `9`, then `V ⊆ Z_m`") is
false; it fails for every even `m`. -/
theorem theoremD_a_printed_false : (¬ ∀ m, 0 < m → 9 ∣ m → V ⊆ Z m) ∧
    ∀ m, 0 < m → Even m → ¬ V ⊆ Z m := 
  ⟨fun h => V_not_subset_Z_of_even (m := 18) (by decide) (by decide)
      (h 18 (by decide) (by decide)),
    fun _ hm he => V_not_subset_Z_of_even he hm.ne'⟩

/-- **Theorem D(b)**, with the exact value of `Z_{2^n}` for `n ≥ 3`. -/
theorem theoremD_b : Z 2 = {x | 2 * x.2 = x.1 * (x.1 - 1)} ∧
    Z 4 = {(1, 1), (-1, 1), (1, 0), (-1, 0), (0, -1), (0, 0), (2, 1), (-2, 1), (2, 6), (-2, 6)} ∧
    ∀ n, 3 ≤ n → Z (2 ^ n) = {(1, 1), (-1, 1), (1, 0), (-1, 0), (0, -1), (0, 0), (0, 1), (2, 1),
      (-2, 1)} := 
  ⟨Z_two, Z_four, fun _ hn => Z_two_pow hn⟩

/-- **Theorem D(c).** -/
theorem theoremD_c : Z 3 = T ∪ {x | 3 * x.2 = x.1 ^ 2 - 1} ∧
    ∀ n, 2 ≤ n → (Z (3 ^ n) \ (T ∪ V)).Finite := 
  ⟨Z_three, fun _ hn => finite_Z_three_pow hn⟩

/-- **Theorem D(d).** -/
theorem theoremD_d : (∀ p, p.Prime → 5 ≤ p → ∀ n, 1 ≤ n → (Z (p ^ n) \ T).Finite) ∧
    Z 5 \ T = {(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1), (2, 3), (-2, 3)} ∧
    ∀ n, 1 < n → Z (5 ^ n) \ T = {(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} := 
  ⟨fun _ hp h5 _ hn => finite_Z_prime_pow hp h5 (by omega), Z_five, fun _ hn => Z_five_pow hn⟩

/-- **Theorem D(e).** -/
theorem theoremD_e {p : ℕ} (hp : p.Prime) (h5 : 5 < p) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
    Z (p ^ n) \ T = {(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} := 
  exists_Z_prime_pow hp h5

/-- **Theorem D(f)**, with the converses. -/
theorem theoremD_f {m : ℕ} (hm : 0 < m) :
    ((1, 1) ∈ Z m ↔ m ∉ ({2, 3, 6} : Set ℕ)) ∧ ((-1, 1) ∈ Z m ↔ m ∉ ({1, 3} : Set ℕ)) := by
  have h1 : (1, 1) ∈ Z m ↔ m ≠ 2 ∧ m ≠ 3 ∧ m ≠ 6 := P_one_one_eq_zero_iff hm.ne'
  have h2 : (-1, 1) ∈ Z m ↔ m ≠ 1 ∧ m ≠ 3 := P_neg_one_one_eq_zero_iff hm.ne'
  refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> simp

/-- **Corollary E.** -/
theorem corollaryE :
    (∀ t d : ℤ, 2 * d ≠ t * (t - 1) → ForcesPeriod t d {1, 2}) ∧
    (∀ t d : ℤ, (t, d) ∉ ({x | 3 * x.2 = x.1 ^ 2 - 1} ∪ T : Set (ℤ × ℤ)) →
      ForcesPeriod t d {3}) ∧
    (∀ t d : ℤ, (t, d) ∉ ({(1, 1), (-1, 1), (1, 0), (-1, 0), (0, -1), (0, 0), (2, 1), (-2, 1),
      (2, 6), (-2, 6)} : Set (ℤ × ℤ)) → ForcesPeriod t d {2, 4}) ∧
    (∀ n, 3 ≤ n → ∃ S : Set (ℤ × ℤ), S.Finite ∧ ∀ t d, (t, d) ∉ S →
      ForcesPeriod t d {2 ^ (n - 1), 2 ^ n}) ∧
    (∀ n, 2 ≤ n → ∃ S : Set (ℤ × ℤ), S.Finite ∧ ∀ t d, (t, d) ∉ T ∪ V → (t, d) ∉ S →
      ForcesPeriod t d {3 ^ n}) ∧
    (∀ n, 1 ≤ n → ∀ t d : ℤ, (t, d) ∉ T ∪ ({(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1),
      (2, 3), (-2, 3)} : Set (ℤ × ℤ)) → ForcesPeriod t d {5 ^ n}) ∧
    (∀ n, 2 ≤ n → ForcesPeriod 2 3 {5 ^ n} ∧ ForcesPeriod (-2) 3 {5 ^ n}) ∧
    (∀ p, p.Prime → 5 < p → ∀ n, 1 ≤ n → ∃ S : Set (ℤ × ℤ), S.Finite ∧ ∀ t d, (t, d) ∉ T →
      (t, d) ∉ S → ForcesPeriod t d {p ^ n}) ∧
    (∀ p, p.Prime → 5 < p → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ t d : ℤ,
      (t, d) ∉ T ∪ ({(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} : Set (ℤ × ℤ)) →
      ForcesPeriod t d {p ^ n}) := 
  ⟨fun _ _ h => forcesPeriod_one_two h, fun _ _ h => forcesPeriod_three h,
    fun _ _ h => forcesPeriod_two_four h, fun _ hn => exists_forcesPeriod_two_pow hn,
    fun _ hn => exists_forcesPeriod_three_pow hn,
    fun _ hn _ _ h => forcesPeriod_five_pow hn h,
    fun _ hn => forcesPeriod_five_pow_two_three hn,
    fun _ hp h5 _ hn => exists_forcesPeriod_prime_pow hp h5 hn,
    fun _ hp h5 => exists_forcesPeriod_large_prime_pow hp h5⟩

/-- The conjecture of p. 4784 is false: it fails for `m = 9` (`(1, 2) ∈ Z_9`) and for every even
`m > 6` (`(0, 1) ∈ Z_m`). The printed value of `Z_6` is also wrong. -/
theorem conjecture_printed_false : Z 9 ≠ conjecturedZ 9 ∧
    (∀ m, 6 < m → Even m → Z m ≠ conjecturedZ m) ∧
    Z 6 ≠ {(1, 0), (-1, 0), (0, -1), (0, 0), (2, 1), (-2, 1)} := by
  have h01 : ∀ m, 2 < m → m ≠ 4 → ((0, 1) : ℤ × ℤ) ∈ Z m := fun m h2 h4 =>
    (P_zero_one_eq_zero_iff (by omega)).mpr ⟨by omega, by omega, h4⟩
  refine ⟨fun h => ?_, fun m hm he h => ?_, fun h => ?_⟩
  · exact one_two_notMem_conjecturedZ (h ▸ mem_Z_nine.1)
  · exact zero_one_notMem_conjecturedZ he (h ▸ h01 m (by omega) (by omega))
  · have := h ▸ h01 6 (by omega) (by omega)
    simp at this

/-- For powers of two the conjecture of p. 4784 is true once `(0, 1)` is added. -/
theorem conjecture_two_pow {n : ℕ} (hn : 3 ≤ n) :
    Z (2 ^ n) = conjecturedZ (2 ^ n) ∪ {(0, 1)} := by
  have h9 : ¬ 9 ∣ 2 ^ n := fun h => by
    have h3 : 3 ∣ 2 ^ n := dvd_trans (by decide) h
    exact absurd (Nat.prime_three.dvd_of_dvd_pow h3) (by decide)
  have he : Even (2 ^ n) := (Nat.even_pow' (by omega)).mpr even_two
  have ho : ¬ Odd (2 ^ n) := Nat.not_odd_iff_even.mpr he
  rw [Z_two_pow hn]
  ext x
  simp only [conjecturedZ, h9, he, ho, false_and, false_or, true_and, Set.mem_union,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end TP
