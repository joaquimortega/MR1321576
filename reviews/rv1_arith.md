# Referee report rv1: arithmetic modules M01–M04, M06

Scope: `QPoly`, `Tau`, `RealCase`, `PowersOfTwo`, `Lucas` (docs and Lean statements) and NOTEBOOK N-01–N-04, N-06–N-08, N-11, N-18, N-19, N-23.
The printed pages 4781–4790, 4793–4797, 4799–4804 were read in the scan.

## Verdicts

| Module | Statements | Written proof | Verdict |
|---|---|---|---|
| M01 `QPoly` | true, faithful | correct; some Mathlib names wrong (1.1–1.3) | accept, minor corrections |
| M02 `Tau` | true, faithful or corrected as recorded | correct; one tactic hint fails (2.1) | accept, minor corrections |
| M03 `RealCase` | true, faithful | correct; one false remark about the paper (3.1) | accept after correcting the remark |
| M04 `PowersOfTwo` | true, stronger than printed | correct and complete | accept |
| M06 `Lucas` | true, faithful | correct; one Mathlib name wrong (6.1) | accept, minor corrections |
| NOTEBOOK | – | N-11 half false (N.1); other entries in scope confirmed; five additions | correct N-11 |

No blockers. No Lean statement has to change. One major: N.1 (with 3.1).

## What was checked

**Numerically (Python, exact arithmetic; no counterexample).**
- `two_pow_le_Q`: `3 ≤ m < 400`. For `m < 300` the smallest ratio `Q_m(1.6)/2^ω` is `1.248`, at `m = 3`.
- Prop. 3.4, Lemmas 3.2 and 3.5: `1 ≤ m ≤ 60`, on rational grids in `[-1,1]` and `±[1, 36/17]`.
- `coeff_Q_one_add_X_nonneg`, Lemma 3.6(a), (b): `m ≤ 60`, symbolically. `X_dvd_P_iff`: `m ≤ 30`, symbolically. `tau_mul`: `k, r ≤ 5`, symbolically.
- `P_zero_one`, `P_one_one`, `P_neg_one_one`: `m ≤ 130`. `circle_eq_zero_iff`: `2 ≤ m ≤ 130`, `|D| ≤ 4`.
- `V_subset_Z`: odd `m ≤ 130`, `|q| ≤ 6`. `V_not_subset_Z_of_even`: even `m ≤ 130` (a witness `q ≤ 4` always exists; `q = 1` is not enough, `P_2(3,3) = 0`).
- Theorem B, all parts, and the sets `Z_m`: `m ≤ 30`, `|t| ≤ 30`, `-60 ≤ d ≤ 300`.
- `fourth_sub_fourth`: `1 ≤ y < x < 1500`. The equations of M04 and `t⁴ + 4 = 5b²`: variable of degree 4 below `200000`. `Z_four`, `Z_five`: `|t| < 100000`, all `d`.
- `exists_of_mul_pred_eq_two_sq`: `|x| ≤ 200000`; all four cases occur, and in `Z_four` they give exactly the points listed in the doc.
- `lucas_eq_sq`: odd `n < 3000`. `lucas_mod_four`: `k < 3000`. `lucas_add_two_mul`: `k, m < 60`. The Pell claim with both signs: `Y < 20000`.

These are finite tests; the general statements rest on the proofs, which I re-derived.

**By hand.**
- *`two_pow_le_Q`.* `c₁u + c₂u² = (3/5)a + (9/50)(b-a) ≥ (9/50)b` as `a ≥ 0`. `n = 1`: `2.28` at `p = 3`, increasing in `p`. `n ≥ 2`: `4.32 ≥ 4`, then factor `8` against `2`.
  `m = 2^k`, `k ≥ 2`: `2.56² - 2.56 = 3.9936`. These cases are exhaustive for `m > 2`.
- *`fourth_sub_fourth`.* Both branches descend strictly: (A) `m² < x²` since `n ≠ 0`; (B) `|e| ≤ r² < r² + s² = |x|` since `s ≠ 0`. The new `y, z` are nonzero in each. The exchange of `m`, `n` changes only the sign of `z`.
  The second use of the classification needs `gcd(k², 2l²) = 1`, which holds (`k` odd, `gcd(m,n) = 1`).
- *`Z_four`.* The four cases of `exists_of_mul_pred_eq_two_sq` are exhaustive (`x ≥ 1` by the parity of `x`; `x ≤ 0` by `x ↦ 1-x`). Rederived: the four factorizations of `t² = x + 2d`, the coprimality claims, and
  `2u⁴ - (2v²-u²)² = (u²+2v²)² - 8v⁴` in case 2. The change of sign of `(a,b)` keeps `d = ab`. Correct.
- *`Z_two_pow`.* `4 ∣ k`, so `sq_le_one_of_mul_pred_eq_two_fourth` applies to `d^{k/4}`; the split on `4d ≤ t²` is complete.
- *`lucas_eq_sq`.* `2s = 3^e k`, `k` even, `k ≥ 2`, `3 ∤ k`; `3^e` odd gives the sign `-1`; `L_k` is odd, so `2` is invertible modulo `L_k` when `L_r = 4`. Correct. The descent in `exists_lucas_of_pell` is correct, with parity `(-1)^n = ε`.
- *`region_of_odd/even`, `mem_of_small_roots`.* Borderline cases (`a = 0`, `|b| = 1`, `a = 1.6`) are covered; 15 = 6 + 3 + 6 points.

**Conventions.** `m = 0`: all statements without `m ≠ 0` hold there (`Q 0 = P 0 = 0`). The hypothesis `m ≠ 0` is necessary in `Q_eq_Q_prod_primeFactors`, `strictMonoOn_Q`, `Q_pos`, `strictAntiOn_Q_of_even`,
`Q_pos_of_lt_neg_one`, `Q_prod_primeFactors_le`, `X_dvd_P_iff`, `V_not_subset_Z_of_even`, `circle_eq_zero_iff`; and `k ≠ 0` in the three finiteness statements.

**Interfaces.** The names of these modules used in M07, M08 and M11 exist and have the hypotheses expected there.

## Findings

### M01

- **1.1 (minor) `two_pow_le_Q`, the bound `b ≥ 3·8^{n-1}`.** In this Mathlib `Finset.prod_le_prod` and `Finset.pow_card_le_prod` need `MulLeftMono`, which `ℤ` and `ℝ` do not have (checked: instance failure over `ℤ`).
  Fix: use `Finset.prod_le_prod₀` (hypotheses `0 ≤ f i`, `f i ≤ g i`) with `Finset.prod_const`; or do it in `ℕ`, where `Finset.pow_card_le_prod` works.
- **1.2 (minor) `eval_one_derivative_Q`.** `Nat.totient_prime_mul_of_dvd` and `Nat.totient_prime_mul_of_not_dvd` do not exist. Real names: `Nat.totient_mul_of_dvd`, `Nat.totient_mul_of_prime_of_not_dvd`.
  The route by `sum_eq_iff_sum_mul_moebius_eq` works, but only for `m > 0`: say that `m = 0` is separate (both sides `0`).
- **1.3 (minor) names marked "?" or "…".** For the divisors of `p n`, `Nat.Coprime.sum_divisors_mul` is about `∑ d` only and does not apply; `Nat.Coprime.divisors_mul` is awkward (`attach`). Recommend the `Finset.ext` proof as the main route.
  For `∑|μ r| = 2^ω`: no such lemma found; `Nat.sum_divisors_filter_squarefree` exists, but its index set is `(normalizedFactors n).toFinset.powerset`, not `primeFactors.powerset`. The induction on primes is safer.
- **1.4 (minor) `coeff_Q_one_add_X_nonneg`, case `p ∤ n`.** "For `n = ∑ a_i X^i`" should read "for `A_n = ∑ a_i X^i`".
- **1.5 (minor) `two_pow_le_Q`.** Say how `c₁`, `c₂` are obtained: `coeff (Q s (1+X)) i · i! = (derivative^[i] (Q s X)).eval 1`, the identity in `eval_one_iterate_derivative_Q_nonneg`. State it as a lemma; `strictMonoOn_Q` uses it too.

### M02

- **2.1 (minor) `V_not_subset_Z_eighteen`.** `decide` fails, and `simp [P, tau]` with the divisors stops at `μ 2, μ 3, μ 6, μ 9, μ 18` (checked). Either of these compiles: `by decide +kernel` for `P 18 (3:ℤ) 3 = 39312`;
  or `simp` with the five values of `μ` (`moebius_apply_prime`; `μ 9 = 0` by `moebius_eq_zero_of_not_squarefree fun h => absurd (h 3 (by decide)) (by simp)`). The alternative "from the next one" needs the two theorems exchanged in the file.
  The same remark on `μ 4` applies to `P_four` (M04).
- **2.2 (minor) docstring of `V_not_subset_Z_of_even`.** It says "for no even multiple `m` of 9"; the statement is for every even `m ≠ 0`, which is true. Say so.
- **2.3 (minor) `tau_mul`.** "`IsAlgClosed.exists_quadratic…`" does not exist. Use `IsAlgClosed.exists_pow_nat_eq` for `s² = t² - 4d` and `a = (t+s)/2`, `b = (t-s)/2`.
- **2.4 (minor) redundant hypotheses.** `hm` in the three `P_…_eq_zero_iff` is not needed for truth, and in `sum_moebius_dvd` one of `hm`, `he` suffices. The unused variable linter fires if a proof does not use them. The written proofs do use `hm`; no change needed.

### M03

- **3.1 (major, with N.1) `region_of_even`.** The remark "(The paper writes `Q_m(λ₁) > 2^n` without saying that for `λ₁ < -1.6` this uses Lemma 3.5(b).)" is false. P. 4794 reads: "from Proposition 3.4(a) and Lemmas 3.2, 3.5(b) and 3.6(c), we get `Q_m(λ₁) > 2^n`". Delete it.
- **3.2 (minor) docstring of `region_of_odd`.** It mentions `a > 0`; the hypothesis is only `|b| ≤ a`. The statement is true also for `a = 0` (`b = 0 = -a`). Correct the docstring.

### M04

- **4.1 (minor) `exists_of_mul_pred_eq_two_sq` and `Z_four`.** `Int.sq_of_isCoprime` and `Int.sq_of_gcd_eq_one` give the *first* factor as `± a0²`; for the second factor apply them to the product in the other order. Tell the implementer.
- **4.2 (minor) `sq_le_one_of_mul_pred_eq_two_fourth`.** Say explicitly that the step "so `f = 0` or `f² = 1`" is `fourth_sub_two_fourth`.

### M06

- **6.1 (minor) `lucas_eq_sq`.** `Nat.Prime.mod_four_ne_three_of_dvd_isSquare_neg_one` does not exist. No prime factor `q` is needed. This compiles, for `n % 4 = 3` and `hs : IsSquare (-1 : ZMod n)`:
  ```lean
  have hn : Odd n := Nat.odd_iff.2 (by omega)
  have h1 : jacobiSym (-1) n = -1 := by rw [jacobiSym.at_neg_one hn, ZMod.χ₄_nat_three_mod_four h]
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one h1 (by simpa using hs)
  ```
  Take `n = (L_k).toNat`. For `L_k ∣ t² + 4` use `(t · 2⁻¹)² = -1` in `ZMod n`, `2` a unit as `n` is odd.
- **6.2 (minor) `Z_five`.** "so `5 ∣ …`: with `e = 2d - t²`" is a leftover. Write: `25 e² = 5t⁴ + 20`, `e = 2d - t²`, hence `5e² = t⁴ + 4`.
- **6.3 (minor) `exists_lucas_of_pell`.** `Y = 2` is treated twice (separately and in "`Y ≥ 2`"). Both are right; keep one.

### NOTEBOOK

- **N.1 (major) N-11.** The first half is false: p. 4794 cites Lemma 3.5(b) explicitly for `R_3`. The second half is right: for `R_2` (p. 4793) only Prop. 3.4(a) is cited, and (c) is needed when `λ₁` or `λ₂` is `< -1`. Keep only that.
- **N.2 (minor) N-06.** (8) is on p. 4796, not p. 4785. The version with the restriction `m > 1` is printed on p. 4786, so the authors knew it; it was lost in (8).
- **N-01, N-02, N-03, N-04, N-07, N-08, N-18, N-19, N-23**: confirmed against the scan and numerically. `P_18(3,3) = 39312`. The printed `Z_6` omits exactly `(0,1)` and `(-1,1)` in the range tested. `Q_2(1.6) = 0.96`.
- **New entries proposed** (none affects a result of the paper):
  1. (P, p. 4801, proof of Lemma 4.5) "`P_{3^n}(3q,3q²) = 0` for all `q ∈ ℤ` and `n ∈ ℕ`" fails for `n = 1`: `P_3(3q,3q²) = 3q`. (10) covers `τ_{3^{n-1}}` only for `n ≥ 2`, the range of Lemma 4.5(a).
  2. (T, p. 4801) "`l(f^{3^n}) = (λ₁^{3^n}+λ₂^{3^n}) - (λ₁^{3^{n-1}}+λ₂^{3^{n-1}})`" has the wrong sign.
  3. (T, p. 4804, proof of D(f), case (iii)) "`m = 3` and `l(f^m) = 3`": the value is `-3` (`τ_1 - τ_3 = -1 - 2`), also by the display just above.
  4. (T, p. 4804, `(1,1)`) "congruences of `r` with respect to 3" should be modulo 6: `τ_r(1,1) = 1, -1, -2, -1, 1, 2`.
  5. (P, p. 4802, end of the proof of Prop. 4.8) System (13⁻) has no solution: `a₃² = 1`, `v = ±1` give `a₃² + 2v ∈ {3, -1}`, not squares. The printed "it implies `(X,Y) = (4,3)`" cannot hold in case (ii), where `Y = t²`.
