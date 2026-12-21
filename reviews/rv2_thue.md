# Referee rv2: M05 (`ThueApprox`, `Thue`), M07 (`OddPrimePowers`), NOTEBOOK N-09, 10, 12, 14, 17, 20, 24

## Verdicts

| Module | Statements | Written proof |
|---|---|---|
| M05 `ThueApprox.lean` | all 6 true, exactly strong enough; can be frozen | correct and complete for all `n ≥ 3`; minor repairs below |
| M05 `Thue.lean` | all 6 true; can be frozen | correct |
| M07 `OddPrimePowers.lean` | all true and faithful; can be frozen | correct; one step needs a helper lemma (finding 7) |
| NOTEBOOK entries in scope | N-09, 12, 14, 17, 20 confirmed | N-24 has the wrong location, N-10 is incomplete, two entries missing |

**No blocker, no major.** Findings are numbered; all are minor.

## 1. M05: what was re-derived

* **`mul_natDegree_le_of_pow_dvd`.** Correct, `k = 0` included.
* **`exists_aux_polynomials`.** Mathlib's exact statement (`Mathlib/NumberTheory/SiegelsLemma.lean:155`):
  `(A : Matrix α β ℤ) (hn : card α < card β) (hm : 0 < card α) : ∃ t : β → ℤ, t ≠ 0 ∧ A *ᵥ t = 0 ∧ ‖t‖ ≤ (card β * max 1 ‖A‖) ^ ((card α : ℝ) / (card β - card α))`.
  `α` = equations (`5nl`), `β` = unknowns (`6nl`): exponent `5nl/nl = 5`. Entries: `i ≤ N-1`, so the powers `i-j`, `i-j+1` are `≤ N` and
  `C(i,j) ≤ 2^N`: entry `≤ (2H)^N`, also `≥ 1`, so `max 1` is harmless. `|r_{e,v}| ≤ H^e` is right, also for `n = 1`.
  `(6nl (2H)^{3nl})^5 ≤ ((6n·2·(2H)^{3n})^5)^l`: right.
* **`wronskian_ne_zero`.** Right; covers `A = 0` (`λ = 0`, `α ≠ 0`) and `B = 0`. Used with `k = 5l`: `3nl < 5ln`.
* **`pow_dvd_leadingCoeff_wronskian`.** Right: `U B' - U' B = q₂ (A B' - A' B)`, and Mathlib's `wronskian a b = a * b' - a' * b`. The order drops from `J+1`
  to `J` exactly once. True (trivially) if the Wronskian or `U` is `0`.
* **`norm_eval_hasseDeriv_le`.** (i) `≤ N 2^N K (a+1)^N`. (ii) `N` terms, each `≤ 2^N · N 2^N K (1+a)^{N+1} ‖x-α‖^{k-j}`. `N² 4^N ≤ 8^{N+1}` is
  `N² ≤ 8·2^N`: true for all `N`. Natural subtraction `k - j` is harmless. Numerically (40000 random cases, `α ∈ ℤ`, `|α| ≤ 3`, the statement without `h`) the
  ratio left/right never exceeds `0.004`.
* **`thue_approx`.**
  - `c₂ = c(8(a+2))^{3n+1}`: `3nl+1 ≤ (3n+1)l`. Right.
  - `c₃ = 36n²c²`: the coefficients of the Wronskian are `≤ 2N·N c^{2l} = 18n²l²c^{2l} ≤ c₃^l`. Right for all `l ≥ 1`.
  - `l`: `q₂⁵ ≥ q₁^{160n}` gives `l ≥ 20`; `s = log q₂/log q₁ ∈ [1.6nl, 1.6n(l+1)) ⊂ [1.6nl, 1.68nl]`. Right.
  - `J = ⌊l/20⌋`: `1 ≤ J ≤ l/20`, `l < 20(J+1) ≤ 40J`. If all derivatives up to `J` vanish, `q₁^J ≤ c₃^l ≤ c₃^{40J}`, so `q₁ ≤ c₃^{40} ≤ D^{40} < q₁`. Right.
  - Lower bound `1/(q₁^N q₂)`: right (degree `≤ N-1`).
  - `‖x-α‖ ≤ 1`: `q₁^n ≥ D^{40} ≥ C`. Right.
  - Term (1): exponent `≤ nl(1.68+3-5+0.05) = -0.27nl ≤ -0.81l`. Term (2): `q₂^{n-1} ≥ q₁^{1.6nl(n-1)} ≥ q₁^{3.2nl}` **because `n ≥ 3`**, exponent
    `≤ -0.2nl ≤ -0.6l`. Checked exactly with rationals for `3 ≤ n < 40`, `20 ≤ l < 400`. Both terms `≤ 2^{-l} < 1/2`. Right.
* **`Thue.lean`.** `homEval_eq_prod` is right for `y = 0`. `exists_root_near`: `|x-βy| ≥ |y||α-β|/2`, right, also for `m = 0`. `thue`: the reduction by
  signs and gcd is complete; `m ≠ 0` and `g^n ∣ m` give `g ≤ |m|` and `m' ≠ 0`. `exists_root_near` returns `α ∈ roots` and `C/|y|^{n-1}`, which is what `thue_approx` takes for `y > 0`.
  `thue_cubic` holds for every `c` with `3 ∣ c`, `9 ∤ c`, negative ones included.

## 2. M05: findings

1. **`thue_approx`, final contradiction (minor, proof text).** `Real.logb`/`rpow` is avoidable. Natural exponents suffice: take fifth powers.
   With `20j ≤ l`, `20 ≤ l`, `3 ≤ n`,
   `T₁⁵ < (c₂C⁵)^{5l} q₁^{8n(l+1)+15nl-5n(5l-j)}` and `8n(l+1) + 15nl + 4l ≤ 5n(5l-j)`, so `T₁⁵ ≤ (c₂C⁵)^{5l}/q₁^{4l}`;
   `T₂⁵ ≤ (c₂C)^{5l}/q₁^{3l}`, as `8nl(n-1) - 15nl ≥ nl ≥ 3l`. Both are `≤ 2^{-5l}` once `q₁ ≥ (2c₂C⁵)²`. The exponent inequality was proved in Lean (`zify`, `nlinarith`).
   Proposed statement (it elaborates; not proved here):
   ```lean
   theorem numeric_contradiction {n l j : ℕ} (hn : 3 ≤ n) (hl : 20 ≤ l) (hj : 20 * j ≤ l)
       {c₂ C q₁ q₂ : ℝ} (hc : 1 ≤ c₂) (hC : 1 ≤ C) (hq : (2 * c₂ * C ^ 5) ^ 2 ≤ q₁) (hq₂ : 0 < q₂)
       (h1 : q₁ ^ (8 * n * l) ≤ q₂ ^ 5) (h2 : q₂ ^ 5 < q₁ ^ (8 * n * (l + 1))) :
       c₂ ^ l * ((C / q₁ ^ n) ^ (5 * l - j) + C / q₂ ^ n) * (q₁ ^ (3 * n * l) * q₂) < 1
   ```
   The other three lemmas (`exists_good_pair`, `lower_bound`, `upper_bound`) are only named; writing out their statements would help a literal implementer.
2. **Missing Mathlib names (minor).** `Polynomial.IsPrimitive.pow` does not exist: induct with `isPrimitive_one`, `IsPrimitive.mul`. `eq_prod_roots_of_monic_of_splits_id` does not exist: use
   `Polynomial.Splits.eq_prod_roots_of_monic` (or `Splits.eval_eq_prod_roots_of_monic`) with `IsAlgClosed.splits`. The other names I looked up exist.
3. **`exists_aux_polynomials` (minor, proof text).** Say that the matrix norm is not a global instance: `attribute [local instance] Matrix.seminormedAddCommGroup` is needed. The bound of the entries is `Matrix.norm_le_iff`.
   `α^e = ∑ r_{e,v} α^v` is `Polynomial.aeval_modByMonic_eq_self_of_root`. The exponent is a real power: rewrite it to `(5 : ℕ)` with `Real.rpow_natCast`.
4. **`norm_eval_hasseDeriv_le`, `hK : 1 ≤ K` (minor).** The written proof needs only `0 ≤ K`, which follows from `hcA 0`. The statement is true as it is; drop `hK`, or
   use it for `0 ≤ K`, to avoid the unused-variable linter.
5. **`exists_root_near`, `h0 : 2 ≤ natDegree` (minor).** Not used by the written proof (`Irreducible` and `Monic` already give degree `≥ 1`, so there is a root). Drop it, or use it for the existence of a root.
6. **`c₃` (minor, proof text).** The hint "`l² ≤ 2^l·2`" gives `18n²l² ≤ 36n²·2^l`, which is not `≤ (36n²)^l` at `l = 1`. State the inequality for `l ≥ 2` (here `l ≥ 20`), or treat `l = 1` directly. Say also that `hasseDeriv` commutes with `map`: `Polynomial.hasseDeriv_map`.

## 3. M07: checks

Python (`-60 ≤ t ≤ 60`, `-60 ≤ d ≤ 1300` unless stated):
* `G_k` monic of degree `k`, `G_k(0) = (-1)^k(2k+1)`, `τ_{2k+1} = t H_k(t²,d)` for `k < 25`; Eisenstein divisibility and irreducibility for every prime `2k+1 < 50`.
* Zeros of `τ_{p^j}` for `p = 3, 5, 7`: only `t = 0`, and `t² = 3d` for `p = 3`.
* `Z_3` as stated. `Z_m ∖ T` is the six points for `m = 7, 11, 13, 25, 49, 125`, and has in addition `(±2,3)` for `m = 5`. `Z_9 ∖ (T ∪ V)` contains `(±1,2)`; `Z_27 ∖ (T ∪ V)` is the six points.
* `mem_six_of_abs_le_one` for all odd `3 ≤ m < 40`, `|t| ≤ 50`. It holds also for `m = 3` (inclusion only).
* `t² - 1 = 3D³`, `D < 3000`: `t = ±1, ±2, ±5`.

By hand: `hn : n ≠ 0` is needed in `finite_Z_prime_pow` (`Z_1 ∖ T` is infinite) and not in `preimage_T` (`p^{0-1} = p^0`). The descent in `eq_zero_or_of_tau_three_pow` (form `X³-6X²+9X-3`) is right.
In `finite_sq_sub_one_eq_three_cube` the case list is complete, `D = 0` included, and the forms `c = 3, 6, 12` satisfy `thue_cubic`. `n₀ = B+2` works in `exists_Z_prime_pow`. `finite_Z_prime` applies `thue` in degree `k ≥ 3` only, with
`p = 5` from `Z_five`: this is necessary (finding 10). The statements agree with Theorem D(c)–(e), p. 4783, and Prop. 4.2, p. 4797.

## 4. M07: findings

7. **`irreducible_G`, step (i) (minor, gap in the proof text).** It uses `τ_p(t,1) = t G_k(t²)` for `t ∈ F = AlgebraicClosure (ZMod p)`, but `tau_two_mul_add_one` is stated only for integers, and `map_tau` does not reach
   elements outside the prime field. Add a helper over any commutative ring. This one was checked in Lean (no `sorry`):
   ```lean
   theorem tau_odd_one {R : Type*} [CommRing R] (t : R) : ∀ k : ℕ,
       tau (2 * k + 1) t 1 = t * aeval (t ^ 2) (G k)
     | 0 => by simp [tau, G]
     | 1 => by simp [tau, G, map_ofNat]; ring
     | k + 2 => by
       have h1 := tau_odd_one t k
       have h2 := tau_odd_one t (k + 1)
       have e : tau (2 * (k + 2) + 1) t (1 : R) =
           (t ^ 2 - 2) * tau (2 * (k + 1) + 1) t 1 - tau (2 * k + 1) t 1 := by
         show tau (2 * k + 3 + 2) t (1 : R) = (t ^ 2 - 2) * tau (2 * k + 1 + 2) t 1 - _
         simp only [tau]; ring
       rw [e, h1, h2]; simp [G, map_ofNat]; ring
   ```
8. **`finite_sq_sub_one_eq_three_cube` (minor, names).** Name the lemma that does the work: `Int.eq_pow_of_mul_eq_pow_odd` gives both cubes at once, units included.

## 5. NOTEBOOK

* **N-09** confirmed (p. 4799). **N-12** confirmed (p. 4803); it is an omitted argument rather than an error, so type C fits better. **N-14** confirmed: PDF page 20 is p. 4797, page 21 is p. 4788, page 22 is p. 4799.
  **N-17** confirmed (formula on p. 4799). **N-20** confirmed by the proof in M07.
9. **N-24 (minor, wrong location).** The heading says "Prop. 4.2(c), `Z_p`", but Lemma 4.6 is used in Prop. 4.7 (p. 4801). Prop. 4.2(c) uses [Mo, p. 278]. The content is right: `s = 2^{n-1}`, `n ≥ 3`, so `4 ∣ s`; `s = 3^{n-1}`, `n ≥ 2`, so `3 ∣ s`.
   Proposed heading: "(S, p. 4801, Lemma 4.6 and Prop. 4.7)".
10. **New entry (P, pp. 4797–4798, proof of Prop. 4.2(c)).** "Last equation has only a finite number of integer solutions if `p ≥ 5`", from [Mo, p. 278]. For `p = 5` the form has degree `(p-1)/2 = 2` in `(t², d)` and Thue's theorem does
    not apply: `x² - 5xy + 5y² = 1` has infinitely many solutions (`(1,1), (4,1), (4,3), (11,3), (11,8), …`). Finiteness for `p = 5` comes only from the explicit solution (Cohn). The argument is right for `p ≥ 7`.
11. **New entry (P, p. 4798, same proof; TeX only).** `h(z)` is written as a monic polynomial `a_0 + … + z^{(p-1)/2}`. Its leading coefficient is `∑_s C(p, 2s) = 2^{p-1}`, as all the terms `k = s` contribute, not only `s = 0`. Eisenstein still applies (`p ∤ 2^{p-1}`), and
    `h = 2^{p-1} G_k` with `G_k` monic, as the docstring of `G` says.
12. **N-10 (minor, incomplete).** The quotation should be "For `d < 0`, one gets the same condition". That is a gap: for `d < 0` the same condition would admit `(±3q, -3q²)` for `p = 3`, but `τ_3(3,-3) = 54 ≠ 0`. For `d < 0` the angles are `2kπ/N` and
    `(π+2kπ+2lπ)/N`, `N = p^{n-1}` odd; the half-sum `(1+4k+2l)π/(2N)` is never a multiple of `π`, so reality forces `cos((π+2lπ)/(2N)) = 0`, that is `t = 0`. (Or: the eigenvalues are real, and Theorem B applies.) The conclusion of Lemma 4.5(a) is right.

## 6. Limits

Only the scan pages 4783, 4788, 4797, 4799–4801, 4803 were read for the entries above; p. 4798 was read in the TeX. The Lean proofs of M05 and M07 are still `sorry`; nothing here was verified by a full build.
