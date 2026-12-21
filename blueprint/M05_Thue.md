# M05 `ThueApprox.lean`, `Thue.lean` — Thue's theorem

> **Quality pass.** `Thue.lean` now also holds `homEval_zero_right` and `cast_homEval`
> (`H(x, y) = y^n h(x / y)`), moved from `OddPrimePowers.lean`, and uses them in `homEval_eq_prod`.

Quoted by the paper as [Mo, p. 278] (p. 4798) and through Lemma 4.6 [Mo, p. 265]. **Depends on** Defs
(`homEval`). **Provides** `thue`, `thue_cubic`; used by M07.

`h ∈ ℤ[X]` monic irreducible, `n = deg h ≥ 3`, `α ∈ ℂ` a root. We allow non-real `α`.
Write `F̃` for the image of `F ∈ ℤ[X]` in `ℂ[X]` and `D_j` for `Polynomial.hasseDeriv j`.

## `ThueApprox.lean`

**`mul_natDegree_le_of_pow_dvd`.** Induction on `k`. `k = 0` trivial. If `(X-α)^{k+1} ∣ G̃`, then `α` is a
root of `G`, so `h ∣ G` (`h` is the minimal polynomial over `ℤ`: `minpoly.isIntegrallyClosed_dvd`,
`minpoly.isIntegrallyClosed_eq…`; or over `ℚ` with Gauss, `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`,
`Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast`). `G = h G₁`, `G₁ ≠ 0`. `α` is a simple root
of `h̃` (`h` irreducible over `ℚ`, char 0, separable: `Irreducible.separable`), so
`(X-α)^k ∣ G̃₁` (`rootMultiplicity_mul`). `deg G = n + deg G₁` (`Monic.natDegree_mul'`).

**`exists_aux_polynomials`.** Let `N = 3nl`. Unknowns: `a_0..a_{N-1}`, `b_0..b_{N-1}`: `6nl` integers.
Equations: `D_j(Ã - α B̃)(α) = 0` for `j < 5l`, where
`D_j(Ã - αB̃)(α) = ∑_i C(i,j)(a_i α^{i-j} - b_i α^{i-j+1})`. (`D_j` is `ℂ`-linear.)
Reduce powers: `X^e %ₘ h = ∑_{v<n} r_{e,v} X^v`, `r_{e,v} ∈ ℤ`, `α^e = ∑_v r_{e,v} α^v`. It suffices to solve
the `5nl` integer equations `∑_i C(i,j)(a_i r_{i-j,v} - b_i r_{i-j+1,v}) = 0` (terms with `i < j` are `0`),
`j < 5l`, `v < n`. Bound: `|r_{e,v}| ≤ H^e` where `H = 1 + max |coeff h|`: `X^{e+1} %ₘ h`:
`r_{e+1,v} = r_{e,v-1} - r_{e,n-1} h_v`, so `|r_{e+1,v}| ≤ H · max_v|r_{e,v}|`. (Also `|r_{0,v}| ≤ 1`.)
So every matrix entry is at most `2^N H^N` in absolute value (`Nat.choose_le_two_pow`).
`Int.Matrix.exists_ne_zero_int_vec_norm_le` with `6nl` unknowns (index type
`Fin N ⊕ Fin N`), `5nl` equations (`Fin (5l) × Fin n`); exponent `5nl/(6nl-5nl) = 5`; so
`‖(a,b)‖ ≤ (6nl · 2^N H^N)^5 ≤ c^l` with `c = (6n · 2 · (2H)^{3n})^5` (`l ≤ 2^l`). The norm of the matrix is the
sup of the entries (`Matrix.norm_le_iff`, as in Mathlib's file). Put `A = ∑ a_i X^i`, `B = ∑ b_i X^i`.
Divisibility: `(X-α)^{k} ∣ W` iff `D_j W(α) = 0` for all `j < k`
(`Polynomial.X_sub_C_pow_dvd_iff` + `taylor_coeff`: `taylor α W` has `coeff j = (D_j W).eval α`, and
`X^k ∣ taylor α W` by `Polynomial.X_pow_dvd_iff`).

**`wronskian_ne_zero`.** Suppose `A B' = A' B`. Put `W = Ã - αB̃`, `(X-α)^k ∣ W`.
 * `B = 0`: `A ≠ 0`, `(X-α)^k ∣ Ã`, so `kn ≤ deg A < kn`: contradiction.
 * `B ≠ 0`: over `ℚ`, `A = λ B` with `λ ∈ ℚ`: with `g = gcd(A,B)`, `A = g A₁`, `B = g B₁`, coprime,
   `wronskian A B = g² · wronskian A₁ B₁`, `IsCoprime.wronskian_eq_zero_iff`, derivative zero ⟹ constant
   (`Polynomial.natDegree_eq_zero_of_derivative_eq_zero`). So `W = (λ - α) B̃` and `λ ≠ α` as `α` is
   irrational (`deg h ≥ 2`: a rational root of an irreducible polynomial forces degree 1;
   `Polynomial.degree_eq_one_of_irreducible_of_root`). So `(X-α)^k ∣ B̃`, `kn ≤ deg B < kn`:
   contradiction.

**`pow_dvd_leadingCoeff_wronskian`.** Over `ℚ` let `U = q₂A - p₂B`, `r = p₁/q₁`. The hypothesis gives
`(X-r)^{J+1} ∣ U`, so `(X-r)^J ∣ U'` and `(X-r)^J ∣ U B' - U' B = q₂ · wronskian A B` (wronskian is
bilinear and alternating: `wronskian_self_eq_zero`). Hence `(q₁X - p₁)^J ∣ wronskian A B` in `ℚ[X]`; the
polynomial `q₁X - p₁` is primitive (`IsCoprime p₁ q₁`), so is its power
(`Polynomial.IsPrimitive.pow`), and divisibility holds in `ℤ[X]`
(`Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast` or `IsPrimitive.dvd_of_fraction_map_dvd_fraction_map`).
Compare leading coefficients (`Polynomial.leadingCoeff_mul`, `leadingCoeff_pow`).

**`norm_eval_hasseDeriv_le`.** `a := ‖α‖`. `N = 0` : `A = B = 0`? (hypothesis `natDegree < 0` is absurd.)
`Ã - rB̃ = W - (r-α)B̃`.
 (i) `‖D_jB̃(x)‖ ≤ ∑_{i<N} C(i,j) K ‖x‖^{i-j} ≤ N 2^N K (a+1)^N`, `‖x‖ ≤ a+1`.
 (ii) Taylor at `α`: `(D_jW)(x) = ∑_{i} C(i+j, j) (D_{i+j}W)(α) (x-α)^i` over `i + j < N`, with
 `(D_{i+j}W)(α) = 0` for `i + j < k`. (`hasseDeriv_comp`, `taylor`/`sum_taylor_eq`.)
 `‖(D_eW)(α)‖ ≤ ∑_{i<N} C(i,e) K(1+a) a^{i-e} ≤ N 2^N K (1+a)^{N+1}`. For `i ≥ k - j`:
 `‖x-α‖^i ≤ ‖x-α‖^{k-j}` (natural subtraction; fine if `j > k`). Total
 `≤ N · 2^N · N 2^N K(1+a)^{N+1} ‖x-α‖^{k-j}`.
 Since `N ≤ 2^{N/2}·…`: use `N·N ≤ 2·2^N ≤ …`: `N² 4^N ≤ 8^{N+1}` (`N² ≤ 8·2^N`; Mathlib/induction). Both
 parts are `≤ K (8(a+2))^{N+1}(…)`.

**`thue_approx`.** WLOG `C ≥ 1`. Suppose the set `S` is infinite. For each `q` only finitely many `p`
occur (`|p - αq| ≤ C`), so `q` is unbounded on `S`. Let `c` be the constant of
`exists_aux_polynomials`; `N = 3nl`, `K = c^l`.
 * `c₂ := c · (8(a+2))^{3n+1}`: then `K (8(a+2))^{N+1} ≤ c₂^l` for `l ≥ 1`.
 * `c₃ := 36 n² c²`: the coefficients of `wronskian A B` are at most `2 · N · (N c^l) c^l ≤ c₃^l` in absolute
   value (`18 n² l² ≤ (36n²)^l`, as `l² ≤ 2^l · 2`…; induction).
 * `D := 2 c₂ c₃ C⁵` (`≥ 1`, larger than each factor). Take `(p₁,q₁) ∈ S` with `q₁ ≥ D^{40} + 1`, `q₁ ≥ 2`,
   then `(p₂,q₂) ∈ S` with `q₂ ≥ q₁^{32n}`.
 * Let `l` be the natural number with `q₁^{8nl} ≤ q₂⁵ < q₁^{8n(l+1)}` (`Nat.log`; `Nat.find`). Since
   `q₂⁵ ≥ q₁^{160 n}`, `l ≥ 20`. (So `q₂ ≈ q₁^s` with `s ∈ [1.6nl, 1.6n(l+1)) ⊂ [1.6nl, 1.68nl]`.)
 * `A, B` for this `l`; `Δ = wronskian A B ≠ 0` (`wronskian_ne_zero` with `k = 5l`: `3nl < 5l·n`).
   `J := l / 20` (floor), `J ≥ 1`, `40 J ≥ l`. If `D_j(q₂A - p₂B)(p₁/q₁) = 0` for all `j ≤ J`, then
   `q₁^J ∣ lead Δ ≠ 0`, `q₁^J ≤ c₃^l ≤ c₃^{40J}`, so `q₁ ≤ c₃^{40}`: contradiction. Fix `j ≤ J` with
   `D_j(q₂A - p₂B)(p₁/q₁) ≠ 0`.
 * *Lower bound.* `q₁^N · D_j(q₂A - p₂B)(p₁/q₁)` is a nonzero integer (degree `≤ N`), so with
   `r₂ = p₂/q₂`: `|D_j(A - r₂B)(p₁/q₁)| ≥ 1/(q₁^N q₂)`.
 * *Upper bound.* `|p_i/q_i - α| ≤ C q_i^{-n}` (`≤ 1` for `i = 1`). So
   `|D_j(A - r₂B)(p₁/q₁)| ≤ c₂^l (C^{5l} q₁^{-n(5l-j)} + C q₂^{-n})`.
 * *Contradiction*: multiply by `q₁^{3nl} q₂`; it suffices that both terms are `< 1/2`.
   (1) `c₂^l C^{5l} q₂ q₁^{3nl - n(5l - j)}`: `20 j ≤ l`. Raise to the power 20 or compare exponents:
   `q₂⁵ < q₁^{8n(l+1)}`, `8(l+1) ≤ 8.4 l`. In exponents of `q₁` divided by `nl`:
   `1.68 + 3 - 5 + 0.05 = -0.27`. So the term is `< (c₂C⁵)^l q₁^{-0.27nl} ≤ (c₂C⁵ q₁^{-0.81})^l ≤ 2^{-l}·…`;
   `q₁ ≥ D^{40}` is far more than enough.
   (2) `c₂^l C q₁^{3nl} q₂^{1-n}`: `q₂^{5(n-1)} ≥ q₁^{8nl(n-1)} ≥ q₁^{16nl}`, so `q₂^{1-n} ≤ q₁^{-3.2nl}` and the term
   is `≤ c₂^l C q₁^{-0.2nl} ≤ (c₂ C q₁^{-0.6})^l < 1/2`.
   In Lean avoid real powers: take fifth powers (lemma `numeric_contradiction`). With `20j ≤ l`, `20 ≤ l`, `3 ≤ n`:
   `T₁⁵ < (c₂C⁵)^{5l} q₁^{8n(l+1)+15nl-5n(5l-j)}` and `8n(l+1) + 15nl + 4l ≤ 5n(5l-j)` (`zify`, `nlinarith`), so `T₁⁵ ≤ (c₂C⁵)^{5l}/q₁^{4l}`;
   `T₂⁵ ≤ (c₂C)^{5l}/q₁^{3l}`, as `8nl(n-1) - 15nl ≥ nl ≥ 3l`. Both are `≤ 2^{-5l}` once `q₁ ≥ (2c₂C⁵)²`, so `T₁, T₂ ≤ 2^{-l} < 1/2`.
 Split this into lemmas, all in `ThueApprox.lean`: `exists_good_pair` (an infinite `S` contains elements with `q` larger than any bound),
 `exists_l` (given `2 ≤ q₁`, `q₁^{32n} ≤ q₂`: there is `l ≥ 20` with `q₁^{8nl} ≤ q₂⁵ < q₁^{8n(l+1)}`),
 `exists_nonvanishing` (the `j ≤ l/20` above), `lower_bound` (`F ∈ ℤ[X]`, `deg F ≤ N`, `F(p/q) ≠ 0` ⟹ `1 ≤ |F(p/q)| q^N`), `upper_bound` (from
 `norm_eval_hasseDeriv_le`), `numeric_contradiction` (in the scaffold).

**Remarks on Mathlib** (from the review rv2).
 * The sup norm of a matrix is not a global instance: `attribute [local instance] Matrix.seminormedAddCommGroup` (or `Matrix.linftyOpNorm…` is *not* what Siegel's lemma uses; look
   at the file). Entries: `Matrix.norm_le_iff`. The exponent in Siegel's lemma is a real number `5nl/(6nl-5nl)`: show it equals `((5:ℕ):ℝ)`, then `Real.rpow_natCast`.
 * `α^e = ∑ r_{e,v} α^v`: `Polynomial.aeval_modByMonic_eq_self_of_root`.
 * `Polynomial.IsPrimitive.pow` does not exist: induction with `isPrimitive_one`, `IsPrimitive.mul`.
 * `hasseDeriv` commutes with `map`: `Polynomial.hasseDeriv_map`.
 * Splitting over `ℂ`: `Polynomial.Splits.eq_prod_roots_of_monic` with `IsAlgClosed.splits`.
 * `18n²l² ≤ (36n²)^l`: for `l = 1` directly, for `l ≥ 2` from `(36n²)^l ≥ 36^{l-1}·36 n⁴ …` or simply `l² ≤ 2·36^{l-1}` and `n² ≤ n^{2l}`.
 * `norm_eval_hasseDeriv_le` has no hypothesis on the sign of `K`: `0 ≤ K` follows from `hcA 0`.

## `Thue.lean`

* `homEval_mul`: termwise, `Finset.mul_sum`.
* `homEval_eq_prod`: for `y ≠ 0`, `H(x,y) = y^n h̃(x/y)` and `h̃ = ∏ (X - α)` (splits over `ℂ`, monic:
  `Polynomial.eq_prod_roots_of_monic_of_splits_id` or the current name); for `y = 0`: both are `x^n`
  (`card roots = n`).
* `finite_homEval_left`: `H(x,y)` for fixed `y` is a monic polynomial of degree `n ≥ 1` in `x`:
  `h.map`-like `∑ coeff h i * y^{n-i} X^i`; roots of it minus `m`. Alternatively by `homEval_eq_prod`: if
  `H(x,y) = m`, then some `|x - αy| ≤ |m|^{1/n} ≤ |m| + 1`, so `x` is bounded.
* `exists_root_near`: the roots `α_1,…,α_n` are distinct (`h` separable). Let `δ > 0` be a lower bound of
  `|α_i - α_j|/2` (`i ≠ j`), `δ ≤ 1`. For a solution pick `α` minimizing `|x - αy|`. For `β ≠ α`:
  `|y||α-β| ≤ |x-αy| + |x-βy| ≤ 2|x-βy|`, so `|x-βy| ≥ δ|y|`. So `|x-αy| δ^{n-1}|y|^{n-1} ≤ |m|`;
  `C = |m|/δ^{n-1}`.
* `thue`: solutions with `y = 0`: `finite_homEval_left`. Solutions with `y < 0`: `(x,y) ↦ (-x,-y)` maps them to
  solutions for `(-1)^n m` (`homEval_mul` with `g = -1`). So it suffices to treat `y > 0`, for all `m ≠ 0`.
  Let `g = gcd(x,y) > 0`; `g^n ∣ m`, so `g ∣ m`, `g ≤ |m|`, and `(x/g, y/g)` is a coprime solution for
  `m' = m/g^n`, `|m'| ≤ |m|`. So the solutions with `y > 0` lie in the union over `1 ≤ g ≤ |m|` and
  `0 < |m'| ≤ |m|` of the images under `g·` of the coprime solutions for `m'`. These are finite by
  `exists_root_near` and `thue_approx`, a finite union over the roots `α` (each satisfies `aeval α h = 0`).
* `thue_cubic`: `h = X³ - C c` is monic of degree 3, Eisenstein at `3`
  (`Polynomial.IsEisensteinAt.irreducible`, `(3)` prime ideal; `X_pow_sub_C` lemmas), and
  `homEval h x y = x³ - c y³` (`Finset.sum_range_succ`, `coeff_X_pow`, `coeff_C`).

## Implementation notes

The written proof was followed; no step was wrong or missing.
 * `nodup_roots_of_monic_irreducible` (simple roots) is in `ThueApprox.lean` and used by both files.
 * `norm_eval_hasseDeriv_le` is split into the bound from the coefficients
   (`norm_eval_hasseDeriv_le_of_coeff`), the Taylor part (`norm_eval_hasseDeriv_le_of_taylor`)
   and the constants (`pow_estimates`).
 * `upper_bound` is not a separate lemma: it is `norm_eval_hasseDeriv_le` inside
   `false_of_nonvanishing`, which is the final contradiction. `exists_good_pair` takes an integer
   bound; `exists_l` is stated over `ℕ`.
 * `numeric_contradiction` is split into `numeric_term_one` and `numeric_term_two`.

<!-- STATEMENTS (generated by scripts/sync_blueprint.py) -->

## Lean statements

### `ThueApprox.lean`

```lean
/-- The complex roots of a monic irreducible integer polynomial are simple. -/
theorem nodup_roots_of_monic_irreducible {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) :
    (h.map (Int.castRingHom ℂ)).roots.Nodup

/-- An integer polynomial `G ≠ 0` divisible in `ℂ[X]` by `(X - α)^k`, `α` a root of the monic
irreducible `h`, has degree at least `k · deg h`. -/
theorem mul_natDegree_le_of_pow_dvd {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) {α : ℂ}
    (hα : aeval α h = 0) {G : ℤ[X]} (hG : G ≠ 0) {k : ℕ}
    (hdvd : (X - C α) ^ k ∣ G.map (Int.castRingHom ℂ)) : k * h.natDegree ≤ G.natDegree

/-- Siegel's lemma for the auxiliary polynomials: with `n = deg h` there is `c ≥ 1` such that for
every `l ≥ 1` there are `A, B ∈ ℤ[X]`, not both zero, of degree `< 3nl`, with coefficients bounded
by `c^l`, such that `(X - α)^{5l}` divides `A - α B` in `ℂ[X]`. -/
theorem exists_aux_polynomials {h : ℤ[X]} (hm : h.Monic) (h0 : h.natDegree ≠ 0) {α : ℂ}
    (hα : aeval α h = 0) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ l : ℕ, l ≠ 0 → ∃ A B : ℤ[X], (A ≠ 0 ∨ B ≠ 0) ∧
      A.natDegree < 3 * h.natDegree * l ∧ B.natDegree < 3 * h.natDegree * l ∧
      (∀ i, |(A.coeff i : ℝ)| ≤ c ^ l) ∧ (∀ i, |(B.coeff i : ℝ)| ≤ c ^ l) ∧
      (X - C α) ^ (5 * l) ∣
        A.map (Int.castRingHom ℂ) - C α * B.map (Int.castRingHom ℂ)

/-- The Wronskian of the auxiliary polynomials is not zero. -/
theorem wronskian_ne_zero {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) (h2 : 2 ≤ h.natDegree)
    {α : ℂ} (hα : aeval α h = 0) {A B : ℤ[X]} (hAB : A ≠ 0 ∨ B ≠ 0) {k : ℕ}
    (hA : A.natDegree < k * h.natDegree) (hB : B.natDegree < k * h.natDegree)
    (hdvd : (X - C α) ^ k ∣ A.map (Int.castRingHom ℂ) - C α * B.map (Int.castRingHom ℂ)) :
    wronskian A B ≠ 0

/-- Non-vanishing: if the first `J + 1` divided derivatives of `q₂ A - p₂ B` vanish at the reduced
fraction `p₁/q₁`, then `q₁^J` divides the leading coefficient of the Wronskian of `A` and `B`. -/
theorem pow_dvd_leadingCoeff_wronskian {A B : ℤ[X]} {p₁ q₁ p₂ q₂ : ℤ} (hq₁ : q₁ ≠ 0)
    (hq₂ : q₂ ≠ 0) (hco : IsCoprime p₁ q₁) {J : ℕ}
    (hz : ∀ j ≤ J, aeval ((p₁ : ℚ) / q₁) (hasseDeriv j (C q₂ * A - C p₂ * B)) = 0) :
    q₁ ^ J ∣ (wronskian A B).leadingCoeff

/-- Upper bound for the divided derivatives of `A - r B` at `x₁` close to `α`, `r` close to `α`. -/
theorem norm_eval_hasseDeriv_le {α : ℂ} {N k : ℕ} {K : ℝ} {A B : ℤ[X]}
    (hA : A.natDegree < N) (hB : B.natDegree < N) (hcA : ∀ i, |(A.coeff i : ℝ)| ≤ K)
    (hcB : ∀ i, |(B.coeff i : ℝ)| ≤ K)
    (hdvd : (X - C α) ^ k ∣ A.map (Int.castRingHom ℂ) - C α * B.map (Int.castRingHom ℂ))
    (j : ℕ) {x r : ℂ} (hx : ‖x - α‖ ≤ 1) :
    ‖(hasseDeriv j (A.map (Int.castRingHom ℂ) - C r * B.map (Int.castRingHom ℂ))).eval x‖ ≤
      K * (8 * (‖α‖ + 2)) ^ (N + 1) * (‖x - α‖ ^ (k - j) + ‖r - α‖)

/-- The numerical contradiction at the end of the proof of Thue's theorem. -/
theorem numeric_contradiction {n l j : ℕ} (hn : 3 ≤ n) (hl : 20 ≤ l) (hj : 20 * j ≤ l)
    {c₂ C q₁ q₂ : ℝ} (hc : 1 ≤ c₂) (hC : 1 ≤ C) (hq : (2 * c₂ * C ^ 5) ^ 2 ≤ q₁) (hq₂ : 0 < q₂)
    (h1 : q₁ ^ (8 * n * l) ≤ q₂ ^ 5) (h2 : q₂ ^ 5 < q₁ ^ (8 * n * (l + 1))) :
    c₂ ^ l * ((C / q₁ ^ n) ^ (5 * l - j) + C / q₂ ^ n) * (q₁ ^ (3 * n * l) * q₂) < 1

/-- **Thue's theorem**: rational approximations of an algebraic integer of degree `n ≥ 3`. -/
theorem thue_approx {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) (h3 : 3 ≤ h.natDegree)
    {α : ℂ} (hα : aeval α h = 0) (C : ℝ) :
    {x : ℤ × ℤ | 0 < x.2 ∧ IsCoprime x.1 x.2 ∧
      ‖(x.1 : ℂ) - α * x.2‖ ≤ C / (x.2 : ℝ) ^ (h.natDegree - 1)}.Finite

```

### `Thue.lean`

```lean
/-- `homEval` is homogeneous. -/
theorem homEval_mul (h : ℤ[X]) (g x y : ℤ) :
    homEval h (g * x) (g * y) = g ^ h.natDegree * homEval h x y

/-- `H(x, 0) = x^{deg h}` for monic `h`. -/
theorem homEval_zero_right {h : ℤ[X]} (hm : h.Monic) (x : ℤ) :
    homEval h x 0 = x ^ h.natDegree

/-- `H(x, y) = y^n h(x / y)` for `y ≠ 0`, `n = deg h`. -/
theorem cast_homEval {K : Type*} [Field K] (h : ℤ[X]) (x : ℤ) {y : ℤ} (hy : (y : K) ≠ 0) :
    ((homEval h x y : ℤ) : K) = (y : K) ^ h.natDegree * aeval ((x : K) / y) h

/-- Factorization over `ℂ`: `H(x, y) = ∏ (x - α y)`, `α` running over the roots of `h`. -/
theorem homEval_eq_prod {h : ℤ[X]} (hm : h.Monic) (x y : ℤ) :
    ((homEval h x y : ℤ) : ℂ) =
      ((h.map (Int.castRingHom ℂ)).roots.map fun α => (x : ℂ) - α * y).prod

/-- For fixed `y`, `H(x, y) = m` has finitely many solutions `x`. -/
theorem finite_homEval_left {h : ℤ[X]} (hm : h.Monic) (h0 : h.natDegree ≠ 0) (y m : ℤ) :
    {x : ℤ | homEval h x y = m}.Finite

/-- Every solution of `H(x, y) = m`, `y ≠ 0`, is a good approximation of some root of `h`. -/
theorem exists_root_near {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) (m : ℤ) :
    ∃ C : ℝ, ∀ x y : ℤ, y ≠ 0 → homEval h x y = m →
      ∃ α ∈ (h.map (Int.castRingHom ℂ)).roots,
        ‖(x : ℂ) - α * y‖ ≤ C / |(y : ℝ)| ^ (h.natDegree - 1)

/-- **Thue's theorem** on binary forms. -/
theorem thue {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) (h3 : 3 ≤ h.natDegree) {m : ℤ}
    (hm0 : m ≠ 0) : {x : ℤ × ℤ | homEval h x.1 x.2 = m}.Finite

/-- The cubic case `x³ - c y³ = m` for `c` such that `X³ - c` is Eisenstein at `3`. -/
theorem thue_cubic {c m : ℤ} (h3 : 3 ∣ c) (h9 : ¬ 9 ∣ c) (hm : m ≠ 0) :
    {x : ℤ × ℤ | x.1 ^ 3 - c * x.2 ^ 3 = m}.Finite

```
