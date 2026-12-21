# M01 `QPoly.lean` — the polynomials `Q_m` (paper pp. 4785–4790: Lemmas 3.1–3.6, Prop. 3.4)

**Depends on** `Defs` (`Q`). **Provides** everything in the file; used by M02, M03.

Notation: `μ` = `ArithmeticFunction.moebius`, `ω(m) = m.primeFactors.card`,
`rad m = ∏ p ∈ m.primeFactors, p`. `Q m x = ∑_{r ∣ m} μ(r) x^{m/r}`. `Nat.divisors 0 = ∅`, so
`Q 0 = 0`.

## Algebra (any commutative ring)

* `Q_one`: `Nat.divisors_one`, `simp [Q]`.
* `map_Q`: `simp [Q, map_sum]`.
* **Prove first** the general lemma `coeff_mul_factorial`: `coeff (Q m (1+X)) i * i! = (derivative^[i] (Q m X)).eval 1` (used for Lemma 3.3, `strictMonoOn_Q`, `two_pow_le_Q`).
* `Q_prime_mul` (`p ∤ n`). Recommended: `Finset.ext` proof for the divisors (no ready-made lemma fits). If `n = 0` then `p ∣ n`, excluded. The divisors of `p n` are the disjoint
  union of `{r ∣ n}` and `{p r : r ∣ n}` (`Nat.Prime.divisors_mul`?, or
  `Nat.divisors_mul`/`Nat.Coprime.sum_divisors_mul`; or prove it by `Finset.ext`: for `s ∣ p n`,
  either `p ∣ s` and `s/p ∣ n`, or `s` is coprime to `p` and `s ∣ n`). For `r ∣ n`:
  `μ(r) x^{pn/r} = μ(r) (x^p)^{n/r}`; and `μ(pr) = -μ(r)`
  (`ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime`,
  `ArithmeticFunction.moebius_apply_prime`), `pn/(pr) = n/r`.
* `Q_prime_mul_of_dvd` (`p ∣ n`). If `n = 0` both sides are `0`. The divisors `s` of `pn` that do not
  divide `n` satisfy `p² ∣ s` (`v_p(s) = v_p(n)+1 ≥ 2`), so `μ(s) = 0`
  (`ArithmeticFunction.moebius_eq_zero_of_not_squarefree`). For `r ∣ n`, `pn/r = p (n/r)`. Use
  `Finset.sum_subset`.
* `Q_eq_Q_prod_primeFactors`. The map `r ↦ r` embeds the divisors of `rad m` in those of `m`, and the
  other divisors of `m` are not squarefree: `r` squarefree and `r ∣ m` ⟹ `r ∣ rad m`
  (`Nat.Squarefree`: `r = ∏ p ∈ r.primeFactors, p` — `Nat.prod_primeFactors_of_squarefree` — and
  `r.primeFactors ⊆ m.primeFactors` — `Nat.primeFactors_mono`). For `r ∣ rad m`:
  `m / r = (m / rad m) * (rad m / r)`; `Nat.prod_primeFactors_dvd`.
* `Q_squarefree`: write `m = p n`; squarefree gives `p ∤ n` (`Nat.squarefree_mul_iff` /
  `Nat.Squarefree` coprimality), apply `Q_prime_mul`.
* `Q_neg_of_odd`: every `m / r` is odd (`Odd.of_dvd_nat`, `Nat.div_dvd_of_dvd`), `Odd.neg_pow`.
* `Q_neg_of_four_dvd`: if `μ(r) ≠ 0`, `r` is squarefree, `4 ∤ r`, so `m/r` is even: `4 ∣ r (m/r)`;
  `m/r` odd would give `4 ∣ r` (`Nat.Coprime.dvd_of_dvd_mul_right`). `Even.neg_pow`.
* `Q_two_mul_of_odd`: `Q_prime_mul Nat.prime_two`.
* `Q_zero_right`: `m / r ≠ 0` for `r ∣ m ≠ 0`, `zero_pow`.
* `Q_one_right`: `∑_{r∣m} μ(r) = [m = 1]`: `ArithmeticFunction.coe_moebius_mul_coe_zeta` /
  `ArithmeticFunction.sum_moebius…` (search `moebius` with `zeta`); evaluate `μ * ζ = 1` at `m`.
* `Q_neg_one_right` (`m > 2`): `m` odd: `Q_neg_of_odd`, `Q_one_right`. `4 ∣ m`: `Q_neg_of_four_dvd`.
  `m = 2n`, `n` odd, `n > 1`: `Q_two_mul_of_odd` gives `Q n 1 - Q n (-1) = 0 + Q n 1 = 0`.

## `abs_Q_le` (Lemma 3.2)

`|Q_m x| ≤ ∑_{r∣m} |μ(r)| |x|^{m/r} ≤ ∑_{r ∣ m} |μ r| = 2^{ω m}`. The last sum is the number of
squarefree divisors: `ArithmeticFunction.sum_abs_moebius…`? If not found: number of subsets of
`primeFactors`, `Nat.sum_divisors_filter_squarefree` (Mathlib) with `Finset.card_powerset`. An
alternative: induction with `Nat.recOnPosPrimePosCoprime`, or reduce to squarefree `m` and use
`Finset.induction_on` over the primes.

## Nonnegative coefficients (Lemma 3.3)

Let `A_m := Q m (1 + X) ∈ ℤ[X]`, and say that a polynomial is *nonnegative* (`≥ 0`) if all its
coefficients are. Sums, products, powers and compositions of nonnegative polynomials are nonnegative
(`Polynomial.coeff_mul`, `Finset.sum_nonneg`; composition: `Polynomial.comp = ∑ coeff * q^i`,
`Polynomial.eval₂_eq_sum_range`).

`coeff_Q_one_add_X_nonneg`: `m = 0` trivial. Induction on `m` over its primes: write `m = p n`
with `p` prime (`m = 1`: `A_1 = 1 + X`).
 * `p ∣ n`: `A_m = Q n ((1+X)^p) = A_n ∘ ((1+X)^p - 1)` and `(1+X)^p - 1 ≥ 0`
   (`Polynomial.coeff_one_add_X_pow`; the constant coefficient is `0`).
 * `p ∤ n`: `A_m = A_n ∘ S - A_n` with `S := (1+X)^p - 1 = X + Y`, `Y ≥ 0` because the coefficient of
   `X` in `S` is `p ≥ 1`. For `A_n = ∑ a_i X^i`, `a_i ≥ 0`: `(X+Y)^i - X^i = ∑_{j<i} C(i,j) X^j Y^{i-j} ≥ 0`
   (or: `(X+Y)^i - X^i = Y ∑_{j<i}(X+Y)^j X^{i-1-j}`, `Commute.geom_sum₂_mul`/`geom_sum₂_mul`).
This replaces the paper's induction on derivatives (5)–(7).
Useful: `Q m (1+X) = (Q m X).comp (1+X)` (`map_Q` for `Polynomial.compRingHom`).

`eval_one_iterate_derivative_Q_nonneg`: `(derivative^[i] F).eval 1 = i! * coeff (F.comp (X+1)) i`:
`Polynomial.taylor_coeff`, `Polynomial.factorial_smul_hasseDeriv`; `Polynomial.taylor_apply`.

## Values of the first two derivatives (Lemma 3.6(a), (b))

* `eval_one_derivative_Q`: `Q_m'(1) = ∑_{r∣m} μ(r) (m/r) = φ(m)`: Mathlib
  `ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq` applied to `Nat.sum_totient`; or induction as
  for squarefree with `Nat.totient_mul_of_dvd`, `Nat.totient_mul_of_prime_of_not_dvd` (`m = 0` is separate: both sides `0`):
  `Q_{pn}'(1) = p Q_n'(1) - Q_n'(1)` or `p Q_n'(1)`.
* `eval_one_derivative_Q_squarefree`: `φ(m) = ∏ (p-1)` (`Nat.totient_eq_prod_factorization` or
  `Nat.totient_mul_prod_primeFactors`, `Nat.prod_primeFactors_of_squarefree`), or induction.
* `eval_one_derivative_derivative_Q`: induction on squarefree `m` (`Nat.recOnMul`-like: strong
  induction, `m = p n`, `p ∤ n`, `n` squarefree). From `Q_{pn} = Q_n ∘ X^p - Q_n`:
  `Q_{pn}''(1) = p² Q_n''(1) + p(p-1) Q_n'(1) - Q_n''(1)`. With `a = ∏(p_i-1)`, `b = ∏(p_i²-1)` for
  `n`: `(p²-1)(b-a) + p(p-1) a = (p²-1) b - (p-1) a`. (`(p²-1) a - p(p-1) a = (p-1)a`.)
  Primes of `pn`: `Nat.primeFactors_mul`, `Finset.prod_insert`.

## Monotonicity (Prop. 3.4), Lemma 3.5

* `strictMonoOn_Q`: for `x = 1+u`, `u ≥ 0`: `Q_m(x) = ∑_i c_i u^i`, `c_i ≥ 0` the coefficients of `A_m`,
  and `c_1 = Q_m'(1) = φ(m) > 0`. For `0 ≤ u < v`: `c_i u^i ≤ c_i v^i` and `c_1 u < c_1 v`
  (`Finset.sum_lt_sum`). Transfer from `ℤ[X]` to `ℝ` by `map_Q` with `Polynomial.eval₂RingHom`/
  `Polynomial.aeval`: `Q m (1+u) = aeval u (Q m (1+X))`, `Polynomial.aeval_eq_sum_range`.
* `Q_pos`: `m = 1`: `Q_1 x = x`. Else `Q_m x > Q_m 1 = 0`.
* `strictMonoOn_Q_of_odd`, `Q_neg_of_lt_neg_one`: from `Q_neg_of_odd`.
* `strictAntiOn_Q_of_even`: `4 ∣ m`: evenness. `m = 2n`, `n` odd: for `y ≥ 1`,
  `Q_m(-y) = Q_n(y²) + Q_n(y)`, strictly increasing in `y ≥ 1` (`y² ≥ 1`).
* `Q_pos_of_lt_neg_one`: same formulas, `Q_pos`.
* `abs_Q_le_abs_Q_neg`: odd or `4 ∣ m`: equality. `m = 2n`: `Q_m(-x) - Q_m(x) = 2 Q_n(x) ≥ 0`, and
  `Q_m(x) ≥ 0` for `x ≥ 1` (`Q_m(1) = 0`, or `Q_pos`). At `x = 1` note `n = 1`: `Q_2(1) = 0`.
* `Q_two_mul_le_Q_neg`: the same difference.
* `Q_prod_primeFactors_le`: `x ≤ x^{m / rad m}` since `m/rad m ≥ 1` and `x ≥ 1` (`le_self_pow₀`), and
  `StrictMonoOn.monotoneOn`.

## `two_pow_le_Q` (Lemma 3.6(c))

By `Q_prod_primeFactors_le` it suffices to treat `s = rad m`, but `rad m` may be `2` (for `m = 2^k`,
`k ≥ 2`): **the paper overlooks this case** (NOTEBOOK N-08). For `m = 2^k`, `k ≥ 2`:
`Q_m(x) = Q_2(x^{m/2})` and `x^{m/2} ≥ x² = 2.56`, so `Q_m(1.6) ≥ 2.56² - 2.56 = 3.99 ≥ 2`
(`Q_2` increasing on `[1, ∞)`).
Otherwise `s > 2` is squarefree with `n = ω(s) = ω(m)` primes. With `u = 3/5`,
`Q_s(1+u) = ∑ c_i u^i ≥ c_1 u + c_2 u²`, `c_1 = Q_s'(1) = a := ∏(p-1)`, `c_2 = Q_s''(1)/2 = (b-a)/2`,
`b := ∏(p²-1)`. So `Q_s(1.6) ≥ (3/5) a + (9/50)(b - a) ≥ (9/50) b`.
 * `n = 1`: `s = p ≥ 3`: `(3/5)(p-1) + (9/50)(p² - p) ≥ 6/5 + 27/25 = 2.28 ≥ 2`. (No separate case
   `p = 3` is needed, unlike in the paper.)
 * `n ≥ 2`: `b ≥ 3 · 8^{n-1}` (at most one prime is `2`, with `p²-1 = 3`; the others have
   `p² - 1 ≥ 8`), and `(9/50)·3·8^{n-1} = (27/50) 8^{n-1} ≥ 2^n` for `n ≥ 2` (`4.32 ≥ 4`; then
   induction). To prove `b ≥ 3·8^{n-1}`: `∏_{p ∈ S}(p²-1)`; if `2 ∈ S` take it out
   (`Finset.mul_prod_erase`); for the rest use `Finset.prod_le_prod₀` with `Finset.prod_const`, or work in `ℕ`, where
   `Finset.pow_card_le_prod` applies (over `ℤ`, `ℝ` it does not: `MulLeftMono` fails).

<!-- STATEMENTS (generated by scripts/sync_blueprint.py) -->

## Lean statements

### `QPoly.lean`

```lean
/-- `Q_1(x) = x`. -/
theorem Q_one (x : R) : Q 1 x = x

/-- `Q` commutes with ring homomorphisms. -/
theorem map_Q {S : Type*} [CommRing S] (φ : R →+* S) (m : ℕ) (x : R) :
    φ (Q m x) = Q m (φ x)

/-- `Q_m(x) = ∑_{r ∣ m} μ(m/r) x^r`. -/
theorem Q_eq_sum_moebius_div (m : ℕ) (x : R) :
    Q m x = ∑ r ∈ m.divisors, ((ArithmeticFunction.moebius (m / r) : ℤ) : R) * x ^ r

/-- Lemma 3.1(a): `Q_m(x) = Q_{p₁⋯p_n}(x^{m/(p₁⋯p_n)})`, `p₁, …, p_n` the prime factors of `m`. -/
theorem Q_eq_Q_prod_primeFactors {m : ℕ} (hm : m ≠ 0) (x : R) :
    Q m x = Q (∏ p ∈ m.primeFactors, p) (x ^ (m / ∏ p ∈ m.primeFactors, p))

/-- Lemma 3.1(b), in the form used for induction: `Q_{pn}(x) = Q_n(x^p) - Q_n(x)` for `p ∤ n`. -/
theorem Q_prime_mul {p n : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) (x : R) :
    Q (p * n) x = Q n (x ^ p) - Q n x

/-- Lemma 3.1(b). -/
theorem Q_squarefree {m p : ℕ} (hm : Squarefree m) (hp : p.Prime) (hpm : p ∣ m) (x : R) :
    Q m x = Q (m / p) (x ^ p) - Q (m / p) x

/-- Lemma 3.1(a) for one repeated prime: `Q_{pn}(x) = Q_n(x^p)` for `p ∣ n`. -/
theorem Q_prime_mul_of_dvd {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) (x : R) :
    Q (p * n) x = Q n (x ^ p)

/-- Lemma 3.1(c): `Q_m` is odd for `m` odd. -/
theorem Q_neg_of_odd {m : ℕ} (hm : Odd m) (x : R) : Q m (-x) = -Q m x

/-- Lemma 3.1(d): `Q_m` is even for `4 ∣ m`. -/
theorem Q_neg_of_four_dvd {m : ℕ} (hm : 4 ∣ m) (x : R) : Q m (-x) = Q m x

/-- Lemma 3.1(e): `Q_{2n}(x) = Q_n(x²) - Q_n(x)` for `n` odd. -/
theorem Q_two_mul_of_odd {n : ℕ} (hn : Odd n) (x : R) :
    Q (2 * n) x = Q n (x ^ 2) - Q n x

/-- Lemma 3.1(f). -/
theorem Q_zero_right (m : ℕ) : Q m (0 : R) = 0

/-- Lemma 3.1(g). -/
theorem Q_one_right {m : ℕ} (hm : m ≠ 1) : Q m (1 : R) = 0

/-- Lemma 3.1(h). -/
theorem Q_neg_one_right {m : ℕ} (hm : 2 < m) : Q m (-1 : R) = 0

/-- Lemma 3.2: `|Q_m(x)| ≤ 2^n` for `|x| ≤ 1`, `n` the number of prime factors of `m`. -/
theorem abs_Q_le {m : ℕ} (hm : m ≠ 0) {x : ℝ} (hx : |x| ≤ 1) :
    |Q m x| ≤ 2 ^ m.primeFactors.card

/-- The coefficients of `Q_m(1 + X)` are nonnegative (equivalent to Lemma 3.3). -/
theorem coeff_Q_one_add_X_nonneg (m i : ℕ) : 0 ≤ (Q m (1 + X : ℤ[X])).coeff i

/-- Lemma 3.3: all derivatives of `Q_m` at `1` are nonnegative. -/
theorem eval_one_iterate_derivative_Q_nonneg (m i : ℕ) :
    0 ≤ (derivative^[i] (Q m (X : ℤ[X]))).eval 1

/-- Lemma 3.6(a), for all `m`: `Q_m'(1) = φ(m)`; for `m = p₁⋯p_n` this is `∏ (p_i - 1)`. -/
theorem eval_one_derivative_Q (m : ℕ) :
    (derivative (Q m (X : ℤ[X]))).eval 1 = m.totient

/-- Lemma 3.6(a) as printed. -/
theorem eval_one_derivative_Q_squarefree {m : ℕ} (hm : Squarefree m) :
    (derivative (Q m (X : ℤ[X]))).eval 1 = ∏ p ∈ m.primeFactors, ((p : ℤ) - 1)

/-- Lemma 3.6(b). -/
theorem eval_one_derivative_derivative_Q {m : ℕ} (hm : Squarefree m) :
    (derivative (derivative (Q m (X : ℤ[X])))).eval 1 =
      ∏ p ∈ m.primeFactors, ((p : ℤ) ^ 2 - 1) - ∏ p ∈ m.primeFactors, ((p : ℤ) - 1)

/-- Proposition 3.4(a), monotonicity (on the closed half line). -/
theorem strictMonoOn_Q {m : ℕ} (hm : m ≠ 0) : StrictMonoOn (Q m : ℝ → ℝ) (Set.Ici 1)

/-- Proposition 3.4(a), positivity. -/
theorem Q_pos {m : ℕ} (hm : m ≠ 0) {x : ℝ} (hx : 1 < x) : 0 < Q m x

/-- Proposition 3.4(b), monotonicity (on the closed half line). -/
theorem strictMonoOn_Q_of_odd {m : ℕ} (hm : Odd m) :
    StrictMonoOn (Q m : ℝ → ℝ) (Set.Iic (-1))

/-- Proposition 3.4(b), sign. -/
theorem Q_neg_of_lt_neg_one {m : ℕ} (hm : Odd m) {x : ℝ} (hx : x < -1) : Q m x < 0

/-- Proposition 3.4(c), monotonicity (on the closed half line). -/
theorem strictAntiOn_Q_of_even {m : ℕ} (hm : Even m) (h0 : m ≠ 0) :
    StrictAntiOn (Q m : ℝ → ℝ) (Set.Iic (-1))

/-- Proposition 3.4(c), sign. -/
theorem Q_pos_of_lt_neg_one {m : ℕ} (hm : Even m) (h0 : m ≠ 0) {x : ℝ} (hx : x < -1) :
    0 < Q m x

/-- Lemma 3.5(a). -/
theorem abs_Q_le_abs_Q_neg (m : ℕ) {x : ℝ} (hx : 1 ≤ x) : |Q m x| ≤ |Q m (-x)|

/-- Lemma 3.5(b). -/
theorem Q_two_mul_le_Q_neg {n : ℕ} (hn : Odd n) {x : ℝ} (hx : 1 ≤ x) :
    Q (2 * n) x ≤ Q (2 * n) (-x)

/-- Lemma 3.5(c). -/
theorem Q_prod_primeFactors_le {m : ℕ} (hm : m ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    Q (∏ p ∈ m.primeFactors, p) x ≤ Q m x

/-- Lemma 3.6(c): `Q_m(1.6) ≥ 2^n` for `m > 2`, `n` the number of prime factors of `m`. -/
theorem two_pow_le_Q {m : ℕ} (hm : 2 < m) : (2 : ℝ) ^ m.primeFactors.card ≤ Q m (8 / 5)

```
