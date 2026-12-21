# M04 `PowersOfTwo.lean` — `Z_2`, `Z_4`, `Z_{2^n}` (Prop. 4.2(a), 4.7(a), 4.8; Theorem D(b))

**Depends on** M02, M03. **Provides** `Z_two`, `Z_four`, `Z_two_pow`; used by M11.

The paper quotes Mordell (pp. 13, 265, 269, 270, 271), Cohn [C2] and Ljunggren [L] here. The proof
below is self-contained: everything reduces to `fourth_sub_fourth`.

## `fourth_sub_fourth`: `x⁴ - y⁴ = z²` ⟹ `y = 0` or `z = 0`

Suppose `y ≠ 0`, `z ≠ 0`, and choose a counterexample with `|x|` minimal (strong induction on
`x.natAbs`, for all `y, z`). `x ≠ 0`.
1. *Coprime.* If a prime `p` divides `x` and `y`, then `p⁴ ∣ z²`, so `p² ∣ z` (`Int.pow_dvd_pow_iff`),
   and `(x/p, y/p, z/p²)` is a smaller counterexample. So `IsCoprime x y`.
2. `(z)² + (y²)² = (x²)²`: `PythagoreanTriple z (y^2) (x^2)`, coprime. Use
   `PythagoreanTriple.coprime_classification` : there are coprime `m, n` of different parity with
   `x² = ±(m²+n²)` (so `+`) and either (A) `z = 2mn`, `y² = m²-n²`, or (B) `z = m²-n²`, `y² = 2mn`.
3. (A): `m⁴ - n⁴ = (m²-n²)(m²+n²) = (yx)²`. `n ≠ 0` (`z ≠ 0`), `xy ≠ 0`, `m² < m²+n² = x²`, so
   `|m| < |x|`: contradiction with minimality.
4. (B): `mn > 0` (`y ≠ 0`); changing both signs, `m, n > 0`. By symmetry let `n` be even, `m` odd (`z`
   is not used below, so the symmetry is harmless). `m · (2n) = y²`, `IsCoprime m (2n)`:
   `m = k²`, `2n = j²` (`Int.sq_of_isCoprime` / `Int.sq_of_gcd_eq_one`, signs from positivity),
   `j = 2l`, `n = 2l²`, `l ≠ 0`. So `(k²)² + (2l²)² = x²`, a coprime triple with `k` odd. Classification
   (`k²` is odd): coprime `r, s` with `k² = r² - s²`, `2l² = 2rs`, `x = ±(r²+s²)`. So `rs = l² > 0`;
   changing signs `r, s > 0`, `r = e²`, `s = f²`, and `e⁴ - f⁴ = k²`, `f ≠ 0`, `k ≠ 0`, and
   `|e| ≤ e⁴ = r² < r²+s² = |x|`. Contradiction.

## Consequences

* `eq_zero_of_fourth_sub_two_sq`: `u⁴ - 1 = 2b²`. `u` is odd. Then `(u²-1)(u²+1) = 2b²`,
  `u²+1 = 2v`, `v` odd, `u²-1 = 2(v-1)`; so `4 v (v-1) = 2b²`, `b = 2c`, `v(v-1) = 2c²`; `v > 0` odd
  coprime to `v-1`: `v · ((v-1)/2) = c²`, so `(v-1)/2 = f²`, i.e. `u² - 1 = 4f²`, `(u-2f)(u+2f) = 1`,
  `f = 0`, so `u² = 1`, `b = 0`. (Alternative: `(b²)² … `: `u⁸ - (…)`; the above is elementary.)
* `sq_eq_one_of_fourth_add_one`: `u⁴ + 1 = 2b²`: `u` odd, and `4b⁴ = (u⁴+1)²`, so
  `4(b⁴ - u⁴) = (u⁴-1)²`; `u⁴ - 1 = 2w`, `b⁴ - u⁴ = w²`. `fourth_sub_fourth`: `u = 0` (impossible) or
  `w = 0`, `u⁴ = 1`, `u² = 1`.
* `fourth_sub_two_fourth`: `+1`: `eq_zero_of_fourth_sub_two_sq` with `b²`. `-1`: previous item with
  `b²`: `a² = 1`, so `2b⁴ = 2`, `b² = 1`.
* `sq_eq_one_add_eight_fourth`: `w` odd, `w = 2v' + 1`: `4v'(v'+1) = 8v⁴`, `v'(v'+1) = 2v⁴`; apply
  `sq_le_one_of_mul_pred_eq_two_fourth` with `x = v'+1` (state it before).
* `exists_of_mul_pred_eq_two_sq`: `x(x-1) = 2y²`. `x`, `x-1` coprime of different parity.
  `x ≥ 1`: if `x` odd, `x · ((x-1)/2) = y²`, coprime, nonnegative: `x = a²`, `(x-1)/2 = b²`. If `x`
  even, `(x/2)(x-1) = y²`: `x = 2b²`, `x-1 = a²`. `x ≤ 0`: apply this to `1-x ≥ 1`:
  `(1-x)(-x) = 2y²`. The sign of `a` is chosen so that `y = ab` (`y² = a²b²`, `sq_eq_sq_iff_abs_eq_abs`).
  (`Int.sq_of_gcd_eq_one`/`Int.sq_of_isCoprime` give the *first* factor as `± square`; apply
  them to the product in the other order for the second factor; use nonnegativity.)
* `sq_le_one_of_mul_pred_eq_two_fourth`: previous item with `y²` instead of `y`: `y² = ab`, so
  `|a||b| = y²`, `a, b` coprime (`a² - 2b² = ±1`), `|a| = e²`, `|b| = f²`: `e⁴ - 2f⁴ = ±1` in the four cases. By `fourth_sub_two_fourth`, `f = 0`, `y = 0`; or `f² = 1`
  and `e⁴ ∈ {1, 3}`, `e⁴ = 1`, so `y⁴ = e⁴f⁴ = 1`, `y² = 1`.

## `Z_2`, `P_4`, `Z_4`

* `Z_two`: `P_2 = t - t² + 2d`. `P_four`: `P_prime_pow_eq` or `P_eq_neg_sum`, `simp [tau]`, `ring` (`simp` does not know `μ 4 = 0`; give it).
* `Z_four`. (⊇) computation. (⊆) `P_4(t,d) = P_2(x, d²)`, `x = t² - 2d` (`P_prime_pow`, or `ring` from
  `P_four`), so `x(x-1) = 2d²` and `t² = x + 2d`. Take `a, b` with `d = ab`:
  1. `x = a²`, `a² - 2b² = 1`: `t² = a(a+2b)`, `a` odd, `IsCoprime a (a+2b)`. Changing the signs of `a`
     and `b`, `a > 0`; `t² ≥ 0`. If `a + 2b = 0` then `a` is even, no. So `a = u²`, and
     `u⁴ - 2b² = 1`: `b = 0`, `d = 0`, `a = 1`, `t² = 1`: `(±1, 0)`.
  2. `x = 2b²`, `2b² - a² = 1`: `t² = 2b(a+b)`; `a, b` odd coprime; `b > 0` after a sign change.
     `t² = 4 · b · ((a+b)/2)`, `IsCoprime b ((a+b)/2)`; `a+b ≥ 0`. So `b = u²`, `(a+b)/2 = v²`,
     `a = 2v² - u²` and `2u⁴ - (2v²-u²)² = 1`, i.e. `(u²+2v²)² = 1 + 8v⁴`. So `v = 0` or `v² = 1`.
     `v = 0`: `a = -b`, `b² = 1`, `d = -1`, `t = 0`: `(0,-1)`. `v² = 1`: `(u²+2)² = 9`, `u² = 1`,
     `b = 1`, `a = 1`, `d = 1`, `t² = 4`: `(±2, 1)`.
  3. `x = -a²`, `a² + 1 = 2b²`: `t² = a(2b - a)`, `a, b` odd, coprime; `a > 0`. `a = u²`,
     `u⁴ + 1 = 2b²`: `u² = 1`, `a = 1`, `b = ±1`, `t² = 2b - 1 ≥ 0`, so `b = 1`, `d = 1`, `t² = 1`:
     `(±1, 1)`.
  4. `x = -2b²`, `a² - 1 = 2b²`: `t² = 2b(a - b)`, `a` odd, `b` even; `b ≥ 0` after a sign change.
     `b = 0`: `d = 0`, `t = 0`: `(0,0)`. `b > 0`: `IsCoprime (2b) (a-b)`, `a - b ≥ 0`, so `2b = u²`,
     `a - b = v²`; `u = 2k`, `b = 2k²`, `a² = 1 + 8k⁴`, so `k² = 1` (`k ≠ 0`), `b = 2`, `a² = 9`,
     `a = v² + 2 > 0`, `a = 3`, `d = 6`, `t² = 4`: `(±2, 6)`.
  This replaces the six systems (11±)–(13±).

## `Z_two_pow`

`k = 2^{n-1}`, `4 ∣ k`, `k ≥ 4`. (⊆) `P_{2^n}(t,d) = P_2(x, d^k)`, `x = τ_k(t,d)`: `x(x-1) = 2 (d^{k/4})⁴`,
so `d^{k/4} ∈ {0, 1, -1}`, hence `|d| ≤ 1`. If `4d ≤ t²` (true for `d ≤ 0`, and for `d = 1`, `|t| ≥ 2`):
`P_eq_zero_iff_of_even`. If `d = 1` and `|t| ≤ 1`: `t ∈ {0, 1, -1}`, all in the list.
(⊇) `P_eq_zero_iff_of_even`; `(0,1)`: `P_zero_one_eq_zero_iff`; `(±1,1)`: `P_one_one_eq_zero_iff`,
`P_neg_one_one_eq_zero_iff` (`2^n ∉ {1,2,3,4,6}` for `n ≥ 3`: `2^n ≥ 8`).

<!-- STATEMENTS (generated by scripts/sync_blueprint.py) -->

## Lean statements

### `PowersOfTwo.lean`

```lean
/-- Fermat: `x⁴ - y⁴ = z²` has only trivial solutions. -/
theorem fourth_sub_fourth {x y z : ℤ} (h : x ^ 4 - y ^ 4 = z ^ 2) : y = 0 ∨ z = 0

/-- `u⁴ - 2b² = 1` implies `b = 0`. -/
theorem eq_zero_of_fourth_sub_two_sq {u b : ℤ} (h : u ^ 4 - 2 * b ^ 2 = 1) : b = 0

/-- `u⁴ + 1 = 2b²` implies `u² = 1`. -/
theorem sq_eq_one_of_fourth_add_one {u b : ℤ} (h : u ^ 4 + 1 = 2 * b ^ 2) : u ^ 2 = 1

/-- `a⁴ - 2b⁴ = ±1` implies `b = 0` or `b² = 1`. -/
theorem fourth_sub_two_fourth {a b : ℤ} (h : a ^ 4 - 2 * b ^ 4 = 1 ∨ a ^ 4 - 2 * b ^ 4 = -1) :
    b = 0 ∨ b ^ 2 = 1

/-- `x(x-1) = 2y²` parametrized: `x` and `x - 1` are, up to a common sign, a square and twice a
square. -/
theorem exists_of_mul_pred_eq_two_sq {x y : ℤ} (h : x * (x - 1) = 2 * y ^ 2) :
    ∃ a b : ℤ, y = a * b ∧ ((x = a ^ 2 ∧ x - 1 = 2 * b ^ 2) ∨ (x = 2 * b ^ 2 ∧ x - 1 = a ^ 2) ∨
      (x = -a ^ 2 ∧ x - 1 = -(2 * b ^ 2)) ∨ (x = -(2 * b ^ 2) ∧ x - 1 = -a ^ 2))

/-- `x(x-1) = 2y⁴` has only the solutions with `y ∈ {0, 1, -1}`. -/
theorem sq_le_one_of_mul_pred_eq_two_fourth {x y : ℤ} (h : x * (x - 1) = 2 * y ^ 4) :
    y = 0 ∨ y ^ 2 = 1

/-- `w² = 1 + 8v⁴` implies `v = 0` or `v² = 1`. -/
theorem sq_eq_one_add_eight_fourth {w v : ℤ} (h : w ^ 2 = 1 + 8 * v ^ 4) :
    v = 0 ∨ v ^ 2 = 1

/-- Proposition 4.2(a): `Z_2 = {(t, t(t-1)/2)}`. -/
theorem Z_two : Z 2 = {x | 2 * x.2 = x.1 * (x.1 - 1)}

/-- The expression of `P_4` in the proof of Proposition 4.8. -/
theorem P_four (t d : ℤ) :
    P 4 t d = -(2 * d ^ 2 + (2 - 4 * t ^ 2) * d + t ^ 4 - t ^ 2)

/-- Proposition 4.8. -/
theorem Z_four : Z 4 = {(1, 1), (-1, 1), (1, 0), (-1, 0), (0, -1), (0, 0), (2, 1), (-2, 1),
    (2, 6), (-2, 6)}

/-- Theorem D(b) made explicit: for `n ≥ 3`, `Z_{2^n}` has exactly nine points.  The printed
theorem says only that it is finite, and the conjecture of p. 4784 omits `(0, 1)`. -/
theorem Z_two_pow {n : ℕ} (hn : 3 ≤ n) : Z (2 ^ n) = {(1, 1), (-1, 1), (1, 0), (-1, 0), (0, -1),
    (0, 0), (0, 1), (2, 1), (-2, 1)}

```
