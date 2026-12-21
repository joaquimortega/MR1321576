# M02 `Tau.lean` — `τ_r`, `P_m`, reduction of `P_{p^n}` to `P_p`; Theorem D(a), (f)

> **Quality pass.** `exists_complex_roots` below is now `exists_add_mul_eq` (public, over any field
> with `2 ≠ 0`, given a square root of the discriminant). `tau_homogeneous` and `P_two` are public in
> `Tau.lean`; `Q_eq_sum_moebius_div` is public in `QPoly.lean`.

Paper pp. 4796–4804 (Lemma 4.1, Lemma 4.3, Cor. 4.4, Lemma 4.5(c), Theorem D(a), (f)).
**Depends on** M01. **Provides** all names; used by every later arithmetic module.

`P m t d = ∑_{r∣m} μ(m/r)(1 - τ_r)`; `∑_{r ∣ m} f(r, m/r) = ∑_{r∣m} f(m/r, r)` is
`Nat.sum_div_divisors` (or `Nat.sum_divisorsAntidiagonal`).

* `tau_add_mul`: two-step induction (`Nat.twoStepInduction` or pattern matching):
  `(a+b)(a^{r+1}+b^{r+1}) - ab(a^r+b^r) = a^{r+2}+b^{r+2}`, `ring`.
* `map_tau`, `map_P`: induction / `simp [map_sum]`.
* `P_eq_neg_sum`: `∑_{r∣m} μ(m/r) = [m=1]` (as in `Q_one_right`; `m = 0` empty sums).
* `P_one`: `simp [P, tau]`.
* `P_add_mul`: `P_eq_neg_sum`, `tau_add_mul`, reindex `r ↔ m/r`.
* `P_prime`: divisors `{1, p}` (`Nat.Prime.divisors`, `Finset.sum_pair`), `μ(p) = -1`.
* `tau_neg`: two-step induction.
* `dvd_tau_of_odd`: `τ_1 = t`; `τ_{r+2} = t τ_{r+1} - d τ_r`; induction on `k`, `r = 2k+1`.
* `tau_mul`: cast to `ℂ` (injective, `map_tau (Int.castRingHom ℂ)`). Take a root `a` of `z² - tz + d`
  (`IsAlgClosed.exists_pow_nat_eq` for `s² = t²-4d`; `a = (t+s)/2`), `b = (t-s)/2`, so `t = a+b`, `d = ab`. Then
  `τ_{kr} = a^{kr}+b^{kr} = (a^k)^r + (b^k)^r = τ_r(a^k+b^k, a^k b^k)`. State the existence of `a, b`
  as a lemma `exists_complex_roots (t d : ℤ) : ∃ a b : ℂ, (t:ℂ) = a + b ∧ (d:ℂ) = a * b`.
* `P_prime_pow`: `n = j+1`, `k = p^j`. The divisors `r` of `p^{j+1}` with `μ(p^{j+1}/r) ≠ 0` are
  `p^{j+1}`, `p^j` (`Nat.sum_divisors_prime_pow`, `ArithmeticFunction.moebius_apply_prime_pow`), so
  `P_{p^{j+1}}(t,d) = τ_{p^j} - τ_{p^{j+1}}` (one lemma `P_prime_pow_eq`, over any ring). By `P_prime`
  the right side is `x - τ_p(x, y)`, `x = τ_k`, `y = d^k`, and `τ_p(x,y) = τ_{kp}(t,d)` (`tau_mul`).
* `P_prime_pow_complex`: the same lemma with `tau_add_mul`.
* `X_dvd_P_iff`. (⇐) `dvd_tau_of_odd` for all `r ∣ m` (odd), with `P_eq_neg_sum`. (⇒) If `X 0 ∣ P_m`,
  apply the evaluation `X 0 ↦ 0`, `X 1 ↦ d` to get `P_m(0, d) = 0` for every `d ∈ ℤ` (`map_P`). For
  `m = 1`: `1 - 0 ≠ 0`. For `m = 2n` take `d = -1` … that may vanish; take instead `d = -4`, i.e.
  `a = 2, b = -2`: `-P_m(0,-4) = Q_m(2) + Q_m(-2) > 0` by `Q_pos` and `Q_pos_of_lt_neg_one`
  (over `ℝ`). So `m` is odd. (Simpler than the paper's "cannot be identically zero".)
* `finite_tau_eq`: `t ↦ τ_k(t, D) - x` is a polynomial in `t`, monic of degree `k ≥ 1`: with
  `F_k := tau k (X : ℤ[X]) (C D)`, prove `(F_k).Monic ∧ natDegree = k` for `k ≥ 1` by two-step
  induction (`F_0 = 2` is not monic: prove for `k ≥ 1`: `degree F_k = k` and leading coefficient `1`;
  treat `k = 2`, `F_2 = X² - 2D` separately; `Polynomial.Monic.sub_of_left`). Then the set is
  contained in the roots of `F_k - C x ≠ 0` (`Polynomial.rootSet_finite`/`(p.roots.toFinset)`).
* `finite_pow_eq`: roots of `X^k - C y`, or `|D| ≤ |y| + 1`.
* `finite_fibre`: union over the finitely many `D` with `D^k = z.2` of `finite_tau_eq`
  (`Set.Finite.biUnion`, `Set.Finite.subset`; `Set.Finite.prod`-like image).

## Indicator sequences

`sum_moebius_dvd`: if `e ∤ m`, no `r ∣ m` is divisible by `e` and `m ≠ e`; sum `0`. If `m = e k`:
the `r` with `e ∣ r ∣ m` are `e s`, `s ∣ k`, and `μ(ek/(es)) = μ(k/s)`; the sum is
`∑_{s∣k} μ(k/s) = [k = 1]`.

If `τ_r(t,d) = ∑_{e ∈ F} c_e [e ∣ r]` for all `r ≥ 1` (`F` a finite set of positive integers), then
`P_m(t,d) = -∑_{e∈F} c_e [m = e]` for `m > 1` and `P_1 = 1 - t`. State this as a lemma.
 * `(0,1)`: `τ_r = 2, 0, -2, 0` for `r ≡ 0,1,2,3 (mod 4)`: `τ_r = -2[2∣r] + 4[4∣r]`.
   So `P_m(0,1) ≠ 0` iff `m ∈ {1, 2, 4}` (`P_1 = 1`).
 * `(1,1)`: period 6: `2,1,-1,-2,-1,1`: `τ_r = 1 - 2[2∣r] - 3[3∣r] + 6[6∣r]`; `P_1 = 0`.
 * `(-1,1)`: period 3: `2,-1,-1`: `τ_r = -1 + 3[3∣r]`; `P_1 = 2`.
 The formulas for `τ_r`: two-step induction with the statement for `r, r+1`, splitting on `r % 12`
 (`omega`), or first prove periodicity `τ_{r+N} = τ_r` and check `r < N` by `decide`.
The paper's proof of (f) treats three cases for `(-1,1)` and leaves `(1,1)` to the reader; this proof is
uniform.

## Theorem D(a)

* `T_subset_Z`: `P_eq_neg_sum` and `τ_r(0,d) = 0` for `r` odd (`dvd_tau_of_odd` with `t = 0`).
* `Z_one`: `P_one`.
* `tau_three_mul_V`: `τ_3(t,d) = t³ - 3td`, so `τ_3(3q,3q²) = 0`; by `tau_mul`,
  `τ_{3j}(3q,3q²) = τ_j(0, 27q⁶) = 0` for `j` odd.
* `V_subset_Z`: `9 ∣ m`, `m` odd. If `μ(m/r) ≠ 0` then `9 ∤ m/r`, hence `3 ∣ r`
  (`m = r (m/r)`; if `3 ∤ r` then `9 ∣ m/r`), `r = 3j`, `j` odd: `τ_r = 0`. `m ≠ 1`.
* `V_not_subset_Z_eighteen`: `P 18 3 3 = 39312`: `by decide +kernel` works (plain `decide`/`simp` do not);
  `(3,3) = (3·1, 3·1²)`. It also follows from the next one.
* `V_not_subset_Z_of_even`: `m = 2n`, `n ≥ 1`. Suppose `P_m(3q,3q²) = 0` for all `q ∈ ℤ`. In `ℤ[X]`,
  `F := P m (3X) (3X²)` then vanishes at all integers, so `F = 0` (`Polynomial.funext`/infinitely many
  roots). But `τ_r(3X, 3X²) = C(s_r) X^r` with `s_r = τ_r(3,3)` (homogeneity, two-step induction), so
  the coefficient of `X^m` in `F` is `-μ(1) s_m = -s_m` (`m ≠ 1`; the other `r ∣ m` are `< m`), and
  `s_m ≠ 0`: `s_{2n} = τ_n(τ_2(3,3), 9) = τ_n(3, 9)` (`tau_mul`; `τ_2(3,3) = 9-6 = 3`) and
  `τ_n(3,9) = 3^n τ_n(1,1)` (homogeneity: `τ_n(ct, c²d) = c^n τ_n(t,d)`), and `τ_n(1,1) ∈
  {2,1,-1,-2}` is never `0`.

<!-- STATEMENTS (generated by scripts/sync_blueprint.py) -->

## Lean statements

### `Tau.lean`

```lean
/-- `τ_r(a + b, a b) = a^r + b^r`. -/
theorem tau_add_mul (r : ℕ) (a b : R) : tau r (a + b) (a * b) = a ^ r + b ^ r

/-- `τ` commutes with ring homomorphisms. -/
theorem map_tau {S : Type*} [CommRing S] (φ : R →+* S) (r : ℕ) (t d : R) :
    φ (tau r t d) = tau r (φ t) (φ d)

/-- `P` commutes with ring homomorphisms. -/
theorem map_P {S : Type*} [CommRing S] (φ : R →+* S) (m : ℕ) (t d : R) :
    φ (P m t d) = P m (φ t) (φ d)

/-- (8), with the correct range `m ≠ 1`: `P_m(t, d) = -∑_{r ∣ m} μ(m/r) τ_r(t, d)`. -/
theorem P_eq_neg_sum {m : ℕ} (hm : m ≠ 1) (t d : R) :
    P m t d = -∑ r ∈ m.divisors, ((moebius (m / r) : ℤ) : R) * tau r t d

/-- `P_1(t, d) = 1 - t`. -/
theorem P_one (t d : R) : P 1 t d = 1 - t

/-- (4): `-l(f^m) = Q_m(λ₁) + Q_m(λ₂)` for `m ≠ 1`. -/
theorem P_add_mul {m : ℕ} (hm : m ≠ 1) (a b : R) : P m (a + b) (a * b) = -(Q m a + Q m b)

/-- `P_p = τ_1 - τ_p` for a prime `p`. -/
theorem P_prime {p : ℕ} (hp : p.Prime) (t d : R) : P p t d = t - tau p t d

/-- `P_2(t, d) = 2d - t(t - 1)`. -/
theorem P_two (t d : R) : P 2 t d = 2 * d - t * (t - 1)

/-- `τ_r` is homogeneous: `t` has weight `1` and `d` weight `2`. -/
theorem tau_homogeneous (r : ℕ) (c t d : R) :
    tau r (c * t) (c ^ 2 * d) = c ^ r * tau r t d

/-- `τ_r(-t, d) = (-1)^r τ_r(t, d)`. -/
theorem tau_neg (r : ℕ) (t d : R) : tau r (-t) d = (-1) ^ r * tau r t d

/-- `t ∣ τ_r(t, d)` for `r` odd (proof of Lemma 4.1(b)). -/
theorem dvd_tau_of_odd {r : ℕ} (hr : Odd r) (t d : R) : t ∣ tau r t d

/-- The roots `a`, `b` of `z² - t z + d`, given a square root `s` of the discriminant. -/
theorem exists_add_mul_eq {K : Type*} [Field K] [NeZero (2 : K)] {t d s : K}
    (hs : s ^ 2 = t ^ 2 - 4 * d) : ∃ a b : K, t = a + b ∧ d = a * b

/-- `τ_{kr}(t, d) = τ_r(τ_k(t, d), d^k)`. -/
theorem tau_mul (k r : ℕ) (t d : ℤ) : tau (k * r) t d = tau r (tau k t d) (d ^ k)

/-- Lemma 4.3(a), integer form: `P_{p^n}(t, d) = P_p(τ_k(t, d), d^k)` for `n ≥ 1`, `k = p^{n-1}`.
This is the map `g_{p^n}` of the paper from the integer zeros of `P_{p^n}` to those of `P_p`. -/
theorem P_prime_pow {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (t d : ℤ) :
    P (p ^ n) t d = P p (tau (p ^ (n - 1)) t d) (d ^ p ^ (n - 1))

/-- Lemma 4.3, complex form (both (a) and (b)): if `x = μ₁^k + μ₂^k` and `y = (μ₁ μ₂)^k` with
`k = p^{n-1}`, then `P_{p^n}(μ₁ + μ₂, μ₁ μ₂) = P_p(x, y)`. -/
theorem P_prime_pow_complex {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (a b : ℂ) :
    P (p ^ n) (a + b) (a * b) =
      P p (a ^ p ^ (n - 1) + b ^ p ^ (n - 1)) ((a * b) ^ p ^ (n - 1))

/-- Lemma 4.1(b), corrected (the printed statement omits the exception `m = 1`): in `ℤ[t, d]`, `t`
divides `P_m` if and only if `m` is odd and `m ≠ 1`. -/
theorem X_dvd_P_iff {m : ℕ} (hm : m ≠ 0) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ∣ P m (MvPolynomial.X 0) (MvPolynomial.X 1) ↔
      Odd m ∧ m ≠ 1

/-- For fixed `D`, `x` and `k ≥ 1` the equation `τ_k(T, D) = x` has finitely many solutions `T`
(the fibres of `g_{p^n}` over a given `D`). -/
theorem finite_tau_eq {k : ℕ} (hk : k ≠ 0) (D x : ℤ) : {t : ℤ | tau k t D = x}.Finite

/-- For fixed `y` and `k ≥ 1` the equation `D^k = y` has finitely many solutions. -/
theorem finite_pow_eq {k : ℕ} (hk : k ≠ 0) (y : ℤ) : {D : ℤ | D ^ k = y}.Finite

/-- Corollary 4.4: the fibres of `(t, d) ↦ (τ_k(t, d), d^k)`, `k ≥ 1`, are finite. -/
theorem finite_fibre {k : ℕ} (hk : k ≠ 0) (z : ℤ × ℤ) :
    {w : ℤ × ℤ | (tau k w.1 w.2, w.2 ^ k) = z}.Finite

/-- Möbius inversion for one indicator: `∑_{r ∣ m} μ(m/r) [e ∣ r] = [m = e]`. -/
theorem sum_moebius_dvd {m e : ℕ} (hm : m ≠ 0) (he : e ≠ 0) :
    ∑ r ∈ m.divisors, moebius (m / r) * (if e ∣ r then 1 else 0) = if m = e then 1 else 0

/-- `P_m(0, 1) = 0` exactly for `m ∉ {1, 2, 4}` (NOTEBOOK: the conjecture of p. 4784 misses
`(0, 1)` for even `m`). -/
theorem P_zero_one_eq_zero_iff {m : ℕ} (hm : m ≠ 0) :
    P m (0 : ℤ) 1 = 0 ↔ m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4

/-- Theorem D(f), first part, with the converse: `P_m(1, 1) = 0` exactly for `m ∉ {2, 3, 6}`. -/
theorem P_one_one_eq_zero_iff {m : ℕ} (hm : m ≠ 0) :
    P m (1 : ℤ) 1 = 0 ↔ m ≠ 2 ∧ m ≠ 3 ∧ m ≠ 6

/-- Theorem D(f), second part, with the converse: `P_m(-1, 1) = 0` exactly for `m ∉ {1, 3}`. -/
theorem P_neg_one_one_eq_zero_iff {m : ℕ} (hm : m ≠ 0) :
    P m (-1 : ℤ) 1 = 0 ↔ m ≠ 1 ∧ m ≠ 3

/-- Theorem D(a), first part: `T ⊆ Z_m` for `m > 1` odd. -/
theorem T_subset_Z {m : ℕ} (hm : Odd m) (h1 : m ≠ 1) : T ⊆ Z m

/-- Theorem D(a), second part. -/
theorem Z_one : Z 1 = {x | x.1 = 1}

/-- `τ_{3j}(3q, 3q²) = 0` for `j` odd: the correct range of (10). -/
theorem tau_three_mul_V {j : ℕ} (hj : Odd j) (q : ℤ) : tau (3 * j) (3 * q) (3 * q ^ 2) = 0

/-- Theorem D(a), third part, corrected: `V ⊆ Z_m` for `m` an **odd** multiple of `9`. -/
theorem V_subset_Z {m : ℕ} (h9 : 9 ∣ m) (hm : Odd m) : V ⊆ Z m

/-- Theorem D(a), third part, and Lemma 4.5(c) are false as printed: `(3, 3) ∈ V`, but
`P_18(3, 3) = 39312`. -/
theorem V_not_subset_Z_eighteen : ¬ V ⊆ Z 18

/-- For no even `m ≠ 0` (in particular, for no even multiple of `9`) is `V` contained in `Z_m`. -/
theorem V_not_subset_Z_of_even {m : ℕ} (hm : Even m) (h0 : m ≠ 0) : ¬ V ⊆ Z m

```
