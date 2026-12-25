# M07 `OddPrimePowers.lean` — powers of odd primes (Prop. 4.2(b),(c), Lemma 4.5, 4.7(b); Theorem D(c)–(e))

**Depends on** M02, M03, M05, M06. **Provides** all; used by M11.

* `monic_G`: two-step induction on `k`, with `(X-2) G_{k+1}` monic of degree `k+2` and `deg G_k = k < k+2`
  (`Polynomial.Monic.sub_of_left`).
* `tau_two_mul_add_one`. From `τ_{r+4} = (t²-2d) τ_{r+2} - d² τ_r` (from the recurrence; `ring`). Let
  `H_k(x,y) := homEval (G k) x y`. One needs `H_{k+2} = (x - 2y) H_{k+1} - y² H_k`. As `homEval` depends on
  `natDegree`, use: for `f` with `natDegree f ≤ N` put `hom_N(f) = ∑_{i ≤ N} f_i x^i y^{N-i}`
  (additive in `f`; `hom_{N+1}(X f) = x hom_N f`; `hom_{N+1}(C a · f) = a y hom_N f`;
  `homEval f = hom_{natDegree f} f`). Alternatively define `H_k` by the recurrence, prove
  `(H_k(x,y) : ℚ) = y^k G_k(x/y)` for `y ≠ 0` and treat `y = 0` separately (`τ_r(t,0) = t^r` for `r ≥ 1`,
  `homEval f x 0 = x^{deg f}` for monic `f`).
* `irreducible_G`: `Polynomial.IsEisensteinAt.irreducible` (or `irreducible_of_eisenstein_criterion`) at
  the ideal `(p)`, `p = 2k+1`. `k ≥ 1` as `p` is prime. Needed:
  (i) `p ∣ coeff (G k) i` for `i < k`. In `(ZMod p)[X]`: `τ_p(X, 1) = X^p`: take `a, b` in an algebraic closure…
  simplest: work in `F = AlgebraicClosure (ZMod p)`: for every `t ∈ F`, `t = a+b`, `1 = ab`, and
  `τ_p(t,1) = a^p + b^p = (a+b)^p = t^p` (`add_pow_char`), so `t G_k(t²) = t^p = t · (t²)^k`, so `G_k(z) = z^k` for
  every `z ≠ 0` in the infinite field `F` (`z = t²`), so `G_k = X^k` in `F[X]`
  (`Polynomial.eq_of_infinite_eval_eq`), hence in `ZMod p`.
  The identity `τ_p(t,1) = t G_k(t²)` is needed for `t ∈ F`, not only for integers: lemma `tau_odd_one`, valid over every commutative ring; proof (checked by the referee): pattern
  matching on `k` (`0`: `simp [tau, G]`; `1`: `simp [tau, G, map_ofNat]; ring`; `k+2`: `tau (2(k+2)+1) t 1 = (t^2-2) * tau (2(k+1)+1) t 1 - tau (2k+1) t 1` by
  `show tau (2*k+3+2) t (1:R) = (t^2-2) * tau (2*k+1+2) t 1 - _; simp only [tau]; ring`, then `rw` the two previous cases, `simp [G, map_ofNat]; ring`).
  (ii) `p² ∤ coeff (G k) 0`: `G_k(0) = (-1)^k (2k+1)`: induction from `g_{k+2} = -2 g_{k+1} - g_k`.
* `eq_zero_of_homEval_eq_zero`: if `y ≠ 0`: `h(x/y) = 0` with `x/y ∈ ℚ` (`homEval = y^n h(x/y)`), so `h`
  irreducible over `ℚ` (Gauss) has degree 1: contradiction. If `y = 0`: `x^n = 0` (monic).
* `eq_zero_of_tau_prime_pow` (`p > 3`): induction on `j`. `j = 0`: `τ_1 = t`. `j+1`: `p^{j+1} = p^j · p`:
  `0 = τ_p(x, y)`, `x = τ_{p^j}(t,d)`, `y = d^{p^j}` (`tau_mul`). `τ_p(x,y) = x · H_k(x², y)`, `k = (p-1)/2 ≥ 2`.
  `x = 0`: induction. `H_k(x²,y) = 0`: `x² = 0`, so `x = 0` again.
  This replaces the argument with `cos` and Niven's theorem.
* `eq_zero_or_of_tau_three_pow`: `τ_3(x,y) = x(x² - 3y)`. `j = 0`: clear. `j = 1`: `t(t²-3d) = 0`.
  `j + 2`: `0 = τ_3(x,y)`, `x = τ_{3^{j+1}}(t,d)`, `y = d^{3^{j+1}}`. If `x = 0`: induction (`j+1`). If
  `x² = 3y`: write `x = τ_3(x', y') = x'(x'² - 3y')`, `x' = τ_{3^j}(t,d)`, `y' = d^{3^j}`, `y = y'³`. With
  `X = x'²`: `X(X-3y')² = 3y'³`, i.e. `X³ - 6X²y' + 9Xy'² - 3y'³ = 0`: the form of
  `h = X³ - 6X² + 9X - 3`, Eisenstein at 3. So `X = 0`, `y' = 0`, `x' = 0`, hence `d = 0` and
  `τ_{3^j}(t,0) = 0` gives `t = 0`; or simply `x' = 0` and induction with `j`.
* `mem_V_iff`: (⇒) `9k² = 3·3k²`. (⇐) `3 ∣ t²`, `t = 3k`, `9k² = 3d`.
* `preimage_T_three`: `n - 1 ≥ 1`. ⊆ previous. ⊇: `t = 0`: odd index; `V`: `tau_three_mul_V` with
  `3^{n-1} = 3 · 3^{n-2}`. `preimage_T`: `eq_zero_of_tau_prime_pow`, `dvd_tau_of_odd`.
* `Z_three`: `P_3 = t - (t³ - 3td) = t(1 + 3d - t²)`.
* `finite_Z_prime`: `p = 5`: `Z_five`. `p ≥ 7`, `p = 2k+1`, `k ≥ 3`: for `t ≠ 0`, `P_p = 0` iff `τ_p = t` iff
  `H_k(t², d) = 1`. `thue` for `G k` with `m = 1`: finitely many `(t², d)`, so finitely many `(t, d)`
  (`Set.Finite.preimage` fails as `t ↦ t²` is not injective; use: `|t| ≤ t²` bounded, or
  `Set.Finite.subset` of `Set.Finite.biUnion`).
* `finite_sq_sub_one_eq_three_cube`: `(t-1)(t+1) = 3D³`.
  * `t` even: `t-1`, `t+1` coprime (odd, difference 2). One is divisible by 3. `3 ∣ t-1`: `((t-1)/3)(t+1) = D³`,
    coprime, so both are cubes (`Int.eq_pow_of_mul_eq_pow…`, or best `Int.eq_pow_of_mul_eq_pow_odd`, which gives both cubes at once, units
    included): `t+1 = a³`, `t-1 = 3b³`: `a³ - 3b³ = 2`. `3 ∣ t+1`: `a³ - 3b³ = -2`.
  * `t` odd: `t - 1 = 2u`, `4u(u+1) = 3D³`, `D = 2E`, `u(u+1) = 6E³`, `u`, `u+1` coprime. The factors `2` and `3` each divide
    exactly one of them: `{u, u+1} = {a³, 6b³}`: `a³ - 6b³ = ±1`; or `{2a³, 3b³}`: `2a³ - 3b³ = ±1`, so
    `(2a)³ - 12 b³ = ±4`.
  `thue_cubic` with `c = 3, 6, 12` (`9 ∤ c`). `t` is determined by `(a,b)` and the case: the solution set is contained in a finite union of images. Then `D` is determined by
  `t` (`D³` injective). Suggest: prove first that the set of `t` is finite.
* `finite_Z_three_pow`: `k = 3^{n-1} = 3j`, `j = 3^{n-2}`. `(t,d) ∈ Z_{3^n} ∖ (T ∪ V)`: `x = τ_k(t,d) ≠ 0`
  (`preimage_T_three`), `P_3(x, d^k) = 0` (`P_prime_pow`): `x² - 1 = 3 (d^j)³`. So `(x, d^j)` lies in a finite set, and
  `(x, d^k)` too; `finite_fibre`.
* `mem_Z_nine`: compute (`P_prime_pow` or `decide`): `τ_3(1,2) = -5`, `25 - 1 = 3 · 8`.
* `finite_Z_prime_pow`: `x = τ_k(t,d) ≠ 0` (`preimage_T`), `(x, d^k) ∈ Z_p ∖ T`, finite; `finite_fibre`.
* `six_subset_Z`: `m = p^n` odd, `> 1`, `∉ {2,3,6}`: `P_eq_zero_iff_of_odd`; `P_one_one_eq_zero_iff`, `P_neg_one_one_eq_zero_iff`
  (`3 ≠ p^n`: `p^n ≥ 5`).
* `mem_six_of_abs_le_one`: if `4d ≤ t²`: `P_eq_zero_iff_of_odd` (and `t ≠ 0`). Otherwise `d = 1`, `t² < 4`, `t = ±1`.
* `Z_five_pow`: `(x, d^k) ∈ Z_5 ∖ T`, `k = 5^{n-1} ≥ 5`: `d^k ∈ {0, 1, 3}`; `3` is not a `k`-th power
  (`|d| ≥ 2 ⟹ |d^k| ≥ 32`), so `|d| ≤ 1`; `mem_six_of_abs_le_one`.
* `exists_Z_prime_pow`: `Z_p ∖ T` finite: let `|y| ≤ B` for all `(x,y)` in it. Take `n₀ = B + 2` (then
  `k = p^{n-1} ≥ 2^{B+1} > B + 1 …`, and `2^k > B`: `Nat.lt_two_pow_self`). If `(t,d) ∈ Z_{p^n} ∖ T`: `|d|^k ≤ B < 2^k`,
  so `|d| ≤ 1`; conclude as before.

<!-- STATEMENTS (generated by scripts/sync_blueprint.py) -->

## Lean statements

### `OddPrimePowers.lean`

```lean
/-- The polynomials `G_k` with `τ_{2k+1}(t, 1) = t G_k(t²)`: `G_0 = 1`, `G_1 = X - 3`,
`G_{k+2} = (X - 2) G_{k+1} - G_k`. For `p = 2k + 1` prime this is the polynomial `h` of the proof of
Proposition 4.2(c), divided by `2^{p-1}`. -/
@[expose] noncomputable def G : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X - 3
  | k + 2 => (X - 2) * G (k + 1) - G k

/-- `G_k` is monic of degree `k`. -/
theorem monic_G (k : ℕ) : (G k).Monic ∧ (G k).natDegree = k

/-- `τ_{2k+1}(t, 1) = t G_k(t²)` over any commutative ring. -/
theorem tau_odd_one {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    tau (2 * k + 1) t 1 = t * aeval (t ^ 2) (G k)

/-- `τ_{2k+1}(t, d) = t · H_k(t², d)`, `H_k` the homogenization of `G_k`. -/
theorem tau_two_mul_add_one (k : ℕ) (t d : ℤ) :
    tau (2 * k + 1) t d = t * homEval (G k) (t ^ 2) d

/-- For `p = 2k + 1` prime, `G_k` is irreducible (Eisenstein at `p`). -/
theorem irreducible_G {k : ℕ} (hp : (2 * k + 1).Prime) : Irreducible (G k)

/-- An irreducible form of degree `≥ 2` has no nontrivial integer zero. -/
theorem eq_zero_of_homEval_eq_zero {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h)
    (h2 : 2 ≤ h.natDegree) {x y : ℤ} (h0 : homEval h x y = 0) : x = 0 ∧ y = 0

/-- Lemma 4.5(b), key step: for a prime `p > 3`, `τ_{p^j}(t, d) = 0` only for `t = 0`. -/
theorem eq_zero_of_tau_prime_pow {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (j : ℕ) {t d : ℤ}
    (h : tau (p ^ j) t d = 0) : t = 0

/-- Lemma 4.5(a), key step: `τ_{3^j}(t, d) = 0` only for `t = 0` or `t² = 3d`. -/
theorem eq_zero_or_of_tau_three_pow (j : ℕ) {t d : ℤ} (h : tau (3 ^ j) t d = 0) :
    t = 0 ∨ t ^ 2 = 3 * d

/-- `t² = 3d` describes `V`. -/
theorem mem_V_iff {t d : ℤ} : (t, d) ∈ V ↔ t ^ 2 = 3 * d

/-- Lemma 4.5(a): for `n ≥ 2` the integer points sent to `T` by `g_{3^n}` are those of `V ∪ T`. -/
theorem preimage_T_three {n : ℕ} (hn : 2 ≤ n) :
    {x : ℤ × ℤ | tau (3 ^ (n - 1)) x.1 x.2 = 0} = V ∪ T

/-- Lemma 4.5(b): for a prime `p > 3` and `n ≥ 1` they are those of `T`. -/
theorem preimage_T {p n : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    {x : ℤ × ℤ | tau (p ^ (n - 1)) x.1 x.2 = 0} = T

/-- Proposition 4.2(b): `Z_3 = T ∪ {(t, (t²-1)/3)}` (`t² ≡ 1 (mod 3)` means `t ≡ 1, 2`). -/
theorem Z_three : Z 3 = T ∪ {x | 3 * x.2 = x.1 ^ 2 - 1}

/-- Proposition 4.2(c), first part: `Z_p ∖ T` is finite for every prime `p ≥ 5`. -/
theorem finite_Z_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : (Z p \ T).Finite

/-- The case of Lemma 4.6 used for `Z_{3^n}`: `t² - 1 = 3D³` has finitely many solutions. -/
theorem finite_sq_sub_one_eq_three_cube : {x : ℤ × ℤ | x.1 ^ 2 - 1 = 3 * x.2 ^ 3}.Finite

/-- Theorem D(c), second part: `Z_{3^n} ∖ (T ∪ V)` is finite for `n ≥ 2`. -/
theorem finite_Z_three_pow {n : ℕ} (hn : 2 ≤ n) : (Z (3 ^ n) \ (T ∪ V)).Finite

/-- `(±1, 2) ∈ Z_9 ∖ (T ∪ V)`: the conjecture of p. 4784 fails for `m = 9`. -/
theorem mem_Z_nine : ((1, 2) : ℤ × ℤ) ∈ Z 9 ∧ ((-1, 2) : ℤ × ℤ) ∈ Z 9

/-- Theorem D(d), first part: `Z_{p^n} ∖ T` is finite for every prime `p ≥ 5` and `n ≥ 1`. -/
theorem finite_Z_prime_pow {p n : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hn : n ≠ 0) :
    (Z (p ^ n) \ T).Finite

/-- The six points that belong to `Z_{p^n}` for every prime `p ≥ 5`. -/
theorem six_subset_Z {p n : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hn : n ≠ 0) :
    ({(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} : Set (ℤ × ℤ)) ⊆ Z (p ^ n) \ T

/-- Points of `Z_m ∖ T`, `m > 1` odd, with `|d| ≤ 1`. -/
theorem mem_six_of_abs_le_one {m : ℕ} (hm : Odd m) (h1 : m ≠ 1) {t d : ℤ} (hd : |d| ≤ 1)
    (h : (t, d) ∈ Z m \ T) :
    (t, d) ∈ ({(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)} : Set (ℤ × ℤ))

/-- Theorem D(d), last part: `Z_{5^n} ∖ T` for `n ≥ 2`. -/
theorem Z_five_pow {n : ℕ} (hn : 2 ≤ n) :
    Z (5 ^ n) \ T = {(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)}

/-- Theorem D(e). -/
theorem exists_Z_prime_pow {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Z (p ^ n) \ T = {(1, 1), (-1, 1), (1, 0), (-1, 0), (2, 1), (-2, 1)}

```
