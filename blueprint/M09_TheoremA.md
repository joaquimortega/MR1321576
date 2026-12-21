# M09 `TheoremA.lean` — Theorem A from the Lefschetz–Hopf formula

> **Quality pass.** The identity `d(f^p)(x) = BC`, `d(f^p)(f x) = CB` is the public lemma
> `exists_derivAt_iterate_comm`, used here and in `Zeta.lean` (`charpoly_derivAt_apply`).
> `perPts`, `mem_periods_iff` and `dvd_finsum_perPts` come before the manifold variables.

Paper pp. 4780, 4784–4785. **Depends on** Defs, M02 (`sum_moebius_dvd`). **Provides** the formula for `l(f^m)`, Theorem A, Dold's
congruence, finiteness of `Fix(f^m)`.

The paper derives Theorem A from Franks' Proposition 2.1 and comparison of formal products. Here Theorem A follows directly from
`L(f^m) = ∑_{x ∈ Fix f^m} sign det(1 - df^m(x))` (hypothesis `LefschetzHopf`) by Möbius inversion. Prop. 2.1 is proved in M10.

## Linear algebra

* `det_aeval_nonneg`. Over `ℂ`: `det q(A) = ∏_{λ} q(λ)`, `λ` the complex roots of the charpoly of `A`, i.e. for a matrix `A`,
  `(Matrix.aeval…)`: Mathlib has `Matrix.det_eq_prod_roots_charpoly`, `Matrix.charpoly…aeval`; search `aeval_eq_prod…`,
  `Matrix.eigenvalues…map`. An alternative without eigenvalues: if `q = 0`: `det 0 ≥ 0` (it is `1` or `0`). `q ≥ 0` on `ℝ`, `q ≠ 0`, factors as
  `c ∏ (X - a_i)² ∏ ((X - b_j)² + c_j²)` with `c > 0`; by induction on the degree: `q` has a real root `a`: its multiplicity is even (sign
  change) … or, simpler: **a nonnegative real polynomial is a sum of two squares, and more precisely `q = g ḡ` with `g ∈ ℂ[X]`**
  (choose one root of each conjugate pair). Then `det q(A) = det g(A_ℂ) · conj(det g(A_ℂ)) = |det g(A_ℂ)|² ≥ 0`.
  We only need the lemma for `q = 1 + X + ⋯ + X^{k-1}` with `k` odd and for `q = ∑_{i<s} X^{2i}`, which have no real roots. The
  implementer may restrict the lemma to a private version with a stronger hypothesis (all of `0 < q.eval x`) **only as a helper**: the stated lemma must be proved. For the stated
  lemma: strong induction on `natDegree q`. Degree 0: `q = C c`, `c ≥ 0`, `det (c • 1) = c^{dim} ≥ 0`. Otherwise take a complex root `z`
  (`Complex.exists_root`). If `z = a` is real: `q = (X-a) q₁`, and `q₁(a) = 0` (`q₁ ≥ 0` right of `a`, `≤ 0` left of it, continuity), so
  `q = (X-a)² q₂`, `q₂ ≥ 0` (off `a` clear, at `a` by continuity), `det q(A) = det(A-a)² det q₂(A)`. If `z = b + ic`, `c ≠ 0`:
  `(X-b)²+c² ∣ q` (`Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero`), `q = ((X-b)²+c²) q₂`, `q₂ ≥ 0`, and
  `det((A-b)² + c²) ≥ 0`: complexify (matrix `B = A - b` mapped to `ℂ`): `B² + c² = (B + ic)(B - ic)`, the determinants are complex conjugate
  (`RingHom.map_det` for `starRingEnd`), so the product is `|·|² ≥ 0`.
* `sign_det_one_sub_pow_of_odd`: `1 - A^k = (1 - A) q(A)`, `q = ∑_{i<k} X^i` (`mul_geom_sum`), `q ≥ 0` on `ℝ` for `k` odd (`Odd.geom_sum_pos`).
  `det` is multiplicative; the product is `≠ 0`, so `det q(A) > 0` and the signs agree (`sign_mul`, `sign_pos`).
* `sign_det_one_sub_pow_of_even`: `k = 2s`: `1 - A^{2s} = (1 - A²) q(A)`, `q = ∑_{i<s} X^{2i} ≥ 0`. (`s = 0`: `1 - 1 = 0`, `det 0 = 0` unless
  `dim E = 0`; if `dim E = 0` all determinants are `1`.)

## Derivatives at periodic points

(The compatibility of the charts, `IsManifold I 1 M`, is not needed. The referee proved the chain rule and `derivAt_iterate_mul` in Lean along these lines.)

`derivAt I g x` is `mfderiv I I g x` read in `E →ₗ E`; `TangentSpace I y` is by definition `E` for all `y`. All iterates of a `C¹` map are `C¹`
(`ContMDiff.iterate`), hence `MDifferentiable` (`ContMDiff.mdifferentiable`, `one_ne_zero`).
* `derivAt_comp` (new lemma): `derivAt I (g ∘ f) x = derivAt I g (f x) * derivAt I f x` (`mfderiv_comp`). Here `derivAt I f x` is used at a
  point that need not be fixed; that is harmless.
* `derivAt_iterate_mul`: induction on `j`: `f^[p(j+1)] = f^[pj] ∘ f^[p]`, `f^[p] x = x`. `j = 0`: `mfderiv_id`.
* `detOneSub_apply`: `f^[p] ∘ f = f ∘ f^[p]`. With `B = derivAt I f x`, `A = derivAt I f^[p] x`, `A' = derivAt I f^[p] (f x)`:
  `A' B = B A` (since `f^[p] x = x`). For `p = 0` both sides are `det 0`. For `p = q+1`: `A = C B` and `A' = B C` with
  `C = derivAt I f^[q] (f x)` (`f^[q+1] = f^[q] ∘ f` at `x`; `f^[q+1] = f ∘ f^[q]` at `f x`, and `f^[q](f x) = x`). So
  `det(1 - BC) = det(1 - CB)` (via matrices: `Matrix.det_one_sub_mul_comm`, `LinearMap.det_toMatrix`, `LinearMap.toMatrix_mul`).

## Finiteness

* `eventually_ne_of_detOneSub_ne_zero`. In the chart `φ = extChartAt I x`, `G = φ ∘ g ∘ φ⁻¹ = writtenInExtChartAt I I x g` (as `g x = x` the
  target chart is also `φ`), `u₀ = φ x`, `G u₀ = u₀`, `HasFDerivWithinAt G A (range I) u₀`, `A = mfderiv I I g x`
  (`MDifferentiableAt.hasMFDerivAt`, `HasMFDerivAt` unfolds to this). `1 - A` is injective, `E` is finite dimensional, so
  `‖(1-A)v‖ ≥ c‖v‖`, `c > 0` (`LinearMap.exists_antilipschitzWith`, or `ContinuousLinearEquiv.ofBijective…antilipschitz`). For `u ∈ range I`
  near `u₀`: `‖G u - u₀ - A(u-u₀)‖ ≤ (c/2)‖u - u₀‖`, so if `G u = u` then `c‖u-u₀‖ ≤ (c/2)‖u-u₀‖`, `u = u₀`. Transfer to `M`:
  for `y` near `x`, `y ∈ φ.source`, `g y ∈ φ.source` (continuity) and `g y = y` implies `G(φ y) = φ y`; `φ` is injective on its
  source. (`HasFDerivWithinAt.eventually_ne` in Mathlib may do most of the work, applied to `G - id`, which has injective derivative.)
* `finite_fixedPoints_iterate`: `Fix(f^m)` is closed (`isClosed_fixedPoints`), in a compact space, and discrete by the previous lemma:
  `IsCompact.finite` with `DiscreteTopology`, or by contradiction `Set.Infinite.exists_accPt_of_…` (`AccPt x (𝓟 S)`).

## The formula

Let `F_m = Fix(f^m)`, finite. `f^m x = x ⟺ minimalPeriod f x ∣ m` (`isPeriodicPt_iff_minimalPeriod_dvd`), and for `m > 0`,
`F_m = ⋃_{p ∣ m} perPts f p`. For `x` with minimal period `p ∣ m`, put `σ₁(x) = sign det(1 - A)`, `σ₂(x) = sign det(1-A²)`,
`A = derivAt I f^[p] x`. `derivAt I f^[m] x = A^{m/p}`, so the summand of `L(f^m)` at `x` is `σ₁(x)` if `m/p` is odd and `σ₂(x)` if `m/p` is even:
`σ₁(x)[p ∣ m] + (σ₂(x) - σ₁(x))[2p ∣ m]`.
* `mem_periods_iff`: `x` is a fixed point of `f^m` and of no `f^k`, `0<k<m`, iff `minimalPeriod f x = m` (`m > 0`):
  `IsPeriodicPt.minimalPeriod_le`, `isPeriodicPt_minimalPeriod`, `minimalPeriod_pos_iff…`.
* `lefschetzPeriod_eq_sum`. All sums below are over the finite set `S = F_m` (it contains `F_r` for `r ∣ m`).
  `l(f^m) = ∑_{r∣m} μ(m/r) L(f^r) = ∑_{x ∈ S} ∑_{r ∣ m} μ(m/r) (σ₁(x)[p_x ∣ r] + (σ₂-σ₁)(x)[2p_x ∣ r])
  = ∑_{x∈S} (σ₁(x)[m = p_x] + (σ₂-σ₁)(x)[m = 2p_x])` by `sum_moebius_dvd`. For `m = p_x`: `σ₁(x) = sign detOneSub f^[m] x`. For
  `m = 2p_x`: `σ₂(x) = sign detOneSub f^[m] x`, `σ₁(x) = sign detOneSub f^[m/2] x`. Convert `finsum` to `Finset.sum`
  (`finsum_mem_eq_finite_toFinset_sum`). `m = 2p` for some `p` iff `Even m`; then `p = m/2`.
* `dvd_finsum_perPts`: `f` permutes `X = perPts f p` (finite), and all its orbits on `X` have exactly `p` elements. Suggestion: `s` is
  constant on orbits; partition the finset by orbits: `Finset.sum_fiberwise`/`Finset.dvd_sum` over the classes of the equivalence relation
  `x ~ y ⟺ ∃ k, y = f^[k] x`; each class is `{x, f x, …, f^[p-1] x}`, `p` distinct points (`periodicOrbit`, `nodup_periodicOrbit`,
  `periodicOrbit_length`; `Function.iterate_injOn_Iio_minimalPeriod`), and contributes `p · s(x)`. Alternatively strong induction on `X.card` for `f`-invariant finite sets:
  remove one orbit.
* `mem_periods_of_lefschetzPeriod_ne_zero`: contrapositive: `m` odd and `perPts f m = ∅`: the formula gives `0`. `m` even and
  `perPts f m = perPts f (m/2) = ∅`: `0`.
* `dold_dvd`: first sum: divisible by `m` (`detOneSub_apply`; note `f x` has the same minimal period, `minimalPeriod_apply`). Second sum:
  divisible by `m/2`; the summand is `0` or `±2` (both determinants are `≠ 0`, so the signs are `±1`): write it as `2 s'(x)`, `s'` integer
  valued and constant on orbits; so the sum is divisible by `2 · (m/2) = m`.
* `exists_int_lefschetzNumber`: `LefschetzHopf` and a finite sum of integers (`finsum_mem_eq_finite_toFinset_sum`, `Int.cast_sum`).

<!-- STATEMENTS (generated by scripts/sync_blueprint.py) -->

## Lean statements

### `TheoremA.lean`

```lean
/-- `det q(A) ≥ 0` for a real polynomial `q` that is nonnegative on `ℝ`. -/
theorem det_aeval_nonneg {q : Polynomial ℝ} (hq : ∀ x : ℝ, 0 ≤ q.eval x) (A : E →ₗ[ℝ] E) :
    0 ≤ LinearMap.det (Polynomial.aeval A q)

/-- `sign det (1 - A^k) = sign det (1 - A)` for `k` odd, if `det (1 - A^k) ≠ 0`. -/
theorem sign_det_one_sub_pow_of_odd (A : E →ₗ[ℝ] E) {k : ℕ} (hk : Odd k)
    (h : LinearMap.det (1 - A ^ k) ≠ 0) :
    SignType.sign (LinearMap.det (1 - A ^ k)) = SignType.sign (LinearMap.det (1 - A))

/-- `sign det (1 - A^k) = sign det (1 - A²)` for `k` even, if `det (1 - A^k) ≠ 0`. -/
theorem sign_det_one_sub_pow_of_even (A : E →ₗ[ℝ] E) {k : ℕ} (hk : Even k)
    (h : LinearMap.det (1 - A ^ k) ≠ 0) :
    SignType.sign (LinearMap.det (1 - A ^ k)) = SignType.sign (LinearMap.det (1 - A ^ 2))

/-- The points of minimal period `m`. -/
def perPts (f : M → M) (m : ℕ) : Set M := {x | minimalPeriod f x = m}

/-- `Per(f)` in terms of `minimalPeriod`. -/
theorem mem_periods_iff {f : M → M} {m : ℕ} : m ∈ periods f ↔ 0 < m ∧ (perPts f m).Nonempty

/-- The sum over the points of period `p` of a function that is constant along the orbits is
divisible by `p`. -/
theorem dvd_finsum_perPts {f : M → M} {p : ℕ} (hp : 0 < p) (hfin : (perPts f p).Finite)
    {s : M → ℤ} (hs : ∀ x ∈ perPts f p, s (f x) = s x) : (p : ℤ) ∣ ∑ᶠ x ∈ perPts f p, s x

/-- Chain rule for `derivAt`; it holds at every point, fixed or not. -/
theorem derivAt_comp {g f : M → M} (hg : ContMDiff I I 1 g) (hf : ContMDiff I I 1 f) (x : M) :
    derivAt I (g ∘ f) x = derivAt I g (f x) * derivAt I f x

/-- Chain rule at a periodic point: `d(f^{pj})(x) = (d(f^p)(x))^j` if `f^p(x) = x`. -/
theorem derivAt_iterate_mul {f : M → M} (hf : ContMDiff I I 1 f) {p : ℕ}
    {x : M} (hx : f^[p] x = x) (j : ℕ) :
    derivAt I f^[p * j] x = derivAt I f^[p] x ^ j

/-- At a point of period `p`, the derivatives of `f^p` at `x` and at `f x` are the two products
`B C` and `C B` of the same pair of linear maps. -/
theorem exists_derivAt_iterate_comm {f : M → M} (hf : ContMDiff I I 1 f) {p : ℕ} {x : M}
    (hx : f^[p] x = x) :
    ∃ B C : E →ₗ[ℝ] E, derivAt I f^[p] x = B * C ∧ derivAt I f^[p] (f x) = C * B

/-- `det (1 - d(f^p))` is constant along a periodic orbit. -/
theorem detOneSub_apply [FiniteDimensional ℝ E] {f : M → M}
    (hf : ContMDiff I I 1 f) {p : ℕ} {x : M} (hx : f^[p] x = x) :
    detOneSub I f^[p] (f x) = detOneSub I f^[p] x

/-- A nondegenerate fixed point is isolated in the set of fixed points. -/
theorem eventually_ne_of_detOneSub_ne_zero [FiniteDimensional ℝ E]
    {g : M → M} (hg : ContMDiff I I 1 g) {x : M} (hx : g x = x) (hd : detOneSub I g x ≠ 0) :
    ∀ᶠ y in nhdsWithin x {x}ᶜ, g y ≠ y

/-- "Since `M` is compact, the cardinal of `Fix(f^m)` is finite" (p. 4780). -/
theorem finite_fixedPoints_iterate [FiniteDimensional ℝ E] [CompactSpace M]
    [T2Space M] {f : M → M} (hf : IsTransversal I f) {m : ℕ} (hm : 0 < m) :
    (fixedPoints f^[m]).Finite

/-- The formula for `l(f^m)`: only the points of period `m`, and of period `m/2` if `m` is even,
contribute. -/
theorem lefschetzPeriod_eq_sum [FiniteDimensional ℝ E] [CompactSpace M]
    [T2Space M] {f : C(M, M)} (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) {m : ℕ} (hm : 0 < m) :
    lefschetzPeriod f m =
      ((∑ᶠ x ∈ perPts f m, (SignType.sign (detOneSub I f^[m] x) : ℤ) +
        if Even m then ∑ᶠ x ∈ perPts f (m / 2), ((SignType.sign (detOneSub I f^[m] x) : ℤ) -
          (SignType.sign (detOneSub I f^[m / 2] x) : ℤ)) else 0 : ℤ) : ℚ)

/-- **Theorem A**, both parts. -/
theorem mem_periods_of_lefschetzPeriod_ne_zero [FiniteDimensional ℝ E]
    [CompactSpace M] [T2Space M] {f : C(M, M)} (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) {m : ℕ} (hm : 0 < m)
    (h : lefschetzPeriod f m ≠ 0) :
    (Odd m → m ∈ periods f) ∧ (Even m → (({m / 2, m} : Set ℕ) ∩ periods f).Nonempty)

/-- Dold's congruence for transversal maps (quoted on p. 4780): `m` divides `l(f^m)`. -/
theorem dold_dvd [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    {f : C(M, M)} (hf : IsTransversal I f) (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m))
    {m : ℕ} (hm : 0 < m) : ∃ z : ℤ, lefschetzPeriod f m = (m * z : ℤ)

/-- The Lefschetz numbers of the iterates of a transversal map are integers. -/
theorem exists_int_lefschetzNumber [FiniteDimensional ℝ E] [CompactSpace M]
    [T2Space M] {f : C(M, M)} (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) {m : ℕ} (hm : 0 < m) :
    ∃ z : ℤ, lefschetzNumber (iter f m) = z

```
