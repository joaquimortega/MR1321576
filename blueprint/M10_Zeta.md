# M10 `Zeta.lean` — the Lefschetz zeta function (Section 2, pp. 4784–4785)

**Depends on** M08, M09. **Provides** Prop. 2.1, (2), the rational expression. Not used by Theorems A–E.

`zetaSeries L = exp(S_L)`, `S_L = ∑_{m≥1} (L m/m) X^m` (`L 0 / 0 = 0`, so the constant term is `0`; `L 0` is irrelevant). Since the constant
coefficient of `S_L` is `0`, `PowerSeries.HasSubst S_L` holds (`HasSubst.of_constantCoeff_zero'`).

* `zetaSeries_congr`: depends only on `L m`, `m ≥ 1`.
* `zetaSeries_add`: `exp(S + S') = exp(S) exp(S')` in `ℚ⟦X⟧`. Mathlib: search `PowerSeries.exp` with `subst`, `exp_mul_exp_eq_exp_add`. Otherwise
  characterize: **`E = zetaSeries L` is the unique power series with constant term 1 and `X E' = (∑_{m≥1} L m X^m) E`**
  (`X · d/dX`, chain rule for `subst`: `PowerSeries.derivative_subst`; uniqueness: the coefficients satisfy `n e_n = ∑_{m=1}^n L_m e_{n-m}`). State
  this as lemma `eq_zetaSeries_of_deriv` and use it for everything below: `(EE')` satisfies the equation for `L + L'`.
* `zetaSeries_basic`: `E = (1 - εX^p)⁻¹`: `X E' = p ε X^p (1 - εX^p)⁻² `, and
  `∑_{j≥1} p ε^j X^{pj} = pεX^p (1-εX^p)⁻¹`.
* `lefschetzNumber_eq_sum`: Möbius inversion: `ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq` (over additive groups), definition of
  `lefschetzPeriod` as `∑_{r∣m} μ(r) L(m/r)` = sum over the antidiagonal. (`L 0` is not involved.)
* `constantCoeff_zetaSeries`: the constant term is `1` (needed for `powInt`).
* `powInt`: for `a` with constant term `≠ 0`: `powInt a (-1) = a⁻¹`, `powInt a 1 = a`, `powInt a (z)` is `z`-th power in the units: prove
  `powInt a (-z) * powInt a z = 1` and `zetaSeries (fun m => z * L m) = powInt (zetaSeries L) z` for `z ∈ ℤ` (`zetaSeries_add`).
* **Infinite products.** Let `u_i` (`i ∈ ι`) be integer-valued sequences such that for every `m ≥ 1` only finitely many `i` have `u_i(r) ≠ 0` for some
  `1 ≤ r ≤ m`. Then `HasProd (fun i => zetaSeries (u_i)) (zetaSeries (∑ᶠ_i u_i))` in the product topology: coefficients of `zetaSeries L` of index `≤ m`
  depend only on `L 1, …, L m` (polynomially), so for each `m` the coefficients of index `≤ m` of the finite partial products are eventually
  constant (`tendsto_pi_nhds`-type criterion: `PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto`). State as lemma `hasProd_zetaSeries_family`.
* `hasProd_zetaSeries`: factor `m` (`M = m+1`): `(1 - X^M)^{-l_M/M} = zetaSeries(r ↦ (l_M/M) · M [M ∣ r]) = zetaSeries(r ↦ l_M [M∣r])` by
  `zetaSeries_basic` (`ε = 1`), `l_M/M` an exact integer division. Sum over `M`: `∑_{M ∣ r} l_M = L r`.
* `zetaSeries_trace_mul`. Do **not** use eigenvalues (`trace(φ^m) = ∑ λ_i^m` is not in Mathlib). Let `A` be the matrix of `φ` in a basis, over `S = ℚ⟦X⟧`:
  `B = 1 - X A`, `R = det B` (`= charpolyRev`, `Matrix.charpolyRev`, `Matrix.reverse_charpoly`, `LinearMap.charpoly_toMatrix`), `N = ∑_k A^k X^k` (matrix of power series with entries `mk fun k => (A^k) i j`), so `B N = 1`
  (coefficientwise). Claim: `X R' = -(∑_{m≥1} tr(A^m) X^m) R`. Proof: in `S[h]`, `det(1 - (X+h)A) = det B · det(1 - h N A)`; take the derivative at `h = 0`:
  `R' = -R · tr(N A)` (`Matrix.derivative_det_one_add_X_smul`; the left side is the substitution of `X + h` in the polynomial `charpolyRev`, i.e. Taylor expansion:
  its derivative at `h = 0` is `R'`). And `X · tr(N A) = ∑_{m ≥ 1} tr(A^m) X^m`. Alternatively Jacobi's formula for the derivative of a determinant, if Mathlib has it.
  Then `R⁻¹` (constant term `1`) satisfies the equation of `eq_zetaSeries_of_deriv`, so `R⁻¹ = zetaSeries (tr φ^m)`.
* `lefschetzZeta_mul_prod`: `L(f^m) = ∑_{k<N} (-1)^k tr(f_{*k}^m)` (`finsum` with support in `range N`, `homologyMap_iter`). Split into even and odd `k`;
  `zetaSeries_add`, `zetaSeries_trace_mul`.
* `sign_det_one_sub`: `det(1 - A) = χ_A(1)` (`LinearMap.eval_charpoly` / `Matrix.eval_charpoly`) and `χ_A = ∏_{a real roots}(X - a) · q`, `q` monic without real roots,
  so `q(1) > 0`(`Polynomial.prod_multiset_X_sub_C_dvd`, monic without roots ⟹ positive, by the intermediate value theorem). So the sign is `(-1)^{#(a > 1)}`; no root is `1`.
* `sign_det_one_sub_sq`: `det(1-A²) = det(1-A) det(1+A)`, `det(1+A) = det(1 - (-A))`, `uPlus(-A) = uMinus(A)`: `charpoly(-A)(X) = (-1)^n χ_A(-X)`. Or directly:
  `det(1+A) = (-1)^n χ_A(-1)`, `sign χ_A(-1) = (-1)^{#(a > -1)} · sign q(-1)`, `n = #roots + deg q`, `deg q` even, so sign `= (-1)^{#roots - #(a > -1)} = (-1)^{#(a<-1)}`.
* `charpoly_derivAt_apply`: `A = CB`, `A' = BC` as in `detOneSub_apply`; `Matrix.charpoly_mul_comm`. `p = 0`: both are the charpoly of `1`.
* Orbits. Helpers: for `γ ∈ orbits f`, `x ∈ γ`: `γ.ncard = minimalPeriod f x`; `γ = {f^[k] x}` for every `x ∈ γ`; for `m > 0`, `Fix(f^m)` is the disjoint union of the `γ` with
  `γ.ncard ∣ m`; `{γ | γ.ncard = p}` is finite. So the sum over `Fix(f^m)` of a function constant on orbits is `∑_{γ : ncard γ ∣ m} ncard γ · s(γ)`.
* `hasProd_lefschetzZeta`. For an orbit `γ` with period `p = ncard γ`, `A_γ = derivAt I f^[p] (x γ)`, let `σ = (-1)^{u₊+u₋}`, `ε = (-1)^{u₋}`. The contribution of `γ` to
  `L(f^m)` (Lefschetz–Hopf) is `0` if `p ∤ m`, and for `m = pj` it is `p · sign det(1 - A_γ^j)`, which is `p(-1)^{u₊} = pσε^j` for `j` odd and `p(-1)^{u₊+u₋} = pσε^j`
  for `j` even (M09 `sign_det_one_sub_pow_of_*`, the two sign lemmas above, `charpoly_derivAt_apply` for the independence of the point). So `L(f^m) = ∑_γ σ_γ [p∣m] p ε^{m/p}`, and
  `zetaSeries(σ [p∣·] p ε^{·/p}) = powInt (1 - εX^p) (-σ)` by `zetaSeries_basic`; `-σ = (-1)^{u₊+u₋+1}`. Conclude with
  `hasProd_zetaSeries_family` (finitely many orbits of each period, by finiteness of `Fix(f^m)`).

<!-- STATEMENTS (generated by scripts/sync_blueprint.py) -->

## Lean statements

### `Zeta.lean`

```lean
/-- The constant term of `zetaSeries L` is `1`. -/
theorem constantCoeff_zetaSeries (L : ℕ → ℚ) : constantCoeff (zetaSeries L) = 1

/-- `zetaSeries` turns sums into products. -/
theorem zetaSeries_add (L L' : ℕ → ℚ) :
    zetaSeries (fun m => L m + L' m) = zetaSeries L * zetaSeries L'

/-- The basic factor: `exp (∑_j ε^j t^{pj} / j) = (1 - ε t^p)⁻¹`. -/
theorem zetaSeries_basic (ε : ℚ) {p : ℕ} (hp : 0 < p) :
    zetaSeries (fun m => if p ∣ m then p * ε ^ (m / p) else 0) =
      (1 - C ε * (X : ℚ⟦X⟧) ^ p)⁻¹

/-- The inversion formula (p. 4780): `L(f^m) = ∑_{r ∣ m} l(f^r)`. -/
theorem lefschetzNumber_eq_sum {M : Type} [TopologicalSpace M] (f : C(M, M)) {m : ℕ}
    (hm : 0 < m) : lefschetzNumber (iter f m) = ∑ r ∈ m.divisors, lefschetzPeriod f r

/-- The formal relation (2): `Z(t) = ∏_{m ≥ 1} (1 - t^m)^{-l_m / m}`, for integers `l_m` divisible
by `m` and `L_m = ∑_{r ∣ m} l_r`. -/
theorem hasProd_zetaSeries {l : ℕ → ℤ} (hl : ∀ m : ℕ, 0 < m → (m : ℤ) ∣ l m) {L : ℕ → ℚ}
    (hL : ∀ m : ℕ, 0 < m → L m = ∑ r ∈ m.divisors, (l r : ℚ)) :
    HasProd (fun m : ℕ => powInt (1 - (X : ℚ⟦X⟧) ^ (m + 1)) (-(l (m + 1) / (m + 1 : ℕ))))
      (zetaSeries L)

/-- The rational expression for one endomorphism:
`exp (∑ trace (φ^m) t^m / m) · det (1 - tφ) = 1`. -/
theorem zetaSeries_trace_mul {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (φ : V →ₗ[ℚ] V) :
    zetaSeries (fun m => LinearMap.trace ℚ V (φ ^ m)) * (φ.charpoly.reverse : ℚ⟦X⟧) = 1

/-- The rational expression of the zeta function (p. 4785), for a space whose homology is finite
dimensional and vanishes in degrees `≥ N`; `det (1 - t f_{*k})` is the reverse of the
characteristic polynomial. -/
theorem lefschetzZeta_mul_prod {M : Type} [TopologicalSpace M] [∀ k, Module.Finite ℚ (Homology M k)]
    {N : ℕ} (hN : ∀ k, N ≤ k → Subsingleton (Homology M k)) (f : C(M, M)) :
    lefschetzZeta f *
        ∏ k ∈ (Finset.range N).filter Even, ((homologyMap f k).charpoly.reverse : ℚ⟦X⟧) =
      ∏ k ∈ (Finset.range N).filter Odd, ((homologyMap f k).charpoly.reverse : ℚ⟦X⟧)

/-- `sign det (1 - A) = (-1)^{u₊(A)}`. -/
theorem sign_det_one_sub (A : E →ₗ[ℝ] E) (h : LinearMap.det (1 - A) ≠ 0) :
    (SignType.sign (LinearMap.det (1 - A)) : ℤ) = (-1) ^ uPlus A

/-- `sign det (1 - A²) = (-1)^{u₊(A) + u₋(A)}`. -/
theorem sign_det_one_sub_sq (A : E →ₗ[ℝ] E) (h : LinearMap.det (1 - A ^ 2) ≠ 0) :
    (SignType.sign (LinearMap.det (1 - A ^ 2)) : ℤ) = (-1) ^ (uPlus A + uMinus A)

/-- `u₊` and `u₋` are well defined on periodic orbits: the characteristic polynomial of `d(f^p)` is
constant along an orbit of period `p`. -/
theorem charpoly_derivAt_apply {f : M → M} (hf : ContMDiff I I 1 f) {p : ℕ} {x : M}
    (hx : f^[p] x = x) :
    (derivAt I f^[p] (f x)).charpoly = (derivAt I f^[p] x).charpoly

/-- **Proposition 2.1** (Franks): `Z_f(t) = ∏_γ (1 - (-1)^{u₋(γ)} t^{p(γ)})^{(-1)^{u₊(γ)+u₋(γ)+1}}`,
the product over the periodic orbits `γ`, with `x γ` any choice of a point in each orbit.
The convergence is that of the product topology; as the coefficients are integers, every coefficient
of the partial products is eventually constant. -/
theorem hasProd_lefschetzZeta [CompactSpace M] [T2Space M] {f : C(M, M)} (hf : IsTransversal I f)
    (hLH : ∀ m, 0 < m → LefschetzHopf I (iter f m)) (x : orbits f → M) (hx : ∀ γ, x γ ∈ γ.1) :
    HasProd (fun γ : orbits f =>
      powInt (1 - C ((-1) ^ uMinus (derivAt I f^[γ.1.ncard] (x γ))) * (X : ℚ⟦X⟧) ^ γ.1.ncard)
        ((-1) ^ (uPlus (derivAt I f^[γ.1.ncard] (x γ)) +
          uMinus (derivAt I f^[γ.1.ncard] (x γ)) + 1)))
      (lefschetzZeta f)

```
