# M18. Lemma 4.6 (Mordell, p. 265)
**Statement 5** `finite_quadratic_eq_mul_pow`: `α β γ δ : ℤ`, `αδ ≠ 0`, `β²-4αγ ≠ 0`, `s ≥ 3`: `{(t,D) ∈ ℤ² : αt²+βt+γ = δD^s}` is finite.
*Proof.* `y = 2αt+β`, `a = β²-4αγ ≠ 0`, `k = 4αδ ≠ 0`: `y² - a = kD^s`; `(t,D) ↦ (y,D)` is injective. The solutions with `y² = a` have `D = 0`: finite. Let `y² ≠ a`.
Let `K` be a number field with `θ ∈ K`, `θ² = a`. Then `(y+θ)(y-θ) = kD^s`. Let `S` be the finite set of the primes `𝔭` of `K` with `v_𝔭(2θ) ≠ 0` or `v_𝔭(k) ≠ 0`. For `𝔭 ∉ S`, `𝔭` divides at most one of `y+θ`, `y-θ` (integers of `K`), so `s ∣ v_𝔭(y+θ)`: `y+θ ∈ K(S,s)`, a finite subgroup of `K^×/K^{×s}`
(TC `finite_selmerGroup_of_numberField`). So there is a finite set of `μ ∈ K^×` with `y+θ = μξ^s`, `ξ ∈ K^×`; and there is one integer `N ≥ 1`, for all the `μ`, with `N^s/μ` integral, so `Nξ` is integral. Fix `μ`.
*Case A, `a = c²`, `c ∈ ℤ`* (in Lean perhaps with TC `Int.exists_dvd_and_eq_mul_pow_of_mul_eq_pow` instead of the Selmer group): `K = ℚ`, `θ = c`, and the same for `y-c = νη^s`: `μu^s - νv^s = 2cN^s`, `u = Nξ`, `v = Nη ∈ ℤ`. Finite by TC `finite_setOf_mul_pow_add_mul_pow_eq` (after clearing denominators).
*Case B, `a` not a square*: `K = ℚ(θ)`, `2a·(Nξ) = u+vθ` with `u, v ∈ ℤ`. Write `μ(X+θY)^s = A(X,Y)+θB(X,Y)`, `A, B` rational forms of degree `s`. Comparing coefficients of `θ`: `B(u,v) = (2aN)^s`. With the two embeddings of `K` in `ℂ`, `2θB = μ(X+θY)^s - μ̄(X-θY)^s`, `μ, μ̄ ≠ 0`, so `B` is a product of `s ≥ 3` pairwise
independent linear forms. So `B` is squarefree of degree `≥ 3`, and Thue's theorem in the form TC `finite_setOf_eval_eq` (`Roth/BinaryForm.lean`) applies, also if `B` has a zero at infinity. `(u,v)` determines `ξ`, then `y`, and `y` determines `D` up to sign. ∎

## Lean
| Part | File | Main declarations |
|---|---|---|
| Case A, `a = c²` | `Mordell/Square.lean` | `finite_sq_sub_sq_eq` |
| `y + θ = μ ξ^s`, finitely many `μ` | `Mordell/Selmer.lean` | `exists_finset_eq_mul_pow` |
| Case B, `K = QuadraticAlgebra ℚ a 0` | `Mordell/QuadraticForm.lean` | `finite_mul_add_eq_mul_pow` |
| Statement 5 | `Mordell/Main.lean` | `finite_sq_sub_eq`, `finite_quadratic_eq_mul_pow` |

Details of the route: `reviews/rv5_own_plan.md`, section "Item 5, Lean statements".
