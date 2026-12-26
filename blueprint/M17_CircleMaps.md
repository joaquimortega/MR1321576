# M17. Circle maps
**Statement 4** `exists_circle_map`: for every `D : ℤ` there is a transversal `g : S¹ → S¹` (model `𝓡 1`) with `g_{*1} = D` on `H_1(S¹;ℚ)` and `periods g` = `∅` if `D = 1`, `{1}` if `D ∈ {-1,0}`, `ℕ⁺\{2}` if `D = -2`, `ℕ⁺` otherwise (the sets `L_D` printed on p. 4781; the paper quotes this existence from [ALM], p. 4781; that every map of degree `D` has at least these periods is not stated in the paper and not proved; `L_D` differs from `{m : l(g^m) ≠ 0}` for `D = -1, -2`, N-04). Derivatives through the inclusion `S¹ → ℂ`.
*Proof.* `D = 1`: rotation by `exp(i)`: no periodic point (`π` irrational). `D = 0`: constant, derivative `0`. `D = -1` (in Lean `g(z) = (2+z)/(1+2z)`, the same map, since `conj w = 1/w` on the circle): `g(z) = conj(h(z))`, `h(z) = (z+a)/(1+az)`, `a = 1/2`; `h` commutes with conj, `g² = h²`; `h^n(z) = z` (`n ≥ 1`) only for `z = ±1`: `(h(z)-1)/(h(z)+1) = q·(z-1)/(z+1)`, `q = (1-a)/(1+a) = 1/3`.
So `Per = {1}`; the derivative of `g^m` at `1`, `-1` is `(-1/3)^m`, `(-3)^m`, never `1`. `|D| ≥ 2`: `g(z) = z^D`. `g^m(z) = z ⟺ z^{D^m-1} = 1`; derivative `D^m ≠ 1`. `m` is a period: take `z` a primitive root of order `N = |D^m-1|`; `g^k(z) = z` with `0<k<m` gives `N ∣ D^k-1 ≠ 0`, so `|D^m-1| ≤ |D^k-1| ≤ |D|^k+1`, impossible if
`|D| ≥ 3`, or `|D| = 2`, `m ≥ 3`, or `D = 2`, `m = 2` (`3 ∤ 1`), and nothing to prove for `m = 1`. `D = -2`, `m = 2`: `z⁴ = z ⟹ z³ = 1 ⟹ g(z) = z^{-2} = z`: `2` is not a period. ∎

## Lean
| Part | File | Main declarations |
|---|---|---|
| criterion with complex derivatives, `|D| ≥ 2` | `CircleMaps/Power.lean` | `isTransversal_circle`, `circlePow`, `periods_circlePow` |
| `D = 1, 0, -1` | `CircleMaps/Small.lean` | `exists_circle_map_one`, `exists_circle_map_zero`, `exists_circle_map_neg_one` |
| Statement 4 | `CircleMaps/Main.lean` | `circlePeriods`, `exists_circle_map` |

Depends on M13 and on `Topology/CircleDegree` (M15).
