# M13. Mayer–Vietoris, the form used here
Let `X = U ∪ V`, `U`, `V` open, coefficients `ℚ`.
**(MV0)** If `H̃_k(X) = 0` for all `k` then `H_k(U ∩ V) → H_k(U) × H_k(V)` is bijective for `k ≥ 1` (TC `bijective_singularHomologyMap_inclusion_prod_neg`), and `H̃_0(U ∩ V) → H̃_0(U) × H̃_0(V)` is
injective (TC `eq_zero_of_comp_reducedSingularHomologyFunctor_map_inclusion_of_union_eq_univ`). So if moreover `H̃_0(U) = H̃_0(V) = 0` and `U ∩ V` is nonempty, then `H_0(U ∩ V) ≈ ℚ`.
**(MV1)** Corollary: if `U`, `V` have `H_0 ≈ H_1 ≈ ℚ`, `H_k = 0` for `k ≥ 2`, `X` is acyclic and `U ∩ V ≠ ∅`, then `U ∩ V` has the homology (1).
Lean form (G1): for open `A`, `B` in a space `Y`, with `A ∪ B = E`, `E` acyclic; the cover of the subspace `E` is transported once.
Also: `HasHomologyOne` is invariant under homotopy equivalence.

## Lean
`TransversalPeriods/Topology/OpenCover.lean`. `TC` = Tau Ceti.

| Statement | Lean |
|---|---|
| homotopy invariance | `HasHomologyOne.of_homotopyEquiv` |
| "homology of a circle" (reduced homology `0` in degrees `≠ 1`, `H_1 ≈ ℚ`) | `HasCircleHomology` |
| (MV0), degrees `≥ 1` | `bijective_homology_inter_prod` |
| (MV1) | `hasHomologyOne_inter` |

Depends on: `Defs`, `HomologyOne`, TC `MayerVietoris.Reduced`.
