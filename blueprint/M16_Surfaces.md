# M16. The list of surfaces on p. 4781
"Surface": compact connected Hausdorff space charted on a real normed space `E` of dimension 2 (G4: this covers `S¹ × S¹`). "`S` with `k` holes": `S \ ⋃_{i<k} e_i(ball 0 1)`, `e_i : ℝ² → S` open embeddings with disjoint images. Lemma: such `e_i` exist for every `k` (W2), so the statements are not vacuous. Only the homology is proved, not that `S` with holes is a manifold with boundary (docstring).
**(S1)** Let `X` be a connected Hausdorff space charted on `ℝ²`, `H_1`, `H_2` finite dimensional, `x ∈ X`. Then `X \ {x}` is connected, `H_1(X\x)` is finite dimensional (G3; the same in (S3)), `H_k(X\x) = 0` for `k ≥ 2`, `dim H_1(X\x) = dim H_1(X) - dim H_2(X) + 1`.
*Proof.* `U = X\x`, `V` a coordinate disc, `U∩V ≃ S¹`. `U` is connected and not compact: TC `isZero_singularHomology_of_noncompactSpace`. Exact: `0 = H_2(U) → H_2(X) → H_1(U∩V) = ℚ → H_1(U) → H_1(X) → H̃_0(U∩V) = 0`; count dimensions. ∎
**(S2)** By induction, for `k ≥ 1` points: `dim H_1 = dim H_1(S) - dim H_2(S) + k`. `S` with `k` holes is a deformation retract of `S` minus `k` points (radial in each `e_i`, identity outside).
**(S3)** `M`, `N` surfaces, `H_2(N) = 0`: `H_2(M#N) = 0`, `dim H_1(M#N) = dim H_1(M) - dim H_2(M) + dim H_1(N) + 1`, for TC `ConnectedSum e₁ e₂`, all balls. *Proof.* `M#N = U ∪ V`, `U = M\pt`, `V = N\pt`, `U∩V` = punctured ball `≃ S¹`. `H_1(U∩V) → H_1(V)` is injective: its kernel is the image of
`H_2(N) = 0` (sequence of (S1) for `N`). Exact: `0 → H_2(M#N) → H_1(U∩V) → H_1(U)⊕H_1(V) → H_1(M#N) → 0`. ∎
Input: `S²` `(b₁,b₂) = (0,1)`, `T²` `(2,1)`, `ℝP²` `(0,0)` over `ℚ` (all in TC).
**Statement 3** `hasHomologyOne_surfaces`: homology (1) for (a) `S²` with 3 holes, (b) `T²` with 1 hole, (c) `(ℝP²#ℝP²)#ℝP²`, (d) `ℝP²#ℝP²` with 1 hole, (e) `ℝP²` with **2** holes; and `finrank H_1 = 3` for `ℝP²` with 3 holes (the printed one, N-05).
Check: `0-1+3`, `2-1+1`, `(0-0+0+1 = 1)` then `1-0+0+1 = 2`, `1-0+1`, `0-0+2`; printed `0-0+3 = 3`. ✓
Not done: that these are the *only* ones (classification of compact surfaces: not in Mathlib or Tau Ceti; more than 3000 lines).

## Lean
| Part | File | Main declarations |
|---|---|---|
| (S1), (S2) points removed | `Surfaces/Puncture.lean` | `HasBetti`, `HasBetti.compl_singleton`, `HasBetti.compl_finset`, `HasBetti.hasHomologyOne` |
| (S2) holes | `Surfaces/Holes.lean` | `DisjointDiscs`, `withHoles`, `exists_disjointDiscs`, `DisjointDiscs.nonempty_homotopyEquiv`, `HasBetti.withHoles` |
| (S3) connected sum | `Surfaces/Sum.lean` | `ConnSum`, `nonempty_homeomorph_connectedSum`, `HasBetti.connSum` |
| Statement 3 | `Surfaces/Main.lean` | `hasHomologyOne_surfaces`, `finrank_homology_rp2_three_holes`, `exists_disjointDiscs_surfaces` |

`ConnSum` is our own definition: `TC.ConnectedSum` has the hypothesis `T1Space` as an instance, so the sum of three planes would need a proof inside the statement. The two are homeomorphic. The correction of the review
(the lemma of Tau Ceti for the retraction is `IsOpenEmbedding.exists_deformation_of_preimage`) is in `reviews/rv5_own_plan.md`.
