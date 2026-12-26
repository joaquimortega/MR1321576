# Vendored code

`TransversalPeriods/LefschetzHopf/PolyhedraENR.lean` comes from [Tau Ceti](https://github.com/TauCetiProject/TauCeti), commit
`faa3720d842aacee29abc9b1d9d9d9ac8f365267` (Lean v4.38.0-rc2), Apache 2.0 license (the text is the one of [`LICENSE`](LICENSE)),
copyright of the Tau Ceti contributors. This project uses the version `b1f62893` of Tau Ceti, which does not have these results yet:

| Declarations | File in Tau Ceti |
|---|---|
| `AbstractSimplicialComplex.intCast_hopfSimplexIndex_realizationMap_comp_symm_iteratedSubdivision`, `ContinuousMap.intCast_globalFixedPointIndex_eq_lefschetzNumber`, `ContinuousMap.intCast_globalFixedPointIndex_eq_lefschetzNumber_of_isEuclideanNeighborhoodRetract`, and their private lemmas | `TauCeti/AlgebraicTopology/Singular/LefschetzNumber/Hopf.lean` |
| `ContinuousMap.lefschetzNumber_comp_comp_of_comp_eq_id` | `TauCeti/AlgebraicTopology/Singular/LefschetzNumber/Retract.lean` |

Changes: the statements are the same; two rewriting steps use the names of the older Mathlib (`Finsupp.finsetSum_apply`, `Finsupp.smul_apply`),
and four private lemmas (section `LinearHomeomorph`) are repeated, because they are private in the older file too.
The file can be deleted when the project moves to a newer Tau Ceti.

`TransversalPeriods/LefschetzHopf/LocalIndex.lean` is written for this project, but its proofs follow
`TauCeti/Geometry/Manifold/FixedPointIndex/Basic.lean`, which treats manifolds without boundary.

Two proofs of the modules M13–M18 follow files of Tau Ceti (version `b1f62893`, Apache 2.0, copyright of the Tau Ceti contributors):

* `TransversalPeriods/Mordell/Square.lean` follows `TauCeti/NumberTheory/SuperellipticEquation/WorkedExamples.lean`;
* the passage to the subspace `A ∪ B` in `TransversalPeriods/Topology/OpenCover.lean` follows
  `TauCeti/AlgebraicTopology/Singular/MayerVietoris/Reduced.lean`.
