# rv6. Final independent review of the results added in job OWN-MR1321576

Reviewed: the 20 files in `TransversalPeriods/{Topology,Planar,Appendix,Realization,Surfaces,CircleMaps,Mordell}`, the last nine theorems of `comparator/challenge.json` as they appear in
`TPChallenge.lean`, `Defs.lean`, README, NOTEBOOK, `formalization.yaml`, blueprint README and M13–M18, the job report, and the paper (pp. 4780–4784, 4801, 4804–4805, read as images).
Nothing was built and Lean was not run: "no sorry", axioms and lint are taken from `scratch/lint.log` and `scratch/pipe.log`. The comparator run was not finished when this was written.

## Verdict

**The nine theorems are correct as statements: no error, no vacuous statement, no hidden hypothesis.** What they do not prove is said in the docstrings. `Defs.lean` is unchanged.
**The documents need corrections before the job is READY**: 3 false sentences (E1–E3), stale sentences (W1–W6), and two missing credits (G1). There are 3 new errata of the paper (P1–P3).

## 1. Fidelity of the statements

| Theorem | Finding |
|---|---|
| `hasHomologyOne_compl_figureEight` | Right. `figureEight` = two unit circles that meet only in `0`, so `S¹ ∨ S¹`. Every `W ⊂ S³` homeomorphic to it; stronger than the paper. |
| `hasHomologyOne_compl_handlebody` | Right. `h` is continuous and injective on a compact space, so it is an embedding; the interior is the one in `ℂ × ℝ`. Not vacuous (`exists_embedding_handlebody`). It does not say that `X` is a manifold; documented. |
| `exists_isTransversal_toMatrix`, `…_trace_det` | Right. The order of the quantifiers is the strong one (one structure and one basis for all `A`). The conditions on the inclusion exclude an artificial structure. `g ≠ 0` is implied by `b` being a basis. |
| `hasHomologyOne_surfaces` | Right. `DisjointDiscs` asks for disjoint images of the whole plane, so the closed unit discs are disjoint, as needed for holes. `GlueRel` is the usual gluing by inversion. The corrected list agrees with the count for `χ = -1`: `2g + b = 3` gives `(0,3), (1,1)`; `k + b = 3`, `k ≥ 1`, gives `(3,0), (2,1), (1,2)`: exactly five. |
| `finrank_homology_rp2_three_holes` | Right: `χ = 1 - 3 = -2`, `dim H_1 = 3`. |
| `exists_disjointDiscs_surfaces` | Right; it gives also `e₃` (case `k = 1` of the last part). |
| `exists_circle_map` | Right. `circlePeriods` is the printed `L_D` in the four cases. The degree is given by the action on `H_1`, which determines `D` because `H_1(S¹;ℚ) ≈ ℚ` (`finrank_homology_circle`, not in the challenge file). |
| `finite_quadratic_eq_mul_pow` | Right: the statement of Lemma 4.6, with the same hypotheses. |

## 2. ERROR (false sentences in the documents)

**E1. `formalization.yaml:346-347`.** "That such maps exist for every (t,d) is expected (N-30) but not proved in Lean." False now, and it contradicts item 7 of the same list. Write: "Such maps exist for every (t,d): TP.exists_isTransversal_trace_det (N-38)."

**E2. `README.md:47`.** "`S³ ∖ V`, `V` any embedded open solid double torus". This is more than the theorem says, and it is false: `V` must be the interior of an embedded *closed* solid double torus. Counterexample for an open embedding: let `C ⊂ S³` be a cellular
continuum with two path components (the closed topologist's sine curve). Then `S³/C ≅ S³`. In `S³/C` take an unknotted figure eight with a free arc attached that ends in the point `[C]`; its complement is an open solid double torus. Its preimage in `S³` has the same complement, but it is not path connected (the arc can reach only one of the two path components of `C`), so `dim H_0 ≥ 2`.
Write: "`V` the interior of any embedded closed solid double torus". In `formalization.yaml:353, 487` "for every embedding" should be "for every embedding of the closed solid".

**E3. `README.md:87`, `formalization.yaml:340-341`.** "the sets of periods of circle maps of degree -1, -2 (N-04)" is listed as an error of the paper. By N-04 and `exists_circle_map` the printed sets are right as sets of periods; the error is the equality `L_D = {m : l(g^m) ≠ 0}`. Write: "the sets `{m : l(g^m) ≠ 0}` for circle maps of degree -1, -2 (N-04)".

## 3. GAP

**G1. Credit: `Mordell/Square.lean:41-92`, `VENDORED.md`.** `finite_sq_sub_sq_eq` and `exists_factor` follow the proof of `TauCeti/NumberTheory/SuperellipticEquation/WorkedExamples.lean` (`finite_setOf_pow_three_eq_two_mul_mul_sub_three`): the same reduction, the same finite union over the pairs of divisors with nearly the same text, and the same comment before it,
with general `c, k, s`. The plan review also says so (`reviews/rv5_own_plan.md:300`: "Follow … it is the same proof"; I met this line in a text search for the file name, after I had compared the two files). No credit is given. Add a sentence to `VENDORED.md`, as for `LocalIndex.lean`, and one to the module docstring.
`Mordell/Selmer.lean` uses the API of the Tau Ceti Selmer files (`mk_mem_selmerGroup_iff`, `dvd_toAdd_valuationOfNeZero`, `finite_selmerGroup_of_numberField`); I found no copied proof.
The same for **`Topology/OpenCover.lean:57-65`** (`bijective_inter_prod_aux`): the definitions of `U`, `V`, `hUV`, `eU`, `eV`, `eUV` are, up to `fun … =>`, those of `TauCeti/AlgebraicTopology/Singular/MayerVietoris/Reduced.lean:254-264` (`eq_zero_of_comp_reducedSingularHomologyFunctor_map_inclusion`), and the squares `sqU`, `sqV` follow the same plan. Same remedy.
A comparison by sequences of 16 tokens of the 20 files with Tau Ceti and Mathlib gave no other run of three or more consecutive matching lines with Tau Ceti, and nothing with Mathlib. (It does not detect rewritten proofs: `Square.lean` was found by reading.)

**G2. Lemmas that Tau Ceti already has.** Not errors, but duplicates of public API:
* `Surfaces/Sum.lean:103-121` (`hm`, `homology_comp_apply`, `homology_id_apply`) and `Realization/Action.lean:64-75` (`push`, `push_push`) are `ContinuousMap.singularHomologyMap`, `…_comp`, `…_id`, which `Topology/OpenCover.lean` uses. Three versions of one notion in the new files.
* `Realization/Action.lean:91` `direction` is `ContinuousMap.normalizeToCircle` (`TauCeti/Topology/Circle/Normalize.lean`).

**G3. Private copies inside the project.**
* `Realization/Action.lean` `turn_zero`, `turn_one`, `continuous_step` repeat `turn_at_zero`, `turn_at_one`, and a consequence of `contDiff_step`, all private in `Realization/Map.lean`.
* `hasCircleHomology_circle` and `HasCircleHomology.of_homotopyEquiv` (`Action.lean:79-88`) are proved again inside `hasCircleHomology_punctured` (`Surfaces/Sum.lean:304`). They belong in `Topology/`.
* Compactness of `holedDisc`: private in `Realization/Main.lean:209` and again in `Appendix/Handlebody.lean` (`isCompact_solid`).
* `eq_zero_of_mfderiv_iterate` (`Realization/Main.lean:109`) and `eq_zero_of_mfderiv_iterate_circle` (`CircleMaps/Power.lean:58`), and the last step of the two proofs of transversality, are the same argument.
* `connectedSpace_compl_singleton` (`Surfaces/Puncture.lean:64`) repeats the construction of `exists_isOpenEmbedding_plane` (`Surfaces/Holes.lean:39`).
* `Topology/OpenCover.lean:159` `bijective_homology_inter_prod` has the same statement as the private `bijective_inter_prod_aux` (l. 48) and is not used in any other file. Make the first one public and delete the wrapper.

**G4. Hypotheses hidden by `_`.** `Realization/Main.lean:142`, `isTransversal_of_eq_planarMap (_ : IsManifold (𝓡∂ 2) ∞ holedDisc)`: a public theorem; by reading, the proof does not use it (not tested, no build allowed). Delete it.
`Planar/Gauge.lean:219, 457`: `have _hn : 0 < ‖z‖` is either used silently by `positivity`/`field_simp` or not used; the name hides which, against the rule in `blueprint/QUALITY_PASS.md` (no `_h` names). Rename it, and delete it if the linter then complains.

## 4. WORDING (stale or not exact)

* **W1. `README.md:58-59`** "the cases of [Mo, p. 265] that are needed" and **`formalization.yaml:75`** "the cases of Lemma 4.6 that are used": the lemma is now proved in full (README l. 76). Write "Lemma 4.6 [Mo, p. 265]".
* **W2. `README.md:114`** "`Defs.lean`: All definitions used in the main statements"; **`blueprint/README.md:12`** (table, "all statement-level definitions"); **`comparator/README.md:6, 14`** "the definitions of `Defs.lean`". Not true for the new theorems: `figureEight`, `holedDisc`, `solidDoubleTorus`, `holeCircle`, `holeCircleMap`, `Plane`, `DisjointDiscs`, `withHoles`,
  `GlueRel`, `ConnSum`, `circlePeriods`, `Sphere2`, `Sphere3`, `Torus2`, `RP2` are in the new files. Write: "definitions of the theorems of the introduction; the others are next to their theorems, and `TPChallenge.lean` has all of them". (The docstring of `Defs.lean` says the same as the README; the file is not to be changed, so say it in the README.)
* **W3. `comparator/README.md:36`** "Result (2026-12-25): all 25 theorems accepted", with the end of the log. The list has 34 theorems, and `last_run.log` ends for now with "Running Lean default kernel on solution". `README.md:93-97` and `formalization.yaml:91` already say that 34 theorems are checked. Update them only after the run ends with "Your solution is okay!".
* **W4. `formalization.yaml`, review and automation.** `reviewers` stops at rv4: add rv5 (plan) and rv6. `wall_time: "2026-12-21/22, one evening"` does not cover this work. `acknowledgements` ("Built on Mathlib") does not name Tau Ceti, on which the new results depend (Mayer–Vietoris, Jordan–Brouwer, invariance of domain, regular sublevels, connected sums, Selmer groups, Roth).
  `sources.location` does not list the Appendix and the list of surfaces, and "Main results formalized" in the description does not list any of the new results.
* **W5. `blueprint/QUALITY_PASS.md:4`** covers "the 13 files"; `README.md:98` cites it as if for the whole project. Say that the 20 new files had the build, `#lint` and the axioms check but not this pass, or do the pass (G2–G4 are what it would find).
* **W6. Blueprint.**
  M14 (i): "`s ≤ 1` or `s·m(z) ≤ 1`" must be "`s·m(z) < 2`", as in Lean (`gauge_stretch`): (ii) uses it with `m = 1`, `s ↓ 1`, `s > 1`.
  M15, 2c: `not_forcesPeriod_empty` does not exist; the Lean name is `ForcesPeriod.nonempty`. "In Lean `P` is the type `{z | Φ z ≤ 0}`": it is `holedDisc`; the equality is `setOf_holedDiscFn_le`.
  M16 depends also on `Topology/CircleDegree` (M15), M17 only on that file and not on the rest of M15.
  `blueprint/README.md`, §3: the list of the main results lacks the new files.
  The 20 Lean files cite `blueprint/OWN_PLAN.md`; the final documents are `M13`–`M18`.
* **W7. `README.md:70-71`, `NOTEBOOK.md:30` (N-05).** "Only the homology is proved, not that the list is complete": add, as in the docstring, that the spaces with holes are not proved to be manifolds with boundary.
* **W8. `NOTEBOOK.md:121` (N-39).** "both factors `y ± c` are `s`-th powers up to finitely many integers": up to finitely many *rational factors* (Lean: `k^{s-1}(y ± c) = a u^s`, `a` in a finite set of integers).
* **W9. Job report.** Item 1 "1,230 lines": now 1,254; item 4 "470": now 484. The state is still "IN PROGRESS".
* **W10. `Realization/Map.lean:42`** `planarMap`: "It is not continuous on `ℂ`": in general (for `A = 0` it is the constant `0`).

Checked and right: no `sorry`, `axiom`, `native_decide`, `set_option`, `nolint` in `TransversalPeriods/` (grep); 34 `#print axioms` lines in `scratch/lint.log`, all with the three standard axioms; 38 files, 12,114 lines, 775 declarations and 0 lint errors; N-24, N-30, N-32, N-36, N-37, N-38; the formulas of M15–M18; what the documents say that the paper says on p. 4781 and in the Appendix.
In N-38, "at the points of a periodic orbit the vertical derivative is 0 or has absolute value > 1" is true: if the derivative vanishes at a point then its image is `0`, a fixed point with derivative `0`.

## 5. New errors in the paper, not in NOTEBOOK.md

* **P1 (P, p. 4805).** "since `H_q(S³, S³∖W) ≃ H_q(S³, S³∖W*)` it follows that `S³∖W` has the same homology groups as `S³∖W*`". Isomorphic relative groups are not enough: no map between the two exact sequences is given. For `q = 3` the sequence is
  `0 → H_3(S³∖W) → ℚ → ℚ → H_2(S³∖W) → 0`, so it gives only `dim H_2 = dim H_3`. One needs also `H_3(S³∖W) = 0`, true because `S³∖W` is an open proper subset of `S³` (a noncompact 3-manifold). The conclusion is right. The Lean proof does not have this gap. `fixed/paper.pdf` still has it.
* **P2 (T, p. 4804).** "`H_q(S³, S³∖W)` which is isomorphic to `Ȟ^q(W)` as we have already seen": it is `Ȟ^{3-q}(W)`, by the formula printed above it. Also in `fixed/paper.pdf`.
* **P3 (T, p. 4784, Figure 1.3).** The figure shows "exceptional points appearing in the different statements of Corollary E". On the axis `t = 0` only `(0,0), (0,-1), (0,-2)` are marked, but the exceptional set in (b), (e)–(h) contains all of `T`, so `(0,1), (0,2), (0,3), (0,4)` are missing (it seems copied from Figure 1.2, where `d ≤ 0`).

Smaller remarks:
* (C, pp. 4781, 4804) "connected sum of two open solid tori": it is the *boundary* connected sum. The connected sum of 3-manifolds is a different space, with `H_2 ≠ 0`. N-37 quotes the sentence without saying this.
* (C, p. 4801, proof of Prop. 4.7) Lemma 4.6 gives finitely many `(t, D)`; the statement is about the pairs `(T, D)`, so one needs also Corollary 4.4 (finite fibres). The same omission as in N-33.
* (T, p. 4781) "eventually knotted": "possibly knotted". p. 4801: "sum of factors": "sum of terms".
