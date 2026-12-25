# rv4 — Referee report on the statements: Lefschetz–Hopf (25 Dec 2026, ~14:56)

Read only; no Lean or lake command was run. Another process was editing the tree during the review (all files became `module`s at about 14:49,
and `scripts/run_comparator.sh` was running), so line numbers and documentation reflect the files as read between 14:40 and 14:56.

## Verdicts

1. **`lefschetzHopf`, `IsTransversal.lefschetzHopf` and their definitions: correct.** I found no vacuity and no hypothesis stronger than claimed.
2. **Homology.lean, ManifoldENR.lean, LocalIndex.lean: statements and docstrings correct.**
3. **Main, TheoremA, Zeta, `ForcesPeriod`: the only change of statement is the removal of the Lefschetz–Hopf hypothesis. They agree with the paper.**
4. **PolyhedraENR.lean: statements and proofs agree with the source; VENDORED.md is accurate.**
5. **README.md, NOTEBOOK.md: mathematics essentially right; some status claims are not supported yet (findings 1–4).**

## 1. The formula

- Hypotheses: `E` finite dimensional, `I : ModelWithCorners ℝ E H`, `M` compact T2 with charts in `H`, `g` continuous; at each fixed point:
  interior, `MDifferentiableAt`, `det (1 - dg) ≠ 0`. This is the classical formula when no fixed point is on the boundary. `g(M) ⊆ Int M` is not asked.
- Junk values. `trace` = 0 and the `finsum` on the left are harmless because `finite_homology` and `exists_subsingleton_homology` are theorems.
  On the right the fixed point set is finite (nondegenerate fixed points are isolated; `M` compact T2), so that `finsum` is an honest sum.
  `det` is on the finite dimensional `E`. `mfderiv = 0` is excluded by `hg`, which is not redundant (without it `det (1 - 0) = 1`).
- **No compatibility of the charts: true.** Hand argument: `mfderiv` at `x = g x` reads source and target in the same chart `chartAt H x`, a
  homeomorphism. The local index of an isolated fixed point is a topological invariant, so it can be computed in that one chart, where
  differentiability with `1 - D` invertible gives `sign det (1 - D)`. The other charts do not enter. Interior points, although defined with the
  preferred chart, are topologically intrinsic (invariance of domain / local homology of a convex body; a mathematical remark, not checked in Lean).
  The atlas only decides which maps count as differentiable.
- Tests by hand, all consistent: one point (`E = 0`: `det = 1`, both sides 1); finite discrete set; empty manifold (0 = 0); constant map to an
  interior point of a disc (1 = 1); `x ↦ x/2` on `[-1,1]` (1 = 1); reflection of the circle (`L = 2`, two fixed points with sign +1);
  `z ↦ z²` (`L = -1`, one sign -1); antipodal map (0 = 0). `x ↦ min(2x,1)` on `[0,1]` has `L = 1`, fixed points
  `0` (sign -1) and `1` (sign +1), both on the boundary, sum 0: the hypothesis that fixed points are interior is necessary. The identity is excluded by `det = 0` in dimension ≥ 1.
- `IsTransversal` matches p. 4780 (`C¹`, `f(M) ⊆ Int M`, `det (I - df^m(x)) ≠ 0` on `Fix(f^m)` for all `m`). `IsManifold I 1 M` is not assumed in
  Theorem A etc. (a generalization), and is assumed in `ForcesPeriod`.

## 2. Homology, ENR, local index

`finite_homology`, `exists_subsingleton_homology` (some bound `N`, not claimed to be `dim M`), `isEuclideanNeighborhoodRetract_of_compactSpace`
and `globalFixedPointIndex_eq_finsum_sign` say what their docstrings say. The last one assumes the ENR property and compactness, so Tau Ceti's
junk value `0` of `globalFixedPointIndex` does not occur. The claim that the Tau Ceti analogue is for boundaryless manifolds is right
(`FixedPointIndex/Basic.lean` assumes `[I.Boundaryless]`).

## 3. Comparison with the old version

A script comparing all `theorem/lemma/def/structure` signatures of `TransversalPeriods/*.lean` with `MR1321576/` finds changes only in `theoremA`,
`trace_det_integers`, `lefschetzPeriod_eq_sum`, `mem_periods_of_lefschetzPeriod_ne_zero`, `dold_dvd`, `exists_int_lefschetzNumber`,
`hasProd_lefschetzZeta`; after deleting `(hLH : …)` from the old signature (and `.1 → .val`) they are identical. In `ForcesPeriod` the only change is
the deleted hypothesis (`diff`). The `diff`s of ThueApprox.lean are proof-only. Checked against pp. 4779–4786: definitions, Theorem A, Corollary C
(a)–(d), Corollary E (a)–(h), Proposition 2.1. (The script looks at signatures, not at `variable` lines; the `diff`s, read before the `module`
conversion, showed new instance arguments only on the private `lefschetzPeriod_eq_sum_fix`.)

## 4. Vendored code

Text comparison with `tauceti-src` (HEAD `faa3720d842a…`, v4.38.0-rc2): the 10 declarations of PolyhedraENR.lean are identical in statement and proof,
except `intCast_hopfSimplexIndex_realizationMap_comp_symm_iteratedSubdivision`, where `_root_.sum_apply → Finsupp.finsetSum_apply` and
`_root_.smul_apply → Finsupp.smul_apply`. That is exactly what VENDORED.md says; the table, the "four private lemmas" and the pinned `b1f62893`
(lake-manifest.json) are right. Not checked: the elaborated types (`variable`s of the two files were compared by eye only).

## 5. README.md, NOTEBOOK.md

N-31 is right. N-30 and N-35 are mathematically right (but see 4–6).

## Findings

1. **inaccuracy** — README.md:77: "`#lint` gives 0 errors in 366 declarations" is the number of the old version (same line in `MR1321576/README.md`),
   although five files were added (also blueprint/QUALITY_PASS.md:12). Rerun `#lint` and give the new number, or drop the claim. "0 warnings": the
   last `scratch/build3.log` I saw shows none; `#lint` I could not check.
2. **inaccuracy (pending)** — README.md:78–79: comparator check of the main theorems. At 14:56 the run on the new challenge (25 theorems) was still in
   progress; `comparator/last_run.log` did not yet end with "Your solution is okay!". comparator/README.md:36 still says "2026-12-22 … all 22
   theorems accepted". Update both after the run; if it fails, remove the claim.
3. **error** (outside point 5) — formalization.yaml:284–286: "The Lefschetz–Hopf formula is a hypothesis for the iterates f^m" is now false; replace by
   "proved (TP.lefschetzHopf, NOTEBOOK N-30, N-35)". Line ~312: "the 22 main results" should be 25. (STATE.md had formalization.yaml as pending/in progress.)
4. **inaccuracy** — NOTEBOOK.md:118 (N-35): "The usual proofs treat a manifold with boundary through its double or a collar … None is needed" suggests a new
   argument. That compact topological manifolds, boundary included, are ENRs, and Lefschetz–Hopf for compact ENRs, are classical (Dold IV.8, VII.6;
   from memory, not looked up). Proposed: "Some textbook proofs use the double or a collar; following Dold (ENRs) none is needed."
5. **suggestion** — NOTEBOOK.md:112 (N-30) and README.md:48: add "finite dimensional" to "model with corners" (`[FiniteDimensional ℝ E]` is assumed).
6. **suggestion** — NOTEBOOK.md:114: "Every pair (t,d) is realized by a transversal map of a disc with two holes" is correctly marked as not proved in
   Lean; it rests on genericity of transversal maps, which I did not verify. A reference (Franks, or Kupka–Smale for maps) would help.
7. **suggestion** — Defs.lean:24–25: "for a compact manifold of dimension n the terms with k > n vanish" is true but not what is proved
   (`exists_subsingleton_homology` gives some bound). Say "vanish for large k (`exists_subsingleton_homology`)".
8. **suggestion** — Defs.lean:115 (docstring of `LefschetzHopf`): "every `C¹` map of a compact manifold into its interior" is weaker than the theorem;
   say "every continuous g, differentiable with det ≠ 0 at its fixed points, all of them interior" (compact Hausdorff, finite dimensional model).
9. **suggestion** — PolyhedraENR.lean:18–20: "the parts … that the version used … does not have yet": not all parts
   (e.g. `fixedPointIndexZeta_eq_lefschetzZeta` is not vendored). Say "the parts needed here that …".

## Not verified

Compilation, axioms, linters, the comparator result (running); the proofs; the statements of the arithmetic theorems B and D (unchanged from the old
version); p. 4798 and pages after 4786.
