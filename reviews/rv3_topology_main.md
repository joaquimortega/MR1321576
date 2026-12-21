# Referee rv3: Defs, HomologyOne, TheoremA, Zeta, Main, README, M08-M11, NOTEBOOK

Read: all the files in scope, PDF pages 2-28 as images, `lef5.tex` for p. 4798. Numerical tests (Python, exact integers): `P_m`, `Z_m` for `m <= 20` and
`m = 25, 27, 32` on `|t| <= 25`, `-60 <= d < 260`; `(±1,1)`, `(0,1)`, `V` for `m <= 40`; circle sets for `|D| <= 4`, `m <= 20`. Lean checks with `lake env lean`
on a scratch file importing `TransversalPeriods.Main`.

## Verdicts

| Module | Verdict |
|---|---|
| Defs | accept (minor remarks) |
| M08 HomologyOne | accept (minor remarks) |
| M09 TheoremA | statements true; settle finding 1 before freezing |
| M10 Zeta | statements true; **revise** before freezing: findings 1, 2 |
| M11 Main | accept: statements true and faithful, or corrected with an entry |
| README | accept, small corrections |
| NOTEBOOK | **revise**: findings 3-5 |

No false statement was found. No blocker.

## Answers to the central questions

**Is `LefschetzHopf` true wherever it is applied?** Yes. It is a bare equality, and it is only assumed for `iter f m`, `m >= 1`, `f` transversal, `E` finite dimensional, `M` compact Hausdorff.
* *The model.* In this Mathlib `ModelWithCorners` over `ℝ` has convex range with nonempty interior and a continuous left inverse. So `H` is homeomorphic to a closed convex body
  in `E` (closed because it is a retract of `E`), every point of which has a neighbourhood homeomorphic to an open set of a half-space. Hence `M` is a compact topological manifold with
  boundary: exotic models give nothing worse. `I.interior M` is defined with the preferred chart, but by invariance of domain it is the topological interior.
* *The left side.* `M` is a compact ENR; `H_k(M; ℚ)` is finite dimensional and zero for `k > dim E`. So the `finsum` has finite support and is the paper's sum, and no `trace` is a junk value.
* *The right side.* The hypotheses pass to iterates: `f^m` is `C^1`, `f^m(M) ⊆ f(M) ⊆ Int M` for `m >= 1`, `det(1 - df^m) ≠ 0` on `Fix(f^m)`. The fixed points are interior, isolated, finite in
  number, of index `sign det(1 - df^m(x))`. The identity `m = 0` is excluded by `0 < m`.
* *Degenerate cases.* `M = ∅`: `0 = 0`. `dim E = 0`: `M` is a finite discrete set, `det = 1` (checked in Lean), and both sides count the fixed points.

**Is it exactly what is needed?** The proofs of A, C, E use it for the divisors of one `m`; `Zeta` and `trace_det_integers` use it for all `m`, resp. `m = 1, 2, 4`. Assuming it for all
`m >= 1` is slightly more than needed in Theorem A, but harmless, since it is a theorem. Leave it.

**Is `ForcesPeriod` faithful, not vacuous, not inconsistent?** Yes. The set `A` and the exceptional set `S` do not depend on the map, as in the paper. For every `(t,d) ∈ ℤ²` there are such maps: a disc
with two holes `M` retracts onto `S¹ ∨ S¹`, whose self-maps realize every integer `2×2` matrix on `H_1`; compose, push into the interior, and perturb to a transversal map (Kupka-Smale).
So the hypotheses are satisfiable for every `(t,d)`. This is not proved in Lean and should be said (finding 3).

**`mfderiv` as an endomorphism.** Legitimate. `TangentSpace I y` is by definition `E`, and `mfderiv I I f x` is read in the preferred charts at `x` and at `f x`. At a fixed point they are the same chart, so
`det(1 - df(x))` is intrinsic. In the chain rule the intermediate points use the same preferred chart as target and as source, so
`derivAt I (g ∘ f) x = derivAt I g (f x) * derivAt I f x` holds at *every* `x`. I proved this, `derivAt_iterate_mul`, and `charpoly_derivAt_apply` in Lean, `sorry`-free, following the blueprint.
Boundary points on the orbit do no harm (`fderivWithin` on `range I`, which has unique derivatives).

**Other definitions.** `periods`, `orbits` (period = `ncard`), `uPlus`/`uMinus` (roots with multiplicity, as Franks needs), `tau`, `P`, `Z`, `T`, `V`, `conjecturedZ` (compared line by line with p. 4784),
`zetaSeries` (constant term `0`, so `subst` is meaningful; `L 0` irrelevant), `powInt` (constant terms are `1` in all uses) are faithful. `P 0 = 0 = lefschetzPeriod f 0`, so `m = 0` is consistent in
`lefschetzPeriod_eq_P` and `lefschetzPeriod_eq_zero_iff`. The `finsum + if` in `lefschetzPeriod_eq_sum` parses as intended (checked with `pp.parens`).

**Is `Main.lean` weaker than the paper?** Only by the hypothesis `LefschetzHopf` (finding 3) and the corrected D(a). Theorems B, D(b), D(f) are stronger than printed. All the sets in B, D(a), D(b) `n = 1, 2, 3, 4, 5`, D(c) `n = 1`,
D(d) for `5`, `25`, D(f) agree with the computation. For `7, 11, 13, 17, 19` it finds only the six points of D(e).

## Major

**1. `[IsManifold I 1 M]` is never used (TheoremA, Zeta; then Main).** The chain rule needs only `MDifferentiable`, and `ContMDiff.iterate` has no `IsManifold` argument. Nor does the isolation argument
need it (`HasMFDerivAt` unfolds in one chart), nor finiteness. In my complete proof of `charpoly_derivAt_apply` with the `variable` block of `Zeta.lean`, Lean warns
`automatically included section variable(s) unused in theorem: [IsManifold I 1 M]`; `#lint` reports the same argument. The implementer may neither suppress the warning nor change a frozen statement
(GUIDE_impl 2, 4). In `TheoremA.lean` the instance is in the signatures, so only `#lint` sees it. In `Main.lean` it counts as used only because the lemmas of `TheoremA.lean` ask for it.
*Fix (before freezing), one of:* (a) at least, move `charpoly_derivAt_apply` before the `variable` line containing `[IsManifold I 1 M]`; or (b) better, delete `[IsManifold I 1 M]` from every statement in
`TheoremA`, `Zeta` and `Main`, keep it in `ForcesPeriod` (faithful to the paper), and record in NOTEBOOK that compatibility of the atlas is not used once Lefschetz-Hopf is given. If the headline statements
should show the hypothesis, (a) is enough for the default linters.

**2. M10, `zetaSeries_trace_mul`: the key fact is not in Mathlib.** The doc relies on `trace(φ^m) = ∑ λ_i^m` and on names (`Matrix.trace_pow_eq_sum_roots…`, `roots_charpoly_pow`) for which grep finds nothing.
Mathlib has only `Matrix.trace_eq_sum_roots_charpoly` (`m = 1`). A literal implementer will be stuck. *Fix:* use a proof without eigenvalues. For the matrix `A` over `S = ℚ⟦X⟧` put `B = 1 - X A`, `R = det B`,
`N = ∑_k A^k X^k`, so `B N = 1`. In `S[h]`: `det(1 - (X+h)A) = det B · det(1 - h A N)`. Take the derivative at `h = 0` (`Matrix.derivative_det_one_add_X_smul`; check the exact name):
`R' = -R · tr(A N)`, that is `X R' = -(∑_{m>=1} tr(A^m) X^m) R`. This is the equation wanted. Alternatively prove the power sum lemma by triangularization over `ℂ`.

**3. NOTEBOOK has no entry for what is assumed or left out.** It is a deviation from the paper in every result on periods, and only README §2 mentions it. *Add entries:*
(i) Lefschetz-Hopf is assumed for the iterates of `f`; why it is true in this generality (above); which results depend on it (A, C, E, Prop. 2.1, `dold_dvd`, `trace_det_integers`) and which do not (B, D, (2),
the rational zeta function); that satisfiability of the hypotheses of `ForcesPeriod` is not proved in Lean.
(ii) The rational expression of `Z_f` assumes finite dimensional homology that vanishes in high degrees. The paper has this for free (compact manifold); Mathlib does not.
(iii) Out of scope: Appendix, list of surfaces, `Per(f) = L_D` for some circle map of each degree. (iv) `M`, `H`, `E` live in `Type` (universe 0).

**4. NOTEBOOK misses mistakes of the paper.** Verified against the page images (the last one against the TeX).
* **p. 4804, proof of D(f), case (iii) (E).** "Then, `m = 3` and `l(f^m) = 3`": it is `-3`. `P_3(-1,1) = t(1 + 3d - t²) = -3`; the formula just above it also gives `-2 - 1`. Conclusion not affected. Add to N-06.
* **pp. 4792-4793, Theorem B(c), `4 ∣ m` (P, a real gap).** The proof replaces `(λ₁, λ₂)` by `(|λ₁|, -|λ₂|)` and then lists the *integer* points `(t,d)` of `R_1`. This symmetry does not preserve integrality of `t`:
  `(t,d) = (3,1)` goes to `t' = √5`. So the integer points of `R_1` do not account for all the integer pairs. Repair: list the integer points of the whole region `|λ₁| <= 1.6`, `|λ₂| <= 1`,
  as `mem_of_small_roots` in M03 does. The conclusion is right.
* **p. 4802, Prop. 4.8, system (13⁻) (E).** The paper says that it has the solution `(1,1)`, giving `(X,Y) = (4,3)`. The pair `a₃ = v = 1` solves only the first equation: the second gives `b₃² = 3`. And
  `(X,Y) = (4,3)` has `Y = 3 ≠ t²`. (`v = -1` gives `b₃² = -1`.) So (13⁻) has *no* solution. N-13 corrects only the names of the unknowns.
* **p. 4802, systems (12⁺), (13⁺) (C).** "Only `(3,1)` arises" and "no integer solutions" ignore the trivial solutions `(ū, b₂, a₂) = (1,0,1)` and `(a₃, v, b₃) = (1,0,1)`. They correspond to `t² = 0` and `t² = 1`,
  treated before, so "nontrivial" is missing.
* **p. 4788, (6) (T).** The argument should be `x^{p₁}`: `P(x) = ∑ A_j(x) Q^{(j)}_{p₂⋯p_n}(x^{p₁})`. Harmless at `x = 1`.
* **p. 4799, after Cor. 4.4 (T).** "Some `Z_p` contain the infinite sets `T`, `V`, …": no `Z_p` with `p` prime contains `V` (Prop. 4.2); `V` appears first in `Z_9`.
* **p. 4793, Figure 3.5 (T).** The line `β` carries two labels; `d = t - 1` is spurious.
* **p. 4804, Appendix (T).** "`X` can be retracted to `Y`": `X = S³∖V ⊂ Y = S³∖W`, so it is `Y` that retracts to `X`.
* **p. 4798 (TeX), Prop. 4.2(c) (P).** The theorem on `H(t,d) = 2^{p-1}` is quoted for `p >= 5`. `H` has degree `(p-1)/2` in `(t², d)`, which is `2` for `p = 5`, where Thue's theorem does not apply.
  It is valid for `p >= 7`; `p = 5` rests on the explicit solution given next.

**5. NOTEBOOK entries that are themselves inaccurate.**
* **N-11**, first half: p. 4794 *does* cite Lemma 3.5(b) for `R_3` ("from Proposition 3.4(a) and Lemmas 3.2, 3.5(b) and 3.6(c)"). Delete it; keep the second half (p. 4793, `R_2` needs Prop. 3.4(c)). The remark in M03
  ("The paper writes `Q_m(λ₁) > 2^n` without saying…") is wrong for the same reason.
* **N-13**, p. 4794: "as in the above case for `2∣m`, `4∤m` and `m ≠ 2` we obtain" reads correctly with a comma after "case". Not an error; delete or call it punctuation.
* **N-16**: "it holds for every continuous self-map of a space with the homology (1)" needs "with integral trace and determinant". For a general space `t, d` may be non-integral rationals.

All other entries (N-01 to N-10, N-12, N-14, N-15, N-17, rest of N-13) agree with the PDF and with the computations (`P_18(3,3) = 39312`; `τ_3(1,2) = -5`; `(0,1) ∈ Z_m` for all even `6 <= m <= 40`;
`V ⊆ Z_m` only for `m = 9, 27` among `m <= 40`; circle sets `{1,2}` for `D = -1`, all `m` for `D = -2`). In N-05 the five surfaces with `χ = -1` are right. I did not re-prove the simplifications N-18 to N-24 (other referees).

## Minor

6. **`HomologyOne.lean` header** cites `blueprint/M08_Homology.md`; the file is `M08_HomologyOne.md`. README lists M08 as depending on M02 only, while the file imports `RealCase` and the doc says M03 (in brackets: not needed). Import `Tau`, or correct README.
7. **`eventually_ne_of_detOneSub_ne_zero`**: the docstring says "in the interior", but there is no such hypothesis, and none is needed. Drop the words.
8. **`dvd_finsum_perPts`**: `hfin` is not needed for truth (the support is a union of orbits, and the `finsum` is `0` if it is infinite), but the documented proof uses it. Keep.
9. **`hasProd_lefschetzZeta`, doc**: the step "sum over `Fix(f^m)` = sum over orbits" is not spelled out. Add helpers: for `γ ∈ orbits f` and `x ∈ γ`, `γ.ncard = minimalPeriod f x`; every `y ∈ γ` generates `γ`;
   `Fix(f^m)` is the disjoint union of the `γ` with `γ.ncard ∣ m`; `{γ | γ.ncard = p}` is finite.
10. **`HasProd` topology**: `WithPiTopology` uses the metric topology of `ℚ`, coarser than the discrete one of formal power series. Nothing is lost: the partial products have integer coefficients, so convergence means that
    each coefficient is eventually constant. Worth a line in the docstring.
11. **M08, `homologyMap_zero`**: `TopCat.singularHomology₀Iso` and `singularHomology₀ε` exist (`Mathlib/AlgebraicTopology/SingularHomology/HomologyZero.lean`). The first gives `H_0(M) ≅ ∐_{π₀(M)} ℚ`, hence nonemptiness and `H_0(pt)`
    at once. Say so instead of "if in Mathlib".
12. **M09, `LinearMap.det_one_sub_mul_comm`** does not exist; use `Matrix.det_one_sub_mul_comm` with `LinearMap.det_toMatrix` and `LinearMap.toMatrix_mul`. For the charpoly, `LinearMap.charpoly_toMatrix`, `LinearMap.toMatrix_mul` and
    `Matrix.charpoly_mul_comm` work (tested).
13. **M10, `powInt a (-z) * powInt a z = 1`** and the formula for `z * L m` need `constantCoeff a ≠ 0`, which holds for `zetaSeries L` (constant term `1`). State the constant term as a lemma.
14. **`theoremB`** carries `[Module.Finite ℚ (Homology M 1)]`, which follows from `hM.one` (`finrank = 2`). It is there only because `RealEigenvalues` needs it. Harmless; mention it in the docstring.
