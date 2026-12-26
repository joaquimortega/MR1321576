## Quality pass (Tau Ceti filters)

Pass of December 2026 on the finished, sorry-free formalization, on branch `qp/quality`. It covers
the 13 files of `TransversalPeriods/`. `Defs.lean` was checked but not edited.

Final state:

* `scripts/lbuild TransversalPeriods`: `Build completed successfully (18278 jobs).`, no warning
  (Mathlib standard linter set, `unusedVariables.analyzeTactics`, `longFile = 1500`).
  `scripts/lbuild TPSolution` also builds.
* `python3 scripts/check_statements.py scaffold-reviewed .`: `OK: no statement changed`.
* `#lint in TransversalPeriods`: 0 errors in 366 declarations (plus 1075 automatically generated
  ones), 15 linters.
* `#print axioms` on `theoremA`, `theoremB`, `corollaryC`, `theoremD_a`–`theoremD_f`,
  `corollaryE`, `conjecture_printed_false`, `hasProd_lefschetzZeta`, `hasProd_zetaSeries`,
  `lefschetzZeta_mul_prod`, `thue`, `dold_dvd` gives `[propext, Classical.choice, Quot.sound]`.
* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint`, `have _ :=` or `_h`
  binder. No line longer than 100 characters. The longest file is `ThueApprox.lean` (1052 lines).
* 6346 lines before the pass, 6288 after.

### Q1. Mathlib duplicates: checked, no helper removed

* `exact?` (with `import Mathlib` only, `maxHeartbeats 100000`) on the 56 private lemmas whose
  statements mention no project notion: no hit. 46 failed, 6 timed out and 4 did not elaborate
  outside their section context.
* Grep of Mathlib for the likely candidates. `det_one_sub_mul_comm'` (TheoremA) and
  `charpoly_mul_comm'` (Zeta) are the `LinearMap` forms of `Matrix.det_one_sub_mul_comm` and
  `Matrix.charpoly_mul_comm`; no `LinearMap` form was found, and each proof is the three-line
  transport through a basis. No lemma was found for `IsPrimitive.pow` (the need of
  `isPrimitive_linear_pow`), for `N ^ 2 ≤ 8 * 2 ^ N`, or for positivity of a monic real
  polynomial without roots.
* This is not an exhaustive proof of absence: the lemmas that timed out, and those that mention
  project notions, were judged by reading and grep only.

### Q2. Project duplicates: merged

| Before | Now |
|---|---|
| `tau_homogeneous`, private, in `Tau` and in `OddPrimePowers` | one public lemma in `Tau` |
| roots of `z² - tz + d` in `Tau` (`exists_complex_roots`), `RealCase`, `Lucas`, `HomologyOne` | public `exists_add_mul_eq` (`Tau`) |
| `P 2 t d = 2d - t(t-1)` in `RealCase` and in `PowersOfTwo` | public `P_two` (`Tau`) |
| `Q m x = ∑ μ(m/r) x^r` in `Tau.P_add_mul` and in `RealCase` | public `Q_eq_sum_moebius_div` (`QPoly`) |
| `nodup_roots_of_irreducible` (`Thue`) | `nodup_roots_of_monic_irreducible` (`ThueApprox`) |
| `y = 0` and `y ≠ 0` forms of `homEval` in `Thue.homEval_eq_prod` and `OddPrimePowers` | public `homEval_zero_right`, `cast_homEval` (`Thue`) |
| the orbit identity `BC` / `CB` in `TheoremA.detOneSub_apply` and `Zeta.charpoly_derivAt_apply` | public `exists_derivAt_iterate_comm` (`TheoremA`) |

The determinant and sign lemmas of `TheoremA` and `Zeta` have different conclusions and are not
duplicates. The periodic formulas for `τ` at `(0,1)`, `(1,1)`, `(-1,1)` are each proved once.

### Q3. Hypotheses and generality

* `cast_homEval`: now any field with `(y : K) ≠ 0` (was a field of characteristic zero).
* `tau_three`, `tau_zero_right`: any commutative ring (were `ℤ`).
* The unused-variables linter and `#lint` report no unused argument. No separate mutation test of
  hypotheses inside conclusions was run.
* Scaffold statements (report only, unchanged): `tau_mul` and `P_prime_pow` are stated over `ℤ`,
  although the identities are polynomial ones. `theoremB` takes
  `[Module.Finite ℚ (Homology M 1)]`, which follows from `hM.one`; its docstring says why.

### Q4. Section variables: changed

The two `omit [TopologicalSpace M] in` of `TheoremA.lean` are gone: `perPts`, `mem_periods_iff` and
`dvd_finsum_perPts` now form a section before the manifold variables. No other `omit` remains and
the linters report no unused section variable.

### Q5. Proofs

* No declaration is longer than 80 lines; the longest are `thue_approx` (78) and
  `exists_aux_polynomials` (73).
* Slow `omega` calls, on goals that were disjunctions of up to ten cases, were replaced by
  substituting the values and `simp` / `tauto`: `Z_four`, `Z_two_pow` (`PowersOfTwo`), `Z_five`
  (`Lucas`), `P_eq_zero_iff_of_odd` (`RealCase`). Under the profiler single calls took up to 23 s
  (on a loaded machine); now no tactic in `Lucas`, `PowersOfTwo` or `RealCase` takes more than
  1.3 s. The profiler, over all files, showed no `nlinarith` or `decide` above 1.5 s.
* Non-terminal bare `simp` calls became `simp only` (`Tau`, `Lucas`, `OddPrimePowers`,
  `PowersOfTwo`). Left: two `simp [...]` with explicit lemmas inside entrywise matrix computations
  (`HomologyOne.trace_pow_eq_tau`, `TheoremA.det_aeval_quadratic_nonneg`), which `ring` or
  `split` finishes.
* No private or new helper is unused. A search for repeated blocks of 6 lines finds only the common
  induction skeleton of the three periodic formulas in `Tau`.
* Scaffold declarations that no other proof uses (the main theorems, and results stated for
  completeness such as `iter_iter`, `Q_squarefree`, `preimage_T`, `tau_neg`) stay.

### Q6. Files

Every file of `TransversalPeriods/` has the copyright header and a module docstring, and every
public declaration a docstring. The notes of `TheoremA.lean` and `Thue.lean` were updated; trailing
spaces in `Main.lean` were removed. The root file `TransversalPeriods.lean` (a single import) has
no header; it was left as it was.

Blueprint: M02, M03, M05 and M09 got a short "Quality pass" note (their bodies were not
rewritten); `STATUS.md` now marks the implementation as done. Its other unchecked items are the
coordinator's and were not examined.

## Update of December 2026: Lean v4.37.0-rc2 and the Lefschetz–Hopf formula

The numbers above are those of the first version (Lean v4.36.0). Since then:

* New files `LefschetzHopf/{ManifoldENR,PolyhedraENR,LocalIndex,Formula,Homology}.lean` (M12); the hypothesis `LefschetzHopf` was removed from all the theorems.
* All the files are Lean `module`s; two definitions, `G` and `perPts`, are `@[expose]`.
* Linters of the new version: `Fin` and `Subtype` projections by name (`isLt`, `val`, `property`) in `ThueApprox` and `Zeta`.
* `PolyhedraENR.lean` is vendored from Tau Ceti; its statements are not changed.
* `#lint in TransversalPeriods`: 0 errors in 400 declarations, 14 linters. Build without warnings.

## The files of M13–M18 (26 December 2026)

A shorter pass on the 20 new files, after the review rv6: lemmas repeated in two files merged, private copies of Tau Ceti lemmas replaced
(except `direction` in `Realization/Action`, which is `ContinuousMap.normalizeToCircle` of Tau Ceti), no unused private lemma, proofs of at most 62 lines, no `set_option` or `nolint`; no warning in the build, `#lint` without errors.
