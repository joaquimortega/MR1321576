# Guide for independent referees

You did not write what you review. Find problems **before** the statements are frozen and cheap agents start proving. Be adversarial and concrete.
Read `blueprint/README.md`, `TransversalPeriods/Defs.lean`, the assigned docs and Lean files, `NOTEBOOK.md`, and the relevant pages of the PDF
`literature/1995TAMS.pdf` (scan; read the pages as images; authoritative) and `literature/lef5.tex`.

For every declaration check:
1. **Truth** of the Lean statement as written, with Lean's conventions (`x/0 = 0`, `Nat.divisors 0 = ∅`, natural subtraction and division, `finsum` of infinite
   support `= 0`, `det = 1` in infinite dimension, `trace = 0` without finite basis, `mfderiv = 0` if not differentiable, `m = 0`, `n = 0`). Test numerically (Python) whenever possible.
2. **Faithfulness** to the printed paper, or to a corrected form recorded in NOTEBOOK.
3. **Hypotheses**: all used by the written proof? any missing? (Unused ones will trigger the linter.)
4. **Proof completeness**: could a literal, cheap implementer do it from the doc? Are the steps right, the constants right, the Mathlib names real (grep)?
5. **Interfaces** between modules.
6. **NOTEBOOK entries**: verify each against the PDF; add new ones.

Output: `reviews/rvN_*.md` with a verdict per module and numbered findings (declaration, severity blocker/major/minor, reason or counterexample, proposed fix). Do not edit
other files. Commit only the review file. Final message: verdicts, blockers and majors, one line each. Do not run full builds; small `lake env lean` checks are fine.
