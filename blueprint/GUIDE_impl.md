# Guide for implementation agents

You replace `sorry`s by proofs in the files assigned to you, following `blueprint/Mxx_*.md`. The statements are **frozen**.

1. **Work only in your worktree** and on your assigned files. Commit there often (also partial progress, every hour at least), by file name (`git add <file>`, never `-A`),
   message ending with `Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`. Do not push or merge. Never commit `literature`, `fixed/`.
   Scratch files: a private subdirectory (named after your task) of `/tmp/claude-1000/s/570013147904/scratchpad/`.
2. **Do not change any existing statement** (name, hypotheses, conclusion). `python3 scripts/check_statements.py scaffold-reviewed .` must report no change. You may add helper
   lemmas (in your files; docstring or `private`) and split files. If a statement is false, unprovable, or has a hypothesis the linter calls unused, stop on it and report
   precisely. Never weaken it.
3. No `sorry` in what you report as done; no `axiom`, `admit`, `native_decide`; no `maxHeartbeats` above 800000 (split the proof); no `set_option linter.*`.
4. **Linter warnings are fixed in the code, never suppressed** (no `have _ := h`, no `_h` renaming of unused hypotheses).
5. If you deviate from the blueprint or find a wrong/missing step, add a note in a section "Implementation notes" at the end of the module doc (before the generated
   statements marker). Mistakes in the *paper* are tagged "NOTEBOOK candidate".
6. **Mathlib first**: `grep -rn` in `.lake/packages/mathlib/Mathlib`, `exact?`, `simp?`. Names in the blueprint may be slightly wrong; check them.
7. Proofs ≤ 80 lines each (split into named lemmas); files ≤ 1200 lines; lines ≤ 100 characters.
8. **Build** with `scripts/lbuild TransversalPeriods.File` only (caps memory, limits parallel builds). Never `lake update`, `lake exe cache get`, `lake clean`. For
   experiments use a small scratch module in your worktree (not committed) or `lake env lean <file>`, never more than one at a time (memory is shared by several agents). Work on one lemma at a time in a scratch file
   importing the finished part, so that each check takes seconds.
9. Independent long commands run in parallel in one tool call; keep every measuring script under about a minute.

**Final report**: for each declaration: proved or not (why); new helpers; statement problems; implementation notes; last lines of the build output;
`check_statements.py` output; final commit hash.
