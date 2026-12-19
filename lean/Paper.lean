import Paper.Essential
import Paper.Additional.ProvedInPaper
import Paper.Additional.ComputerAssistedResults
import Paper.Additional.FurtherClaims

/-!
# The results of "Revealing Private Information in a Patent Race" in Lean

This library is the front door to the formalization in `RevealingRR`. It has one theorem per
result of the paper, named by the result's number in the current version of the paper
(`Paper.proposition_8`, `Paper.lemma_F_3`, `Paper.lemma_SE_7`, ...), and one theorem per
computer-assisted step (`Paper.C1` to `Paper.C6`). Each theorem restates its formal statement in
full and is proved in a line or a few lines from theorems of `RevealingRR`; its docstring gives the
paper's statement, every difference between the two, where the paper proves it, and the theorems of
`RevealingRR` behind it. The table of all results, with file and line, is `Paper/INDEX.md`.

Lean checks that each statement holds. It checks its own proof of the statement, which need not
follow the paper's written argument.

## What the paper relies on (`Paper/Essential.lean`)

The paper depends on the computer at one place: the steps (C1) to (C6) of Supplementary Appendix
SF, inequalities between value functions without closed form, and the derivation of parts (ii) to
(iv) of Lemma F.3 from them, which the paper leaves to Lean. `Paper.C1` to `Paper.C6` state the
steps and `Paper.lemma_F_3` the lemma. Through Lemmas F.1 and F.3 they carry Propositions 8 and 12.
`lake build Paper.Essential` builds exactly what these need.

## Additional (`Paper/Additional/`)

* `ProvedInPaper.lean`: results with a complete written proof in the paper or its Supplementary
  Appendix, verified in Lean ("Proved in the paper; verified in Lean.").
* `ComputerAssistedResults.lean`: Propositions 8 and 12 and Lemma F.1, which the paper derives from
  the steps, stated and proved in full in Lean.
* `FurtherClaims.lean`: claims outside numbered statements that the paper bases on computation
  (namespace `Paper.Claims`).

`lake build Paper` builds everything. `Paper/Audit.lean` (not imported here) prints the axioms of
every theorem; its output is `Paper/audit_output.txt`.
-/
