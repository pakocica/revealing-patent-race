# Revealing Private Information in a Patent Race: the Lean 4 formalization

Pavel Kocourek and Eugen Kováč

## What this is

This folder holds a formalization of the results of the paper "Revealing Private Information in a Patent
Race" in Lean 4. Lean is a proof assistant: a program that checks every step of a proof written in a formal
language. The formalization uses the mathematics library Mathlib.

Each result of the paper is stated here as a Lean theorem, and Lean checks a formal proof of that statement. The
formal proof is the formalization's own. It need not follow the argument written in the paper.

## How to find a result of the paper

The library `Paper` is the front door. It has one theorem for each result, named by the result's number in the
current version of the paper:

- `Paper.proposition_1` to `Paper.proposition_12` and `Paper.lemma_1`;
- the lemmas of the appendices, for example `Paper.lemma_A_3` or `Paper.lemma_F_3`;
- the lemmas of the Supplementary Appendix, for example `Paper.lemma_SB_1` or `Paper.lemma_SE_7`;
- the computer-assisted steps of Supplementary Appendix SF, `Paper.C1` to `Paper.C6`.

Each theorem restates its result in full. Its documentation gives the paper's statement, every difference
between the two statements, where the paper proves the result, and the theorems of the library `RevealingRR`
behind it.

- `Paper/INDEX.md` is the table of all results, with file and line.
- `GUIDE.pdf` shows each statement as printed in the paper beside its Lean statement.

## What the paper relies on, and what is additional

**What the paper relies on** (`Paper/Essential.lean`). The paper depends on the computer at one place: the steps
(C1) to (C6) of Supplementary Appendix SF. These are inequalities between value functions that have no closed
form. The paper also leaves to Lean the derivation of parts (ii) to (iv) of Lemma F.3 from these steps.
`Paper.C1` to `Paper.C6` state the steps and `Paper.lemma_F_3` states the lemma. Through Lemmas F.1 and F.3 they
carry Propositions 8 and 12.

**Additional** (`Paper/Additional/`). These results are verified in Lean as well, but the paper does not depend on
the Lean proofs for them.

- `Paper/Additional/ProvedInPaper.lean`: results with a complete written proof in the paper or its Supplementary Appendix
  (42 results). Lean verifies the statements.
- `Paper/Additional/ComputerAssistedResults.lean`: Propositions 8 and 12 and Lemma F.1. The paper derives them from the steps.
  Lean also proves each of them in full.
- `Paper/Additional/FurtherClaims.lean`: three claims outside the numbered statements that the paper bases on computation
  (namespace `Paper.Claims`).

## What Lean does not have as stated

A few parts of statements are not in Lean exactly as the paper states them. The list is the last section of
`Paper/INDEX.md` and the last section of `GUIDE.pdf` ("What Lean does not have as stated").

## How to check it yourself

1. Install elan, the Lean version manager: <https://github.com/leanprover/elan>. elan installs the Lean version
   named in `lean-toolchain`, which is `leanprover/lean4:v4.36.0-rc2`. Mathlib is pinned to the same version in
   `lakefile.toml` and `lake-manifest.json`.
2. In this folder, download the prebuilt Mathlib (about 7 GB):

   ```sh
   lake exe cache get
   ```

3. Build the front library. This checks every theorem of `Paper` and everything it uses (611 of the 643 modules
   of `RevealingRR`):

   ```sh
   lake build Paper
   ```

   `lake build Paper.Essential` builds only what the steps (C1) to (C6) and Lemma F.3 need (450 modules).

4. To build every module, including the certificate modules that no result of `Paper` uses, run also:

   ```sh
   lake build RevealingRR RevealingRR.CertInLeanAll RevealingRR.MainTheoremInLeanExtra
   ```

5. Print the axioms that each front theorem depends on:

   ```sh
   lake env lean Paper/Audit.lean
   ```

   The saved output is `Paper/audit_output.txt`. Every one of the 55 front theorems depends only on the three
   standard axioms of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`. No proof uses `sorry` (an
   unfinished proof) or `native_decide` (compiled evaluation that bypasses the kernel).

**Time and memory.** The figures below are for one recorded build, on 19 December 2026, of all 643 modules from
their sources, on a computer with an Apple M5 processor (10 cores) and 32 GB of memory. It took 1 h 52 min. The
largest single process needed 10.9 GB. In that build the 174 memory-heavy certificate modules were built one at a
time and the others in parallel. Lake builds modules in parallel, so several heavy modules can run at once. On a
machine with less memory, build the heaviest modules one at a time first, for example
`lake build RevealingRR.CertCheckTubeW2Res`. The build prints style warnings about lines longer than 100
characters; it prints no other warnings about the sources.

## Layout of this folder

| Path | What it holds | Files |
|---|---|---:|
| `Paper.lean`, `Paper/` | the front library: one theorem per result; `Paper/INDEX.md`; the axioms check `Paper/Audit.lean` and its output | 1 + 7 |
| `RevealingRR.lean`, `RevealingRR/` | the formalization: the model, the proofs and the certificate modules | 1 + 643 |
| `GUIDE.pdf` | each statement of the paper beside its Lean statement | 1 |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the build configuration, the pinned Mathlib and the Lean version | 3 |
| `README.md`, `.gitignore` | this file; the build folder `.lake/` is not kept | 2 |

The folder is a complete Lean project: run the commands above inside it.

## How it was written

The formalization was developed with the assistance of the AI system Claude (Anthropic). The validity of the
formal proofs does not depend on how they were written, because Lean checks every step.

## Paper

Pavel Kocourek and Eugen Kováč, "Revealing Private Information in a Patent Race".
