# Revealing Private Information in a Patent Race: code

Pavel Kocourek and Eugen Kováč

This repository holds the code that goes with the paper "Revealing Private Information in a Patent Race".

| Folder | What it holds | Where to start |
|---|---|---|
| `lean/` | The Lean 4 formalization. Each result of the paper is stated as a Lean theorem, and Lean checks a formal proof of it. This includes the computer-assisted steps on which the paper relies. | `lean/README.md`. `lean/GUIDE.pdf` shows each statement of the paper beside its Lean statement. |
| `python/` | The numerical verification. It solves the model in each information setting, checks the numerical statements of the paper on a grid of values of the research difficulty, and regenerates the data of the figures. | `python/README.md`. `python/GUIDE.pdf` is the same text as a PDF, followed by the results: every check with the margin by which it holds, and the comparison with the data of the paper's figures. |

The two folders are independent of each other, and each has its own documentation.
