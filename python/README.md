# Numerical verification for "Revealing Private Information in a Patent Race" (Kocourek and Kováč)

This folder contains the Python code behind the numerical statements and the
figures of the paper. Section 7 of the paper says that several of its claims
are established "numerically: we consider a dense grid of values of rho; for
each grid point we solve the relevant systems of ODEs and verify the
corresponding claim". This package does that:

* `patentrace/` solves the model in each information setting of the paper;
* `check_claims.py` checks every numerical statement of the paper on a grid
  and prints, for each inequality, the margin by which it holds;
* `make_tables.py` regenerates the data behind every figure;
* `compare_with_paper.py` compares the regenerated data with the data from
  which the paper's figures were drawn.

The results of one complete run are in `output/`, so they can be read without
running anything: `output/claims_report.txt`, `output/comparison_report.txt`
and `output/tables/`.

All quantities are normalized as in the paper (footnote 7 and Lemma A.3): the
prize is v = 1 and the cost parameter is a = 1, so the only parameter is the
research difficulty rho = a r / v, which takes the place of the discount rate.
Efforts and hazard rates of the general model are those computed here times
v / a, values are those computed here times v, and times are in units of a / v.

## Install and run

Python 3.10 or later with NumPy and SciPy (tested with Python 3.12, NumPy
1.26 and 2.5, SciPy 1.17 and 1.18):

    python -m pip install -r requirements.txt
    python -m pip install pytest          # only for the tests
    python -m pip install mpmath          # only for tests/high_precision.py

Then, from this folder:

    python -m pytest                      # tests, about 15 seconds
    python check_claims.py --save         # claims report, 2 to 3 minutes
    python make_tables.py                 # data of the figures, about 30 seconds
    python compare_with_paper.py --save   # comparison with the paper's data, 1 second

The run times are for one core of an Apple M5 laptop. Without `--save` the two
reports are only printed. `check_claims.py` ends with exit code 1 if an
inequality fails, and `compare_with_paper.py` if a difference from the paper's
data exceeds its tolerance. The tests can also be run without pytest, as
`python tests/test_reference_values.py` and `python tests/test_second_methods.py`.
Two optional scripts print the accuracy figures quoted under "Numerical method":
`python tests/accuracy.py` (about 30 seconds) and `python tests/high_precision.py`,
a check in 40-digit arithmetic (about 1 minute).

## Contents

| Path | Content |
|---|---|
| `patentrace/complete_information.py` | Section 3: the four states under complete information |
| `patentrace/private_information.py` | Sections 4 and 5: private information, nobody has revealed |
| `patentrace/revealed_breakthrough.py` | Section 6: one firm is known to have a breakthrough |
| `patentrace/optional_revelation.py` | Section 7: no revelation, instant revelation, mixed revelation |
| `patentrace/welfare.py` | Section 7.4: expected time to patent and joint profits |
| `patentrace/stable_manifold.py` | the stable manifold of a critical point as a function of the belief |
| `patentrace/numerics.py` | the tolerances shared by all modules, each with the reason for its value |
| `check_claims.py`, `make_tables.py`, `compare_with_paper.py` | the three scripts described above |
| `paper_tables/` | the data files of the paper's figures; `typed_*.txt` hold the numbers typed into the figure source |
| `output/` | the reports and tables of one complete run |
| `GUIDE.pdf` | this README as a PDF, followed by the two reports of `output/` |
| `tests/` | tests against values that do not depend on this code, and against second methods; two optional scripts that measure the accuracy (`accuracy.py`, and `high_precision.py` in 40-digit arithmetic) |

A short example:

    from patentrace.optional_revelation import (OptionalRevelation, MixedRevelation,
                                                threshold_no_revelation)

    print(threshold_no_revelation())             # rho_N = 0.111348...
    game = OptionalRevelation(0.15)              # rho = 0.15
    print(game.private.efforts(0.0))             # (E1(0), E0(0)) under private information
    print(game.revealed.efforts(0.0))            # (E1A(0), E1B(0), E0B(0)) after a revelation
    mixed = MixedRevelation(game)
    print(mixed.deadline, mixed.hazard(0.0))     # T = 1.1274, hazard rate at t = 0

## Notation

The first column is the notation of this README and of the reports; the
second gives the name in the code (attribute, method or function), where
there is one.

| README | Code | Paper | Meaning |
|---|---|---|---|
| rho | `rho` | rho | research difficulty a r / v |
| e11, e10, e01, e00 | `e11`, `e10`, `e01`, `e00` (fields of `complete_information.equilibrium(rho)`) | e^{kl}_C | efforts under complete information; k own, l rival's breakthroughs |
| E1(p), E0(p) | `PrivateInformation.efforts(p)` | E^1_S, E^0_S | efforts under private information at belief p, with and without a breakthrough |
| p\* | `PrivateInformation.p_star` | p\*_S | critical belief under private information |
| E1A(p), E1B(p), E0B(p) | `RevealedBreakthrough.efforts(p)` | E^{1,A}_A, E^{1,B}_A, E^{0,B}_A | efforts when firm A's breakthrough is public |
| p\*_BA | `RevealedBreakthrough.p_star` | p^{B\*}_A | critical belief in that game |
| V1, V0, V1A, ... | `.values(p)` | V | values; with a = v = 1, V1 = 1 - E1, V0 = 1 - E1 - E0, and so on |
| D(p) | `OptionalRevelation.gain_from_revealing(p)` | D(p) | gain from revealing, V1A(p) - V1(p) |
| rho_N, rho_I | `threshold_no_revelation()`, `threshold_instant_revelation()` | rho_N, rho_I | thresholds of Proposition 8 |
| G_M(p) | `MixedRevelation.hazard(p)`, field `hazard` of `mixing_point` | G_M, g_M | hazard rate of revealing in the mixed-revelation equilibrium |
| V0M(p), E0_M(p) | `MixedRevelation.v0(p)`, field `e0` of `mixing_point` | V^0_M, E^0_M | value and effort of a firm without a breakthrough in the mixing phase |
| V_bar(p) | `OptionalRevelation.v_bar(p)` | V-bar | V1A(p) + (1 - p) V1A'(p), Proposition 12 |
| p_bar | `MixedRevelation.final_belief` | p-bar_M | belief at which the mixing phase ends |
| T | `MixedRevelation.deadline` | T | time at which the mixing phase ends |
| Phi(p) | `OptionalRevelation.rest_point_function(p)` | Phi | function whose zeros are the possible rest points of the mixing dynamics (Supplementary Appendix SF) |

## From the paper to the code

### Statements

The second column names the function that computes the objects of the
statement; the third gives the rows of `output/claims_report.txt` that check it.

| Where in the paper | Statement | Computed by | Rows |
|---|---|---|---|
| Proposition 1 and the footnote before it (Section 3) | e01_C < e00_C, e10_C < e11_C, e01_C < e10_C | `complete_information.equilibrium` | 1-3 |
| Lemmas D.1, D.2, D.4 (Appendix D) | the critical point under private information lies in the admissible set; one stable eigenvalue; signs of the stable eigenvector | `private_information.critical_point`, `private_information.jacobian`, `stable_manifold.stable_direction` | 4-6 |
| Proposition 3 (Section 5) | the belief and E1 increase over time, E0 decreases, E0 < E1 | `PrivateInformation.efforts`, `.slopes`, `.belief_speed` | 7-10 |
| Lemmas E.1, SE.1, SE.7; e1A\* > 20/39 in step (C4); p_dagger in the proof of Lemma F.3(i) | the critical point when firm A's breakthrough is public (0 < e0B\* < e1B\*, so 0 < p\*_BA < 1; 1/2 < e1A\* < e1B\*; e1B\* + e0B\* < 1) | `revealed_breakthrough.critical_point`, `revealed_breakthrough.jacobian` | 11-14 |
| Proposition 5 and its footnote (Section 6); "(E0B)' < 0 globally" in Supplementary Appendix SE | the belief, E1A and E1B increase over time; E0B decreases in the belief; E0B < E1B | `RevealedBreakthrough.efforts`, `.slopes`, `.belief_speed` | 15-19 |
| Proposition 6 and equation (35) | E1A < E1B; firm A's value given that B has a breakthrough is below V1B | `RevealedBreakthrough.efforts`, `.value_of_a_against_successful_b` | 20-21 |
| Proposition 9 and Appendix E | V1B(p) > v11_C | `RevealedBreakthrough.values`, `complete_information.equilibrium` | 22 |
| Proposition 7 (Section 6; used again at the end of Section 7.4) | comparison of the two critical points | the two `critical_point` functions | 23-26 |
| Section 7, text before Figure 2 | E0B_A(p) < E0_S(p) and E1B_A(p) > E1_S(p) on [0, p\*) | `PrivateInformation.efforts`, `RevealedBreakthrough.efforts` | 27-28 (29-30: the rest of the range drawn in Figure 2) |
| Proposition 8; Lemma F.1; step (C1) | rho_N is about 0.1113, rho_I about 0.1706, rho_N < rho_I; signs of D(0) and of the left-hand side of (13) | `threshold_no_revelation`, `threshold_instant_revelation`, `OptionalRevelation.gain_from_revealing`, `.instant_condition` | 31-39 |
| Proposition 11, equation (14) | e0_I lies in (0, V1A(0)) | `OptionalRevelation.instant_effort` | 40 |
| Proposition 10; Lemma F.1(i), (ii); Proposition 12(i) | the sign of D on [0, p\*]; the zero p_bar of D; p_bar < 1/8; p_bar < p\* | `OptionalRevelation.gain_from_revealing`, `.zeros_of_gain` | 41-44 |
| step (C2) | D < 0 on [p\*_BA, p\*]; D' < 0 and a second inequality at the zeros of D; D < 0 on [1/8, p\*] | `OptionalRevelation.gain_from_revealing`, `.gain_slope` | 45-48 |
| Section 7.2, "our computations indicate" after Proposition 11 | see "Definitions" below | `OptionalRevelation.value_of_never_revealing_against_instant` and the efforts at belief 0 | 49-52 |
| step (C3); strategic substitutes (Section 7.3) | V1B - V_bar > 0 | `OptionalRevelation.substitutes_gap` | 53 |
| step (C4) | Phi > 0 on (0, 19/20] for rho < rho_I | `OptionalRevelation.rest_point_function` | 54 |
| Lemma F.3(ii), (iii); Proposition 12(ii); Lemma 1 | the solution of (36) reaches p = 0 with G_M > 0, G_M < E0_M - p E1A and V1B > V_bar; G_M decreases | `MixedRevelation`, `OptionalRevelation.mixing_point` | 55-58 |
| Section 7.4, first paragraph | T increases in rho and tends to 0 at rho_N; the hazard rate tends to the innovation rate at rho_I | `MixedRevelation.deadline`, `.hazard` | 59-61 |
| Section 7.4, probability of revelation | increasing in rho, tends to 0 at rho_N and to 1 at rho_I | `MixedRevelation.probability_either_reveals` (rows 65-67: `.probability_one_reveals`) | 62-67 |
| step (C6); Lemma F.3(i), (iv) | sign of D(p\*) and of D for rho >= 1.455; rest points are sources; no mixing phase for rho >= rho_I | `OptionalRevelation.gain_from_revealing`, `.zeros_of_rest_point_function`, `.mixing_jacobian`, `MixedRevelation.exit_belief` | 68-74 |
| Section 7.4, Figure 5 | optional revelation is weakly better than complete and than private information on both criteria (rows 75-78); the setting with the highest joint profits is the one with the shortest expected time to patent (row 79) | `welfare.welfare` | 75-79 |
| Section 7.4 | private information slows the race before the first breakthrough and speeds it up after it | `complete_information.equilibrium`, `PrivateInformation.efforts` | 80-83 |
| Section 7.4 | for rho below about 0.19 the race is faster under private information | `welfare.welfare` | 84 |

### Figures

Each figure is drawn from a data file. `make_tables.py` writes the files to
`output/tables/` under the names and with the column names of the paper's
files; the data that the paper's figure source contains as typed numbers
(Figures 3 and 4) are written to files as well.

| Figure | File in `output/tables/` | Computed by |
|---|---|---|
| Figure 1 (effort over time, rho = 0.1) | `pp01_L.txt`; `figure_numbers.txt` for the jump at t = 2 | `PrivateInformation.belief_path`, `.efforts` |
| Figure 2 (efforts with and without revelation, rho = 0.1) | `pp01.txt` (columns p, e1, e0), `1p01.txt` | `PrivateInformation.efforts`, `RevealedBreakthrough.efforts` |
| Figure 3 (hazard rate and belief over time, rho = 0.15) | `fig3_hazard.txt`, `fig3_belief.txt` | `MixedRevelation.hazard`, `.time`, `PrivateInformation.time_to_reach` |
| Figure 4 (deadline and probability of revelation) | `fig4_deadline.txt`, `fig4_probability.txt` | `MixedRevelation.deadline`, `.probability_either_reveals`, `.probability_one_reveals` |
| Figure 5 (welfare relative to complete information) | `ET_patent.txt` | `welfare.welfare` |
| Figure S1 (complete information) | `complete_info.txt` | `complete_information.equilibrium` |
| Figure S2 (the isocline, rho = 0.1) | `pp01.txt` (columns p, e1, y1, y1_hat) | `PrivateInformation.isocline` |
| thresholds and other single numbers in Figures 1, 3, 4, 5, S2 | `figure_numbers.txt` | see `make_tables.figure_numbers_table` |

The figure file of the paper has three more pages that the paper does not
include; their data (`whichEQ.txt`, `page14.txt`, `mixing_field_*.txt`) are
regenerated and compared as well.

Two parts of Figure 4 are drawn without data: in the left panel, a dashed
segment marked with the symbol for infinity for rho >= rho_I (with instant
revelation the firms never stop revealing, so there is no finite deadline),
which `fig4_deadline.txt` does not contain; in the right panel, the point at
which the curve reaches 1 is typed at rho = 0.1706, where
`fig4_probability.txt` has the computed rho_I = 0.170608.

### Comparison with the paper's data

`output/comparison_report.txt` gives, for every file and column, the largest
difference between the paper's data and the regenerated data, and a
tolerance; `compare_with_paper.py` ends with exit code 1 if a difference
exceeds its tolerance. The tolerances are a few times the differences found
(1e-12 where the paper's values are exact up to rounding, up to 5e-5 where the
paper used an ODE solver with relative tolerance 1e-9, 1e-3 for the times of
Figure 3 and the expected time under optional revelation). Two differences are
documented and not tested: the row rho = 0 of `complete_info.txt` and the
column `P_either` against the right panel of Figure 4. In summary:

| Data | Largest difference | Remark |
|---|---|---|
| `complete_info.txt` | 3e-15 | the row rho = 0 of the paper's file has e00 = 0; this package gives the limit for rho -> 0, e00 = 0.3586 |
| `pp01.txt`, `1p01.txt` (efforts as functions of the belief) | 4e-7 | |
| `pp01_L.txt` (efforts and belief as functions of time) | 2e-6 in the efforts, 1e-5 in the belief | |
| Figure 3 | 2e-10 in the hazard rate and the final belief; 5e-4 in the times, 2e-5 in T | |
| Figure 4, left | 8e-5 in T (relative difference 2e-5) | |
| Figure 4, right | the printed values agree with the column `P_one` to within 0.002 | see "Probability of revelation" below |
| `ET_patent.txt` | 7e-10 in six columns; 5e-6 in `ET_one_rev`; 5e-4 in `ET_voluntary` (relative 1.7e-4, at rho = 0.17) | the expected times computed here are confirmed by second methods (see "Accuracy"); the cause of the differences in these two columns was not determined |
| single numbers in the figures | the four-digit numbers of Figures 1 and S2 and the thresholds 0.1113 and 0.1706 agree to the digits printed, and the final belief of Figure 3 to 1.3e-10; the deadline of Figure 3 is typed as 1.12739787530086, the value computed here is 1.12737858001 (difference 1.9e-5) | |

## Numerical method

**Critical points.** For private information the paper reduces the critical
point to one equation in e1 on an interval that contains exactly one root
(Lemma D.1 and its proof); for the game with a revealed breakthrough it does
the same in e1B (Lemma E.1). The code finds this root with Brent's method on
that interval, which guarantees that it is the critical point of the paper
and not another zero of the system, and then applies three Newton steps to
the full system. The Newton steps matter for large rho, where the reduction
alone loses digits.

**Stable manifolds.** At each critical point the Jacobian has exactly one
eigenvalue with negative real part (Lemmas D.2 and SE.1; the code stops if it
finds otherwise). The equilibrium efforts as functions of the belief are the
stable manifold of the critical point. Along it the belief is monotone in
time, so the code integrates the efforts in the belief, dE/dp = F / F_p,
which is the form (S17) of the paper. The integration starts at the belief
p\* - 1e-6 (and p\* + 1e-6 for the branch above the critical belief) on the
tangent line given by the stable eigenvector and runs away from the critical
point, down to p = 0 and up to p = 0.999. In this direction the manifold
attracts neighbouring solutions, so the error of the start (about 1e-12)
and the errors of the steps shrink as the integration proceeds. The
integrator is the explicit Runge-Kutta method of order 8 of SciPy (`DOP853`)
with relative tolerance 1e-12, absolute tolerance 1e-14 and steps of at most
0.01, and its dense output gives the efforts at any belief. Within 1e-6 of
the critical belief the efforts are taken from the tangent line. Slopes
dE/dp are never obtained by differencing: they are the quotient F / F_p
evaluated on the manifold, and the eigenvector at the critical point.

**Values that solve a linear equation along a manifold.** Firm A's value
given that B has a breakthrough (equation (35)) and the expected remaining
times of `welfare.py` solve dW/dt = (rate) W - (flow) along an equilibrium
path, and the solution wanted is the bounded one. It is computed like the
manifold: its value at the critical point is known in closed form, and the
equation is integrated in the belief away from the critical point.

**Thresholds.** rho_N is the zero of rho -> D(0; rho) and rho_I the zero of
the left-hand side of condition (13); both are found with Brent's method on
[0.01, 1] with tolerance 1e-14 in rho. The search interval is much wider
than the brackets (0.1113, 0.1114) and (0.1706, 0.1707) of the paper, so that
finding the zeros inside those brackets is a test and not an assumption.

**Mixed revelation.** The final belief p_bar is the zero of D on (0, p\*_BA)
(Brent). Equation (36) is integrated backward in the belief from p_bar to 0,
with the hazard rate from equation (21) and V_bar from the slope F / F_p of
E1A. Time, the deadline T and the probabilities of revelation are then
integrated forward in the belief, dt/dp = 1 / (dp/dt).

**Accuracy, and how it was measured.** The efforts and values on the
stable manifolds are accurate to about 1e-11 or better for rho between 0.001
and 10, and to about 1e-15 at the belief 0, where the thresholds are
decided. This was measured in the following ways. The figures below are
printed by `python tests/accuracy.py` (except the second bullet, printed by
`python tests/high_precision.py`); the tests assert looser bounds, so that they
do not fail on another platform.

* *Interval arithmetic.* For the computer-assisted proof of the paper, E1(0)
  and E1A(0) at rho = 0.1113 and 0.1114 and the left-hand side of (13) at
  rho = 0.1706 and 0.1707, the ends of the brackets of step (C1), were
  enclosed in intervals of radius below 1e-25 by interval arithmetic,
  independently of this package. `tests/test_reference_values.py` contains
  these six values rounded to double precision; the package agrees with all
  six to 2e-16.
* *Higher precision.* `tests/high_precision.py` is a second implementation
  in 40-digit arithmetic that shares no code with the package (Newton's
  method for the critical point, a Taylor-series integrator, start offset
  1e-12). It compares the two at rho = 0.1113, 1 and 10 on both branches of
  both manifolds. The differences are at most 1e-16 at the critical points,
  6e-16 at p = 0 and 7e-14 at the other beliefs compared.
* *Start offset.* Starting the integration at a distance of 1e-5, 1e-7 or
  1e-8 from the critical belief instead of 1e-6 changes the efforts by at
  most 3e-12, over 500 beliefs in [0, 0.999] and six values of rho from
  0.001 to 10; the three thresholds rho_N, rho_I and rho_x change by at most
  1.5e-12.
* *Integration in time.* Leaving the critical point along the stable
  eigenvector and integrating the system backward in time until the belief
  reaches 0, which is how the authors' original code proceeds, gives the same
  efforts at p = 0 to 6e-15.
* *Second methods for derived quantities.* The expected times computed from
  the equations for the expected remaining time agree with the integrals
  over time of the survival probabilities to 2e-13, and under mixed
  revelation with the three integrals given under "Definitions" to 3e-12;
  the probabilities of revelation computed in the belief agree with
  Gauss-Legendre quadrature in time to 1e-13, and with the probabilities
  obtained by following the true states of the two firms to 2e-8 (the
  accuracy of that computation, which starts at the belief 1e-9); the value
  V0(0) agrees with the expected discounted payoff along the equilibrium
  path to 1e-14; the deadline T agrees with an integration of the belief
  forward in time to 1e-12.

Slopes dE/dp are less accurate than the efforts next to a critical belief,
because there the quotient F / F_p divides two small numbers: its error is
about (error of the efforts) times rho divided by the distance to the
critical belief. For rho up to 10 and the grids used here this is about
1e-8 or less. The margins in `output/claims_report.txt` should be read against these
accuracies; the smallest are 1.4e-8 (rows 21 and 22, at rho = 10) and 3.7e-8
(row 69, at rho = 1.455, next to the point where D(p\*) changes sign).

## Definitions used where the paper gives a quantity in words

* **Joint expected profits** (Section 7.4, Figure 5): twice the value of one
  firm at time 0, when both firms have no breakthrough: 2 v00 under complete
  information, 2 V0(0) under private information, and under optional
  revelation 2 V0(0) for rho <= rho_N, 2 V0M(0) for rho_N < rho < rho_I and
  2 v0_I for rho >= rho_I.
* **Expected time to patent** (Section 7.4, Figure 5): the expected time until
  the first firm completes its second breakthrough, from time 0.
  Under complete information it is
  1/(2 e00) + 1/(e10 + e01) + e01/(e10 + e01) * 1/(2 e11).
  Under private information it is the integral over time of the probability
  that no firm has patented, where each firm moves from state 0 to state 1 at
  the rate E0(p_t) and patents from state 1 at the rate E1(p_t).
  Under instant revelation it is 1/(2 e0_I) plus the expected time of the game
  with a revealed breakthrough started at belief 0 with the rival in state 0.
  In the mixed-revelation equilibrium, with S(t) the probability that neither
  firm has patented or revealed by time t (each does so at the rate
  p E1A + G_M), it is

      int_0^T S dt + int_0^T 2 G_M S [(1 - p) W0(p) + p W1(p)] dt + S(T) W(p_bar),

  where W0(p) and W1(p) are the expected remaining times in the game with a
  revealed breakthrough at belief p when the other firm has no breakthrough
  or has one, and W(p_bar) is the expected remaining time of the
  private-information race from belief p_bar. The code obtains these numbers
  from the equivalent differential equations for the expected remaining time
  (see `welfare.py`); the tests evaluate the integrals above directly.
* **Complete information as the benchmark of Figure 5.** The benchmark is
  complete information: every breakthrough is public. In the data file its
  columns are called `ET_mandatory` and `v0_mandatory`. The columns
  `ET_one_rev` and `v0_instant` describe play in which only the first
  breakthrough is revealed, at once; this is the equilibrium for rho >= rho_I.
* **Probability of revelation** (Section 7.4, Figure 4, right panel). The data
  file `fig4_probability.txt` has two columns. `P_either` is the probability
  that either firm reveals before a patent is made, as the formula in the
  text of Section 7.4 defines it:
  int_0^T 2 g exp(-int_0^t 2 (p e1 + g) ds) dt. `P_one` is the probability
  that one given firm reveals before it patents, the other firm being
  ignored: the same formula without the two factors 2.
  The printed values of the panel agree with the column `P_one` to within
  0.002 over its 28 points; `P_either` is between 1.07 and 1.93 times the
  printed value. `output/comparison_report.txt` lists
  the three numbers for every point of the panel.
* **The hazard rate of revealing** is the rate seen by the rival, who does not
  know the firm's state (Section 7.3). A firm that has a breakthrough reveals
  at the rate G_M / p. Only the rate seen from outside enters the values,
  the expected times and the probabilities above.
* **"Our computations indicate" after Proposition 11.** The three statements
  are read at the belief 0, where a firm decides whether to reveal a new
  breakthrough: the value of never revealing against a rival that reveals at
  once exceeds V1(0); D(0) increases in rho; E0B(0) / E0(0) decreases in rho;
  and E1B(0) - E1(0) decreases in rho, all for rho_N < rho < rho_I.
* **"Private information slows the race before the first breakthrough and
  speeds it up after it"** (Section 7.4) is read as four comparisons of
  efforts at every belief in [0, p\*]: e00_C > E0(p) when neither firm has a
  breakthrough and e11_C > E1(p) when both have one, e10_C < E1(p) for the
  leader and e01_C < E0(p) for the laggard when one firm has one.
* **"The information setting that yields the highest joint profits also
  produces the shortest expected patenting time"** (Section 7.4) is checked as
  stated (row 79): at every grid value of rho, the setting with the highest
  joint profits is the one with the shortest expected time to patent. For
  rho <= rho_N optional revelation and private information are the same
  setting, so two settings are compared there.
* **Zeros.** Where a quantity is zero (the hazard rate after T, the deadline
  and the probability for rho <= rho_N), the tables contain 0. The paper's
  figures draw these values slightly above the axis.

## The computer-assisted steps (C1) to (C6)

Supplementary Appendix SF lists six steps that are proved with computer
assistance. The grid check of each is the following.

| Step | What the paper states | What the code checks | Rows |
|---|---|---|---|
| (C1) | D(0) < 0 for rho <= 0.1113 and > 0 for rho >= 0.1114; the left-hand side of (13) is positive for rho <= 0.1706 and negative for rho >= 0.1707; one sign change each | these four signs at every grid value of rho in the stated ranges; D(0) / (rho - rho_N) > 0 and LHS / (rho_I - rho) > 0 at every grid value, with rho_N and rho_I the computed zeros, which lie in the two brackets | 31-39 |
| (C2) | for rho <= 0.1707: D < 0 on [p\*_BA, p\*]; at every zero p < p\*_BA of D: D' < 0 and V1B > V1_S + (1 - p) V1_S'; for 0.1113 <= rho <= 0.1707: D < 0 on [1/8, p\*] | exactly these inequalities, on 401 beliefs per interval; the zeros of D are located by a scan of 2001 beliefs and Brent's method | 45-48 |
| (C3) | V1B - V_bar > 0 for 0.1113 <= rho <= 0.1707 and p in [0, 1/8] | exactly this inequality | 53 |
| (C4) | Phi > 0 on (0, 19/20] for rho < rho_I; e1A\* > 20/39 | exactly these inequalities; Phi on 830 beliefs: 30 geometrically spaced from 1e-6 to p\*_BA / 400 (Phi tends to 0 at p = 0 as rho rises to rho_I), then 400 equally spaced on (0, p\*_BA] and 400 on (p\*_BA, 19/20] | 54, 12, 13 |
| (C5) | in words: one inequality under which the solution of (36) cannot reach the curve G_M = 0, and further inequalities under which G_M decreases along it | **not the inequalities of (C5)**, which the paper does not state, but the conclusions that the paper draws from them: Lemma F.3(ii) (the solution of (36) from p_bar exists on [0, p_bar] with G_M > 0, G_M < E0_M - p E1A and V1B > V_bar) and Lemma F.3(iii) (G_M decreases in the belief along the solution), for each of the 229 grid values of rho between rho_N and rho_I | 55-58 |
| (C6), parts stated explicitly | for rho >= 0.1706 every rest point with a positive hazard rate is a source; D(p\*) = 0 only for rho in (1.44, 1.455), where the rest point with hazard rate 0 is a source; D > 0 on [0, p\*] for rho >= 1.455 | D(p\*) < 0 for grid values up to 1.44, D > 0 on [0, p\*] from 1.455 on, one sign change of D(p\*) between them (at rho_x = 1.4548); at every zero of Phi in (0, 19/20], for every grid value rho >= 0.1706, the trace and the determinant of the Jacobian of the mixing dynamics are positive; the same at (p\*, V0(p\*)) for rho = rho_x | 68-73 |
| (C6), barrier part | in words: inequalities that make explicit curves barriers, so that no path of the mixing phase ends at a zero of D below p\* | **not the barrier inequalities**, which the paper does not state, but the conclusion, Lemma F.3(iv): for every grid value of rho in [rho_I, 1.5] and every zero of D in (0, p\*), the solution of (36) started at that zero leaves the set where G_M > 0, G_M < E0_M - p E1A and V1B > V_bar at a positive belief, so it is not the mixing phase of an equilibrium. (It runs into the rest point of rows 71-72.) For rho >= 1.455, D has no zero. | 74 |

## What the checks do not cover

* **A grid is not a proof.** A statement "for all rho" is checked at 514
  values of rho between 0.001 and 10, and a statement "for all p" at 401
  beliefs per interval, up to the belief 0.999 (and, in row 54, from the
  belief 1e-6). The grid is dense where the
  margins are small: around rho_N, rho_I and rho_x = 1.4548 it contains
  points at distances down to 1e-6 from them.
* **rho below 0.001 and above 10.** For large rho the two sides of several
  inequalities come close (the margin of rows 21 and 22 is 1.4e-8 at
  rho = 10), and slopes dE/dp, which are quotients of two small numbers next
  to a critical belief, lose accuracy in proportion to rho. With the grid
  extended to rho = 30 (set `RHO_MAX = 30.0` in `check_claims.py`) all rows
  still pass, but there the margin of row 17
  (dE1B/dp > 0) is 2e-7, no larger than the numerical error of the quotient
  at the beliefs next to the critical belief, and the margins of rows 21 and
  22 fall to 2.5e-10. The grid therefore ends at 10, where every margin is
  at least a thousand times the accuracy of the computation.
* **Steps (C5) and the barrier part of (C6)** are checked through their
  conclusions, as described above, not through the inequalities themselves.
* **Lemma F.3(i)** (every equilibrium other than instant revelation stops
  revealing) is covered only through its computational ingredients: the
  absence of rest points for rho < rho_I (row 54) and the source property for
  rho >= rho_I (rows 71-73).
* **Existence and uniqueness of the equilibria** (Propositions 2, 4, 8 and
  12) are proved in the paper; the code computes the equilibria that the
  paper characterizes and does not search for others.
* **Statements that the paper proves analytically** (Propositions 1, 3, 5, 6,
  7 and the lemmas of Appendices D and E) are included as checks of the code
  as much as of the statements.
* **Readings.** Where the paper states a finding in words, the rows check
  the reading given under "Definitions"; another reading would need another
  check.
* **Rows 65-67** (the probability that one given firm reveals) are not
  statements of the paper; they are listed because the data file contains
  this column.
* **Welfare** (rows 75-79 and 84) is checked on the 116 values of rho in
  [0.01, 0.5] of Figure 5, the range of the paper's statement.
* **The order of the other two settings.** Row 79 compares the best setting
  only. At 31 of the 116 grid values, those with rho between 0.1467 and
  0.1917, private information has a shorter expected time to patent than
  complete information, while complete information has the higher joint
  profits.

## How it was written

This numerical verification was prepared with the assistance of the AI system Claude (Anthropic). It reimplements the computations of the authors' original code and reproduces the data behind the paper's figures.
