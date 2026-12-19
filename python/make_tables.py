"""Regenerate the data behind every figure of the paper.

Run:  python make_tables.py

Writes one space-separated file per data set to output/tables/, with the
file names and column names of the paper's data files.  Each file is computed
on the grid of the corresponding file in paper_tables/, so that the two can
be compared row by row (compare_with_paper.py does that).  Where the grid of
a paper file consists of the output points of an adaptive integrator, the
points are read from that file; only its first column is used.

    file                         figure                       parameter
    complete_info.txt            Figure S1                    rho in [0, 1]
    pp01.txt                     Figures 2 and S2             rho = 0.1
    1p01.txt                     Figure 2                     rho = 0.1
    pp01_L.txt                   Figure 1                     rho = 0.1
    fig3_hazard.txt              Figure 3, left               rho = 0.15
    fig3_belief.txt              Figure 3, right              rho = 0.15
    fig4_deadline.txt            Figure 4, left               rho in (rho_N, rho_I)
    fig4_probability.txt         Figure 4, right              rho in (rho_N, rho_I)
    ET_patent.txt                Figure 5                     rho in [0.01, 0.5]
    figure_numbers.txt           single numbers of Figures 1, 3, 4, 5 and S2
    whichEQ.txt                  not used in the paper        rho in [0.001, 0.4]
    mixing_field_*.txt           not used in the paper        rho = 0.2
    page14.txt                   not used in the paper        rho in [0.001, 0.3]

The last three belong to pages of the figure file that the paper does not
include; they are regenerated because their data files exist.

In the paper's figures the data of Figures 3 and 4 are typed into the figure
source; here they are written to files.  Zeros are written as zeros.
"""

from pathlib import Path

import numpy as np

from patentrace import complete_information
from patentrace.numerics import BELIEF_MAX
from patentrace.optional_revelation import (MixedRevelation, OptionalRevelation,
                                            threshold_instant_revelation,
                                            threshold_no_revelation)
from patentrace.private_information import PrivateInformation
from patentrace.revealed_breakthrough import RevealedBreakthrough
from patentrace.welfare import figure_5_grid, welfare

HERE = Path(__file__).parent
PAPER_TABLES = HERE / "paper_tables"
OUTPUT = HERE / "output" / "tables"

RHO_FIGURES_1_2 = 0.1       # Figures 1, 2 and S2
RHO_FIGURE_3 = 0.15         # Figure 3
RHO_PHASE_PORTRAIT = 0.2    # phase portrait of the mixing dynamics (not in the paper)
BREAKTHROUGH_TIME = 2.0     # time of the first breakthrough drawn in Figure 1
FIGURE_3_TIME_MAX = 2.0     # the hazard rate of Figure 3 is drawn up to this time
# The value typed in the paper's figures for the tick of rho_I.  In the
# probability panel it is also the abscissa of the point at which the curve
# reaches 1, so it is not a point of the mixed-revelation range.
RHO_I_TICK = 0.1706
RHO_FIGURE_4_END = 0.2      # last abscissa of the probability panel of Figure 4


def read_table(path):
    """Columns of a space-separated file with a header row, as a dictionary."""
    with open(path) as handle:
        names = handle.readline().split()
    data = np.loadtxt(path, skiprows=1, ndmin=2)
    return {name: data[:, i] for i, name in enumerate(names)}


def write_table(name, columns):
    """Write a dictionary of equally long columns to output/tables/name."""
    OUTPUT.mkdir(parents=True, exist_ok=True)
    rows = np.column_stack(list(columns.values()))
    with open(OUTPUT / name, "w") as handle:
        handle.write(" ".join(columns) + "\n")
        for row in rows:
            handle.write(" ".join(f"{x:.15g}" for x in row) + "\n")
    print(f"wrote {name}: {rows.shape[0]} rows")


def complete_information_table():
    """Figure S1: values and efforts under complete information."""
    rho = read_table(PAPER_TABLES / "complete_info.txt")["r"]
    solutions = [complete_information.equilibrium(r) for r in rho]
    columns = {"r": rho}
    for name in ("v11", "v10", "v01", "v00", "e11", "e10", "e01", "e00"):
        columns[name] = np.array([getattr(s, name) for s in solutions])
    write_table("complete_info.txt", columns)


def private_information_tables(private):
    """Figures 1, 2 and S2: the private-information race at rho = 0.1."""
    paper_beliefs = read_table(PAPER_TABLES / "pp01.txt")["p"]
    p = np.clip(paper_beliefs, 0.0, BELIEF_MAX)
    e1, e0 = private.efforts(p)
    write_table("pp01.txt", {
        "e1": e1, "e0": e0, "p": p, "v1": 1 - e1, "v0": 1 - e1 - e0,
        "y1": private.isocline(p, private.e0_star),
        "y1_hat": private.e1_star - (private.p_star - p) * private.e0_star,
    })

    paper_times = read_table(PAPER_TABLES / "pp01_L.txt")["T_L"]   # decreasing
    p = private.belief_path(paper_times[::-1])[::-1]
    e1, e0 = private.efforts(p)
    ones = np.ones_like(p)
    write_table("pp01_L.txt", {
        "T_L": paper_times, "e1_L": e1, "e0_L": e0, "p_L": p,
        "v1_L": 1 - e1, "v0_L": 1 - e1 - e0,
        "e1SS": private.e1_star * ones, "e0SS": private.e0_star * ones,
        "pSS": private.p_star * ones, "v1SS": (1 - private.e1_star) * ones,
        "v0SS": (1 - private.e1_star - private.e0_star) * ones,
    })


def revealed_breakthrough_table(revealed):
    """Figure 2: the race with a revealed breakthrough at rho = 0.1."""
    p = read_table(PAPER_TABLES / "1p01.txt")["pB"]
    e1a, e1b, e0b = revealed.efforts(p)
    write_table("1p01.txt", {"e1A": e1a, "e1B": e1b, "e0B": e0b, "pB": p,
                             "v1A": 1 - e1a})


def figure_3_tables():
    """Figure 3: hazard rate and belief over time in the mixed-revelation
    equilibrium at rho = 0.15.  Before the deadline the points are those of
    the paper's figure (given by their beliefs), with the final belief
    replaced by the one computed here; after it the belief follows the
    private-information race."""
    game = OptionalRevelation(RHO_FIGURE_3)
    mixed = MixedRevelation(game)
    typed = read_table(PAPER_TABLES / "typed_fig3_belief.txt")
    typed_final_belief = typed["p"][np.argmin(np.abs(typed["p"] - mixed.final_belief))]
    before = typed["p"] < typed_final_belief
    after = typed["p"] > typed_final_belief

    p_before = np.append(typed["p"][before], mixed.final_belief)
    t_before = np.array([mixed.time(p) for p in p_before])
    hazard = mixed.hazard(p_before)
    p_after = typed["p"][after]
    t_after = mixed.deadline + np.array(
        [game.private.time_to_reach(p, initial_belief=mixed.final_belief)
         for p in p_after])

    write_table("fig3_belief.txt", {"t": np.concatenate([t_before, t_after]),
                                    "p": np.concatenate([p_before, p_after])})
    # The hazard rate drops to zero at the deadline.
    write_table("fig3_hazard.txt", {
        "t": np.concatenate([t_before, [mixed.deadline, FIGURE_3_TIME_MAX]]),
        "g": np.concatenate([hazard, [0.0, 0.0]]),
    })
    return mixed


def figure_4_tables(rho_n, rho_i):
    """Figure 4: the deadline T and the probability of revelation as functions
    of rho, at the values of rho of the paper's figure.

    The probability file has two columns: `P_either`, the probability that
    either firm reveals before a patent as the formula of Section 7.4 defines
    it, and `P_one`, the probability that one given firm reveals before it
    patents (the same formula without the two factors 2).
    """
    typed = read_table(PAPER_TABLES / "typed_fig4_deadline.txt")
    inside = (typed["rho"] > rho_n) & (typed["rho"] < rho_i)
    rho = np.sort(typed["rho"][inside])
    deadline = [MixedRevelation(OptionalRevelation(r)).deadline for r in rho]
    # T = 0 without revelation, that is up to rho_N.
    write_table("fig4_deadline.txt", {
        "rho": np.concatenate([[0.0, rho_n], rho]),
        "T": np.concatenate([[0.0, 0.0], deadline]),
    })

    typed = read_table(PAPER_TABLES / "typed_fig4_probability.txt")
    # The typed end points 0.1113 and 0.1706 stand for the thresholds.
    inside = (typed["rho"] > rho_n) & (typed["rho"] < RHO_I_TICK)
    rho = np.sort(typed["rho"][inside])
    either, one = [], []
    for r in rho:
        mixed = MixedRevelation(OptionalRevelation(r))
        either.append(mixed.probability_either_reveals)
        one.append(mixed.probability_one_reveals)
    # 0 without revelation (rho <= rho_N), 1 with instant revelation (rho >= rho_I).
    write_table("fig4_probability.txt", {
        "rho": np.concatenate([[0.0, rho_n], rho, [rho_i, RHO_FIGURE_4_END]]),
        "P_either": np.concatenate([[0.0, 0.0], either, [1.0, 1.0]]),
        "P_one": np.concatenate([[0.0, 0.0], one, [1.0, 1.0]]),
    })


def welfare_table():
    """Figure 5: expected time to patent and value of one firm at time 0.

    Column names as in the paper's file: `mandatory` is complete information
    (every breakthrough is public), `privacy` is private information without
    the option to reveal, `voluntary` is optional revelation, and
    `one_rev` / `instant` is play in which the first breakthrough is always
    revealed at once.  Joint profits are twice the v0 columns.
    """
    rho = figure_5_grid()
    records = [welfare(r) for r in rho]

    def column(name):
        return np.array([getattr(record, name) for record in records])

    write_table("ET_patent.txt", {
        "r": rho,
        "ET_mandatory": column("time_complete"),
        "ET_privacy": column("time_private"),
        "ET_voluntary": column("time_optional"),
        "ET_one_rev": column("time_instant"),
        "v0_mandatory": column("value_complete"),
        "v0_privacy": column("value_private"),
        "v0_voluntary": column("value_optional"),
        "v0_instant": column("value_instant"),
    })


def figure_numbers_table(private, mixed, rho_n, rho_i):
    """Single numbers that are typed into the paper's figures."""
    p_at_breakthrough = private.belief_path([BREAKTHROUGH_TIME])[0]
    e1, e0 = private.efforts(p_at_breakthrough)
    numbers = {
        "fig1_effort_before_breakthrough_at_t2": e0,
        "fig1_effort_after_breakthrough_at_t2": e1,
        "figS2_critical_belief": private.p_star,
        "figS2_critical_effort_e1": private.e1_star,
        "figS2_slope_e0": private.e0_star,
        "fig3_deadline": mixed.deadline,
        "fig3_final_belief": mixed.final_belief,
        "fig4_fig5_rho_N": rho_n,
        "fig4_fig5_rho_I": rho_i,
    }
    OUTPUT.mkdir(parents=True, exist_ok=True)
    with open(OUTPUT / "figure_numbers.txt", "w") as handle:
        handle.write("quantity value\n")
        for name, value in numbers.items():
            handle.write(f"{name} {value:.15g}\n")
    print(f"wrote figure_numbers.txt: {len(numbers)} rows")


def incentive_table():
    """Values at the belief 0 behind the figure "Incentive to reveal" (not in
    the paper): V1A(0), V1(0) and the value of never revealing against a
    rival that reveals at once."""
    rho = read_table(PAPER_TABLES / "whichEQ.txt")["r"]
    games = [OptionalRevelation(r) for r in rho]
    write_table("whichEQ.txt", {
        "r": rho,
        "v1A": np.array([g.revealed.values(0.0)[0] for g in games]),
        "v1": np.array([g.private.values(0.0)[0] for g in games]),
        "v1_tilde": np.array([g.value_of_never_revealing_against_instant()
                              for g in games]),
    })


def values_at_critical_belief_table():
    """V1(p*) and V1A(p*) behind the figure of page 14 (not in the paper)."""
    rho = read_table(PAPER_TABLES / "typed_page14.txt")["rho"]
    games = [OptionalRevelation(r) for r in rho]
    write_table("page14.txt", {
        "rho": rho,
        "v1_private": np.array([1 - g.private.e1_star for g in games]),
        "v1_revealed": np.array([g.revealed.values(g.private.p_star)[0]
                                 for g in games]),
    })


def phase_portrait_tables():
    """The mixing dynamics in the (p, v0) plane at rho = 0.2 (not in the paper).

    quiver:      (dp/dt, dv0/dt) on a 12 x 12 grid;
    nullclines:  for each p, the v0 at which dp/dt = 0 and the smaller v0 at
                 which dv0/dt = 0;
    trajectory:  the solution of equation (36) from the zero of D, which ends
                 at a rest point before reaching p = 0.
    """
    game = OptionalRevelation(RHO_PHASE_PORTRAIT)

    paper = read_table(PAPER_TABLES / "mixing_field_quiver.txt")
    point = game.mixing_point(paper["p"], paper["v0"])
    write_table("mixing_field_quiver.txt", {
        "p": paper["p"], "v0": paper["v0"],
        "pdot": point.belief_speed, "v0dot": point.v0_speed})

    # At a given belief the hazard rate is affine in v0, so dp/dt is affine
    # and dv0/dt quadratic in v0; their coefficients follow from the values
    # at v0 = 0, 1/2 and 1.
    p = read_table(PAPER_TABLES / "mixing_field_nullclines.txt")["p"]
    at_0, at_half, at_1 = (game.mixing_point(p, v0) for v0 in (0.0, 0.5, 1.0))
    belief_nullcline = at_0.slack / (at_0.slack - at_1.slack)
    c = at_0.v0_speed
    a = 2.0 * (at_1.v0_speed - 2.0 * at_half.v0_speed + c)
    b = at_1.v0_speed - c - a
    discriminant = np.sqrt(b * b - 4.0 * a * c)
    value_nullcline = np.minimum((-b - discriminant) / (2.0 * a),
                                 (-b + discriminant) / (2.0 * a))
    write_table("mixing_field_nullclines.txt", {
        "p": p, "pdot0": belief_nullcline, "v0dot0": value_nullcline})

    mixed = MixedRevelation(game)
    p = read_table(PAPER_TABLES / "mixing_field_trajectory.txt")["p"]
    p = np.maximum(p, mixed.exit_belief)
    write_table("mixing_field_trajectory.txt", {"p": p, "v0": mixed.v0(p)})


def main():
    rho_n = threshold_no_revelation()
    rho_i = threshold_instant_revelation()
    private = PrivateInformation(RHO_FIGURES_1_2)
    revealed = RevealedBreakthrough(RHO_FIGURES_1_2)

    complete_information_table()
    private_information_tables(private)
    revealed_breakthrough_table(revealed)
    mixed = figure_3_tables()
    figure_4_tables(rho_n, rho_i)
    welfare_table()
    figure_numbers_table(private, mixed, rho_n, rho_i)
    incentive_table()
    values_at_critical_belief_table()
    phase_portrait_tables()


if __name__ == "__main__":
    main()
