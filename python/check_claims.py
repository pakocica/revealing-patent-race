"""Check every numerical statement of the paper on a grid.

Run:  python check_claims.py            (prints the report)
      python check_claims.py --save     (also writes output/claims_report.txt)

Each row of the report is one inequality.  Its "margin" is the amount by
which the inequality holds at the grid point where it is tightest; a row
passes when the margin is positive.  The exit code is 1 if any row fails.

Three kinds of margin need a word of explanation.

  * A statement "f changes sign exactly once, at x0" is checked as
    f(x) / (x - x0) > 0 (or < 0) at every grid point.  The quotient stays away
    from zero when the crossing is transversal, so the margin is informative.
  * A statement "f is increasing in rho" is checked as a positive difference
    quotient between neighbouring grid points.
  * A statement "f tends to L" is checked along grid points that approach
    the limit point: the distance |f - L| must shrink from each point to the
    next, and the margin is LIMIT_TOLERANCE minus the last distance.
"""

import sys
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

from patentrace import complete_information, private_information, revealed_breakthrough
from patentrace.numerics import BELIEF_MAX, ROOT_XTOL
from patentrace.optional_revelation import (MixedRevelation, OptionalRevelation,
                                            threshold_instant_revelation,
                                            threshold_no_revelation)
from patentrace.welfare import figure_5_grid, welfare

# Numerals of the computer-assisted steps (C1) to (C6) of Supplementary
# Appendix SF.
RHO_N_BRACKET = (0.1113, 0.1114)
RHO_I_BRACKET = (0.1706, 0.1707)
RHO_X_BRACKET = (1.44, 1.455)       # D(p*) = 0 only for rho in this interval
RHO_BARRIER_MAX = 1.5               # (C6) treats rho_I <= rho <= 1.5 separately
# End points of the overlapping intervals [0.1706, 0.1827], [0.1815, 1.44] and
# [1.4, 1.5] on which the computer-assisted proof of (C6) works.
RHO_C6_PIECES = (0.1815, 0.1827, 1.4, RHO_BARRIER_MAX)
BELIEF_EIGHTH = 1.0 / 8.0
BELIEF_REST_POINT_MAX = 19.0 / 20.0
E1A_STAR_LOWER_BOUND = 20.0 / 39.0

# The grid of research difficulties.
RHO_MIN = 0.001                     # smallest rho of the grid
RHO_MAX = 10.0                      # largest rho of the grid.  For larger rho
                                    # the two sides of several inequalities
                                    # differ by less than 1e-6, and the margin
                                    # of the slopes, computed as quotients
                                    # F / F_p, comes down to their numerical
                                    # error next to the critical points (see
                                    # the README)
RHO_STEP = 0.0025                   # step on [0.01, 0.5]
RHO_STEP_MIXED = 0.0003             # step on [0.1113, 0.1707]
RHO_POINTS_UPPER = 60               # points on [0.5, RHO_MAX], log-spaced
RHO_POINTS_X_BRACKET = 16           # points on [1.44, 1.455], equally spaced
# Distances from rho_N, rho_I and rho_x at which grid points are added.
THRESHOLD_OFFSETS = (1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6, 1e-6)

# Number of beliefs per interval on which an inequality "for all p" is checked.
BELIEF_POINTS = 401

# Step (C4) states Phi > 0 on the half-open interval (0, 19/20].  Next to the
# belief 0, where Phi tends to a value that vanishes at rho_I, the check adds
# geometrically spaced beliefs from SMALL_BELIEF_MIN up to the first point of
# the equally spaced grid.
SMALL_BELIEF_MIN = 1.0e-6
SMALL_BELIEF_POINTS = 31

# A limit for rho -> rho_N or rho -> rho_I is checked along the grid points
# within this distance of the threshold: slightly more than the largest of
# THRESHOLD_OFFSETS, so that the point at that offset is included.
LIMIT_NEIGHBOURHOOD = 1.01e-3

# A limit is confirmed when the quantity is closer to it than this at the last
# grid point, which is at a distance of 1e-6 from the threshold: two decimal
# places of quantities of order one.  The slowest of them, the probability
# that one given firm reveals, is then within 0.0093 of its limit 1; the
# others are within 1e-4 of theirs.
LIMIT_TOLERANCE = 0.01

# "For rho below approximately 0.19" (Section 7.4): the crossing point must
# round to 0.19.
CROSSING_PRINTED = 0.19
CROSSING_TOLERANCE = 0.005


def research_difficulty_grid(rho_n, rho_i, rho_x):
    """The grid of rho on which the statements "for all rho" are checked.

    A coarse part that covers [RHO_MIN, RHO_MAX]; a fine part on the interval
    [0.1113, 0.1707], to which the steps (C2), (C3) and (C5) refer; points
    that approach the three values of rho at which a margin vanishes; and the
    end points of the intervals named in steps (C1) and (C6).
    """
    signed_offsets = np.concatenate([-np.array(THRESHOLD_OFFSETS),
                                     np.array(THRESHOLD_OFFSETS)])
    parts = [
        [RHO_MIN, 0.002, 0.005],
        np.arange(0.01, 0.5 + RHO_STEP / 2, RHO_STEP),
        np.geomspace(0.5, RHO_MAX, RHO_POINTS_UPPER),
        np.arange(RHO_N_BRACKET[0], RHO_I_BRACKET[1] + RHO_STEP_MIXED / 2,
                  RHO_STEP_MIXED),
        rho_n + signed_offsets,
        rho_i + signed_offsets,
        rho_x + signed_offsets,
        np.linspace(*RHO_X_BRACKET, RHO_POINTS_X_BRACKET),
        [*RHO_N_BRACKET, *RHO_I_BRACKET, *RHO_C6_PIECES],
    ]
    # Rounded so that a value that occurs in two parts is kept once.
    return np.unique(np.round(np.concatenate(parts), 12))


class Row:
    """One inequality of the report, with the tightest margin seen so far."""

    def __init__(self, where, statement, domain):
        self.where, self.statement, self.domain = where, statement, domain
        self.points = 0
        self.margin = np.inf
        self.rho = self.belief = None
        self.failed = False
        self.note = ""

    def observe(self, margins, rho, beliefs=None):
        """Record margins (positive = the inequality holds) at one rho."""
        margins = np.atleast_1d(np.asarray(margins, dtype=float))
        if margins.size == 0:
            return
        self.points += margins.size
        worst = int(np.argmin(margins))
        if margins[worst] < self.margin:
            self.margin = margins[worst]
            self.rho = rho
            self.belief = None if beliefs is None else np.atleast_1d(beliefs)[worst]

    def fail(self, note):
        self.failed = True
        self.note = note

    @property
    def passed(self):
        return self.points > 0 and self.margin > 0 and not self.failed


# Order of the rows in the report: by section of the paper.
ROW_ORDER = (
    "ci1 ci2 ci3 "
    "pi1 pi2 pi3 pi4 pi5 pi6 pi7 "
    "rb1 rb2 rb3 rb4 rb5 rb6 rb7 rb8 rb9 rb10 rb11 rb12 rb13 rb14 rb15 rb16 "
    "ec1a ec2a ec1b ec2b "
    "th1 th2 th3 c1a c1b c1c c1d c1e c1f ir1 "
    "f1a f1b f1c f1d c2a c2b c2c c2d "
    "s1 s2 s3 s4 "
    "c3 c4 m1 m2 m3 m4 "
    "t1 t2 t3 p1e p2e p3e p1o p2o p3o "
    "c6a c6b c6c c6d c6e c6g c6f "
    "w1 w2 w3 w4 w5 el1 el2 el3 el4 w6").split()


class Report:
    """The rows of the report, kept by a short key and printed in ROW_ORDER."""

    def __init__(self):
        self.rows = {}

    def ordered_rows(self):
        return [self.rows[key] for key in ROW_ORDER if key in self.rows]

    def row(self, key, where, statement, domain):
        if key not in self.rows:
            self.rows[key] = Row(where, statement, domain)
        return self.rows[key]

    def monotone(self, key, where, statement, domain, rhos, values, increasing):
        """A quantity that increases (or decreases) in rho: difference quotients."""
        rhos, values = np.asarray(rhos), np.asarray(values)
        quotients = np.diff(values) / np.diff(rhos)
        row = self.row(key, where, statement, domain)
        for left, right, q in zip(rhos[:-1], rhos[1:], quotients):
            row.observe(q if increasing else -q, 0.5 * (left + right))

    def limit(self, key, where, statement, domain, rhos, values, limit):
        """A quantity that tends to `limit` along the given sequence of rho."""
        distances = np.abs(np.asarray(values) - limit)
        row = self.row(key, where, statement, domain)
        row.observe(LIMIT_TOLERANCE - distances[-1], rhos[-1])
        row.points = len(rhos)
        row.note = (f"distance to the limit {distances[0]:.1e} at rho = {rhos[0]:.7f}, "
                    f"{distances[-1]:.1e} at rho = {rhos[-1]:.7f}")
        if np.any(np.diff(distances) >= 0):
            row.fail("the distance to the limit does not shrink monotonically")

    def text(self):
        lines = []
        header = (f"{'No.':>3}  {'Result':6}  {'Margin':>9}  {'at rho':>10}  "
                  f"{'at p':>7}  {'Points':>8}  Statement")
        lines.append(header)
        lines.append("-" * 118)
        for number, row in enumerate(self.ordered_rows(), start=1):
            rho = "" if row.rho is None else f"{row.rho:.7g}"
            belief = "" if row.belief is None else f"{row.belief:.4f}"
            result = "PASS" if row.passed else "FAIL"
            lines.append(f"{number:>3}  {result:6}  {row.margin:>9.2e}  {rho:>10}  "
                         f"{belief:>7}  {row.points:>8}  {row.statement}")
            lines.append(f"{'':53}[{row.where}; {row.domain}]")
            if row.note:
                lines.append(f"{'':53}{row.note}")
        return "\n".join(lines)

    @property
    def all_passed(self):
        return all(row.passed for row in self.rows.values())


def belief_grid(lower, upper):
    return np.linspace(lower, upper, BELIEF_POINTS)


# ----------------------------------------------------------------------
# Section 3: complete information
# ----------------------------------------------------------------------

def check_complete_information(report, rho):
    c = complete_information.equilibrium(rho)
    domain = "all rho"
    report.row("ci1", "Proposition 1", "e01_C < e00_C", domain).observe(c.e00 - c.e01, rho)
    report.row("ci2", "Proposition 1", "e10_C < e11_C", domain).observe(c.e11 - c.e10, rho)
    report.row("ci3", "Section 3, footnote before Proposition 1",
               "e01_C < e10_C", domain).observe(c.e10 - c.e01, rho)
    return c


# ----------------------------------------------------------------------
# Sections 4 and 5: private information
# ----------------------------------------------------------------------

def check_private_information(report, rho, private):
    e1s, e0s, ps = private.e1_star, private.e0_star, private.p_star
    domain = "all rho"
    report.row("pi1", "Lemma D.1",
               "critical point: 0 < e0* < min(e1*, 1 - e1*) and p* < 1", domain
               ).observe(min(e0s, e1s - e0s, 1 - e1s - e0s, 1 - ps), rho)

    eigenvalues = np.linalg.eigvals(private_information.jacobian(e1s, e0s, ps, rho))
    real_parts = np.sort(eigenvalues.real)
    report.row("pi2", "Lemma D.2",
               "Jacobian at the critical point: one negative eigenvalue, "
               "two with positive real part", domain
               ).observe(min(-real_parts[0], real_parts[1]), rho)
    d1, d0 = private.manifold.critical_slopes
    report.row("pi3", "Lemma D.4",
               "stable eigenvector: dE1/dp > 0 > dE0/dp at the critical point", domain
               ).observe(min(d1, -d0), rho)

    p = belief_grid(0.0, ps)
    domain = "all rho, p in [0, p*]"
    report.row("pi4", "Proposition 3", "the belief increases over time: "
               "(dp/dt) / (p* - p) > 0", "all rho, p in [0, p*)"
               ).observe(private.belief_speed(p[:-1]) / (ps - p[:-1]), rho, p[:-1])
    slope1, slope0 = private.slopes(p)
    e1, e0 = private.efforts(p)
    report.row("pi5", "Proposition 3", "E1 increases over time: dE1/dp > 0", domain
               ).observe(slope1, rho, p)
    report.row("pi6", "Proposition 3", "E0 decreases over time: dE0/dp < 0", domain
               ).observe(-slope0, rho, p)
    report.row("pi7", "Proposition 3", "E0(p) < E1(p)", domain).observe(e1 - e0, rho, p)


# ----------------------------------------------------------------------
# Section 6: one firm known to have a breakthrough
# ----------------------------------------------------------------------

def check_revealed_breakthrough(report, rho, private, revealed, complete):
    a, b, c, pa = (revealed.e1a_star, revealed.e1b_star, revealed.e0b_star,
                   revealed.p_star)
    domain = "all rho"
    report.row("rb1", "Lemmas E.1 and SE.7",
               "critical point: 0 < e0B* < e1B* (so 0 < p*_BA < 1), 1/2 < e1A* < e1B* "
               "and e1B* + e0B* < 1", domain
               ).observe(min(c, b - c, a - 0.5, b - a, 1 - b - c), rho)
    report.row("rb2", "step (C4)", "e1A* > 20/39", domain
               ).observe(a - E1A_STAR_LOWER_BOUND, rho)
    p_dagger = (1 - a) / a
    report.row("rb3", "proof of Lemma F.3(i); step (C4)",
               "p*_BA < p_dagger < 19/20, with p_dagger = (1 - e1A*) / e1A*", domain
               ).observe(min(p_dagger - pa, BELIEF_REST_POINT_MAX - p_dagger), rho)

    eigenvalues = np.linalg.eigvals(revealed_breakthrough.jacobian(a, b, c, pa, rho))
    real_parts = np.sort(eigenvalues.real)
    report.row("rb4", "Lemma SE.1",
               "Jacobian at the critical point: one negative eigenvalue, "
               "three with positive real part", domain
               ).observe(min(-real_parts[0], real_parts[1]), rho)

    p = belief_grid(0.0, pa)
    domain = "all rho, p in [0, p*_BA]"
    report.row("rb5", "Proposition 5", "the belief increases over time: "
               "(dp/dt) / (p*_BA - p) > 0", "all rho, p in [0, p*_BA)"
               ).observe(revealed.belief_speed(p[:-1]) / (pa - p[:-1]), rho, p[:-1])
    slope_a, slope_b, _ = revealed.slopes(p)
    report.row("rb6", "Proposition 5", "E1A increases over time: dE1A/dp > 0", domain
               ).observe(slope_a, rho, p)
    report.row("rb7", "Proposition 5", "E1B increases over time: dE1B/dp > 0", domain
               ).observe(slope_b, rho, p)

    p = np.concatenate([belief_grid(0.0, pa), belief_grid(pa, BELIEF_MAX)[1:]])
    domain = f"all rho, p in [0, {BELIEF_MAX}]"
    e1a, e1b, e0b = revealed.efforts(p)
    report.row("rb8", "footnote to Proposition 5; Supplementary Appendix SE",
               "E0B decreases in the belief: dE0B/dp < 0", domain
               ).observe(-revealed.slopes(p)[2], rho, p)
    report.row("rb9", "footnote to Proposition 5", "E0B(p) < E1B(p)", domain
               ).observe(e1b - e0b, rho, p)
    report.row("rb10", "Proposition 6", "E1A(p) < E1B(p), that is V1A > V1B", domain
               ).observe(e1b - e1a, rho, p)
    value_a = revealed.value_of_a_against_successful_b(p)
    report.row("rb11", "Proposition 6, equation (35)",
               "firm A's value given that B has a breakthrough is below V1B", domain
               ).observe((1 - e1b) - value_a, rho, p)
    report.row("rb12", "Proposition 9; Appendix E",
               "V1B(p) > v11_C (this contains the range [0, p*_BA] of Section 7)",
               domain).observe((1 - e1b) - complete.v11, rho, p)

    domain = "all rho"
    where = "Proposition 7"
    report.row("rb13", where, "e1B* > e1*", domain).observe(b - private.e1_star, rho)
    report.row("rb14", where, "e0B* < e0*", domain).observe(private.e0_star - c, rho)
    report.row("rb15", where, "e1A* < e1*", domain).observe(private.e1_star - a, rho)
    report.row("rb16", where, "p*_BA < p*", domain).observe(private.p_star - pa, rho)


# ----------------------------------------------------------------------
# Section 7: optional revelation
# ----------------------------------------------------------------------

def check_effort_comparison(report, rho, private, revealed):
    """Figure 2 and the text before it."""
    ps = private.p_star
    for key, p, domain, where in (
            ("a", belief_grid(0.0, ps)[:-1], "all rho, p in [0, p*)",
             "Section 7.1, text before Figure 2"),
            ("b", belief_grid(ps, BELIEF_MAX), f"all rho, p in [p*, {BELIEF_MAX}]",
             "range drawn in Figure 2, not claimed in the text")):
        e1, e0 = private.efforts(p)
        _, e1b, e0b = revealed.efforts(p)
        report.row("ec1" + key, where, "E0B_A(p) < E0_S(p)", domain
                   ).observe(e0 - e0b, rho, p)
        report.row("ec2" + key, where, "E1B_A(p) > E1_S(p)", domain
                   ).observe(e1b - e1, rho, p)


def check_thresholds(report, rho, game, rho_n, rho_i):
    """Step (C1): the signs of D(0) and of the left-hand side of (13)."""
    gain_at_zero = game.gain_from_revealing(0.0)
    condition = game.instant_condition()
    where = "step (C1)"
    if rho <= RHO_N_BRACKET[0]:
        report.row("c1a", where, "D(0) < 0", f"rho <= {RHO_N_BRACKET[0]}"
                   ).observe(-gain_at_zero, rho)
    if rho >= RHO_N_BRACKET[1]:
        report.row("c1b", where, "D(0) > 0", f"rho >= {RHO_N_BRACKET[1]}"
                   ).observe(gain_at_zero, rho)
    if rho <= RHO_I_BRACKET[0]:
        report.row("c1c", where, "left-hand side of (13) > 0",
                   f"rho <= {RHO_I_BRACKET[0]}").observe(condition, rho)
    if rho >= RHO_I_BRACKET[1]:
        report.row("c1d", where, "left-hand side of (13) < 0",
                   f"rho >= {RHO_I_BRACKET[1]}").observe(-condition, rho)
    report.row("c1e", "step (C1); Lemma F.1; Proposition 8",
               "D(0) changes sign exactly once, at rho_N: D(0) / (rho - rho_N) > 0",
               "all rho").observe(gain_at_zero / (rho - rho_n), rho)
    report.row("c1f", "step (C1); Proposition 11",
               "the left-hand side of (13) changes sign exactly once, at rho_I: "
               "LHS / (rho_I - rho) > 0", "all rho"
               ).observe(condition / (rho_i - rho), rho)
    e0_instant = game.instant_effort()
    report.row("ir1", "Proposition 11", "0 < e0_I < V1A(0)", "all rho"
               ).observe(min(e0_instant, game.revealed.values(0.0)[0] - e0_instant), rho)


def check_gain_from_revealing(report, rho, game, rho_n, rho_i):
    """Lemma F.1 and step (C2): the sign of D on [0, p*]."""
    private, revealed = game.private, game.revealed
    ps, pa = private.p_star, revealed.p_star
    p = belief_grid(0.0, ps)
    gain = game.gain_from_revealing(p)
    zeros = game.zeros_of_gain()

    if rho <= rho_n:
        report.row("f1a", "Lemma F.1(i)", "D(p) < 0", "rho <= rho_N, p in (0, p*]"
                   ).observe(-gain[1:], rho, p[1:])
    elif rho < rho_i:
        row = report.row("f1b", "Lemma F.1(ii)",
                         "D has one zero p_bar, with D > 0 below and D < 0 above: "
                         "D(p) / (p_bar - p) > 0",
                         "rho_N < rho < rho_I, p in [0, p*]")
        if len(zeros) != 1:
            row.fail(f"{len(zeros)} zeros of D at rho = {rho}")
            return zeros
        row.observe(gain / (zeros[0] - p), rho, p)
        report.row("f1c", "Supplementary Appendix SF, proof of Lemma F.3(ii)",
                   "p_bar < 1/8", "rho_N < rho < rho_I"
                   ).observe(BELIEF_EIGHTH - max(zeros), rho)
        report.row("f1d", "Proposition 12(i)", "p_bar < p*", "rho_N < rho < rho_I"
                   ).observe(ps - max(zeros), rho)

    if rho <= RHO_I_BRACKET[1]:
        where = "step (C2)"
        domain = f"rho <= {RHO_I_BRACKET[1]}"
        q = belief_grid(pa, ps)
        report.row("c2a", where, "D(p) < 0", domain + ", p in [p*_BA, p*]"
                   ).observe(-game.gain_from_revealing(q), rho, q)
        for zero in zeros:
            if zero < pa:
                report.row("c2b", where, "D'(p) < 0 at every zero p < p*_BA of D",
                           domain).observe(-game.gain_slope(zero), rho, zero)
                v1_private = private.values(zero)[0]
                v1_private_slope = -private.slopes(zero)[0]
                report.row("c2c", where,
                           "V1B_A(p) > V1_S(p) + (1 - p) V1_S'(p) at every zero "
                           "p < p*_BA of D", domain
                           ).observe(revealed.values(zero)[1] - v1_private
                                     - (1 - zero) * v1_private_slope, rho, zero)
        if rho >= RHO_N_BRACKET[0]:
            q = belief_grid(BELIEF_EIGHTH, ps)
            report.row("c2d", where, "D(p) < 0",
                       f"{RHO_N_BRACKET[0]} <= rho <= {RHO_I_BRACKET[1]}, p in [1/8, p*]"
                       ).observe(-game.gain_from_revealing(q), rho, q)
    return zeros


def check_mixing_inequalities(report, rho, game, rho_i):
    """Steps (C3) and (C4)."""
    if RHO_N_BRACKET[0] <= rho <= RHO_I_BRACKET[1]:
        p = belief_grid(0.0, BELIEF_EIGHTH)
        report.row("c3", "step (C3)", "V1B(p) - V_bar(p) > 0 (strategic substitutes)",
                   f"{RHO_N_BRACKET[0]} <= rho <= {RHO_I_BRACKET[1]}, p in [0, 1/8]"
                   ).observe(game.substitutes_gap(p), rho, p)
    if rho < rho_i:
        regular = belief_grid(0.0, game.revealed.p_star)[1:]
        p = np.concatenate([np.geomspace(SMALL_BELIEF_MIN, regular[0],
                                         SMALL_BELIEF_POINTS)[:-1],
                            regular,
                            belief_grid(game.revealed.p_star,
                                        BELIEF_REST_POINT_MAX)[1:]])
        report.row("c4", "step (C4)", "Phi(p) > 0 (no rest point of the mixing dynamics)",
                   "rho < rho_I, p in (0, 19/20]"
                   ).observe(game.rest_point_function(p), rho, p)


def check_mixed_equilibrium(report, rho, game, record):
    """Lemma F.3(ii) and (iii), Proposition 12, for rho_N < rho < rho_I."""
    mixed = MixedRevelation(game)
    domain = "rho_N < rho < rho_I, p in [0, p_bar]"
    row = report.row("m1", "Lemma F.3(ii); Proposition 12(ii)",
                     "the solution of (36) from p_bar reaches p = 0 with G_M > 0",
                     domain)
    if mixed.exit_belief > 0:
        row.fail(f"the solution leaves the admissible set at p = "
                 f"{mixed.exit_belief:.6f} for rho = {rho}")
        return
    p = belief_grid(0.0, mixed.final_belief)
    point = mixed.point(p)
    row.observe(point.hazard, rho, p)
    report.row("m2", "Lemma F.3(ii); Lemma 1",
               "G_M < E0_M - p E1A along the solution (the belief increases)", domain
               ).observe(point.slack, rho, p)
    report.row("m3", "Lemma F.3(ii)", "V1B - V_bar > 0 along the solution", domain
               ).observe(point.substitutes_gap, rho, p)
    report.row("m4", "Lemma F.3(iii); Proposition 12(ii)",
               "G_M decreases in the belief along the solution, hence over time: "
               "difference quotients of G_M < 0", domain
               ).observe(-np.diff(point.hazard) / np.diff(p), rho, p[1:])
    record["rho"].append(rho)
    record["deadline"].append(mixed.deadline)
    record["either"].append(mixed.probability_either_reveals)
    record["one"].append(mixed.probability_one_reveals)
    record["hazard_share"].append(point.hazard[0] / point.e0[0])


def check_incentives_at_zero(rho, game, record):
    """Quantities of the discussion after Proposition 11, at the belief 0."""
    e1, e0 = game.private.efforts(0.0)
    _, e1b, e0b = game.revealed.efforts(0.0)
    record["rho"].append(rho)
    record["withholding"].append(
        game.value_of_never_revealing_against_instant() - (1 - e1))
    record["gain"].append(game.gain_from_revealing(0.0))
    record["effort_ratio"].append(e0b / e0)
    record["effort_gap"].append(e1b - e1)


def check_no_mixing_above(report, rho, game, zeros, rho_i, rho_x):
    """Step (C6) and Lemma F.3(iv), for rho >= 0.1706."""
    private, revealed = game.private, game.revealed
    ps = private.p_star
    gain_at_critical_belief = game.gain_from_revealing(ps)
    where = "step (C6)"
    if rho <= RHO_X_BRACKET[0]:
        report.row("c6a", where, "D(p*) < 0",
                   f"{RHO_I_BRACKET[0]} <= rho <= {RHO_X_BRACKET[0]}"
                   ).observe(-gain_at_critical_belief, rho)
    if rho >= RHO_X_BRACKET[1]:
        p = belief_grid(0.0, ps)
        report.row("c6b", where, "D(p) > 0", f"rho >= {RHO_X_BRACKET[1]}, p in [0, p*]"
                   ).observe(game.gain_from_revealing(p), rho, p)
    if RHO_X_BRACKET[0] <= rho <= RHO_X_BRACKET[1]:
        report.row("c6c", where,
                   "D(p*) changes sign exactly once, at rho_x: "
                   "D(p*) / (rho - rho_x) > 0",
                   f"{RHO_X_BRACKET[0]} <= rho <= {RHO_X_BRACKET[1]}"
                   ).observe(gain_at_critical_belief / (rho - rho_x), rho)

    for belief in game.zeros_of_rest_point_function(BELIEF_REST_POINT_MAX):
        v0 = revealed.values(belief)[0] - game.rest_point_effort(belief)
        jacobian = game.mixing_jacobian(belief, v0)
        domain = f"rho >= {RHO_I_BRACKET[0]}, zeros of Phi in (0, 19/20)"
        report.row("c6d", where, "rest points with a positive hazard rate are "
                   "sources: trace of the Jacobian > 0", domain
                   ).observe(np.trace(jacobian), rho, belief)
        report.row("c6e", where, "rest points with a positive hazard rate are "
                   "sources: determinant of the Jacobian > 0", domain
                   ).observe(np.linalg.det(jacobian), rho, belief)

    if rho_i <= rho <= RHO_BARRIER_MAX:
        row = report.row(
            "c6f", "Lemma F.3(iv); step (C6)",
            "no mixing phase ends at a zero of D: the solution of (36) from the "
            "zero leaves the admissible set at a belief > 0",
            f"rho_I <= rho <= {RHO_BARRIER_MAX}, zeros of D in (0, p*)")
        for zero in zeros:
            row.observe(MixedRevelation(game, final_belief=zero).exit_belief, rho, zero)


def check_rest_point_without_revelation(report, rho_x):
    """Step (C6): where D(p*) = 0, the rest point with hazard rate 0 is a source."""
    game = OptionalRevelation(rho_x)
    ps = game.private.p_star
    jacobian = game.mixing_jacobian(ps, game.private.values(ps)[1])
    report.row("c6g", "step (C6)",
               "the rest point (p*, V0(p*)) with hazard rate 0 is a source: "
               "trace and determinant of the Jacobian > 0",
               "rho = rho_x, where D(p*) = 0"
               ).observe(min(np.trace(jacobian), np.linalg.det(jacobian)), rho_x, ps)


def check_sequences_in_rho(report, mixed_record, zero_record, rho_n, rho_i):
    """Statements about how quantities vary with rho inside (rho_N, rho_I)."""
    domain = "rho_N < rho < rho_I"
    where = "Section 7.2, after Proposition 11"
    rhos = zero_record["rho"]
    for rho, difference in zip(rhos, zero_record["withholding"]):
        report.row("s1", where, "withholding is worth more against a rival that "
                   "reveals at once than against a silent one", domain
                   ).observe(difference, rho)
    report.monotone("s2", where, "revealing becomes more attractive as rho rises: "
                    "D(0) increases in rho", domain, rhos, zero_record["gain"], True)
    report.monotone("s3", where, "an unsuccessful rival cuts its effort "
                    "proportionally more: E0B_A(0) / E0_S(0) decreases in rho",
                    domain, rhos, zero_record["effort_ratio"], False)
    report.monotone("s4", where, "the extra effort of a successful rival shrinks: "
                    "E1B_A(0) - E1_S(0) decreases in rho",
                    domain, rhos, zero_record["effort_gap"], False)

    where = "Section 7.4"
    rhos = np.array(mixed_record["rho"])
    near_n = rhos - rho_n <= LIMIT_NEIGHBOURHOOD
    near_i = rho_i - rhos <= LIMIT_NEIGHBOURHOOD
    toward_n = np.flatnonzero(near_n)[::-1]     # rho decreasing to rho_N
    toward_i = np.flatnonzero(near_i)           # rho increasing to rho_I

    def sequence(name, indices):
        return rhos[indices], np.array(mixed_record[name])[indices]

    report.monotone("t1", where, "the deadline T increases in rho", domain,
                    rhos, mixed_record["deadline"], True)
    report.limit("t2", where, "T tends to 0 as rho falls to rho_N",
                 "grid points with rho - rho_N <= 1e-3",
                 *sequence("deadline", toward_n), 0.0)
    report.limit("t3", where, "the hazard rate tends to the innovation rate as rho "
                 "rises to rho_I: G_M / E0_M at t = 0 tends to 1",
                 "grid points with rho_I - rho <= 1e-3",
                 *sequence("hazard_share", toward_i), 1.0)
    for key, name, label in (
            ("e", "either", "probability that either firm reveals before a patent "
                            "(formula of Section 7.4)"),
            ("o", "one", "probability that one given firm reveals before it patents")):
        report.monotone("p1" + key, where, f"{label}: increases in rho", domain,
                        rhos, mixed_record[name], True)
        report.limit("p2" + key, where, f"{label}: tends to 0 as rho falls to rho_N",
                     "grid points with rho - rho_N <= 1e-3", *sequence(name, toward_n), 0.0)
        report.limit("p3" + key, where, f"{label}: tends to 1 as rho rises to rho_I",
                     "grid points with rho_I - rho <= 1e-3", *sequence(name, toward_i), 1.0)


# ----------------------------------------------------------------------
# Section 7.4: welfare
# ----------------------------------------------------------------------

def check_welfare(report, rho_n):
    grid = figure_5_grid()
    domain = f"{len(grid)} values of rho in [0.01, 0.5]"
    where = "Section 7.4, Figure 5"
    records = [welfare(rho) for rho in grid]
    ratio = []
    for rho, w in zip(grid, records):
        report.row("w1", where, "expected time to patent: optional revelation < "
                   "complete information", domain
                   ).observe(w.time_complete - w.time_optional, rho)
        report.row("w2", where, "joint profits: optional revelation > complete "
                   "information", domain
                   ).observe(2 * (w.value_optional - w.value_complete), rho)
        if rho > rho_n:
            strict = "rho > rho_N (for rho <= rho_N the two settings coincide)"
            report.row("w3", where, "expected time to patent: optional revelation < "
                       "private information", strict
                       ).observe(w.time_private - w.time_optional, rho)
            report.row("w4", where, "joint profits: optional revelation > private "
                       "information", strict
                       ).observe(2 * (w.value_optional - w.value_private), rho)
        # For rho <= rho_N optional revelation and private information are
        # the same setting, so only two settings are compared.
        times = [w.time_complete, w.time_private]
        values = [w.value_complete, w.value_private]
        if rho > rho_n:
            times.append(w.time_optional)
            values.append(w.value_optional)
        best = int(np.argmax(values))
        others = [t for i, t in enumerate(times) if i != best]
        report.row("w5", where, "the setting with the highest joint profits has the "
                   "shortest expected time: its lead in expected time > 0", domain
                   ).observe(min(others) - times[best], rho)
        ratio.append(w.time_private / w.time_complete)

    def time_ratio_minus_one(rho):
        w = welfare(rho)
        return w.time_private / w.time_complete - 1.0

    crossing = brentq(time_ratio_minus_one, grid[0], grid[-1], xtol=ROOT_XTOL)
    row = report.row("w6", "Section 7.4",
                     "the race is faster under private than under complete "
                     "information exactly for rho below rho_c, about 0.19",
                     domain)
    for rho, r in zip(grid, ratio):
        row.observe((r - 1.0) / (rho - crossing), rho)
    row.note = (f"rho_c = {crossing:.6f}; the margin is that of "
                "(E[tau_private] / E[tau_complete] - 1) / (rho - rho_c) > 0")
    if abs(crossing - CROSSING_PRINTED) >= CROSSING_TOLERANCE:
        row.fail(f"crossing at {crossing:.6f} does not round to {CROSSING_PRINTED}")
    return crossing


def check_effort_levels(report, rho, private, complete):
    """Section 7.4: private information slows the race before the first
    breakthrough and speeds it up after it."""
    p = belief_grid(0.0, private.p_star)
    e1, e0 = private.efforts(p)
    where = "Section 7.4"
    domain = "all rho, p in [0, p*]"
    report.row("el1", where, "neither firm has a breakthrough: e00_C > E0_S(p)", domain
               ).observe(complete.e00 - e0, rho, p)
    report.row("el2", where, "one firm has a breakthrough, the leader: e10_C < E1_S(p)",
               domain).observe(e1 - complete.e10, rho, p)
    report.row("el3", where, "one firm has a breakthrough, the laggard: e01_C < E0_S(p)",
               domain).observe(e0 - complete.e01, rho, p)
    report.row("el4", where, "both firms have a breakthrough: e11_C > E1_S(p)", domain
               ).observe(complete.e11 - e1, rho, p)


def run():
    rho_n = threshold_no_revelation()
    rho_i = threshold_instant_revelation()
    rho_x = brentq(
        lambda rho: OptionalRevelation(rho).gain_from_revealing(
            private_information.critical_point(rho)[2]),
        *RHO_X_BRACKET, xtol=ROOT_XTOL)
    grid = research_difficulty_grid(rho_n, rho_i, rho_x)

    report = Report()
    report.row("th1", "step (C1); Proposition 8", "0.1113 < rho_N < 0.1114", ""
               ).observe(min(rho_n - RHO_N_BRACKET[0], RHO_N_BRACKET[1] - rho_n), rho_n)
    report.row("th2", "step (C1); Proposition 8", "0.1706 < rho_I < 0.1707", ""
               ).observe(min(rho_i - RHO_I_BRACKET[0], RHO_I_BRACKET[1] - rho_i), rho_i)
    report.row("th3", "Lemma F.1", "rho_N < rho_I", "").observe(rho_i - rho_n, None)

    mixed_record = {name: [] for name in
                    ("rho", "deadline", "either", "one", "hazard_share")}
    zero_record = {name: [] for name in
                   ("rho", "withholding", "gain", "effort_ratio", "effort_gap")}
    for rho in grid:
        game = OptionalRevelation(rho)
        private, revealed = game.private, game.revealed
        complete = check_complete_information(report, rho)
        check_private_information(report, rho, private)
        check_revealed_breakthrough(report, rho, private, revealed, complete)
        check_effort_comparison(report, rho, private, revealed)
        check_thresholds(report, rho, game, rho_n, rho_i)
        zeros = check_gain_from_revealing(report, rho, game, rho_n, rho_i)
        check_mixing_inequalities(report, rho, game, rho_i)
        if rho_n < rho < rho_i:
            check_mixed_equilibrium(report, rho, game, mixed_record)
            check_incentives_at_zero(rho, game, zero_record)
        if rho >= RHO_I_BRACKET[0]:
            check_no_mixing_above(report, rho, game, zeros, rho_i, rho_x)
        check_effort_levels(report, rho, private, complete)
    check_rest_point_without_revelation(report, rho_x)
    check_sequences_in_rho(report, mixed_record, zero_record, rho_n, rho_i)
    crossing = check_welfare(report, rho_n)

    inside = (grid > rho_n) & (grid < rho_i)
    header = "\n".join([
        "Numerical statements of \"Revealing Private Information in a Patent Race\"",
        "checked on a grid of the research difficulty rho (normalization a = v = 1)",
        "",
        f"rho_N = {rho_n:.9f}   (zero of D(0))",
        f"rho_I = {rho_i:.9f}   (zero of the left-hand side of condition (13))",
        f"rho_x = {rho_x:.9f}   (zero of D(p*), step (C6))",
        f"rho_c = {crossing:.6f}      (equal expected time under private and "
        "complete information)",
        "",
        f"Grid of rho, {len(grid)} points in [{RHO_MIN}, {RHO_MAX:g}] (\"all rho\" below):",
        f"  {RHO_MIN}, 0.002, 0.005; 0.01 to 0.5 in steps of {RHO_STEP}; "
        f"{RHO_POINTS_UPPER} log-spaced points from 0.5 to {RHO_MAX:g};",
        f"  {RHO_N_BRACKET[0]} to {RHO_I_BRACKET[1]} in steps of {RHO_STEP_MIXED}; "
        "rho_N, rho_I and rho_x plus and minus",
        "  1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6, 1e-6; 16 points from 1.44 to 1.455; "
        "and 0.1815, 0.1827, 1.4, 1.5.",
        f"  {int(inside.sum())} of these points lie strictly between rho_N and rho_I.",
        f"Beliefs: {BELIEF_POINTS} equally spaced points on each interval named in a row; "
        f"in row (C4) also",
        f"  {SMALL_BELIEF_POINTS - 1} geometrically spaced points from {SMALL_BELIEF_MIN:g} "
        "to the first of them.",
        "p* is the critical belief under private information, p*_BA the critical "
        "belief when firm A's",
        "breakthrough is public, p_bar the belief at which the mixing phase ends.",
        "Margin: the amount by which the inequality holds where it is tightest "
        "(see the top of check_claims.py).",
        "",
    ])
    assert set(report.rows) <= set(ROW_ORDER)
    failed = [row for row in report.rows.values() if not row.passed]
    footer = (f"\n{len(report.rows)} rows, {len(report.rows) - len(failed)} pass, "
              f"{len(failed)} fail")
    return header + "\n" + report.text() + footer, report.all_passed


def main():
    text, all_passed = run()
    print(text)
    if "--save" in sys.argv:
        output = Path(__file__).parent / "output"
        output.mkdir(exist_ok=True)
        (output / "claims_report.txt").write_text(text + "\n")
    sys.exit(0 if all_passed else 1)


if __name__ == "__main__":
    main()
