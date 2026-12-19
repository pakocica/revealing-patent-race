"""Optional revelation of the first breakthrough (Section 7, Appendix F).

A firm may reveal its first breakthrough at any time.  After a revelation the
rival never reveals (Proposition 9 `prop:NRS`) and the race continues as in
`revealed_breakthrough`, with the firm that revealed as firm A.  The paper
finds three types of equilibrium (Proposition 8 `nprop:alleq`):

    no revelation       for rho <= rho_N   (Proposition 10 `prop:NR`)
    mixed revelation    for rho_N < rho < rho_I   (Proposition 12 `prop:charmix`)
    instant revelation  for rho >= rho_I   (Proposition 11 `prop:IR`)

`OptionalRevelation` holds what the three cases share for one value of rho;
`MixedRevelation` solves the mixed-revelation phase.
"""

from collections import namedtuple
from functools import lru_cache

import numpy as np
from scipy.optimize import brentq

from .numerics import ROOT_XTOL, integrate, positive_root_of_quadratic
from .private_information import PrivateInformation
from .revealed_breakthrough import RevealedBreakthrough

# Interval of rho in which the two thresholds are searched.  Each of the two
# conditions changes sign exactly once for rho > 0 (step (C1) of Supplementary
# Appendix SF), and both sign changes lie well inside this interval.
THRESHOLD_SEARCH_INTERVAL = (0.01, 1.0)

# Number of beliefs at which a function is sampled when all its zeros on an
# interval are wanted.  Each sign change between neighbours is then refined
# by Brent's method.  In every case computed, the functions concerned (D and
# Phi below) have at most one zero on the interval.
ZERO_SCAN_POINTS = 2001

# Step of the central differences for the Jacobian of the mixing dynamics.
# The field is accurate to about 1e-11, so the derivatives are accurate to
# about 1e-11 / 1e-5 + (1e-5)**2, that is 1e-6; the trace and the determinant
# that are compared with zero are of order 1.
JACOBIAN_STEP = 1.0e-5

MixingPoint = namedtuple(
    "MixingPoint", "e0 hazard slack belief_speed v0_speed substitutes_gap")


class OptionalRevelation:
    """Quantities of Section 7 for one research difficulty rho."""

    def __init__(self, rho, private=None, revealed=None):
        self.rho = rho
        self.private = private or PrivateInformation(rho)
        self.revealed = revealed or RevealedBreakthrough(rho)

    # ------------------------------------------------------------------
    # No revelation (Section 7.2, Proposition 10)
    # ------------------------------------------------------------------

    def gain_from_revealing(self, p):
        """D(p) = V1A(p) - V1(p) of Appendix F: what a firm with a breakthrough
        gains by revealing at belief p when its rival never reveals.

        A no-revelation equilibrium exists if and only if D <= 0 on [0, p*)
        (Proposition 10 `prop:NR`).  In efforts, D = E1(p) - E1A(p).
        """
        return self.private.efforts(p)[0] - self.revealed.efforts(p)[0]

    def gain_slope(self, p):
        """D'(p), from the slopes of the two stable manifolds."""
        return self.private.slopes(p)[0] - self.revealed.slopes(p)[0]

    def zeros_of_gain(self, belief_max=None):
        """All zeros of D in (0, belief_max); belief_max defaults to p* of
        the private-information race."""
        upper = self.private.p_star if belief_max is None else belief_max
        return _zeros(self.gain_from_revealing, 0.0, upper)

    # ------------------------------------------------------------------
    # Instant revelation (Section 7.2, Proposition 11)
    # ------------------------------------------------------------------

    def instant_effort(self):
        """e0_I: the effort of both firms before the first breakthrough when
        breakthroughs are revealed at once.

        The positive root of equation (14) `eq:e0bullet`, which with a = 1 is
        (3/2) e^2 + (V0B(0) + rho - V1A(0)) e - rho V1A(0) = 0.
        """
        v1a, _, v0b = self.revealed.values(0.0)
        return float(positive_root_of_quadratic(
            1.5, v0b + self.rho - v1a, -self.rho * v1a))

    def instant_value(self):
        """v0_I = V1A(0) - e0_I: the value of a firm before the first
        breakthrough in the instant-revelation equilibrium (proof of
        Proposition 11)."""
        return self.revealed.values(0.0)[0] - self.instant_effort()

    def instant_condition(self):
        """The left-hand side of condition (13) `eq:revinstant`.

        The instant-revelation equilibrium exists if and only if it is not
        positive.  With a = v = 1:
        (1 - V1A(0))^2 / 2 + e0_I V1B(0) - (rho + e0_I) V1A(0).
        """
        v1a, v1b, _ = self.revealed.values(0.0)
        e0 = self.instant_effort()
        return 0.5 * (1.0 - v1a) ** 2 + e0 * v1b - (self.rho + e0) * v1a

    def value_of_never_revealing_against_instant(self):
        """The value of a firm with a breakthrough that never reveals while
        its rival reveals at once (proof of Proposition 11): the root x in
        (0, 1) of

            q(x) = (1 - x)^2 / 2 + e0_I V1B(0) - (rho + e0_I) x.
        """
        _, v1b, _ = self.revealed.values(0.0)
        e0 = self.instant_effort()
        # q(x) = x^2/2 - (1 + rho + e0) x + 1/2 + e0 V1B(0); smaller root.
        b = -(1.0 + self.rho + e0)
        c = 0.5 + e0 * v1b
        return 2.0 * c / (-b + np.sqrt(b * b - 2.0 * c))

    # ------------------------------------------------------------------
    # Mixed revelation (Section 7.3, Proposition 12)
    # ------------------------------------------------------------------

    def v_bar(self, p):
        """V_bar(p) = V1A(p) + (1 - p) V1A'(p) of Proposition 12."""
        e1a = self.revealed.efforts(p)[0]
        return 1.0 - e1a - (1.0 - p) * self.revealed.slopes(p)[0]

    def substitutes_gap(self, p):
        """V1B(p) - V_bar(p).  Positive means that the gain from postponing
        revelation increases in the rival's hazard rate of revealing (step
        (C3) of Supplementary Appendix SF)."""
        return self.revealed.values(p)[1] - self.v_bar(p)

    def mixing_point(self, p, v0):
        """The mixing dynamics at belief p when a firm without a breakthrough
        has value v0 and a firm with one is indifferent, v1 = V1A(p),
        equation (20) `eq:mix:indifference`.

        Returns
          e0            = V1A(p) - v0, equation (19);
          hazard        the hazard rate of revealing G_M of equation (21)
                        `eq:revODEthetamix`;
          slack         e0 - p E1A(p) - hazard, which Lemma 1
                        `lem:instantORnever` requires to be non-negative;
          belief_speed  dp/dt, equation (18) `eq:revODEp`;
          v0_speed      dv0/dt, equation (17) `eq:revODE0`;
          substitutes_gap  V1B(p) - V_bar(p).
        """
        rho = self.rho
        e1a, e1b, e0b = self.revealed.efforts(p)
        v1a, v1b, v0b = 1.0 - e1a, 1.0 - e1b, 1.0 - e1b - e0b
        v_bar = v1a - (1.0 - p) * self.revealed.slopes(p)[0]
        e0 = v1a - v0
        hazard = ((0.5 * e1a ** 2 - (rho + e0) * v1a + (e0 - p * e1a) * v_bar)
                  / (v_bar - v1b))
        slack = e0 - p * e1a - hazard
        v0_speed = -(0.5 * e0 ** 2 + hazard * v0b
                     - (rho + hazard + p * e1a) * v0)
        return MixingPoint(e0, hazard, slack, (1.0 - p) * slack, v0_speed,
                           v1b - v_bar)

    def mixing_jacobian(self, p, v0):
        """Derivative of (dp/dt, dv0/dt) with respect to (p, v0), by central
        differences.  Used for the rest points of step (C6)."""
        def speeds(q, w):
            point = self.mixing_point(q, w)
            return np.array([point.belief_speed, point.v0_speed])

        h = min(JACOBIAN_STEP, p)  # a smaller step next to p = 0, to stay inside p >= 0
        d_p = (speeds(p + h, v0) - speeds(p - h, v0)) / (2.0 * h)
        d_v0 = (speeds(p, v0 + h) - speeds(p, v0 - h)) / (2.0 * h)
        return np.column_stack([d_p, d_v0])

    def rest_point_effort(self, p):
        """e0_hat(p) = p + sigma(p) / (E1B - E1A), with sigma the right-hand
        side of (S13): the only effort e0 with which the mixing dynamics can
        be at rest at belief p with a positive hazard rate (proof of Lemma
        F.3(i) in Supplementary Appendix SF)."""
        e1a, e1b, _ = self.revealed.efforts(p)
        sigma = 0.5 * e1a ** 2 - (self.rho + p * e1b) * (1.0 - e1a)
        return p + sigma / (e1b - e1a)

    def rest_point_function(self, p):
        """Phi(p) of the proof of Lemma F.3(i): a rest point of the mixing
        dynamics with a positive hazard rate needs Phi(p) = 0.

        Phi = e0_hat^2 / 2 + g_hat V0B - (rho + g_hat + p E1A) (V1A - e0_hat),
        with g_hat = e0_hat - p E1A.
        """
        e1a, e1b, e0b = self.revealed.efforts(p)
        e0_hat = self.rest_point_effort(p)
        g_hat = e0_hat - p * e1a
        return (0.5 * e0_hat ** 2 + g_hat * (1.0 - e1b - e0b)
                - (self.rho + g_hat + p * e1a) * (1.0 - e1a - e0_hat))

    def zeros_of_rest_point_function(self, belief_max):
        """All zeros of Phi in (0, belief_max)."""
        return _zeros(self.rest_point_function, 0.0, belief_max)


def _zeros(function, lower, upper):
    """Zeros of a function in (lower, upper): every sign change between
    neighbouring points of a fine grid, refined by Brent's method."""
    grid = np.linspace(lower, upper, ZERO_SCAN_POINTS)
    values = function(grid)
    return [brentq(function, grid[i], grid[i + 1], xtol=ROOT_XTOL)
            for i in np.flatnonzero(values[:-1] * values[1:] < 0)]


class MixedRevelation:
    """The phase of an equilibrium in which firms randomize over revelation.

    Appendix F.4 gives the construction.  The phase ends at the belief
    `final_belief` at which a firm with a breakthrough is indifferent between
    revealing and never revealing, D(final_belief) = 0.  There the value of a
    firm without a breakthrough equals its value V0 in the private-information
    race, and before that it solves equation (36) `eq:V0M:ode`,

        dV0M/dp = (dv0/dt) / (dp/dt),

    which is integrated backward from `final_belief` toward p = 0.

    Lemma F.2 `lem:postponeRcor` requires three inequalities along the
    solution: hazard > 0, slack > 0 and V1B - V_bar > 0.  The integration
    stops at the first belief at which one of them fails; `exit_belief` is
    that belief, or 0 if all three hold down to p = 0.  In the mixed-revelation
    equilibrium (rho_N < rho < rho_I) they hold down to 0, and the attributes
    `deadline`, `probability_either_reveals` and `probability_one_reveals`
    are available.

    Parameters
    ----------
    game : OptionalRevelation
    final_belief : the belief at which the phase ends.  By default the zero
        of D in (0, p*_BA), where p*_BA is the critical belief of the game
        with a revealed breakthrough (Lemma F.1 `nlem:singleCrossing` and
        step (C2)).
    """

    def __init__(self, game, final_belief=None):
        self.game = game
        if final_belief is None:
            if game.gain_from_revealing(0.0) <= 0:
                raise ValueError("D(0) <= 0: there is no mixing phase for "
                                 f"rho = {game.rho} (rho <= rho_N)")
            final_belief = brentq(game.gain_from_revealing, 0.0,
                                  game.revealed.p_star, xtol=ROOT_XTOL)
        self.final_belief = final_belief
        self._solve_backward()
        if self.exit_belief == 0.0:
            self._solve_forward()

    def _solve_backward(self):
        game = self.game

        def slope(p, v0):
            point = game.mixing_point(p, v0[0])
            return point.v0_speed / point.belief_speed

        def hazard_vanishes(p, v0):
            return game.mixing_point(p, v0[0]).hazard

        def slack_vanishes(p, v0):
            return game.mixing_point(p, v0[0]).slack

        def gap_vanishes(p, v0):
            return game.mixing_point(p, v0[0]).substitutes_gap

        events = (hazard_vanishes, slack_vanishes, gap_vanishes)
        for event in events:
            event.terminal = True

        v0_end = game.private.values(self.final_belief)[1]
        start = game.mixing_point(self.final_belief, v0_end)
        if min(start.hazard, start.slack, start.substitutes_gap) <= 0.0:
            self.exit_belief = self.final_belief
            self._v0 = None
            return
        solution = integrate(slope, self.final_belief, 0.0, v0_end, events=events)
        self.exit_belief = float(solution.t[-1]) if solution.status == 1 else 0.0
        self._v0 = solution.sol

    def v0(self, p):
        """V0M(p): the value of a firm without a breakthrough."""
        return self._v0(p)[0]

    def point(self, p):
        """The mixing dynamics along the solution: see `mixing_point`."""
        return self.game.mixing_point(p, self.v0(p))

    def hazard(self, p):
        """G_M(p): the hazard rate of revealing, equation (21)."""
        return self.point(p).hazard

    def _solve_forward(self):
        """Time, and the probabilities of revelation, as functions of the belief.

        With H(p) = dp/dt, the time at which the belief reaches p is the
        integral of 1/H from 0 to p, and the deadline is T = t(final_belief)
        (proof of Lemma F.2).  The probability that either firm reveals
        before a patent is the integral of Section 7.4,

            int_0^T 2 g exp(-int_0^t 2 (p e1 + g) ds) dt,

        with g = G_M(p_t) and e1 = E1A(p_t).  The same expression without the
        two factors 2 is the probability that one given firm reveals before
        it patents, when the other firm is ignored.
        """
        game = self.game

        def rates(p, y):
            point = self.point(p)
            exit_hazard = p * game.revealed.efforts(p)[0] + point.hazard
            cumulative = y[1]
            return np.array([
                1.0,
                exit_hazard,
                2.0 * point.hazard * np.exp(-2.0 * cumulative),
                point.hazard * np.exp(-cumulative),
            ]) / point.belief_speed

        solution = integrate(rates, 0.0, self.final_belief, np.zeros(4))
        self._forward = solution.sol
        (self.deadline, _, self.probability_either_reveals,
         self.probability_one_reveals) = solution.y[:, -1]

    def time(self, p):
        """The time at which the belief reaches p <= final_belief."""
        return self._forward(p)[0]


@lru_cache(maxsize=None)
def threshold_no_revelation():
    """rho_N: the zero of rho -> D(0; rho) (Lemma F.1 `nlem:singleCrossing`)."""
    return brentq(lambda rho: OptionalRevelation(rho).gain_from_revealing(0.0),
                  *THRESHOLD_SEARCH_INTERVAL, xtol=ROOT_XTOL)


@lru_cache(maxsize=None)
def threshold_instant_revelation():
    """rho_I: the zero of the left-hand side of condition (13) `eq:revinstant`."""
    return brentq(lambda rho: OptionalRevelation(rho).instant_condition(),
                  *THRESHOLD_SEARCH_INTERVAL, xtol=ROOT_XTOL)


def equilibrium_type(rho):
    """'no revelation', 'mixed revelation' or 'instant revelation'
    (Proposition 8 `nprop:alleq`)."""
    if rho <= threshold_no_revelation():
        return "no revelation"
    if rho < threshold_instant_revelation():
        return "mixed revelation"
    return "instant revelation"
