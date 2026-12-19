"""Welfare: expected time to patent and joint expected profits (Section 7.4).

The paper compares three information settings in Figure 5: complete
information, private information without the option to reveal, and optional
revelation.  It defines the two criteria in words; the definitions used here
are the following.

Joint expected profits.  Both firms start without a breakthrough and are
symmetric, so the joint expected profits are twice the value of one firm at
time 0: 2 v00 under complete information, 2 V0(0) under private information,
and under optional revelation 2 V0(0), 2 V0M(0) or 2 v0_I in the
no-revelation, mixed-revelation and instant-revelation equilibrium.

Expected time to patent.  The time until the first firm completes its second
breakthrough.  Along an equilibrium path the public belief moves
deterministically, so the expected remaining time is a function W of the
belief.  Over a short time dt the race ends with probability (patent hazard)
dt, hence

    dW/dt = -1 + (hazard of leaving the current phase) W
               - (hazard of moving to another phase) (expected time there),

the Bellman equation (22) `eq:hjb` with a flow payoff of one and no
discounting.  The hazard rates are those seen by an outside observer who
shares the public belief: a firm that is in state 1 with probability p and
then exerts effort e1 patents at the rate p e1.  Equivalently, the expected
time is the integral over time of the probability that no patent has been
made; the tests compute it that way as a check.
"""

from collections import namedtuple

import numpy as np

from .complete_information import equilibrium as complete_equilibrium
from .numerics import integrate
from .optional_revelation import (MixedRevelation, OptionalRevelation,
                                  equilibrium_type)

Welfare = namedtuple(
    "Welfare",
    "time_complete time_private time_optional time_instant "
    "value_complete value_private value_optional value_instant")


def figure_5_grid():
    """The 116 values of rho in [0.01, 0.5] of the paper's Figure 5: dense
    around the two thresholds (taken as 0.1113 and 0.1707), coarser elsewhere."""
    low, high = 0.1113, 0.1707
    return np.unique(np.concatenate([
        np.linspace(0.01, low - 0.01, 20),
        np.linspace(low - 0.01, low + 0.005, 15),
        np.linspace(low + 0.005, high - 0.005, 40),
        np.linspace(high - 0.005, high + 0.01, 15),
        np.linspace(high + 0.01, 0.5, 30),
    ]))


def expected_time_complete(rho):
    """Expected time to patent under complete information.

    The race passes through the states (0,0), then (1,0), then possibly
    (1,1).  It leaves (0,0) at the rate 2 e00; in (1,0) the leader patents at
    the rate e10 and the laggard catches up at the rate e01; in (1,1) a
    patent arrives at the rate 2 e11.  Hence

        1/(2 e00) + 1/(e10 + e01) + e01/(e10 + e01) * 1/(2 e11).
    """
    c = complete_equilibrium(rho)
    return (1.0 / (2.0 * c.e00) + 1.0 / (c.e10 + c.e01)
            + c.e01 / (c.e10 + c.e01) / (2.0 * c.e11))


def expected_time_private(private):
    """Function p -> expected time to patent in the private-information race
    when both firms are believed to have a breakthrough with probability p.

    Each firm patents at the rate p E1(p), so dW/dt = -1 + 2 p E1(p) W, and
    at the critical point W = 1 / (2 p* e1*).  Valid for p in [0, p*].
    """
    def rate_of_change(p, efforts, w):
        return -1.0 + 2.0 * p * efforts[0] * w

    at_critical_point = 1.0 / (2.0 * private.p_star * private.e1_star)
    solution = private.manifold.attached_solution(
        rate_of_change, at_critical_point, 0.0)
    return lambda p: solution(p)[0]


def expected_time_after_revelation(revealed):
    """Function p -> (W0, W1): the expected time to patent in the race with a
    revealed breakthrough at belief p, when the other firm (firm B) truly has
    no breakthrough (W0) or has one (W1).

    Firm A patents at the rate E1A.  Firm B patents at the rate E1B if it has
    a breakthrough, and otherwise obtains one at the rate E0B:

        dW1/dt = -1 + (E1A + E1B) W1,
        dW0/dt = -1 + (E1A + E0B) W0 - E0B W1.

    Valid for p in [0, p*_BA].
    """
    def rate_of_change(_, efforts, w):
        e1a, e1b, e0b = efforts
        w0, w1 = w
        return np.array([-1.0 + (e1a + e0b) * w0 - e0b * w1,
                         -1.0 + (e1a + e1b) * w1])

    w1_star = 1.0 / (revealed.e1a_star + revealed.e1b_star)
    w0_star = ((1.0 + revealed.e0b_star * w1_star)
               / (revealed.e1a_star + revealed.e0b_star))
    return revealed.manifold.attached_solution(
        rate_of_change, [w0_star, w1_star], 0.0)


def expected_time_instant(game):
    """Expected time to patent when the first breakthrough is revealed at once.

    Both firms exert the effort e0_I until the first breakthrough, which
    takes 1 / (2 e0_I) on average.  Then the race with a revealed
    breakthrough starts at the belief 0, with the other firm in state 0.
    """
    w0_at_zero = expected_time_after_revelation(game.revealed)(0.0)[0]
    return 1.0 / (2.0 * game.instant_effort()) + w0_at_zero


def expected_time_mixed(game, mixed):
    """Expected time to patent in the mixed-revelation equilibrium.

    Before the deadline each firm patents at the rate p E1A(p) and reveals at
    the rate G_M(p).  When a firm reveals, the other firm has a breakthrough
    with probability p, and the race with a revealed breakthrough starts at
    the belief p.  At the deadline (belief `mixed.final_belief`) the
    private-information race takes over.  Hence, before the deadline,

        dW/dt = -1 + 2 (p E1A + G_M) W - 2 G_M ((1 - p) W0(p) + p W1(p)),

    with (W0, W1) from `expected_time_after_revelation`.  The equation is
    integrated in the belief, backward from the final belief to p = 0.
    """
    after_revelation = expected_time_after_revelation(game.revealed)
    at_deadline = expected_time_private(game.private)(mixed.final_belief)

    def slope(p, w):
        point = mixed.point(p)
        w0, w1 = after_revelation(p)
        e1a = game.revealed.efforts(p)[0]
        rate_of_change = (-1.0 + 2.0 * (p * e1a + point.hazard) * w[0]
                          - 2.0 * point.hazard * ((1.0 - p) * w0 + p * w1))
        return rate_of_change / point.belief_speed

    return integrate(slope, mixed.final_belief, 0.0, at_deadline).y[0, -1]


def welfare(rho):
    """Both criteria in every setting, for one research difficulty.

    `time_instant` and `value_instant` describe play in which the first
    breakthrough is always revealed at once; this is an equilibrium only for
    rho >= rho_I, and it is reported for every rho as in the paper's data
    file.  The `optional` entries follow the equilibrium type at rho.
    """
    game = OptionalRevelation(rho)
    complete = complete_equilibrium(rho)
    time_private = float(expected_time_private(game.private)(0.0))
    value_private = float(game.private.values(0.0)[1])
    time_instant = float(expected_time_instant(game))
    value_instant = float(game.instant_value())

    kind = equilibrium_type(rho)
    if kind == "no revelation":
        time_optional, value_optional = time_private, value_private
    elif kind == "instant revelation":
        time_optional, value_optional = time_instant, value_instant
    else:
        mixed = MixedRevelation(game)
        time_optional = float(expected_time_mixed(game, mixed))
        value_optional = float(mixed.v0(0.0))

    return Welfare(
        time_complete=expected_time_complete(rho), time_private=time_private,
        time_optional=time_optional, time_instant=time_instant,
        value_complete=complete.v00, value_private=value_private,
        value_optional=value_optional, value_instant=value_instant)
