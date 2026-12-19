"""Complete information (Section 3, Appendix B, Supplementary Appendix SB).

Both firms observe every breakthrough.  In state (k, l) a firm has k
breakthroughs and its rival has l.  With a = v = 1 the first-order condition
(1) `eq:effort` reads e_kl = v_(k+1)l - v_kl, with v_2l = 1 and v_k2 = 0, and
the Bellman equation (26) `eq:bench:mpe` of the symmetric equilibrium reads

    0 = e_kl^2 / 2 + e_lk (v_k(l+1) - v_kl) - rho v_kl.

Substituting the values

    v11 = 1 - e11,   v10 = 1 - e10,   v01 = 1 - e11 - e01,   v00 = 1 - e10 - e00

turns the four Bellman equations into the four quadratic equations solved
below, one state after another (Supplementary Appendix SB).
"""

from collections import namedtuple

import numpy as np
from scipy.optimize import brentq

from .numerics import ROOT_XTOL, positive_root_of_quadratic

# The search for the laggard's effort e01 starts at this fraction of the
# interval (0, 1 - e11).  The root is far above it: e01 / (1 - e11) is 0.75
# at rho = 0 and increases with rho.
LOWER_BRACKET_MARGIN = 1.0e-9

CompleteInformation = namedtuple(
    "CompleteInformation", "e11 e10 e01 e00 v11 v10 v01 v00")


def equilibrium(rho):
    """Efforts and values in the four states, for research difficulty rho >= 0.

    State (1, 1): e11 is the positive root of (3/2) z^2 + (rho - 1) z - rho.

    States (1, 0) and (0, 1): the Bellman equation of the laggard gives the
    leader's effort as a function of the laggard's,
        e10 = e01^2 / (2 (1 - e11 - e01)) - rho,
    and the Bellman equation of the leader gives e10 as the positive root of
        z^2 / 2 + (rho + e01) z - e01 e11 - rho.
    The laggard's effort e01 is the point of (0, 1 - e11) where the two agree.

    State (0, 0): e00 is the positive root of
        (3/2) z^2 + (rho - e11 + e10 - e01) z - rho (1 - e10).
    At rho = 0 this root is the limit of the roots for rho > 0.
    """
    e11 = positive_root_of_quadratic(1.5, rho - 1.0, -rho) if rho > 0 else 2.0 / 3.0

    def leader_from_laggard_equation(e01):
        return e01 ** 2 / (2.0 * (1.0 - e11 - e01)) - rho

    def leader_from_leader_equation(e01):
        return positive_root_of_quadratic(0.5, rho + e01, -(e01 * e11 + rho))

    def gap(e01):
        return leader_from_laggard_equation(e01) - leader_from_leader_equation(e01)

    # The gap is negative just above e01 = 0 and tends to plus infinity as
    # e01 approaches 1 - e11.  The end points themselves are left out: at
    # rho = 0 the gap vanishes at e01 = 0, which is not the limit of the
    # equilibria for rho > 0, and at 1 - e11 it is not defined.
    lower = (1.0 - e11) * LOWER_BRACKET_MARGIN
    upper = np.nextafter(1.0 - e11, 0.0)
    e01 = brentq(gap, lower, upper, xtol=ROOT_XTOL)
    e10 = leader_from_leader_equation(e01)

    linear = rho - e11 + e10 - e01
    if rho > 0:
        e00 = positive_root_of_quadratic(1.5, linear, -rho * (1.0 - e10))
    else:
        e00 = -linear / 1.5
    return CompleteInformation(
        e11=float(e11), e10=float(e10), e01=float(e01), e00=float(e00),
        v11=float(1.0 - e11), v10=float(1.0 - e10),
        v01=float(1.0 - e11 - e01), v00=float(1.0 - e10 - e00))


def bellman_residuals(rho, solution):
    """Left-hand sides of the four Bellman equations (26); all zero in equilibrium."""
    s = solution
    return np.array([
        0.5 * s.e11 ** 2 + s.e11 * (0.0 - s.v11) - rho * s.v11,
        0.5 * s.e10 ** 2 + s.e01 * (s.v11 - s.v10) - rho * s.v10,
        0.5 * s.e01 ** 2 + s.e10 * (0.0 - s.v01) - rho * s.v01,
        0.5 * s.e00 ** 2 + s.e00 * (s.v01 - s.v00) - rho * s.v00,
    ])
