"""One firm is known to have a breakthrough (Section 6).

Firm A's first breakthrough is public.  Firm B's state is private, and p is
firm A's belief that firm B has a breakthrough.  This is also the game that
follows a revelation in Section 7: the firm that revealed is firm A
(Proposition 9 `prop:NRS`).

Notation: e1A is the effort of firm A, e1B the effort of firm B with a
breakthrough, e0B the effort of firm B without one.  With a = v = 1 the
values are v1A = 1 - e1A, v1B = 1 - e1B and v0B = 1 - e1B - e0B, equation
(12) `eq:ODE1p:efforts`.
"""

import numpy as np
from scipy.optimize import brentq

from .numerics import ROOT_XTOL, polish_root
from .private_information import psi, psi_fixed_point, psi_inverse
from .stable_manifold import StableManifold


def field(e1a, e1b, e0b, p, rho):
    """Right-hand sides of Problem S1, equations (S13)-(S16)
    `eq:ODE1pe-eq1` to `eq:ODE1pe-eq4`.

    Returns (de1A/dt, de1B/dt, de0B/dt, dp/dt).  These are equations (8)-(11)
    of the main text written for the efforts instead of the values.
    """
    de1a = 0.5 * e1a ** 2 - (rho + p * e1b) * (1.0 - e1a)
    de1b = 0.5 * e1b ** 2 - (rho + e1a) * (1.0 - e1b)
    de0b = 0.5 * e0b ** 2 - 0.5 * e1b ** 2 + (rho + e1a) * e0b
    dp = (1.0 - p) * (e0b - p * e1b)
    return de1a, de1b, de0b, dp


def jacobian(e1a, e1b, e0b, p, rho):
    """Derivative of `field` with respect to (e1A, e1B, e0B, p)."""
    return np.array([
        [e1a + rho + p * e1b, -p * (1.0 - e1a), 0.0, -e1b * (1.0 - e1a)],
        [-(1.0 - e1b), e1b + rho + e1a, 0.0, 0.0],
        [e0b, -e1b, e0b + rho + e1a, 0.0],
        [0.0, -(1.0 - p) * p, 1.0 - p, -(e0b - p * e1b) - (1.0 - p) * e1b],
    ])


def critical_point(rho):
    """The critical point (e1A*, e1B*, e0B*, p*) of Problem S1 (Lemma E.1 `lem:uniqueSS1p`).

    At a critical point with p < 1: e0B = p e1B, e0B = psi(e1A),
    e1A = psi(e1B), and e1B is the unique root of

        (psi(psi(z)) / z)^2 + psi(psi(z)) / (1 - z) = 1

    between psi_inverse(psi_inverse(0)), where the left-hand side is 0, and
    the fixed point of psi, where it exceeds 1.
    """
    def residual(z):
        e0b = psi(psi(z, rho), rho)
        return (e0b / z) ** 2 + e0b / (1.0 - z) - 1.0

    lower = psi_inverse(psi_inverse(0.0, rho), rho)
    e1b = brentq(residual, lower, psi_fixed_point(rho), xtol=ROOT_XTOL)
    e1a = psi(e1b, rho)
    e0b = psi(e1a, rho)
    return tuple(polish_root(lambda *y: field(*y, rho), lambda *y: jacobian(*y, rho),
                             (e1a, e1b, e0b, e0b / e1b)))


class RevealedBreakthrough:
    """The equilibrium when firm A is known to have a breakthrough (Proposition 4).

    The equilibrium efforts are functions E1A(p), E1B(p), E0B(p) of firm A's
    belief: the stable manifold of the critical point.  They do not depend on
    the initial belief (Appendix E).
    """

    def __init__(self, rho, **manifold_options):
        self.rho = rho
        self.e1a_star, self.e1b_star, self.e0b_star, self.p_star = critical_point(rho)
        critical = (self.e1a_star, self.e1b_star, self.e0b_star, self.p_star)
        self.manifold = StableManifold(
            lambda e1a, e1b, e0b, p: field(e1a, e1b, e0b, p, rho),
            critical, jacobian(*critical, rho), **manifold_options)

    def efforts(self, p):
        """(E1A(p), E1B(p), E0B(p))."""
        e1a, e1b, e0b = self.manifold(p)
        return e1a, e1b, e0b

    def values(self, p):
        """(V1A(p), V1B(p), V0B(p)) = (1 - E1A, 1 - E1B, 1 - E1B - E0B)."""
        e1a, e1b, e0b = self.manifold(p)
        return 1.0 - e1a, 1.0 - e1b, 1.0 - e1b - e0b

    def slopes(self, p):
        """(dE1A/dp, dE1B/dp, dE0B/dp), equation (S17) `eq:ODE1pe-sigma-eq`."""
        da, db, d0 = self.manifold.slopes(p)
        return da, db, d0

    def belief_speed(self, p):
        """dp/dt on the equilibrium path, equation (11) `eq:ODE1p-eq4`."""
        return self.manifold.belief_speed(p)

    def value_of_a_against_successful_b(self, p):
        """Firm A's continuation value given that firm B has a breakthrough.

        The bounded solution of equation (35) `eq:vAB`,

            -dv/dt = e1A - e1A^2 / 2 - (rho + e1A + e1B) v,

        used for the last statement of Proposition 6 `prop:e1Ae1B`.
        """
        e1a_star, e1b_star = self.e1a_star, self.e1b_star
        at_critical_point = ((e1a_star - 0.5 * e1a_star ** 2)
                             / (self.rho + e1a_star + e1b_star))

        def rate_of_change(_, efforts, v):
            e1a, e1b, _ = efforts
            return -(e1a - 0.5 * e1a ** 2) + (self.rho + e1a + e1b) * v

        p = np.asarray(p, dtype=float)
        value = np.empty(p.shape)
        below = p < self.p_star
        if np.any(below):
            lower = self.manifold.attached_solution(rate_of_change, at_critical_point, 0.0)
            value[below] = lower(p[below])[0]
        if np.any(~below):
            upper = self.manifold.attached_solution(
                rate_of_change, at_critical_point, self.manifold.belief_max)
            value[~below] = upper(p[~below])[0]
        return value
