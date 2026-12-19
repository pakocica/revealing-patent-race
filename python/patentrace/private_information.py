"""Private information, neither firm has revealed (Sections 4 and 5).

Each firm knows only its own number of breakthroughs.  The belief p is the
probability that a firm that has not patented has one breakthrough, equation
(2) `eq:belief`.  With the normalization a = v = 1 (footnote 7, Lemma A.3
`lem:norm`) the only parameter is the research difficulty rho, which takes
the place of the discount rate r.

Notation: e1 is the effort of a firm with a breakthrough, e0 the effort of a
firm without one.  The values are v1 = 1 - e1 and v0 = 1 - e1 - e0, equation
(7) `eq:ODEsym-eq4`.
"""

import numpy as np
from scipy.optimize import brentq

from .numerics import ROOT_XTOL, integrate, polish_root, positive_root_of_quadratic
from .stable_manifold import StableManifold


def psi(z, rho):
    """The function psi of equation (S2) `eq:psi`: psi(z) = z^2 / (2 (1 - z)) - rho."""
    return z * z / (2.0 * (1.0 - z)) - rho


def psi_inverse(y, rho):
    """The inverse of psi on (0, 1): the root z in (0, 1) of z^2 / (2 (1 - z)) = y + rho."""
    s = y + rho
    return 2.0 * s / (s + np.sqrt(s * s + 2.0 * s))


def psi_fixed_point(rho):
    """The fixed point of psi in (0, 1): the positive root of 3 z^2 + 2 (rho - 1) z - 2 rho.

    It equals the complete-information effort when both firms have a
    breakthrough.
    """
    return ((1.0 - rho) + np.sqrt((1.0 - rho) ** 2 + 6.0 * rho)) / 3.0


def field(e1, e0, p, rho):
    """Right-hand sides of Problem 1, equations (32)-(34)
    `eq:ODEsyme-eq1`, `eq:ODEsyme-eq2`, `eq:ODEsyme-eq3`.

    Returns (de1/dt, de0/dt, dp/dt).  These are equations (4)-(6) of the main
    text written for the efforts instead of the values.
    """
    hazard = rho + p * e1  # discounting plus the rival's patent
    de1 = 0.5 * e1 ** 2 - hazard * (1.0 - e1)
    de0 = 0.5 * e0 ** 2 - 0.5 * e1 ** 2 + hazard * e0
    dp = (1.0 - p) * (e0 - p * e1)
    return de1, de0, dp


def jacobian(e1, e0, p, rho):
    """Derivative of `field` with respect to (e1, e0, p)."""
    return np.array([
        [e1 + rho - p + 2.0 * p * e1, 0.0, -e1 * (1.0 - e1)],
        [-e1 + p * e0, e0 + rho + p * e1, e1 * e0],
        [-(1.0 - p) * p, 1.0 - p, -(e0 - p * e1) - (1.0 - p) * e1],
    ])


def critical_point(rho):
    """The critical point (e1*, e0*, p*) of Problem 1 (Lemma D.1 `lem:uniqueSSpp`).

    At a critical point with p < 1, equations (S3)-(S4) `eq:ppSS1`,
    `eq:ppSS2` give e0 = p e1 and e0 = psi(e1), and e1 is the unique root of

        (psi(z) / z)^2 + psi(z) / (1 - z) = 1

    between psi_inverse(0), where the left-hand side is 0, and the fixed
    point of psi, where it exceeds 1.
    """
    def residual(z):
        return (psi(z, rho) / z) ** 2 + psi(z, rho) / (1.0 - z) - 1.0

    e1 = brentq(residual, psi_inverse(0.0, rho), psi_fixed_point(rho), xtol=ROOT_XTOL)
    e0 = psi(e1, rho)
    return tuple(polish_root(lambda *y: field(*y, rho), lambda *y: jacobian(*y, rho),
                             (e1, e0, e0 / e1)))


class PrivateInformation:
    """The equilibrium of the race under private information (Proposition 2).

    The equilibrium efforts are functions E1(p), E0(p) of the belief: the
    stable manifold of the critical point.  On the equilibrium path the
    belief starts at 0 and rises toward p* (Proposition 3 `prop:eincdec`).
    Beliefs above p* are off the equilibrium path of this game, but they are
    needed when a firm compares revealing with not revealing.
    """

    def __init__(self, rho, **manifold_options):
        self.rho = rho
        self.e1_star, self.e0_star, self.p_star = critical_point(rho)
        critical = (self.e1_star, self.e0_star, self.p_star)
        self.manifold = StableManifold(
            lambda e1, e0, p: field(e1, e0, p, rho),
            critical, jacobian(*critical, rho), **manifold_options)

    def efforts(self, p):
        """(E1(p), E0(p))."""
        e1, e0 = self.manifold(p)
        return e1, e0

    def values(self, p):
        """(V1(p), V0(p)) = (1 - E1, 1 - E1 - E0)."""
        e1, e0 = self.manifold(p)
        return 1.0 - e1, 1.0 - e1 - e0

    def slopes(self, p):
        """(dE1/dp, dE0/dp)."""
        d1, d0 = self.manifold.slopes(p)
        return d1, d0

    def belief_speed(self, p):
        """dp/dt on the equilibrium path, equation (6) `eq:ODEsym-eq3`."""
        return self.manifold.belief_speed(p)

    def belief_path(self, times, initial_belief=0.0):
        """Belief p_t at the given increasing times, from p_0 = initial_belief."""
        times = np.asarray(times, dtype=float)
        solution = integrate(lambda t, p: self.belief_speed(p[0]),
                             0.0, times[-1], initial_belief, max_step=np.inf)
        return solution.sol(times)[0]

    def time_to_reach(self, p, initial_belief=0.0):
        """Time at which the belief reaches p < p*, from p_0 = initial_belief."""
        solution = integrate(lambda q, t: 1.0 / self.belief_speed(q),
                             initial_belief, p, 0.0)
        return solution.y[0, -1]

    def isocline(self, p, slope):
        """Y(p; m) of Lemma SD.5 `lem:alpha`, drawn in Figure S2 for m = e0*.

        It is the positive root x of alpha(x, p; m) = 0, where
        alpha = (1/2 + p) x^2 + (rho - p + p (1 - p) m) x - (rho + (1 - p) E0(p) m):
        the effort at which a solution of dX/dp = F1/F_p through (p, x) has
        slope m.
        """
        _, e0 = self.efforts(p)
        return positive_root_of_quadratic(
            0.5 + p,
            self.rho - p + p * (1.0 - p) * slope,
            -(self.rho + (1.0 - p) * e0 * slope))
