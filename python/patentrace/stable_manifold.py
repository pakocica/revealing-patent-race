"""The stable manifold of a critical point, as a function of the belief.

In each private-information setting of the paper the equilibrium efforts
solve an autonomous system of differential equations in time,

    d(efforts)/dt = F(efforts, p),      dp/dt = F_p(efforts, p),

and the equilibrium is the solution that converges to the unique critical
point (Propositions 2 and 4).  At the critical point the Jacobian has exactly
one eigenvalue with negative real part (Lemma D.2 `lem:uniquenu` and Lemma
SE.1 `lem:uniquenu1p`), so the solutions that converge to it form a curve
through the critical point: its stable manifold.  The belief is monotone
along this curve, so the curve is the graph of functions E(p), which solve

    dE/dp = F(E, p) / F_p(E, p).

This is the form of equation (S17) `eq:ODE1pe-sigma-eq`.  The class below
follows the curve from the critical point in both directions: down to p = 0
(the branch along which the belief rises over time) and up to p close to 1
(the branch along which the belief falls over time).
"""

import numpy as np

from .numerics import BELIEF_MAX, START_OFFSET, integrate


def stable_direction(jacobian):
    """Stable eigenvalue and eigenvector of a Jacobian with one stable direction.

    The eigenvector is scaled so that its last component (the belief) is 1:
    the other components are then the slopes dE/dp of the stable manifold at
    the critical point.
    """
    eigenvalues, eigenvectors = np.linalg.eig(jacobian)
    stable = np.flatnonzero(eigenvalues.real < 0)
    if len(stable) != 1:
        raise RuntimeError(
            f"expected one stable eigenvalue, found {len(stable)}: {eigenvalues}"
        )
    vector = eigenvectors[:, stable[0]].real
    return eigenvalues[stable[0]].real, vector / vector[-1]


class StableManifold:
    """Efforts on the stable manifold as functions of the belief p.

    Parameters
    ----------
    field : function (effort_1, ..., effort_n, p) -> (F_1, ..., F_n, F_p)
        Right-hand sides of the system in time.  Must accept arrays.
    critical_point : sequence (effort_1*, ..., effort_n*, p*)
    jacobian : array (n+1, n+1), the derivative of the field at the critical point
    belief_max : the upper branch is followed up to this belief
    start_offset : distance from p* at which the integration starts
    """

    def __init__(self, field, critical_point, jacobian,
                 belief_max=BELIEF_MAX, start_offset=START_OFFSET):
        self.field = field
        self.critical_efforts = np.array(critical_point[:-1], dtype=float)
        self.critical_belief = float(critical_point[-1])
        self.eigenvalue, direction = stable_direction(np.asarray(jacobian))
        self.critical_slopes = direction[:-1]
        self.start_offset = start_offset
        self.belief_max = belief_max
        self._lower = self._follow(-start_offset, 0.0)
        self._upper = self._follow(+start_offset, belief_max)

    def _slopes_off_critical_point(self, p, efforts):
        rates = self.field(*efforts, p)
        return np.array(rates[:-1]) / rates[-1]

    def _follow(self, offset, belief_end):
        """Integrate dE/dp = F/F_p from p* + offset to belief_end."""
        belief_start = self.critical_belief + offset
        efforts_start = self.critical_efforts + offset * self.critical_slopes
        return integrate(self._slopes_off_critical_point,
                         belief_start, belief_end, efforts_start).sol

    def _near_critical_point(self, p):
        return np.abs(p - self.critical_belief) <= self.start_offset

    def __call__(self, p):
        """Efforts at belief p: an array of shape (n,) or (n, len(p))."""
        p = np.asarray(p, dtype=float)
        if np.any(p < 0.0) or np.any(p > self.belief_max):
            raise ValueError(f"belief outside [0, {self.belief_max}]")
        beliefs = np.atleast_1d(p)
        efforts = np.empty((len(self.critical_efforts), beliefs.size))
        near = self._near_critical_point(beliefs)
        below = (beliefs < self.critical_belief) & ~near
        above = (beliefs > self.critical_belief) & ~near
        efforts[:, near] = (self.critical_efforts[:, None]
                            + np.outer(self.critical_slopes,
                                       beliefs[near] - self.critical_belief))
        if below.any():
            efforts[:, below] = self._lower(beliefs[below])
        if above.any():
            efforts[:, above] = self._upper(beliefs[above])
        return efforts[:, 0] if p.ndim == 0 else efforts

    def belief_speed(self, p):
        """dp/dt at belief p on the manifold."""
        return self.field(*self(p), p)[-1]

    def slopes(self, p):
        """dE/dp at belief p: the ratio F/F_p of equation (S17).

        Next to the critical point, where the ratio is 0/0, the slopes are
        those of the stable eigenvector.
        """
        p = np.asarray(p, dtype=float)
        beliefs = np.atleast_1d(p)
        near = self._near_critical_point(beliefs)
        slopes = np.repeat(self.critical_slopes[:, None], beliefs.size, axis=1)
        if not near.all():
            rates = self.field(*self(beliefs[~near]), beliefs[~near])
            slopes[:, ~near] = np.array(rates[:-1]) / rates[-1]
        return slopes[:, 0] if p.ndim == 0 else slopes

    def attached_solution(self, rate_of_change, value_at_critical_point, belief_end):
        """Bounded solution W(p) of dW/dt = rate_of_change(p, efforts, W) along
        the manifold, where `efforts` are the efforts at belief p.

        The paper's continuation values and the expected remaining times used
        for the welfare comparison are of this kind: a linear equation in W
        whose solutions all explode over time except one.  That one equals
        `value_at_critical_point` at the critical point, and is found by
        integrating away from the critical point,

            dW/dp = rate_of_change(p, efforts, W) / (dp/dt).

        Returns a function of p, valid between the critical belief and
        `belief_end` and, like the efforts, constant within `start_offset`
        of the critical belief.
        """
        sign = 1.0 if belief_end > self.critical_belief else -1.0
        belief_start = self.critical_belief + sign * self.start_offset

        def slope(p, w):
            efforts = self(p)
            belief_speed = self.field(*efforts, p)[-1]
            return np.asarray(rate_of_change(p, efforts, w)) / belief_speed

        solution = integrate(slope, belief_start, belief_end,
                             value_at_critical_point).sol

        def value(p):
            p = np.asarray(p, dtype=float)
            inside = sign * (p - belief_start) >= 0
            return solution(np.where(inside, p, belief_start))

        return value
