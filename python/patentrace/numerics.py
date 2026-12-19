"""Numerical settings shared by all modules, and two small helpers.

The tolerances that all modules share are named constants in this file, each
with the reason for its value; a constant used by one module only is defined
at the top of that module.  The README section "Numerical method" explains
how the accuracy that results from them was measured.
"""

import numpy as np
from scipy.integrate import solve_ivp

# Distance in the belief p from a critical point at which the integration of
# a stable manifold starts.  Inside this distance the manifold is replaced by
# its tangent line, which is off by about (curvature) * START_OFFSET**2,
# that is 1e-12.  The integration runs away from the critical point, a
# direction in which errors made at the start shrink.
START_OFFSET = 1.0e-6

# Relative and absolute tolerances of every initial value problem.  The
# inequalities of the paper hold by 1e-7 or more at the grid points next to
# the thresholds, so the solutions must be good to about 1e-9.  These
# tolerances give errors of about 1e-12 (see the README).
ODE_RTOL = 1.0e-12
ODE_ATOL = 1.0e-14

# Integrator: an explicit Runge-Kutta method of order 8 with a dense output
# of order 7, so that a solution can be evaluated between steps.
ODE_METHOD = "DOP853"

# Largest step of the integrator, in the belief p.  The dense output between
# two steps is less accurate than the steps themselves; with steps of at most
# 0.01 its error stays below 1e-11.
ODE_MAX_STEP = 0.01

# First step of the integrator, as a fraction of the interval.  Given
# explicitly so that the right-hand side is never evaluated outside the
# interval (the automatic choice of scipy can do that); the step size then
# adapts within a few steps.
FIRST_STEP_FRACTION = 1.0e-6

# Newton steps used to polish a critical point.  The starting point is
# already accurate to 1e-8 or better and Newton's method doubles the number
# of correct digits per step, so two steps would do; three leave a margin.
NEWTON_STEPS = 3

# Largest belief to which the upper branches (p above the critical point) are
# followed.  The belief p = 1 is never reached, and the paper's own data stop
# at 0.999.
BELIEF_MAX = 0.999

# Tolerance in the argument of every one-dimensional root search (Brent's
# method).  Beliefs and research difficulties are of order 0.1 to 1, so this
# is close to machine precision.
ROOT_XTOL = 1.0e-14


def integrate(rhs, x_start, x_end, y_start, events=None, max_step=ODE_MAX_STEP):
    """Solve y'(x) = rhs(x, y) from x_start to x_end with the package settings.

    Returns scipy's solution object; its attribute ``sol`` evaluates the
    solution at any x between the end points.
    """
    length = abs(x_end - x_start)
    solution = solve_ivp(
        rhs,
        (x_start, x_end),
        np.atleast_1d(np.asarray(y_start, dtype=float)),
        method=ODE_METHOD,
        rtol=ODE_RTOL,
        atol=ODE_ATOL,
        max_step=max_step,
        first_step=min(max_step, FIRST_STEP_FRACTION * length),
        dense_output=True,
        events=events,
    )
    if solution.status < 0:
        raise RuntimeError(f"integration failed: {solution.message}")
    return solution


def polish_root(function, jacobian, point):
    """Improve a zero of a system of equations by Newton's method.

    The critical points are first located by a bracketed search in one
    variable, which identifies the right zero but, for large rho, loses
    several digits in the other variables.  A few Newton steps on the full
    system restore them.
    """
    point = np.array(point, dtype=float)
    for _ in range(NEWTON_STEPS):
        point -= np.linalg.solve(jacobian(*point), np.array(function(*point)))
    return point


def positive_root_of_quadratic(a, b, c):
    """The positive root of a x^2 + b x + c with a > 0 and c < 0.

    Written in the form that does not subtract two nearly equal numbers.
    Accepts numbers or arrays.
    """
    root = np.sqrt(b * b - 4.0 * a * c)
    safe_denominator = np.where(b > 0, b + root, 1.0)
    return np.where(b > 0, -2.0 * c / safe_denominator, (root - b) / (2.0 * a))[()]
