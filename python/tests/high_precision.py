"""Optional accuracy check: the stable manifolds in 40-digit arithmetic.

Run:  python tests/high_precision.py      (needs mpmath; about 1 minute)

This is a second implementation that shares no code with the package: the
critical point is found by Newton's method on the full system, the stable
eigenvector by mpmath's eigenvalue routine, and dE/dp = F / F_p is integrated
with mpmath's Taylor-series method from a start offset of 1e-12.  The script
prints the largest difference between this computation and the package, at
the critical points and at several beliefs on both branches.

It is not collected by pytest, because of its run time and because mpmath is
not otherwise needed.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from mpmath import eig, findroot, matrix, mp, mpf, odefun

from patentrace.private_information import PrivateInformation
from patentrace.revealed_breakthrough import RevealedBreakthrough

mp.dps = 40
START_OFFSET = mpf(10) ** (-12)
DERIVATIVE_STEP = mpf(10) ** (-20)     # central differences are exact to 1e-40 here
RESEARCH_DIFFICULTIES = (0.1113, 1.0, 10.0)


def field_private(y, rho):
    """Equations (32)-(34): (de1/dt, de0/dt, dp/dt)."""
    e1, e0, p = y
    hazard = rho + p * e1
    return [e1 ** 2 / 2 - hazard * (1 - e1),
            e0 ** 2 / 2 - e1 ** 2 / 2 + hazard * e0,
            (1 - p) * (e0 - p * e1)]


def field_revealed(y, rho):
    """Equations (S13)-(S16): (de1A/dt, de1B/dt, de0B/dt, dp/dt)."""
    a, b, c, p = y
    return [a ** 2 / 2 - (rho + p * b) * (1 - a),
            b ** 2 / 2 - (rho + a) * (1 - b),
            c ** 2 / 2 - b ** 2 / 2 + (rho + a) * c,
            (1 - p) * (c - p * b)]


def jacobian(field, y, rho):
    n = len(y)
    result = matrix(n, n)
    for j in range(n):
        up, down = list(y), list(y)
        up[j] += DERIVATIVE_STEP
        down[j] -= DERIVATIVE_STEP
        f_up, f_down = field(up, rho), field(down, rho)
        for i in range(n):
            result[i, j] = (f_up[i] - f_down[i]) / (2 * DERIVATIVE_STEP)
    return result


def manifold(field, guess, rho):
    """Critical point and the two branches E(p) of its stable manifold.

    `guess` is a starting point for Newton's method (the package's critical
    point); the result is accurate to about 40 digits whatever the accuracy
    of the guess.
    """
    rho = mpf(rho)
    n = len(guess)
    root = findroot(lambda *y: field(list(y), rho), [mpf(g) for g in guess])
    critical = [root[i] for i in range(n)]
    values, vectors = eig(jacobian(field, critical, rho))
    stable = [i for i in range(n) if values[i].real < 0]
    assert len(stable) == 1
    vector = [vectors[i, stable[0]].real for i in range(n)]
    slopes = [vector[i] / vector[n - 1] for i in range(n - 1)]

    def slope_field(p, efforts):
        rates = field(list(efforts) + [p], rho)
        return [rates[i] / rates[n - 1] for i in range(n - 1)]

    def branch(sign):
        p_start = critical[n - 1] + sign * START_OFFSET
        start = [critical[i] + sign * START_OFFSET * slopes[i] for i in range(n - 1)]
        # mpmath integrates forward only: use s = sign * (p - p_start) >= 0.
        solution = odefun(
            lambda s, e: [sign * d for d in slope_field(p_start + sign * s, e)],
            0, start)
        return lambda p: solution(sign * (mpf(p) - p_start))

    return critical, branch(-1), branch(+1)


def largest_difference(reference, values):
    return max(abs(r - mpf(float(v))) for r, v in zip(reference, values))


def main():
    print("largest difference between the package and the 40-digit computation")
    print(f"{'rho':>7}  {'game':9}  {'critical point':>14}  {'p = 0':>9}  "
          f"{'lower branch':>12}  {'upper branch':>12}")
    for rho in RESEARCH_DIFFICULTIES:
        for name, field, model in (
                ("private", field_private, PrivateInformation(rho)),
                ("revealed", field_revealed, RevealedBreakthrough(rho))):
            p_star = model.manifold.critical_belief
            guess = list(model.manifold.critical_efforts) + [p_star]
            critical, lower, upper = manifold(field, guess, rho)
            at_critical_point = largest_difference(critical, guess)
            at_zero = largest_difference(lower(0), model.manifold(0.0))
            on_lower = max(largest_difference(lower(p), model.manifold(p))
                           for p in (0.25 * p_star, 0.5 * p_star, 0.75 * p_star))
            on_upper = max(largest_difference(upper(p), model.manifold(p))
                           for p in (0.5 * (p_star + 0.999), 0.9, 0.95, 0.999))
            print(f"{rho:>7}  {name:9}  {float(at_critical_point):>14.1e}  "
                  f"{float(at_zero):>9.1e}  {float(on_lower):>12.1e}  "
                  f"{float(on_upper):>12.1e}")


if __name__ == "__main__":
    main()
