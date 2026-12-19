"""Measure the accuracy figures quoted in the README (section "Numerical method").

Run:  python tests/accuracy.py      (about 10 seconds)

Each line prints one measured figure.  The tests in this folder assert looser
bounds, so that they do not fail on another platform; this script prints the
actual sizes.  The 40-digit comparison is in tests/high_precision.py.

It is not collected by pytest (its name does not start with test_).
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

import test_reference_values as reference
import test_second_methods as second
from patentrace import private_information, revealed_breakthrough, stable_manifold
from patentrace import optional_revelation
from patentrace.numerics import ROOT_XTOL
from patentrace.optional_revelation import MixedRevelation, OptionalRevelation
from patentrace.private_information import PrivateInformation
from patentrace.revealed_breakthrough import RevealedBreakthrough
from patentrace.welfare import (expected_time_after_revelation, expected_time_instant,
                                expected_time_mixed, expected_time_private)


def certified_values():
    differences = []
    for rho, value in reference.CERTIFIED_E1_PRIVATE_AT_0.items():
        differences.append(abs(PrivateInformation(rho).efforts(0.0)[0] - value))
    for rho, value in reference.CERTIFIED_E1A_REVEALED_AT_0.items():
        differences.append(abs(RevealedBreakthrough(rho).efforts(0.0)[0] - value))
    for rho, value in reference.CERTIFIED_INSTANT_CONDITION.items():
        differences.append(abs(OptionalRevelation(rho).instant_condition() - value))
    return max(differences)


def start_offset():
    beliefs = np.linspace(0.0, 0.999, 500)
    largest = 0.0
    for rho in (0.001, 0.01, 0.1113, 0.1706, 1.4548, 10.0):
        for model in (PrivateInformation, RevealedBreakthrough):
            default = model(rho).manifold(beliefs)
            for offset in (1e-5, 1e-7, 1e-8):
                other = model(rho, start_offset=offset).manifold(beliefs)
                largest = max(largest, np.max(np.abs(default - other)))
    return largest


def thresholds(offset=None):
    """rho_N, rho_I and rho_x, with the manifolds started at the given offset."""
    defaults = stable_manifold.StableManifold.__init__.__defaults__
    if offset is not None:
        stable_manifold.StableManifold.__init__.__defaults__ = (defaults[0], offset)
    try:
        rho_n = brentq(lambda r: OptionalRevelation(r).gain_from_revealing(0.0),
                       *optional_revelation.THRESHOLD_SEARCH_INTERVAL, xtol=ROOT_XTOL)
        rho_i = brentq(lambda r: OptionalRevelation(r).instant_condition(),
                       *optional_revelation.THRESHOLD_SEARCH_INTERVAL, xtol=ROOT_XTOL)
        rho_x = brentq(lambda r: OptionalRevelation(r).gain_from_revealing(
            private_information.critical_point(r)[2]), 1.44, 1.455, xtol=ROOT_XTOL)
    finally:
        stable_manifold.StableManifold.__init__.__defaults__ = defaults
    return np.array([rho_n, rho_i, rho_x])


def integration_in_time():
    largest = 0.0
    for rho in (0.05, 0.1113, 0.1706, 1.0):
        for model, field in ((PrivateInformation(rho), private_information.field),
                             (RevealedBreakthrough(rho), revealed_breakthrough.field)):
            in_time = second.efforts_at_zero_by_time_integration(field, model)
            largest = max(largest, np.max(np.abs(in_time - model.manifold(0.0))))
    return largest


def expected_times():
    differences = []
    for rho in (0.05, 0.2):
        private = PrivateInformation(rho)
        function = expected_time_private(private)
        for belief in (0.0, 0.1):
            differences.append(abs(function(belief)
                                   - second.expected_time_private_direct(private, belief)))
        revealed = RevealedBreakthrough(rho)
        function = expected_time_after_revelation(revealed)
        for belief in (0.0, 0.1):
            w0, w1 = function(belief)
            differences.append(abs(w0 - second.expected_time_after_revelation_direct(
                revealed, belief, False)))
            differences.append(abs(w1 - second.expected_time_after_revelation_direct(
                revealed, belief, True)))
    game = OptionalRevelation(0.2)
    direct = (1 / (2 * game.instant_effort())
              + second.expected_time_after_revelation_direct(game.revealed, 0.0, False))
    differences.append(abs(expected_time_instant(game) - direct))
    return max(differences)


def expected_time_mixed_three_integrals():
    """The three integrals of the README, by Gauss-Legendre quadrature in time."""
    differences = []
    for rho in (0.12, 0.15, 0.165):
        game = OptionalRevelation(rho)
        mixed = MixedRevelation(game)
        path = second.mixing_path(game, mixed)
        nodes, weights = np.polynomial.legendre.leggauss(24)
        times = 0.5 * mixed.deadline * (nodes + 1)
        weights = 0.5 * mixed.deadline * weights
        total = 0.0
        for t, weight in zip(times, weights):
            p, cumulative = path(t)
            after = ((1 - p) * second.expected_time_after_revelation_direct(
                game.revealed, p, False)
                + p * second.expected_time_after_revelation_direct(game.revealed, p, True))
            total += weight * np.exp(-2 * cumulative) * (1 + 2 * mixed.hazard(p) * after)
        total += np.exp(-2 * path(mixed.deadline)[1]) * second.expected_time_private_direct(
            game.private, mixed.final_belief)
        differences.append(abs(expected_time_mixed(game, mixed) - total))
    return max(differences)


def probabilities_and_deadline():
    nodes, weights = np.polynomial.legendre.leggauss(40)
    quadrature, deadline, states = [], [], []
    for rho in (0.12, 0.15):
        game = OptionalRevelation(rho)
        mixed = MixedRevelation(game)
        path = second.mixing_path(game, mixed)
        times = 0.5 * mixed.deadline * (nodes + 1)
        beliefs, cumulative = path(times)
        hazard = mixed.hazard(np.minimum(beliefs, mixed.final_belief))
        either = 0.5 * mixed.deadline * np.sum(weights * 2 * hazard * np.exp(-2 * cumulative))
        one = 0.5 * mixed.deadline * np.sum(weights * hazard * np.exp(-cumulative))
        quadrature += [abs(either - mixed.probability_either_reveals),
                       abs(one - mixed.probability_one_reveals)]
        deadline.append(abs(path(mixed.deadline)[0] - mixed.final_belief))

        start = 1e-9

        def rates(p, y):
            x0, x1, _ = y
            point = mixed.point(p)
            e1 = game.revealed.efforts(p)[0]
            per_firm = point.hazard / p
            return np.array([-point.e0 * x0, point.e0 * x0 - (e1 + per_firm) * x1,
                             2 * per_firm * x1 * (x0 + x1)]) / point.belief_speed

        solution = solve_ivp(rates, (start, mixed.final_belief), [1 - start, start, 0.0],
                             **second.TIME_TOLERANCES)
        states.append(abs(solution.y[2, -1] - mixed.probability_either_reveals))
    return max(quadrature), max(states), max(deadline)


def value_as_expected_payoff():
    differences = []
    for rho in (0.05, 0.2):
        private = PrivateInformation(rho)

        def rates(t, y):
            p, q0, q1, _ = y
            p = min(p, private.p_star)
            e1, e0 = private.efforts(p)
            flow = q1 * e1 - 0.5 * (q0 * e0 ** 2 + q1 * e1 ** 2)
            return [private.belief_speed(p), -e0 * q0, e0 * q0 - e1 * q1,
                    np.exp(-rho * t) * (q0 + q1) * flow]

        payoff = solve_ivp(rates, (0.0, second.TIME_HORIZON), [0.0, 1.0, 0.0, 0.0],
                           **second.TIME_TOLERANCES).y[3, -1]
        differences.append(abs(payoff - private.values(0.0)[1]))
    return max(differences)


def main():
    print("largest differences (see the README, section \"Numerical method\")")
    print(f"  certified enclosures, six values:                       {certified_values():.1e}")
    print(f"  start offset 1e-5, 1e-7, 1e-8, efforts (500 beliefs):   {start_offset():.1e}")
    base = thresholds()
    change = max(np.max(np.abs(thresholds(offset) - base)) for offset in (1e-5, 1e-7, 1e-8))
    print(f"  start offset, thresholds rho_N, rho_I, rho_x:           {change:.1e}")
    print(f"  integration in time, efforts at p = 0:                  {integration_in_time():.1e}")
    print(f"  expected times against survival integrals:              {expected_times():.1e}")
    print(f"  expected time, mixed revelation, three integrals:       "
          f"{expected_time_mixed_three_integrals():.1e}")
    quadrature, states, deadline = probabilities_and_deadline()
    print(f"  probabilities of revelation, quadrature in time:        {quadrature:.1e}")
    print(f"  probability, state probabilities of the two firms:      {states:.1e}")
    print(f"  deadline T, forward integration in time:                {deadline:.1e}")
    print(f"  V0(0) against the expected discounted payoff:           "
          f"{value_as_expected_payoff():.1e}")


if __name__ == "__main__":
    main()
