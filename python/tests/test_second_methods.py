"""Tests that recompute quantities of the package by a second, different method.

  * stable manifolds: integration in time instead of in the belief, a
    different start offset, and the residual of the differential equation;
  * complete information: the four Bellman equations solved as one system;
  * the hazard rate of revealing: the residual of the value equation (16);
  * the function Phi of the proof of Lemma F.3(i): its zeros are rest points
    of the mixing dynamics, and its values follow from the three steady-state
    equations;
  * time paths: integration in time against integrals over the belief;
  * expected times: integrals over time of the probability that no patent
    has been made, instead of the equations for the expected remaining time;
  * the probability of revelation: a backward recursion, and the state
    probabilities of the two firms, instead of the formula of Section 7.4;
  * the value under private information: the expected discounted payoff
    along the equilibrium path, instead of the value read off the manifold;
  * a sample of rows of the paper's data files.

Run with  python -m pytest  or as a plain script:  python tests/test_second_methods.py
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve

from patentrace import complete_information, private_information, revealed_breakthrough
from patentrace.optional_revelation import MixedRevelation, OptionalRevelation
from patentrace.private_information import PrivateInformation
from patentrace.revealed_breakthrough import RevealedBreakthrough
from patentrace.welfare import (expected_time_after_revelation, expected_time_instant,
                                expected_time_mixed, expected_time_private, welfare)

PAPER_TABLES = Path(__file__).resolve().parent.parent / "paper_tables"

# Time after which the probability that no patent has been made is below
# 1e-20 in every case tested here (the patent hazard is at least 0.25 from
# time 20 on).
TIME_HORIZON = 250.0
TIME_TOLERANCES = dict(method="DOP853", rtol=1e-12, atol=1e-15)


def read_table(path):
    with open(path) as handle:
        names = handle.readline().split()
    data = np.loadtxt(path, skiprows=1)
    return {name: data[:, i] for i, name in enumerate(names)}


# ----------------------------------------------------------------------
# Stable manifolds
# ----------------------------------------------------------------------

def test_critical_points_are_zeros_of_the_fields():
    for rho in (0.001, 0.1, 0.15, 1.0, 10.0):
        point = private_information.critical_point(rho)
        assert np.max(np.abs(private_information.field(*point, rho))) < 1e-13
        point = revealed_breakthrough.critical_point(rho)
        assert np.max(np.abs(revealed_breakthrough.field(*point, rho))) < 1e-13


def efforts_at_zero_by_time_integration(field, model):
    """Leave the critical point along the stable eigenvector and integrate
    the system backward in time until the belief reaches 0."""
    manifold = model.manifold
    offset = 1e-8
    start = np.append(manifold.critical_efforts - offset * manifold.critical_slopes,
                      manifold.critical_belief - offset)

    def belief_is_zero(t, y):
        return y[-1]

    belief_is_zero.terminal = True
    solution = solve_ivp(lambda t, y: -np.array(field(*y, model.rho)), (0.0, 1000.0),
                         start, events=belief_is_zero, **TIME_TOLERANCES)
    return solution.y_events[0][0][:-1]


def test_manifolds_agree_with_integration_in_time():
    for rho in (0.05, 0.1113, 0.1706, 1.0):
        private = PrivateInformation(rho)
        in_time = efforts_at_zero_by_time_integration(private_information.field, private)
        assert np.max(np.abs(in_time - private.manifold(0.0))) < 1e-10
        revealed = RevealedBreakthrough(rho)
        in_time = efforts_at_zero_by_time_integration(revealed_breakthrough.field,
                                                      revealed)
        assert np.max(np.abs(in_time - revealed.manifold(0.0))) < 1e-10


def test_manifolds_do_not_depend_on_the_start_offset():
    beliefs = np.array([0.0, 0.05, 0.2, 0.45, 0.6, 0.9, 0.999])
    for rho in (0.01, 0.1113, 0.1706, 1.4548):
        for model in (PrivateInformation, RevealedBreakthrough):
            default = model(rho).manifold(beliefs)
            for offset in (1e-5, 1e-7):
                other = model(rho, start_offset=offset).manifold(beliefs)
                assert np.max(np.abs(default - other)) < 1e-11


def test_manifolds_satisfy_the_differential_equation():
    """The derivative of the interpolated solution equals F / F_p."""
    step = 1e-5
    for rho in (0.05, 0.15, 1.0):
        for model in (PrivateInformation(rho), RevealedBreakthrough(rho)):
            p_star = model.manifold.critical_belief
            beliefs = np.concatenate([np.linspace(0.01, p_star - 0.01, 40),
                                      np.linspace(p_star + 0.01, 0.99, 40)])
            numerical = (model.manifold(beliefs + step)
                         - model.manifold(beliefs - step)) / (2 * step)
            assert np.max(np.abs(numerical - model.manifold.slopes(beliefs))) < 1e-7


# ----------------------------------------------------------------------
# Complete information
# ----------------------------------------------------------------------

def test_complete_information_as_one_system():
    """Solve the four Bellman equations (26) in the values, with scipy's
    general solver, and compare with the state-by-state solution."""
    def residuals(values, rho):
        v11, v10, v01, v00 = values
        e11, e10, e01, e00 = 1 - v11, 1 - v10, v11 - v01, v10 - v00
        return [0.5 * e11 ** 2 + e11 * (0 - v11) - rho * v11,
                0.5 * e10 ** 2 + e01 * (v11 - v10) - rho * v10,
                0.5 * e01 ** 2 + e10 * (0 - v01) - rho * v01,
                0.5 * e00 ** 2 + e00 * (v01 - v00) - rho * v00]

    for rho in (0.01, 0.1, 0.5, 1.0):
        values = fsolve(residuals, [0.3, 0.5, 0.05, 0.15], args=(rho,), xtol=1e-14)
        solution = complete_information.equilibrium(rho)
        reference = [solution.v11, solution.v10, solution.v01, solution.v00]
        assert np.max(np.abs(values - reference)) < 1e-11


# ----------------------------------------------------------------------
# Mixed revelation
# ----------------------------------------------------------------------

def test_hazard_rate_keeps_a_successful_firm_indifferent():
    """With g = G_M, the value v1 = V1A(p_t) solves equation (16):
    -dv1/dt = e1^2 / 2 + g V1B - (rho + g + p e1) v1."""
    for rho in (0.12, 0.15, 0.17):
        game = OptionalRevelation(rho)
        mixed = MixedRevelation(game)
        for p in np.linspace(0.0, mixed.final_belief, 7):
            point = mixed.point(p)
            v1a, v1b, _ = game.revealed.values(p)
            e1 = 1 - v1a
            time_derivative = -game.revealed.slopes(p)[0] * point.belief_speed
            right_hand_side = (0.5 * e1 ** 2 + point.hazard * v1b
                               - (rho + point.hazard + p * e1) * v1a)
            assert abs(-time_derivative - right_hand_side) < 1e-13


def test_zeros_of_phi_are_rest_points():
    """At a zero P of Phi (proof of Lemma F.3(i)), with v0 = V1A(P) - e0_hat(P),
    the mixing dynamics (17)-(18) with the hazard rate (21) are at rest, and the
    hazard rate equals g_hat = e0_hat - P E1A."""
    for rho in (0.1707, 0.3, 1.0, 5.0):
        game = OptionalRevelation(rho)
        zeros = game.zeros_of_rest_point_function(19.0 / 20.0)
        assert len(zeros) >= 1
        for belief in zeros:
            e0_hat = game.rest_point_effort(belief)
            v0 = game.revealed.values(belief)[0] - e0_hat
            point = game.mixing_point(belief, v0)
            g_hat = e0_hat - belief * game.revealed.efforts(belief)[0]
            assert abs(point.belief_speed) < 1e-10
            assert abs(point.v0_speed) < 1e-10
            assert abs(point.hazard - g_hat) < 1e-10


def test_phi_from_the_steady_state_equations():
    """Phi computed another way: at a belief P and with v1 = V1A(P), solve the
    steady states of (16) and (18) for the hazard rate g and the effort e0
    (with E1 = E1A, (16) gives g directly, and (18) gives e0 = g + P E1A), and
    evaluate the steady state of (17) with v0 = V1A(P) - e0.  This residual is
    Phi(P)."""
    for rho in (0.05, 0.15, 0.3, 1.0):
        game = OptionalRevelation(rho)
        beliefs = np.array([1e-4, 0.01, 0.05, 0.1, 0.2, 0.3])
        e1a = game.revealed.efforts(beliefs)[0]
        v1a, v1b, v0b = game.revealed.values(beliefs)
        # (16) at rest: 0 = e1a^2/2 + g V1B - (rho + g + P e1a) V1A
        g = (0.5 * e1a ** 2 - (rho + beliefs * e1a) * v1a) / (v1a - v1b)
        e0 = g + beliefs * e1a
        residual = 0.5 * e0 ** 2 + g * v0b - (rho + g + beliefs * e1a) * (v1a - e0)
        assert np.max(np.abs(residual - game.rest_point_function(beliefs))) < 1e-12


def mixing_path(game, mixed):
    """Belief and cumulative hazard of one firm, int (p e1 + g) ds, as
    functions of time on [0, T]."""
    def rates(t, y):
        point = mixed.point(min(y[0], mixed.final_belief))
        return [point.belief_speed,
                y[0] * game.revealed.efforts(y[0])[0] + point.hazard]

    return solve_ivp(rates, (0.0, mixed.deadline), [0.0, 0.0],
                     dense_output=True, **TIME_TOLERANCES).sol


def test_time_path_of_the_mixing_phase():
    """Integrating dp/dt forward in time for the duration T must lead from the
    belief 0 to the final belief; T itself is computed as an integral over
    the belief."""
    for rho in (0.12, 0.15, 0.17):
        game = OptionalRevelation(rho)
        mixed = MixedRevelation(game)
        path = mixing_path(game, mixed)
        assert abs(path(mixed.deadline)[0] - mixed.final_belief) < 1e-9
        for belief in (0.1 * mixed.final_belief, 0.5 * mixed.final_belief):
            assert abs(path(mixed.time(belief))[0] - belief) < 1e-9


def test_time_path_under_private_information():
    """The belief path computed in time agrees with the time computed as an
    integral over the belief."""
    private = PrivateInformation(0.1)
    for time in (0.5, 2.0, 10.0):
        belief = private.belief_path([time])[0]
        assert abs(private.time_to_reach(belief) - time) < 1e-9


def test_probability_of_revelation_by_quadrature_in_time():
    """The formula of Section 7.4, evaluated by Gauss-Legendre quadrature in
    time instead of as a differential equation in the belief."""
    nodes, weights = np.polynomial.legendre.leggauss(40)
    for rho in (0.12, 0.15):
        game = OptionalRevelation(rho)
        mixed = MixedRevelation(game)
        path = mixing_path(game, mixed)
        times = 0.5 * mixed.deadline * (nodes + 1)
        beliefs, cumulative = path(times)
        hazard = mixed.hazard(np.minimum(beliefs, mixed.final_belief))
        either = 0.5 * mixed.deadline * np.sum(
            weights * 2 * hazard * np.exp(-2 * cumulative))
        one = 0.5 * mixed.deadline * np.sum(weights * hazard * np.exp(-cumulative))
        assert abs(either - mixed.probability_either_reveals) < 1e-9
        assert abs(one - mixed.probability_one_reveals) < 1e-9


def test_probability_of_revelation_from_state_probabilities():
    """Follow the true states of the two firms.  A firm with a breakthrough
    reveals at the rate g / p, so that the rate seen by its rival is g.  With
    x0 (x1) the probability that a firm has no (one) breakthrough and has
    neither patented nor revealed, the probability that either firm reveals
    before a patent is the integral of 2 (g / p) x1 (x0 + x1)."""
    for rho in (0.12, 0.15):
        game = OptionalRevelation(rho)
        mixed = MixedRevelation(game)
        start = 1e-9

        def rates(p, y):
            x0, x1, _ = y
            point = mixed.point(p)
            e1 = game.revealed.efforts(p)[0]
            per_firm = point.hazard / p
            return np.array([-point.e0 * x0,
                             point.e0 * x0 - (e1 + per_firm) * x1,
                             2 * per_firm * x1 * (x0 + x1)]) / point.belief_speed

        # At a small belief p the firm has a breakthrough with probability p.
        solution = solve_ivp(rates, (start, mixed.final_belief),
                             [1 - start, start, 0.0], **TIME_TOLERANCES)
        x0, x1, probability = solution.y[:, -1]
        assert abs(probability - mixed.probability_either_reveals) < 1e-7
        # Bayes' rule: the belief is the share of firms with a breakthrough.
        assert abs(x1 / (x0 + x1) - mixed.final_belief) < 1e-7


# ----------------------------------------------------------------------
# Expected time to patent, as the integral of the survival probability
# ----------------------------------------------------------------------

def expected_time_private_direct(private, belief):
    """Integral over time of the probability that neither firm has patented,
    when each firm starts with a breakthrough with probability `belief`."""
    def rates(t, y):
        p, q0, q1, _ = y
        e1, e0 = private.efforts(min(p, private.p_star))
        return [private.belief_speed(min(p, private.p_star)),
                -e0 * q0, e0 * q0 - e1 * q1, (q0 + q1) ** 2]

    solution = solve_ivp(rates, (0.0, TIME_HORIZON), [belief, 1 - belief, belief, 0.0],
                         **TIME_TOLERANCES)
    return solution.y[3, -1]


def expected_time_after_revelation_direct(revealed, belief, rival_has_breakthrough):
    """Integral over time of the probability that no patent has been made in
    the race with a revealed breakthrough, given firm B's true state."""
    def rates(t, y):
        p, s10, s11, _ = y
        e1a, e1b, e0b = revealed.efforts(min(p, revealed.p_star))
        return [revealed.belief_speed(min(p, revealed.p_star)),
                -(e1a + e0b) * s10, e0b * s10 - (e1a + e1b) * s11, s10 + s11]

    start = [belief, 0.0, 1.0, 0.0] if rival_has_breakthrough else [belief, 1.0, 0.0, 0.0]
    return solve_ivp(rates, (0.0, TIME_HORIZON), start, **TIME_TOLERANCES).y[3, -1]


def test_expected_time_private():
    for rho in (0.05, 0.2):
        private = PrivateInformation(rho)
        function = expected_time_private(private)
        for belief in (0.0, 0.1):
            direct = expected_time_private_direct(private, belief)
            assert abs(function(belief) - direct) < 1e-8


def test_expected_time_after_revelation():
    for rho in (0.05, 0.2):
        revealed = RevealedBreakthrough(rho)
        function = expected_time_after_revelation(revealed)
        for belief in (0.0, 0.1):
            w0, w1 = function(belief)
            assert abs(w0 - expected_time_after_revelation_direct(
                revealed, belief, False)) < 1e-8
            assert abs(w1 - expected_time_after_revelation_direct(
                revealed, belief, True)) < 1e-8


def test_expected_time_instant():
    game = OptionalRevelation(0.2)
    direct = (1 / (2 * game.instant_effort())
              + expected_time_after_revelation_direct(game.revealed, 0.0, False))
    assert abs(expected_time_instant(game) - direct) < 1e-8


def test_expected_time_mixed():
    """E[tau] = int_0^T S dt + int_0^T 2 g S ((1 - p) ET_0(p) + p ET_1(p)) dt
    + S(T) ET_private(p_T), where S(t) = exp(-2 int_0^t (p e1 + g) ds) is the
    probability that neither firm has patented or revealed by time t."""
    rho = 0.15
    game = OptionalRevelation(rho)
    mixed = MixedRevelation(game)
    path = mixing_path(game, mixed)
    nodes, weights = np.polynomial.legendre.leggauss(24)
    times = 0.5 * mixed.deadline * (nodes + 1)
    weights = 0.5 * mixed.deadline * weights
    total = 0.0
    for t, weight in zip(times, weights):
        p, cumulative = path(t)
        survival = np.exp(-2 * cumulative)
        after = ((1 - p) * expected_time_after_revelation_direct(game.revealed, p, False)
                 + p * expected_time_after_revelation_direct(game.revealed, p, True))
        total += weight * survival * (1 + 2 * mixed.hazard(p) * after)
    survival_at_deadline = np.exp(-2 * path(mixed.deadline)[1])
    total += survival_at_deadline * expected_time_private_direct(
        game.private, mixed.final_belief)
    assert abs(expected_time_mixed(game, mixed) - total) < 1e-8


# ----------------------------------------------------------------------
# Values
# ----------------------------------------------------------------------

def test_value_under_private_information_is_the_expected_payoff():
    """V0(0) equals the expected discounted payoff along the equilibrium
    path: a firm in state 1 wins the prize 1 at the rate e1, pays the flow
    cost e^2 / 2, and the race is still on with the probability that the
    rival has not patented."""
    for rho in (0.05, 0.2):
        private = PrivateInformation(rho)

        def rates(t, y):
            p, q0, q1, _ = y
            p = min(p, private.p_star)
            e1, e0 = private.efforts(p)
            flow = q1 * e1 - 0.5 * (q0 * e0 ** 2 + q1 * e1 ** 2)
            return [private.belief_speed(p), -e0 * q0, e0 * q0 - e1 * q1,
                    np.exp(-rho * t) * (q0 + q1) * flow]

        payoff = solve_ivp(rates, (0.0, TIME_HORIZON), [0.0, 1.0, 0.0, 0.0],
                           **TIME_TOLERANCES).y[3, -1]
        assert abs(payoff - private.values(0.0)[1]) < 1e-9


# ----------------------------------------------------------------------
# The paper's data files
# ----------------------------------------------------------------------

def test_sample_of_the_paper_data():
    table = read_table(PAPER_TABLES / "complete_info.txt")
    for row in (100, 500, 999):
        solution = complete_information.equilibrium(table["r"][row])
        for name in ("v11", "v10", "v01", "v00", "e11", "e10", "e01", "e00"):
            assert abs(getattr(solution, name) - table[name][row]) < 1e-12

    table = read_table(PAPER_TABLES / "ET_patent.txt")
    for row in (10, 60, 110):
        w = welfare(table["r"][row])
        assert abs(w.time_complete - table["ET_mandatory"][row]) < 1e-9
        assert abs(w.time_private - table["ET_privacy"][row]) < 1e-8
        assert abs(w.value_complete - table["v0_mandatory"][row]) < 1e-9
        assert abs(w.value_private - table["v0_privacy"][row]) < 1e-9
        assert abs(w.value_optional - table["v0_voluntary"][row]) < 1e-9
        assert abs(w.value_instant - table["v0_instant"][row]) < 1e-9
        # The paper's file was computed with the trapezoidal rule on a time
        # grid; these two columns agree to its accuracy.
        assert abs(w.time_instant - table["ET_one_rev"][row]) < 1e-5
        assert abs(w.time_optional - table["ET_voluntary"][row]) < 1e-3


if __name__ == "__main__":
    for name, function in sorted(globals().items()):
        if name.startswith("test_") and callable(function):
            function()
            print("passed", name)
