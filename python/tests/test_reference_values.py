"""Tests against reference values that do not depend on this code.

Three kinds of reference value are used:

  * the brackets and bounds of the computer-assisted steps (C1) to (C6) of
    Supplementary Appendix SF, which are proved in the paper's Lean 4
    formalization, and six values enclosed by interval arithmetic for that
    proof;
  * numbers printed in the paper or typed into its figures;
  * values that follow from the paper's equations by hand.

Run with  python -m pytest  or as a plain script:  python tests/test_reference_values.py
"""

import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import numpy as np
from scipy.optimize import brentq

from patentrace import complete_information
from patentrace.optional_revelation import (MixedRevelation, OptionalRevelation,
                                            equilibrium_type,
                                            threshold_instant_revelation,
                                            threshold_no_revelation)
from patentrace.private_information import PrivateInformation, critical_point
from patentrace.revealed_breakthrough import RevealedBreakthrough
from patentrace.welfare import welfare

# Values at the ends of the brackets of step (C1), rounded to double precision
# from enclosures that were computed with interval arithmetic (validated
# numerics, radius below 1e-25) for the computer-assisted proof of the paper,
# independently of this package: E1_S(0) and E1A_A(0) at rho = 0.1113 and
# 0.1114, and the left-hand side of (13) at rho = 0.1706 and 0.1707.
CERTIFIED_E1_PRIVATE_AT_0 = {0.1113: 0.48605975366088234, 0.1114: 0.48612587274534174}
CERTIFIED_E1A_REVEALED_AT_0 = {0.1113: 0.48606189757369102, 0.1114: 0.48612356905708465}
CERTIFIED_INSTANT_CONDITION = {0.1706: 3.3969616119652e-07, 0.1707: -3.7146724653425e-06}


# ----------------------------------------------------------------------
# Brackets proved in the Lean formalization
# ----------------------------------------------------------------------

def test_threshold_no_revelation_in_bracket():
    assert 0.1113 < threshold_no_revelation() < 0.1114


def test_threshold_instant_revelation_in_bracket():
    assert 0.1706 < threshold_instant_revelation() < 0.1707


def test_signs_at_the_ends_of_the_brackets():
    assert OptionalRevelation(0.1113).gain_from_revealing(0.0) < 0
    assert OptionalRevelation(0.1114).gain_from_revealing(0.0) > 0
    assert OptionalRevelation(0.1706).instant_condition() > 0
    assert OptionalRevelation(0.1707).instant_condition() < 0


def test_gain_at_critical_belief_changes_sign_between_1_44_and_1_455():
    def gain_at_critical_belief(rho):
        game = OptionalRevelation(rho)
        return game.gain_from_revealing(game.private.p_star)

    assert gain_at_critical_belief(1.44) < 0 < gain_at_critical_belief(1.455)
    crossing = brentq(gain_at_critical_belief, 1.44, 1.455, xtol=1e-12)
    assert abs(crossing - 1.4548) < 5e-5


def test_e1a_at_critical_point_exceeds_20_over_39():
    for rho in (0.001, 0.05, 0.1113, 0.1707, 1.0, 10.0):
        assert RevealedBreakthrough(rho).e1a_star > 20.0 / 39.0


def test_final_belief_of_mixing_below_one_eighth():
    for rho in (0.112, 0.14, 0.17, 0.1706):
        assert 0 < MixedRevelation(OptionalRevelation(rho)).final_belief < 1.0 / 8.0


def test_values_certified_by_interval_arithmetic():
    for rho, reference in CERTIFIED_E1_PRIVATE_AT_0.items():
        assert abs(PrivateInformation(rho).efforts(0.0)[0] - reference) < 1e-12
    for rho, reference in CERTIFIED_E1A_REVEALED_AT_0.items():
        assert abs(RevealedBreakthrough(rho).efforts(0.0)[0] - reference) < 1e-12
    for rho, reference in CERTIFIED_INSTANT_CONDITION.items():
        assert abs(OptionalRevelation(rho).instant_condition() - reference) < 1e-12


# ----------------------------------------------------------------------
# Numbers printed in the paper
# ----------------------------------------------------------------------

def test_thresholds_as_printed():
    """Proposition 8: rho_N is approximately 0.1113 and rho_I approximately 0.1706."""
    assert round(threshold_no_revelation(), 4) == 0.1113
    assert round(threshold_instant_revelation(), 4) == 0.1706


def test_equilibrium_types():
    assert equilibrium_type(0.05) == "no revelation"
    assert equilibrium_type(0.15) == "mixed revelation"
    assert equilibrium_type(0.3) == "instant revelation"


def test_figure_3_numbers():
    """Figure 3 (rho = 0.15): deadline, final belief and hazard rates typed
    into the figure."""
    mixed = MixedRevelation(OptionalRevelation(0.15))
    assert abs(mixed.deadline - 1.12739787530086) < 5e-5
    assert abs(mixed.final_belief - 0.042059257693018) < 1e-9
    assert abs(mixed.hazard(0.0) - 0.316931525908342) < 1e-9
    assert abs(mixed.hazard(mixed.final_belief) - 0.25032808023058) < 1e-9


def test_figure_s2_numbers():
    """Figure S2 (rho = 0.1): p* = 0.5229, e1* = 0.5815, slope e0* = 0.3041."""
    private = PrivateInformation(0.1)
    assert round(private.p_star, 4) == 0.5229
    assert round(private.e1_star, 4) == 0.5815
    assert round(private.e0_star, 4) == 0.3041


def test_figure_1_numbers():
    """Figure 1 (rho = 0.1): at t = 2 the effort jumps from 0.3175 to 0.5452."""
    private = PrivateInformation(0.1)
    e1, e0 = private.efforts(private.belief_path([2.0])[0])
    assert round(float(e0), 4) == 0.3175
    assert round(float(e1), 4) == 0.5452


def test_private_information_faster_below_about_0_19():
    """Section 7.4: for rho below approximately 0.19 the race is faster under
    private information than under complete information."""
    def time_difference(rho):
        w = welfare(rho)
        return w.time_private - w.time_complete

    assert time_difference(0.15) < 0 < time_difference(0.25)
    assert round(brentq(time_difference, 0.15, 0.25, xtol=1e-10), 2) == 0.19


# ----------------------------------------------------------------------
# Values that follow from the equations by hand
# ----------------------------------------------------------------------

def test_complete_information_closed_forms():
    """e11 solves (3/2) z^2 + (rho - 1) z - rho = 0: 2/3 at rho = 0 and
    sqrt(2/3) at rho = 1."""
    assert abs(complete_information.equilibrium(0.0).e11 - 2.0 / 3.0) < 1e-15
    assert abs(complete_information.equilibrium(1.0).e11 - math.sqrt(2.0 / 3.0)) < 1e-15


def test_complete_information_bellman_equations():
    for rho in (0.0, 0.01, 0.1, 0.5, 1.0, 10.0):
        solution = complete_information.equilibrium(rho)
        residuals = complete_information.bellman_residuals(rho, solution)
        assert np.max(np.abs(residuals)) < 1e-13
        assert min(solution[:4]) > 0


def test_critical_point_at_rho_0_15_is_exact():
    """At rho = 0.15 the critical point of the private-information race is
    e1* = 0.6, e0* = 0.3, p* = 0.5: psi(0.6) = 0.36 / 0.8 - 0.15 = 0.3 and
    (0.3 / 0.6)^2 + 0.3 / 0.4 = 1."""
    e1, e0, p = critical_point(0.15)
    assert abs(e1 - 0.6) < 1e-14 and abs(e0 - 0.3) < 1e-14 and abs(p - 0.5) < 1e-14


if __name__ == "__main__":
    for name, function in sorted(globals().items()):
        if name.startswith("test_") and callable(function):
            function()
            print("passed", name)
