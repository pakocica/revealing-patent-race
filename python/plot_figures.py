"""Draw the main figures of the paper from the regenerated data.

Run:  python plot_figures.py        (needs matplotlib: python -m pip install matplotlib)

Reads the data written by make_tables.py (output/tables/) and writes PNG
files to output/figures/.  The agreement of these data with the data of the
paper's figures is reported by compare_with_paper.py.

    file                           figure of the paper
    figure1_effort_over_time.png   Figure 1, rho = 0.1
    figure2_efforts.png            Figure 2, rho = 0.1
    figure3_mixed_revelation.png   Figure 3, rho = 0.15
    figure4_deadline_probability.png   Figure 4
    figure5_welfare.png            Figure 5
    equilibrium_types.png          not in the paper: the three types of
                                   equilibrium (Proposition 8)

The picture that is not in the paper has no data file: D(0) and the
left-hand side of condition (13) are computed here on a grid of rho (a few
seconds).  Zeros are drawn as zeros.
"""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from make_tables import read_table
from patentrace.optional_revelation import OptionalRevelation

HERE = Path(__file__).parent
TABLES = HERE / "output" / "tables"
FIGURES = HERE / "output" / "figures"

# Okabe-Ito colours, which stay apart for colour-blind readers; every curve
# also has its own line style, so the figures read in grey as well.
BLUE, ORANGE, GREEN, GREY = "#0072B2", "#D55E00", "#009E73", "#555555"
BLACK_PATH = "#333333"          # the path of one firm in Figure 1, drawn translucent
DPI = 200

plt.rcParams.update({
    "figure.facecolor": "white", "axes.facecolor": "white", "savefig.facecolor": "white",
    "font.size": 9.5, "axes.titlesize": 10.5, "axes.labelsize": 9.5, "legend.fontsize": 8.5,
    "axes.spines.top": False, "axes.spines.right": False, "lines.linewidth": 1.8,
    "legend.frameon": False,
})


def table(name):
    return read_table(TABLES / name)


def number(name):
    """A single number from output/tables/figure_numbers.txt."""
    with open(TABLES / "figure_numbers.txt") as handle:
        rows = dict(line.split() for line in handle.readlines()[1:])
    return float(rows[name])


def threshold_ticks(ax, rho_n, rho_i, extra=()):
    ticks = sorted(set(extra) | {rho_n, rho_i})
    labels = []
    for t in ticks:
        if t == rho_n:
            labels.append(f"rho_N\n{rho_n:.4f}")
        elif t == rho_i:
            labels.append(f"rho_I\n{rho_i:.4f}")
        else:
            labels.append(f"{t:g}")
    ax.set_xticks(ticks)
    ax.set_xticklabels(labels)
    for tick, label in zip(ticks, ax.get_xticklabels()):
        if tick == rho_n:
            label.set_horizontalalignment("right")
        elif tick == rho_i:
            label.set_horizontalalignment("left")
    for value in (rho_n, rho_i):
        ax.axvline(value, color=GREY, linewidth=0.8, linestyle=":", zorder=1)


def save(fig, name):
    FIGURES.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIGURES / name, dpi=DPI, bbox_inches="tight", pad_inches=0.08,
                metadata={"Software": None})
    plt.close(fig)
    print(f"wrote {name}")


def equilibrium_types(rho_n, rho_i):
    """D(0) and the left-hand side of condition (13) as functions of rho."""
    rho = np.linspace(0.04, 0.26, 111)
    games = [OptionalRevelation(r) for r in rho]
    gain = np.array([g.gain_from_revealing(0.0) for g in games])
    condition = np.array([g.instant_condition() for g in games])

    fig, ax = plt.subplots(figsize=(6.4, 3.6))
    ax.axhline(0.0, color="black", linewidth=0.7)
    ax.plot(rho, 1e3 * gain, color=BLUE, label="gain from revealing at belief 0, D(0)")
    ax.plot(rho, 1e3 * condition, color=ORANGE, linestyle="--",
            label="left-hand side of condition (13)")
    threshold_ticks(ax, rho_n, rho_i, extra=(0.05, 0.25))
    ax.set_xlim(rho[0], rho[-1])
    ax.set_ylim(-7.5, 9.5)
    top = 8.9
    for x, text in (((rho[0] + rho_n) / 2, "no\nrevelation"),
                    ((rho_n + rho_i) / 2, "mixed\nrevelation"),
                    ((rho_i + rho[-1]) / 2, "instant\nrevelation")):
        ax.text(x, top, text, ha="center", va="top", fontsize=9, color="black")
    ax.set_xlabel("research difficulty rho")
    ax.set_ylabel("value (thousandths of the prize)")
    ax.set_title("The three types of equilibrium")
    ax.legend(loc="lower right")
    save(fig, "equilibrium_types.png")


def figure_1():
    """Effort of a firm over time under private information, rho = 0.1, with
    the first breakthrough at t = 2."""
    new = table("pp01_L.txt")
    t_break = 2.0
    e0_break = number("fig1_effort_before_breakthrough_at_t2")
    e1_break = number("fig1_effort_after_breakthrough_at_t2")

    fig, ax = plt.subplots(figsize=(6.4, 3.4))
    t, e1, e0 = new["T_L"], new["e1_L"], new["e0_L"]
    ax.plot(t, e1, color=ORANGE, linestyle="--", linewidth=1.3,
            label="E1: effort with a breakthrough")
    ax.plot(t, e0, color=BLUE, linestyle=":", linewidth=1.5,
            label="E0: effort without a breakthrough")
    before, after = t <= t_break, t >= t_break
    ax.plot(t[before], e0[before], color=BLACK_PATH, linewidth=3.2, alpha=0.45,
            solid_capstyle="butt", label="effort of a firm with its breakthrough at t = 2")
    ax.plot([t_break, t_break], [e0_break, e1_break], color=BLACK_PATH, linewidth=3.2,
            alpha=0.45)
    ax.plot(t[after], e1[after], color=BLACK_PATH, linewidth=3.2, alpha=0.45,
            solid_capstyle="butt")
    ax.annotate("breakthrough", xy=(t_break, (e0_break + e1_break) / 2),
                xytext=(t_break + 0.12, (e0_break + e1_break) / 2), va="center")
    ax.set_xlim(0, 4)
    ax.set_ylim(0, 0.7)
    ax.set_xlabel("time t")
    ax.set_ylabel("effort")
    ax.set_title("Figure 1: a firm's effort over time, private information, rho = 0.1")
    ax.legend(loc="lower right", ncol=1)
    save(fig, "figure1_effort_over_time.png")


def figure_2():
    """Efforts after a revelation and without one, rho = 0.1."""
    new_s, new_a = table("pp01.txt"), table("1p01.txt")
    fig, (left, right) = plt.subplots(1, 2, figsize=(7.6, 3.4))

    left.plot(new_a["pB"], new_a["e1B"], color=ORANGE, linestyle="--",
              label="E1B: rival of the firm that revealed")
    left.plot(new_a["pB"], new_a["e1A"], color=GREEN, linestyle=":", linewidth=2.1,
              label="E1A: the firm that revealed")
    left.plot(new_s["p"], new_s["e1"], color=BLUE, label="E1: nobody has revealed")
    left.set_xlim(0, 1)
    left.set_ylim(0.4, 0.73)
    left.set_title("(a) firm with a breakthrough")

    right.plot(new_s["p"], new_s["e0"], color=BLUE, label="E0: nobody has revealed")
    right.plot(new_a["pB"], new_a["e0B"], color=ORANGE, linestyle="--",
               label="E0B: rival of the firm that revealed")
    right.set_xlim(0, 1)
    right.set_ylim(0.24, 0.36)
    right.set_title("(b) firm without a breakthrough")
    for ax in (left, right):
        ax.set_xlabel("belief p")
        ax.set_ylabel("effort")
        ax.legend(loc="lower right" if ax is left else "upper right", handlelength=2.6)
    fig.suptitle("Figure 2: efforts after a revelation and without one, rho = 0.1",
                 fontsize=10.5)
    fig.tight_layout()
    save(fig, "figure2_efforts.png")


def figure_3():
    """Hazard rate and belief over time, mixed revelation, rho = 0.15."""
    hazard, belief = table("fig3_hazard.txt"), table("fig3_belief.txt")
    deadline = number("fig3_deadline")
    fig, (left, right) = plt.subplots(1, 2, figsize=(7.6, 3.2))

    left.plot(hazard["t"], hazard["g"], color=BLUE, label="hazard rate of revealing")
    left.set_ylim(0, 0.4)
    left.set_ylabel("hazard rate")
    left.set_title("(a) hazard rate of revealing")

    right.plot(belief["t"], belief["p"], color=BLUE, label="belief")
    right.set_ylim(0, 0.16)
    right.set_ylabel("belief p")
    right.set_title("(b) belief about the rival")
    for ax in (left, right):
        ax.axvline(deadline, color=GREY, linewidth=0.8, linestyle=":")
        ax.set_xlim(0, 1.5)
        ax.set_xticks([0, 0.5, deadline, 1.5])
        ax.set_xticklabels(["0", "0.5", f"T\n{deadline:.3f}", "1.5"])
        ax.set_xlabel("time t")
    fig.suptitle("Figure 3: mixed revelation over time, rho = 0.15", fontsize=10.5)
    fig.tight_layout()
    save(fig, "figure3_mixed_revelation.png")


def figure_4(rho_n, rho_i):
    """The deadline T and the probability of revelation as functions of rho."""
    deadline, probability = table("fig4_deadline.txt"), table("fig4_probability.txt")
    fig, (left, right) = plt.subplots(1, 2, figsize=(7.6, 3.4))

    # T = 0 up to rho_N; the file starts at rho = 0, the panel at 0.09.
    left.plot(deadline["rho"], deadline["T"], color=BLUE, label="deadline T")
    top = 6.6
    left.plot([rho_i, 0.19], [6.0, 6.0], color=BLUE, linestyle="--",
              label="no deadline (instant revelation)")
    left.text((rho_i + 0.19) / 2, 6.0, "infinite", ha="center", va="bottom",
              fontsize=8.5)
    left.set_ylim(0, top)
    left.set_ylabel("deadline T")
    left.set_title("(a) deadline of the mixing phase")
    left.legend(loc="upper left")

    right.plot(probability["rho"], probability["P_either"], color=BLUE,
               label="P_either: either firm reveals")
    right.plot(probability["rho"], probability["P_one"], color=ORANGE, linestyle="--",
               label="P_one: one given firm reveals")
    right.set_ylim(0, 1.05)
    right.set_ylabel("probability of revelation")
    right.set_title("(b) probability of revelation")
    right.legend(loc="upper left", fontsize=8)
    for ax in (left, right):
        ax.set_xlim(0.09, 0.19)
        threshold_ticks(ax, rho_n, rho_i)
        ax.set_xlabel("research difficulty rho")
    fig.suptitle("Figure 4: deadline and probability of revelation", fontsize=10.5)
    fig.tight_layout()
    save(fig, "figure4_deadline_probability.png")


def figure_5(rho_n, rho_i):
    """Expected time to patent and joint profits relative to complete information."""
    new = table("ET_patent.txt")
    fig, (left, right) = plt.subplots(1, 2, figsize=(7.6, 3.4))
    for ax, kind, title in ((left, "ET", "(a) expected time to patent"),
                            (right, "v0", "(b) joint expected profits")):
        ax.axhline(1.0, color=GREY, linestyle="--", linewidth=1.2,
                   label="complete information (= 1)")
        ax.plot(new["r"], new[f"{kind}_privacy"] / new[f"{kind}_mandatory"], color=BLUE,
                linestyle=":", linewidth=2.1, label="private information")
        ax.plot(new["r"], new[f"{kind}_voluntary"] / new[f"{kind}_mandatory"], color=ORANGE,
                linewidth=3.0, alpha=0.6, label="optional revelation")
        ax.set_xlim(0, 0.4)
        threshold_ticks(ax, rho_n, rho_i, extra=(0, 0.3, 0.4))
        ax.set_xlabel("research difficulty rho")
        ax.set_title(title)
    left.set_ylabel("relative to complete information")
    handles, labels = left.get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", bbox_to_anchor=(0.5, 0.0), ncol=3,
               handlelength=2.6)
    fig.suptitle("Figure 5: welfare relative to complete information", fontsize=10.5)
    fig.tight_layout()
    save(fig, "figure5_welfare.png")


def main():
    rho_n = number("fig4_fig5_rho_N")
    rho_i = number("fig4_fig5_rho_I")
    figure_1()
    figure_2()
    figure_3()
    figure_4(rho_n, rho_i)
    figure_5(rho_n, rho_i)
    equilibrium_types(rho_n, rho_i)


if __name__ == "__main__":
    main()
