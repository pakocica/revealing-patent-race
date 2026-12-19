"""Compare the regenerated data with the data of the paper's figures.

Run:  python compare_with_paper.py           (after make_tables.py; exit code 1
                                             if a difference exceeds its tolerance)
      python compare_with_paper.py --save    (also writes output/comparison_report.txt)

paper_tables/ holds the data files from which the paper's figures were drawn,
and, in the files typed_*.txt, the numbers that are typed into the figure
source.  output/tables/ holds the same data as computed by this package, row
for row on the same grid.  For every file and column the report gives the
largest absolute difference, the row at which it occurs and the tolerance
for that column (TOLERANCES below).  The script ends with exit code 1 if a
difference exceeds its tolerance.  The two documented differences (the row
rho = 0 of complete_info.txt and the column P_either against the printed
probability panel of Figure 4) are reported and do not count as failures.
"""

import sys
from pathlib import Path

import numpy as np

from make_tables import OUTPUT, PAPER_TABLES, read_table

LINE = "{:<28} {:<14} {:>5}  {:>10}  {:>9}  {:>22}  {:>18}  {:>18}  {}"

# Largest accepted difference, by file and column.  Each tolerance is a few
# times the difference found, which in turn reflects the accuracy of the
# paper's own computation (see the README, "Comparison with the paper's data"):
# 1e-12 where the paper's values are exact up to rounding, 1e-6 to 5e-5 for
# data the paper obtained with an implicit ODE solver at relative tolerance
# 1e-9, 1e-3 for times and expected times that the paper's computation
# evaluates on a fixed time grid.
TOLERANCES = {
    "complete_info.txt": 1e-12,
    "pp01.txt": {"p": 1e-12, "y1_hat": 1e-12, None: 1e-6},
    "pp01_L.txt": {"T_L": 0.0, "p_L": 5e-5, "e1SS": 1e-12, "e0SS": 1e-12, "pSS": 1e-12,
                   "v1SS": 1e-12, "v0SS": 1e-12, None: 1e-5},
    "1p01.txt": {"pB": 0.0, None: 1e-6},
    "fig3_belief.txt": {"t": 1e-3, "p": 1e-9},
    "fig3_hazard.txt": {"t": 1e-3, "g": 1e-9},
    "fig4_deadline.txt": 2e-4,
    "fig4_probability.txt": {"P_one": 5e-3},
    "ET_patent.txt": {"ET_voluntary": 1e-3, "ET_one_rev": 2e-5, "ET_privacy": 5e-9,
                      "v0_privacy": 5e-10, "v0_voluntary": 5e-10, None: 1e-10},
    # typed to four digits: half a unit of the last digit
    "figure_numbers.txt": {"fig3_deadline": 5e-5, "fig3_final_belief": 1e-9, None: 5e-5},
    "whichEQ.txt": 1e-7,
    "page14.txt": 1e-7,
    "mixing_field_quiver.txt": 2e-5,
    "mixing_field_nullclines.txt": 5e-6,
    "mixing_field_trajectory.txt": 1e-8,
}


def tolerance(name, column):
    value = TOLERANCES[name]
    if isinstance(value, dict):
        return value.get(column, value.get(None))
    return value


def read_numbers(path):
    """A file of "quantity value" lines as a dictionary."""
    with open(path) as handle:
        next(handle)
        return {name: float(value) for name, value in
                (line.split() for line in handle if line.strip())}


class Comparison:
    def __init__(self):
        self.lines = [LINE.format("file", "column", "rows", "largest", "tolerance", "at",
                                  "paper", "this package", "").rstrip(),
                      LINE.format("", "", "", "difference", "", "", "", "", "").rstrip(),
                      "-" * 140]
        self.compared = 0
        self.exceeded = []

    def note(self, text=""):
        self.lines.append(text)

    def check(self, name, column, difference):
        """Compare a difference with its tolerance; returns the mark printed."""
        limit = tolerance(name, column)
        self.compared += 1
        if difference > limit:
            self.exceeded.append(f"{name} {column}")
            return limit, "EXCEEDS"
        return limit, ""

    def columns(self, name, paper, own, key, rows=slice(None), names=None,
                own_names=None, documented=False):
        """Compare columns of two tables over the given rows.

        `key` is the column that identifies a row in the report; `names` are
        the columns of the paper's table to compare (default: all), and
        `own_names` the corresponding columns of this package's table.
        A `documented` difference is reported without a tolerance.
        """
        names = list(paper) if names is None else names
        own_names = names if own_names is None else own_names
        for column, own_column in zip(names, own_names):
            theirs, ours = paper[column][rows], own[own_column][rows]
            difference = np.abs(ours - theirs)
            worst = int(np.argmax(difference))
            label = column if column == own_column else f"{column}/{own_column}"
            if documented:
                limit, mark = "-", "documented difference"
            else:
                limit, mark = self.check(name, own_column, difference[worst])
                limit = f"{limit:.0e}"
            self.lines.append(LINE.format(
                name, label, len(theirs), f"{difference[worst]:.2e}", limit,
                f"{key} = {own[key][rows][worst]:.9g}",
                f"{theirs[worst]:.12g}", f"{ours[worst]:.12g}", mark).rstrip())

    def text(self):
        if self.exceeded:
            footer = (f"\n{self.compared} comparisons, {len(self.exceeded)} exceed their "
                      "tolerance: " + ", ".join(self.exceeded))
        else:
            footer = f"\n{self.compared} comparisons, all within their tolerance"
        return "\n".join(self.lines) + "\n" + footer


def reverse(table):
    return {name: column[::-1] for name, column in table.items()}


def run():
    c = Comparison()

    def tables(paper_name, own_name=None):
        return (read_table(PAPER_TABLES / paper_name),
                read_table(OUTPUT / (own_name or paper_name)))

    c.note("Figure S1 (complete information), rows with rho > 0")
    paper, own = tables("complete_info.txt")
    c.columns("complete_info.txt", paper, own, "r", rows=slice(1, None))
    c.note("  row rho = 0 (documented difference): the paper's file has "
           f"e00 = {paper['e00'][0]:g} and v00 = {paper['v00'][0]:.9f};")
    c.note("  this package gives the limit of the")
    c.note(f"  equilibrium for rho -> 0, e00 = {own['e00'][0]:.9f} and "
           f"v00 = {own['v00'][0]:.9f}.  The other six columns of that row differ")
    others = [n for n in paper if n not in ("r", "e00", "v00")]
    largest = max(abs(paper[n][0] - own[n][0]) for n in others)
    limit, mark = c.check("complete_info.txt", "row rho = 0, other columns", largest)
    c.note(f"  by at most {largest:.1e} (tolerance {limit:.0e}) {mark}".rstrip() + ".")

    c.note()
    c.note("Figures 2 and S2 (private information, rho = 0.1)")
    paper, own = tables("pp01.txt")
    c.columns("pp01.txt", paper, own, "p")
    c.note("Figure 1 (private information over time, rho = 0.1)")
    paper, own = tables("pp01_L.txt")
    c.columns("pp01_L.txt", paper, own, "T_L")
    c.note("Figure 2 (one firm known to have a breakthrough, rho = 0.1)")
    paper, own = tables("1p01.txt")
    c.columns("1p01.txt", paper, own, "pB")

    c.note()
    c.note("Figure 3 (mixed revelation over time, rho = 0.15); the paper's numbers "
           "are typed into the figure source")
    paper, own = tables("typed_fig3_belief.txt", "fig3_belief.txt")
    c.columns("fig3_belief.txt", paper, own, "p")
    paper, own = tables("typed_fig3_hazard.txt", "fig3_hazard.txt")
    paper = reverse(paper)
    c.columns("fig3_hazard.txt", paper, own, "t", rows=slice(0, -2))
    c.note(f"  after the deadline the hazard rate is 0; the figure draws it at "
           f"{paper['g'][-1]:g}, the file of this package has {own['g'][-1]:g}.")

    c.note()
    c.note("Figure 4, left (deadline T), points with rho_N < rho < rho_I")
    paper, own = tables("typed_fig4_deadline.txt", "fig4_deadline.txt")
    c.columns("fig4_deadline.txt", paper, own, "rho", rows=slice(2, None), names=["T"])
    c.note(f"  for rho <= rho_N the deadline is 0; the figure draws it at "
           f"{paper['T'][0]:g}, the file of this package has {own['T'][0]:g}.")

    c.note()
    c.note("Figure 4, right (probability of revelation), points with "
           "rho_N < rho < rho_I")
    paper, own = tables("typed_fig4_probability.txt", "fig4_probability.txt")
    paper = reverse(paper)
    inside = slice(2, -2)
    c.note("  P_either: probability that either firm reveals before a patent "
           "(formula of Section 7.4)")
    c.note("  P_one:    probability that one given firm reveals before it patents "
           "(the formula without the two factors 2)")
    c.columns("fig4_probability.txt", paper, own, "rho", rows=inside,
              names=["P"], own_names=["P_either"], documented=True)
    c.columns("fig4_probability.txt", paper, own, "rho", rows=inside,
              names=["P"], own_names=["P_one"])
    printed = paper["P"][inside]
    distance_one = np.max(np.abs(own["P_one"][inside] - printed))
    distance_either = np.max(np.abs(own["P_either"][inside] - printed))
    closer, other = (("P_one", "P_either") if distance_one < distance_either
                     else ("P_either", "P_one"))
    ratio = own["P_either"][inside] / printed
    c.note(f"  The values of the printed panel agree with the column {closer} to within "
           f"{min(distance_one, distance_either):.1e};")
    c.note(f"  the column {other} differs from them by up to "
           f"{max(distance_one, distance_either):.2f}.  P_either is between "
           f"{ratio.min():.3f} and {ratio.max():.3f} times the printed value.")
    c.note("  All points of the panel:")
    c.note("        rho      printed     P_one   P_either")
    for rho, shown, one, either in zip(own["rho"][inside], printed,
                                         own["P_one"][inside],
                                         own["P_either"][inside]):
        c.note(f"  {rho:.6f}   {shown:.6f}  {one:.6f}   {either:.6f}")
    c.note(f"  for rho <= rho_N the probability is 0; the figure draws it at "
           f"{paper['P'][0]:g}, the file of this package has {own['P_either'][0]:g}.")

    c.note()
    c.note("Figure 5 (welfare)")
    paper, own = tables("ET_patent.txt")
    c.columns("ET_patent.txt", paper, own, "r")

    c.note()
    c.note("Single numbers typed into the figures")
    paper = read_numbers(PAPER_TABLES / "typed_numbers.txt")
    own = read_numbers(OUTPUT / "figure_numbers.txt")
    for name, typed in paper.items():
        difference = abs(own[name] - typed)
        limit, mark = c.check("figure_numbers.txt", name, difference)
        c.lines.append(LINE.format("figure_numbers.txt", "", 1, f"{difference:.2e}",
                                   f"{limit:.0e}", name[:22], f"{typed:.12g}",
                                   f"{own[name]:.12g}", mark).rstrip())

    c.note()
    c.note("Data of pages of the figure file that the paper does not include")
    paper, own = tables("whichEQ.txt")
    c.columns("whichEQ.txt", paper, own, "r")
    paper, own = tables("typed_page14.txt", "page14.txt")
    c.columns("page14.txt", paper, own, "rho")
    for name, key in (("mixing_field_quiver.txt", "p"),
                      ("mixing_field_nullclines.txt", "p"),
                      ("mixing_field_trajectory.txt", "p")):
        paper, own = tables(name)
        c.columns(name, paper, own, key)
    return c


def main():
    comparison = run()
    text = comparison.text()
    print(text)
    if "--save" in sys.argv:
        (Path(__file__).parent / "output" / "comparison_report.txt").write_text(
            text + "\n")
    sys.exit(1 if comparison.exceeded else 0)


if __name__ == "__main__":
    main()
