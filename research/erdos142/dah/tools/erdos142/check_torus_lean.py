"""Build and audit the three-term integer bound and the longer circle lifts."""

import os
from argparse import ArgumentParser
from pathlib import Path
from shutil import which
from subprocess import check_output, run
from tempfile import TemporaryDirectory


MODULES = (
    "TorusBlock", "TorusWeighted", "TorusProduct", "TorusWider", "TorusTransfer", "TorusGrid", "TorusPacking", "TorusIntegerBound",
    "TorusAsymptotic", "FourTorus", "IntervalLifts",
)
THEOREMS = (
    "Erdos142Torus.linear_gap_height",
    "Erdos142Torus.area_optimized",
    "Erdos142Torus.weighted_height_range",
    "Erdos142Torus.weighted_midpoint",
    "Erdos142TorusProduct.triangle_lift",
    "Erdos142TorusProduct.terminal_pair",
    "Erdos142TorusProduct.endpoint_sum",
    "Erdos142TorusProduct.low_sheet_growth",
    "Erdos142TorusProduct.effective_area_bounds",
    "Erdos142TorusWider.high_lift",
    "Erdos142TorusWider.high_deficits",
    "Erdos142TorusWider.lower_growth",
    "Erdos142TorusWider.upper_growth",
    "Erdos142Grid.torus_grid_lower",
    "Erdos142Packing.certified_roth_lower",
    "Erdos142Integer.roth_lower",
    "Erdos142Integer.explicit_lower",
    "Erdos142Integer.strict_constant",
    "Erdos142FourTorus.four_height",
    "Erdos142FourTorus.five_lift",
    "Erdos142FourTorus.six_point_obstruction",
    "Erdos142FourTorus.two_arc_length_bound",
    "Erdos142Interval.real_lift",
)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=Path("open-math-agents/.oma/formal-conjectures"))
    parser.add_argument("--lake", type=Path)
    args = parser.parse_args()
    project = args.project.resolve()
    source = Path(__file__).resolve().parent
    env = os.environ.copy()
    local_elan = project.parent / "elan"
    lake = args.lake or which("lake")
    if lake is None:
        lake = local_elan / "bin/lake"
        env["ELAN_HOME"] = str(local_elan)
        env["PATH"] = os.pathsep.join((str(local_elan / "bin"), env["PATH"]))
    prefix = [str(lake), "env"]
    lean = check_output(prefix + ["which", "lean"], cwd=project, env=env, text=True).strip()
    search = check_output(prefix + ["printenv", "LEAN_PATH"], cwd=project, env=env, text=True).strip()
    with TemporaryDirectory(prefix="erdos142-lean-") as output:
        env["LEAN_PATH"] = os.pathsep.join((output, search))
        for module in MODULES:
            print(f"Checking {module}", flush=True)
            command = [lean, "-DwarningAsError=true", "-R", str(source), "-o",
                       str(Path(output) / f"{module}.olean"), str(source / f"{module}.lean")]
            run(command, cwd=project, env=env, check=True)
        statements = ["import TorusAsymptotic", "import TorusWider", "import FourTorus", "import IntervalLifts",
                      *(f"#print axioms {name}" for name in THEOREMS)]
        audit = check_output([lean, "-DwarningAsError=true", "--stdin"], cwd=project, env=env,
                             input="\n".join(statements) + "\n", text=True)
        for name in THEOREMS:
            line = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if line not in audit.splitlines():
                raise SystemExit(f"Unexpected axiom audit for {name}\n{audit}")
        print(audit, end="")


if __name__ == "__main__":
    main()
