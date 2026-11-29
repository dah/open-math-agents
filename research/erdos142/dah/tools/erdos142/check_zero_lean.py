"""Build the finite witness or replay the complete uniform theorem with the collaborator's sources."""

from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
from shutil import copyfile, which
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import os
import re


def lean_environment(project):
    env = os.environ.copy()
    lake = which("lake")
    if lake is None:
        elan = project.parent / "elan"
        lake = str(elan / "bin/lake")
        env["ELAN_HOME"] = str(elan)
        env["PATH"] = os.pathsep.join((str(elan / "bin"), env["PATH"]))
    lean = check_output([lake, "env", "which", "lean"], cwd=project, env=env, text=True).strip()
    env["LEAN_PATH"] = check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=project, env=env, text=True).strip()
    return lean, env


def sources_for(target, libraries):
    available = {p.stem: p for folder in libraries for p in folder.glob("*.lean")}
    inputs = {}
    pending = {target}
    while pending:
        module = pending.pop()
        imports = set(re.findall(r"^import (\w+)$", available[module].read_text(), re.MULTILINE))
        inputs[module] = imports & available.keys()
        pending.update(inputs[module] - inputs.keys())
    return {k: available[k] for k in inputs}, TopologicalSorter(inputs)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=Path("open-math-agents/.oma/formal-conjectures"))
    parser.add_argument("--parent", type=Path, help="collaborator's wroblewski-proof source directory")
    parser.add_argument("--punctured", type=Path, help="collaborator's wroblewski-599-400 source directory")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if bool(args.parent) != bool(args.punctured) or args.jobs < 1:
        parser.error("Use both collaborator directories for the full theorem and at least one job.")
    libraries = [args.parent, args.punctured] if args.parent else []
    libraries.append(Path(__file__).resolve().parent)
    target = "ZeroFiberUniform" if args.parent else "ZeroFiberWitness"
    sources, graph = sources_for(target, libraries)
    expected = ["finite_witness", "gap_power"]
    if args.parent:
        expected.extend(["all_sizes", "one_based", "uniform_erdos142"])
    project = args.project.resolve()
    lean, env = lean_environment(project)
    graph.prepare()
    with TemporaryDirectory(prefix="erdos142-zero-") as tmp:
        folder = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join((tmp, env["LEAN_PATH"]))
        for source in sources.values():
            copyfile(source, folder / source.name)

        def check(module):
            warning_mode = "true" if module.startswith("ZeroFiber") else "false"
            result = run([lean, "-j1", f"-DwarningAsError={warning_mode}", f"--root={tmp}", "-o",
                          str(folder / f"{module}.olean"), str(folder / f"{module}.lean")],
                         cwd=project, env=env, text=True, capture_output=True)
            log = result.stdout + result.stderr
            if result.returncode or "sorryAx" in log:
                raise RuntimeError(f"{module}\n{log}")
            print(f"Checked {module}", flush=True)

        with ThreadPoolExecutor(args.jobs) as pool:
            active = {}
            while graph.is_active():
                for module in graph.get_ready():
                    active[pool.submit(check, module)] = module
                for job in wait(active, return_when=FIRST_COMPLETED).done:
                    job.result()
                    graph.done(active.pop(job))
        audit = "import " + target + "\n" + "\n".join("#print axioms Erdos142Zero." + n for n in expected)
        lines = check_output([lean, "--stdin"], input=audit, cwd=project, env=env, text=True).splitlines()
        for n in expected:
            prefix = f"'Erdos142Zero.{n}' "
            line = next(line for line in lines if line.startswith(prefix))
            detail = line.removeprefix(prefix)
            if detail != "does not depend on any axioms":
                match = re.fullmatch(r"depends on axioms: \[(.+)\]", detail)
                standard = {"propext", "Classical.choice", "Quot.sound"}
                if not match or not set(match[1].split(", ")) <= standard:
                    raise RuntimeError(f"Unexpected axioms for {n}: {line}")
            print(line)


if __name__ == "__main__":
    main()
