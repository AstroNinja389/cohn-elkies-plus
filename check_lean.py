"""Rebuild the Lean modules in an empty directory using an existing installation."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LIB = ROOT / "lean"
MODULES = (
    "Amplification", "Gram", "Ordering", "ShortClosing", "GaussianCS",
    "FiniteEnergy", "Obstruction", "Incidence", "DualTail", "Projection",
    "ShellChoice", "Exceptional", "Classes",
)
REVISION = "0c200c9b54fe785fbaeea52be8f47c60245788bc"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, env=None):
    proc = subprocess.run(args, cwd=LIB, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
    if proc.returncode:
        raise SystemExit(proc.stdout)
    return proc.stdout.strip()


def check(lean, project, modules):
    cache = project.resolve() / ".lake" / "packages"
    mathlib = cache / "mathlib"
    libdir = Path(".lake/build/lib/lean")
    if not (mathlib / libdir / "Mathlib").is_dir():
        raise SystemExit("Expected a project with Mathlib already built in .lake/packages.")
    actual = run("git", "-C", str(mathlib), "rev-parse", "HEAD")
    if actual != REVISION:
        raise SystemExit("Expected Mathlib " + REVISION + ", got " + actual)
    print("Mathlib", actual)
    version = run(lean, "--version")
    if "4.37.0-rc2" not in version:
        raise SystemExit("Expected Lean 4.37.0-rc2, got " + version)
    print(version)
    libs = [str(p / libdir) for p in sorted(cache.iterdir()) if (p / libdir).is_dir()]
    total = 0
    with tempfile.TemporaryDirectory(prefix=".replay-", dir=ROOT) as out:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([out] + libs))
        for module in modules:
            src = LIB / (module + ".lean")
            data = src.read_bytes()
            print("Checking", src.name, "SHA256", hashlib.sha256(data).hexdigest(), flush=True)
            report = run(lean, "-j2", "-R", str(LIB), "-o", str(Path(out) / (module + ".olean")),
                         str(src), env=env)
            expected = len(re.findall(rb"(?m)^#print axioms ", data))
            if "sorryAx" in report or "declaration uses 'sorry'" in report:
                raise SystemExit(report)
            rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report)
            if not expected or len(rows) != expected:
                raise SystemExit("Unexpected number of axiom reports for " + src.name + "\n" + report)
            for name, axioms in rows:
                deps = {a.strip() for a in axioms.split(",") if a.strip()}
                if deps - ALLOWED:
                    raise SystemExit("Unexpected axiom in " + name + ": " + axioms)
                print(name, "[" + ", ".join(sorted(deps)) + "]")
            total += len(rows)
    print("Passed:", len(modules), "modules,", total, "axiom reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True, help="Path to the installed Lean executable")
    parser.add_argument("--mathlib-project", type=Path, required=True, help="Root of a built Lake project")
    parser.add_argument("--part", choices=("short", "quantitative", "all"), default="all")
    args = parser.parse_args()
    selected = (() if args.part == "quantitative" else MODULES)
    if args.part != "short":
        selected += ("Quantitative",)
    check(str(args.lean.resolve()), args.mathlib_project, selected)
