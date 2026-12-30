"""Build and check the optional index package with its own Lake workspace."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "scripts"))
import sources  # noqa: E402

# The intermediate targets keep independent memory-intensive modules apart.
# Lake follows their actual imports. An empty target list builds the whole
# library, including any new modules outside these dependency closures.
PARTS = {
    1: [
        [
            "+AtiyahSinger.Analysis.AssociatedSphereIndexAssembly",
            "+AtiyahSinger.Analysis.AssociatedTensorVerticalSobolevExtension",
            "+AtiyahSinger.Topology.ComplexThomCharacter",
            "+AtiyahSinger.Topology.ExteriorParityThomClass",
        ],
    ],
    2: [
        [
            "+AtiyahSinger.Analysis.AssociatedSphereGreenIndexSummary",
            "+AtiyahSinger.Geometry.FrameSpherePoleNormalization",
            "+AtiyahSinger.Analysis.AssociatedForwardJointReverseBound",
        ],
        ["+AtiyahSinger.Analysis.AssociatedSphereIndexAuxiliary"],
        ["+AtiyahSinger.Geometry.FrameSphereCotangentPoleComparison"],
    ],
    3: [
        ["+AtiyahSinger.Geometry.FrameSphereNormalBundle"],
        ["+AtiyahSinger.Analysis.AssociatedSphereCoefficientWitness"],
        [],
    ],
}
MATHLIB = re.compile(r"^(?:public +)?(?:meta +)?import +(?:all +)?(Mathlib\.[\w.]+)", re.M)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def inventory():
    if (ROOT / "lean-toolchain").read_bytes() != (ROOT.parent / "lean-toolchain").read_bytes():
        raise ValueError("The two packages require the same toolchain")
    core = json.loads((ROOT.parent / "lake-manifest.json").read_text())
    local = json.loads((ROOT / "lake-manifest.json").read_text())
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    if config["require"] != [{"name": "complex_geometry", "path": ".."}]:
        raise ValueError("Expected the core at the repository root")
    parent, = [p for p in local["packages"] if not p["inherited"]]
    if (parent["name"] != "complex_geometry" or parent["type"] != "path" or parent["dir"] != ".."
            or sorted([p for p in local["packages"] if p["inherited"]], key=lambda p: p["name"])
            != sorted([dict(p, inherited=True) for p in core["packages"]], key=lambda p: p["name"])):
        raise ValueError("The index manifest must inherit the pinned dependencies of the core")
    _, expected = sources.inventory()
    sources.verify(sources.VENDOR, expected, ["SOURCE.txt"])
    modules = set()
    mathlib = set()
    for path in sources.VENDOR.rglob("*.lean"):
        modules.add(".".join(path.relative_to(sources.VENDOR).with_suffix("").parts))
        mathlib.update(MATHLIB.findall(path.read_text(encoding="utf-8")))
    if not modules or not mathlib:
        raise ValueError("Empty source or Mathlib inventory")
    return modules, sorted(mathlib)


def run(*args, audit=False):
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "3")
    print("lake", *(args[:3] if args[0] == "exe" else args), flush=True)
    log = []
    with subprocess.Popen(["lake", *args], cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
        for line in proc.stdout:
            log.append(line)
            if not audit and ("Built AtiyahSinger." in line or line.startswith("error:")):
                print(line, end="", flush=True)
        status = proc.wait()
    output = "".join(log)
    if status or re.search(r"declaration uses .sorry.", output):
        print(output, file=sys.stderr)
        raise SystemExit(status or 1)
    warnings = sum(line.startswith("warning:") for line in log)
    if warnings:
        print(f"Lake emitted {warnings} warnings, including replayed diagnostics")
    if audit and warnings:
        raise ValueError("Unexpected diagnostics in the index test")
    return output


def audit_modules(modules, report):
    checked = re.findall(r"^checked-module (\S+) (\d+)$", report, re.M)
    if sorted(name for name, _ in checked) != sorted(modules):
        raise ValueError("Compiled modules differ from the vendored sources")
    test = (ROOT / "Tests/Index.lean").read_text(encoding="utf-8")
    requested = re.findall(r"^#print axioms (\S+)$", test, re.M)
    reports = re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", report)
    if (not requested or len(requested) != len(set(requested))
            or sorted(name for name, _ in reports) != sorted(requested)):
        raise ValueError("Missing or duplicate named axiom reports")
    for name, axioms in reports:
        if not {a.strip() for a in axioms.split(",") if a.strip()} <= ALLOWED:
            raise ValueError(f"Unapproved axiom in {name}")
        print(name, " ".join(axioms.split()))
    total = sum(int(size) for _, size in checked)
    print(f"Checked {len(checked)} modules, {total} declarations and {len(reports)} named reports")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="fetch Mathlib cache entries")
    parser.add_argument("--part", type=int, choices=PARTS,
                        help="run one CI job (1 or 2 builds a prefix, 3 completes and audits)")
    args = parser.parse_args()
    modules, mathlib = inventory()
    if args.cache:
        run("exe", "cache", "get", *mathlib)
    for part in ([args.part] if args.part else PARTS):
        for targets in PARTS[part]:
            run("build", *targets)
    if args.part in {None, 3}:
        result = run("env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                     "Tests/Index.lean", audit=True)
        audit_modules(modules, result)


if __name__ == "__main__":
    main()
