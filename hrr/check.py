"""Build and check the optional index and Riemann–Roch libraries in their Lake workspace."""

import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "scripts"))
import sources  # noqa: E402
sys.path.insert(0, str(ROOT.parent / "scripts"))
from interface import check_interface  # noqa: E402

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
    expected_dir = "../.lake/packages"
    if config.get("packagesDir") != expected_dir or local.get("packagesDir") != expected_dir:
        raise ValueError("The optional package must share the pinned core dependencies")
    if ([lib["name"] for lib in config["lean_lib"]] != ["AtiyahSinger", "ComplexGeometryHRR"]
            or config["defaultTargets"] != ["AtiyahSinger"]):
        raise ValueError("Unexpected optional Lake libraries or default targets")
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
            if not audit and ("Built AtiyahSinger." in line or "Built ComplexGeometryHRR" in line
                              or line.startswith("error:")):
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
        raise ValueError("Unexpected diagnostics in the optional axiom check")
    return output


def audit_modules(modules, report, test_name="Index"):
    checked = re.findall(r"^checked-module (\S+) (\d+)$", report, re.M)
    if sorted(name for name, _ in checked) != sorted(modules):
        raise ValueError("Compiled modules differ from the expected source inventory")
    test = (ROOT / f"Tests/{test_name}.lean").read_text(encoding="utf-8")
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


def hrr_inventory():
    """Check the project library and recover the exact core inventory beside it."""
    core = runpy.run_path(str(ROOT.parent / "check.py"))
    core_modules, mathlib = core["inventory"]()
    paths = sorted((ROOT / "ComplexGeometryHRR").rglob("*.lean"))
    paths.append(ROOT / "ComplexGeometryHRR.lean")
    tests = {p.relative_to(ROOT).as_posix() for p in (ROOT / "Tests").rglob("*.lean")}
    if tests != {"Tests/Index.lean", "Tests/HRR.lean"}:
        raise ValueError("Unexpected optional test inventory")
    names, deps = set(), set(mathlib)
    for path in [*paths, ROOT / "Tests/HRR.lean"]:
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"Expected a regular Lean file at {path}")
        source = path.read_text(encoding="utf-8")
        if core["PROHIBITED"].search(source):
            raise ValueError(f"Unchecked declaration in {path}")
        if re.search(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+all\s+", source, re.M):
            raise ValueError(f"Private import in {path}")
        if any(name.split(".", 1)[0] == "Tests" for name in core["IMPORT"].findall(source)):
            raise ValueError(f"Test dependency in {path}")
        deps.update(MATHLIB.findall(source))
        if path in paths:
            name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
            if name in names:
                raise ValueError(f"Duplicate HRR module {name}")
            names.add(name)
    return core_modules | names, sorted(deps)


def reuse_index():
    """Exit code 3 is the pinned Lake's request for a build."""
    print("Checking whether the restored index package is current", flush=True)
    probe = subprocess.run(["lake", "build", "--no-build", "AtiyahSinger"], cwd=ROOT,
                           env={"LEAN_NUM_THREADS": "3", **os.environ},
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if probe.returncode == 3:
        print("Lake requires an index build")
        return False
    if probe.returncode:
        print(probe.stdout, file=sys.stderr)
        raise SystemExit(probe.returncode)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="fetch Mathlib cache entries")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--part", type=int, choices=PARTS,
                      help="build one index stage; the last stage also checks HRR")
    mode.add_argument("--if-ready", type=Path, metavar="MARKER",
                      help="skip a stale index, create MARKER only after both checks pass")
    args = parser.parse_args()
    if args.if_ready and args.if_ready.exists():
        raise ValueError("Expected a fresh verification marker")
    index, mathlib = inventory()
    if args.part in {None, 3}:
        project, deps = hrr_inventory()
        mathlib = sorted(set(mathlib) | set(deps))
    if args.cache:
        run("exe", "cache", "get", *mathlib)
    if args.if_ready:
        if not reuse_index():
            return
    else:
        for part in ([args.part] if args.part else PARTS):
            for targets in PARTS[part]:
                run("build", *targets)
    if args.part in {None, 3}:
        audit = ("env", "lean", "-DwarningAsError=true", "-DautoImplicit=false")
        audit_modules(index, run(*audit, "Tests/Index.lean", audit=True))
        run("build", "ComplexGeometryHRR", "+ComplexGeometryHRR.LineExamples",
            "+ComplexGeometryHRR.NumericalHRRExamples", "+ComplexGeometry", "+ANNS.ChapterI.MonoUniversal")
        audit_modules(project | index, run(*audit, "Tests/HRR.lean", audit=True), "HRR")
        check_interface(ROOT, hrr=True)
        if args.if_ready:
            args.if_ready.touch(exist_ok=False)


if __name__ == "__main__":
    main()
