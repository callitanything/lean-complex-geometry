"""Reproduce the analytic germ modules from a pinned lean-SCV archive.

No upstream build scripts run. The digest covers the original bytes and names
of all files used, including the sources from which only part is retained.
"""

import argparse
import hashlib
from pathlib import Path
import re
import tarfile

REV = "8e67c93adb9342d922c06bf1fbe5301a98847c0e"
ROOT = Path(__file__).resolve().parents[2] / "vendor"
LIBRARIES = ("SeveralComplexVariables", "ComplexAnalysis", "ToMathlib")
IMPORT = re.compile(r"^(?:public +)?(?:meta +)?import +(?:all +)?([\w.]+)", re.M)
DIGEST = "45db4631322f9a42768aa4f6fe9a876ebf4d61610e658d3c4a8057147204dcc2"
LICENSE_HASH = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def port(name, data):
    """Replace the duplicate Osgood and analyticity proofs and update the Lean 4.37 API."""
    text = data.decode()
    if name == "SeveralComplexVariables.LocallyUniform":
        # Picard iteration only uses convergence of the functions.
        text = (text[:text.index("public import Mathlib.Analysis.Normed.Group.FunctionSeries")]
                + "public import Mathlib.Analysis.Calculus.Deriv.Pi\n"
                + "public import SeveralComplexVariables.Analyticity\n\n"
                + text[text.index("public section"):text.index("/-- A locally uniformly convergent sum")]
                + text[text.index("section FiniteDimensional"):text.index("/-- Locally uniform convergence of the Fréchet")]
                + "end FiniteDimensional\n")
        text = text.replace("  apply SeveralComplexVariables.analyticOnNhd_pi_of_analyticOnNhd_update hU hg",
                            "  intro y hy\n  apply hg.analyticAt_of_differentiableAt_update (hU.mem_nhds hy)")
        text = text.replace("(hlim'.differentiableOn hfdiff hV).analyticAt",
                            "(hlim'.differentiableOn hfdiff hV).differentiableAt")
    text = text.replace("public import SeveralComplexVariables.Analyticity",
                        "public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc")
    if name == "SeveralComplexVariables.IdentityPrinciple":
        text = text.replace("module\n", "module\n\npublic import Mathlib.Analysis.Analytic.Uniqueness")
    if name == "SeveralComplexVariables.WeierstrassDivision.Picard":
        text = text.replace("module\n", "module\n\npublic import Mathlib.Analysis.Calculus.FDeriv.Pow")
    if name == "SeveralComplexVariables.AnalyticGerm.Polynomial":
        text = text.replace("Polynomial.coeff r j", "r.coeff j")
    if name == "SeveralComplexVariables.AnalyticGerm.Noetherian":
        text = text.replace("RingEquiv.symm_symm]\n      rfl\n", "RingEquiv.symm_symm]\n")
    if name == "ToMathlib.Algebra.Polynomial.OfFn":
        text = text.replace("simp [coeff_add, coeff_X_pow, hi.ne,", "simp [coeff_X_pow, hi.ne,")
    text = text.rstrip() + "\n"
    if text != data.decode():
        text = "-- Adapted for Lean 4.37.0 and the existing TauCeti proofs. See vendor/README.md.\n" + text
    return text.encode()


def modules(archive):
    prefix = f"lean-SCV-{REV}/"
    originals = {}
    with tarfile.open(archive, "r|gz") as tar:
        for entry in tar:
            if entry.isfile() and entry.name.startswith(prefix):
                rel = entry.name[len(prefix):]
                if rel == "LICENSE" or rel.endswith(".lean"):
                    originals[rel] = tar.extractfile(entry).read()
    if sha(originals["LICENSE"]) != LICENSE_HASH:
        raise SystemExit("Unexpected license")
    selected = {ROOT / "LICENSE-lean-SCV": originals["LICENSE"]}
    hashes = {}
    todo = {"SeveralComplexVariables.AnalyticGerm.RelativePrimality"}
    while todo:
        name = todo.pop()
        if name in hashes:
            continue
        rel = name.replace(".", "/") + ".lean"
        src = originals[rel]
        hashes[name] = sha(src)
        patched = port(name, src)
        selected[ROOT / rel] = patched
        for dep in IMPORT.findall(patched.decode()):
            if dep.split(".")[0] in LIBRARIES:
                todo.add(dep)
            elif not (dep.startswith("Mathlib.") or
                      dep == "TauCeti.Analysis.Complex.CauchyIntegralPolydisc"):
                raise SystemExit(f"Unexpected import {dep}")
    listing = "".join(f"{k} {hashes[k]}\n" for k in sorted(hashes))
    if sha(listing.encode()) != DIGEST:
        raise SystemExit("Unexpected lean-SCV import graph or source bytes")
    return selected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--write", action="store_true", help="restore the selected sources")
    args = parser.parse_args()
    expected = modules(args.archive)
    if args.write:
        for path, data in expected.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    present = {ROOT / "LICENSE-lean-SCV"}
    for lib in LIBRARIES:
        present.update((ROOT / lib).rglob("*.lean"))
    changed = {p for p in expected if not p.is_file() or p.read_bytes() != expected[p]}
    if changed or present != set(expected):
        raise SystemExit("Unexpected files: " + ", ".join(
            str(p.relative_to(ROOT)) for p in sorted(changed | (present ^ set(expected)))))
    print(f"Verified {len(expected) - 1} lean-SCV modules and their license at {REV}.")


if __name__ == "__main__":
    main()
