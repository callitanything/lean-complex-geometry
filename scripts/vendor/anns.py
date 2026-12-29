"""Verify or reproduce the ANNS sources for the complex geometry library.

Read the upstream tarball as data. Only the pinned source files are written.
The port narrows the umbrella Mathlib import and retains only the necessary comparison results.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import tarfile

REV = "113fc6c5c06e11cce6272a2432dfe3c3284423e9"
ROOT = Path(__file__).resolve().parents[2] / "vendor"
IMPORT = re.compile(r"^(?:public +)?(?:meta +)?import +(?:all +)?([\w.]+)", re.M)
DIGEST = "8d6e0227e07fc0f67eed7ad7e31c8e07616bf0e71faccc7399c586cb464702b9"
LICENSE_HASH = "b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1"

CHERN_ROOTS = ("ANNS.ChapterI.FlatSimplyConnectedGauge",
               "ANNS.ChapterII.FlatChernNatural", "ANNS.ChapterII.FlatChernTorsion")
CHERN_DIGEST = "e213175bcb4d5e43d36473b19115c41d0889c2a3f09c9408a4c44eae2445cca8"
EXTRA_IMPORTS = {
    "ANNS.ChapterI.SimplicialFunctionCochains": "Mathlib.Algebra.Category.ModuleCat.Basic",
    "ANNS.ChapterI.IntegralSimplicialFunctionCochains": "Mathlib.Algebra.Category.ModuleCat.Basic",
    "ANNS.ChapterI.UCTSingular": "Mathlib.LinearAlgebra.DirectSum.Basis",
}


def adapt_chern(name, data):
    original = src = data.decode()
    if name == "ANNS.ChapterI.GreeneOpenCells":
        # The comparison only needs the two lemmas on coordinates and closed faces.
        src = (src[:src.index("variable {M :")]
               + src[src.index("open SimplicialStars"):src.index("def apex (")]
               + "end Stars\n\nend ANNS.GreeneWu\n")
        src = src.replace("public import ANNS.ChapterI.GreeneCriterion\n", "")
        src = src.replace("open scoped ContDiff Manifold\n", "")
        src = src.replace("I.8.66 — from triangulations to the compact cover of Greene–Wu, Lemma 10",
                          "Two facts on coordinates and compact faces of a simplicial realization")
    if name == "ANNS.ChapterII.FlatChernTorsion":
        src = src.replace("import ANNS.ChapterII.FlatChernSmooth",
                          "import ANNS.ChapterII.FlatChernCriterion")
    if name in EXTRA_IMPORTS:
        src = src.replace("module\n", f"module\n\npublic import {EXTRA_IMPORTS[name]}\n", 1)
    src = re.sub(r"\bLinearEquiv\.coe_coe\b", "LinearEquiv.coe_toLinearMap", src)
    # The fixed Mathlib expresses divisibility by existence of preimages.
    src = re.sub(r"\bDivisibleBy ([MFG]) ℤ", r"IsDivisibleBy \1 ℕ", src)
    src = src.replace("Module.Baer.of_divisible", "Module.Baer.of_isDivisibleBy")
    if name in {"ANNS.ChapterI.SingularCohomologyScalars",
                "ANNS.ChapterI.SimplicialUniversalCoefficients"}:
        start = src.index("  div x k :=")
        src = (src[:start] + "  exists_div x k hk := by\n"
               "    refine ⟨(k : ℂ)⁻¹ • x,?_⟩\n"
               "    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,"
               "mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk),one_smul]"
               + src[src.index("\n\n", start):])
    if name == "ANNS.ChapterI.UCTTensor":
        src = src.replace("conv_lhs => arg 3; rw [← DivisibleBy.div_cancel y h]",
                          "obtain ⟨z,rfl⟩ := IsDivisibleBy.exists_div y h")
    src = re.sub(r"[ \t]+$", "", src, flags=re.MULTILINE).rstrip() + "\n"
    if src != original:
        src = "-- Adapted for Lean 4.37.0. See vendor/README.md and scripts/vendor/anns.py.\n" + src
    return src.encode()


def add_chern(files, selected):
    # Follow the narrowed imports but hash the original bytes, including shared modules.
    todo = set(CHERN_ROOTS)
    raw = {}
    while todo:
        name = todo.pop()
        if name in raw:
            continue
        raw[name] = files[name.replace(".", "/") + ".lean"]
        src = adapt_chern(name, raw[name])
        selected.setdefault(name, src)
        todo.update(dep for dep in IMPORT.findall(src.decode()) if dep.startswith("ANNS."))
    listing = "".join(f"{k} {sha(raw[k])}\n" for k in sorted(raw))
    if sha(listing.encode()) != CHERN_DIGEST:
        raise SystemExit("Unexpected ANNS Chern dependency graph or source bytes")


def sha(data):
    return hashlib.sha256(data).hexdigest()


# Additional imports for coordinate atlases, coefficient sheaves and their cohomology.
COMPARISON_ROOTS = (
    "ANNS.ChapterIII.CartanSerreScalars",
    "ANNS.ChapterIII.DualTransition",
    "ANNS.ChapterIII.HolomorphicOmega",
    "ANNS.ChapterIII.OkaManifoldAtlas",
)
COMPARISON_RAW = "609324f666dd22ffc235ee497a63bb6d4e266664fba454c221b582b78a3dc915"
COMPARISON_PORT = "8c782d78361fc0c6a0836898d8710183f5a67fe4d3be29b3fe4dd0f7cd6ec504"


def adapt_comparison(name, original, edits):
    # Each edit gives a one-based upstream line, the number of lines replaced,
    # and new text. Work backwards to preserve the upstream line numbers.
    lines = original.decode().splitlines(keepends=True)
    bound = len(lines)
    for line, count, replacement in reversed(edits):
        start = line - 1
        if not 0 <= start <= start + count <= bound:
            raise SystemExit(f"Invalid adaptation in {name} on line {line}")
        lines[start:start + count] = [replacement]
        bound = start
    text = re.sub(r"[ \t]+$", "", "".join(lines), flags=re.MULTILINE).rstrip() + "\n"
    if text.encode() != original:
        text = "-- Adapted for Lean 4.37.0. See vendor/README.md and scripts/vendor/anns.py.\n" + text
    return text.encode()


def add_comparison(files, selected):
    """Stop at previously checked modules so the shared adaptations are preserved."""
    port = Path(__file__).with_name("comparison-port.json")
    edits = json.loads(port.read_text(encoding="utf-8"))
    pending = set(COMPARISON_ROOTS)
    raw, output = {}, {}
    while pending:
        name = pending.pop()
        if name in selected or name in output:
            continue
        raw[name] = files[name.replace(".", "/") + ".lean"]
        source = adapt_comparison(name, raw[name], edits.get(name, []))
        output[name] = source
        for dep in IMPORT.findall(source.decode()):
            if dep.startswith("ANNS."):
                pending.add(dep)
            elif not dep.startswith(("Mathlib.", "Oka.")):
                raise SystemExit(f"Unexpected import in {name}: {dep}")
    if unused := edits.keys() - output.keys():
        raise SystemExit(f"Unused adaptations: {sorted(unused)}")
    for data, digest in ((raw, COMPARISON_RAW), (output, COMPARISON_PORT)):
        listing = "".join(f"{name} {sha(data[name])}\n" for name in sorted(data))
        if sha(listing.encode()) != digest:
            raise SystemExit("Unexpected ANNS comparison dependencies or source bytes")
    selected.update(output)


def modules(archive):
    prefix = f"anns-lean-{REV}/"
    with tarfile.open(archive, "r|gz") as tar:
        files = {}
        for entry in tar:
            if not entry.isfile() or not entry.name.startswith(prefix):
                continue
            rel = entry.name[len(prefix):]
            if rel == "LICENSE" or (rel.endswith(".lean") and
                    (rel.startswith(("ANNS/ChapterI/", "ANNS/ChapterII/", "ANNS/ChapterIII/"))
                     or rel == "ANNS/Foundations.lean")):
                files[rel] = tar.extractfile(entry).read()
    if sha(files["LICENSE"]) != LICENSE_HASH:
        raise SystemExit("Unexpected license")
    selected = {}
    imports = {"Mathlib.Geometry.Manifold.VectorBundle.Hom", "Mathlib.Geometry.Manifold.Instances.Icc"}
    # The path atlas has explicit imports independent of ANNS.Foundations.
    for root in ["EhresmannFibration", "MonoSimple", "MonoUniversal"]:
        todo = {"ANNS.ChapterI." + root}
        while todo:
            name = todo.pop()
            if name in selected:
                continue
            src = files[name.replace(".", "/") + ".lean"]
            selected[name] = src
            for dep in IMPORT.findall(src.decode()):
                if dep.startswith("Mathlib."):
                    if root == "EhresmannFibration":
                        imports.add(dep)
                elif dep != "Mathlib":
                    todo.add(dep)
    listing = "".join(f"{k} {sha(selected[k])}\n" for k in sorted(selected))
    if sha(listing.encode()) != DIGEST:
        raise SystemExit("Unexpected ANNS dependency graph or source bytes")
    header = "-- Adapted for Lean 4.37.0 by narrowing the Mathlib import.\n"
    header += "".join(f"public import {name}\n" for name in sorted(imports))
    selected["ANNS.Foundations"] = selected["ANNS.Foundations"].replace(
        b"public import Mathlib\n", header.encode())
    module = "ANNS.ChapterI.FlowContinuity"
    selected[module] = b"-- Adapted for Lean 4.37.0 by using the new name for Nonneg.property.\n" + (
        selected[module].replace(b"mem_closedBall_self r.property", b"mem_closedBall_self r.val_nonneg"))
    for suffix in ("FaithfulTransport", "FlatMonodromy", "FlatTransport", "MonodromyNaturality"):
        name = "ANNS.ChapterI." + suffix
        src = selected[name].decode()
        src = src.replace("hp.liftPath γ e", "hp.liftPath γ.toContinuousMap e")
        src = src.replace("hp.liftPath_lifts _ _ _", "hp.liftPath_lifts γ.toContinuousMap _ _")
        selected[name] = ("-- Adapted for Lean 4.37.0 by passing the underlying continuous map.\n"
                          + src).encode()
    add_chern(files, selected)
    add_comparison(files, selected)
    return {ROOT / "LICENSE-ANNS": files["LICENSE"],
            **{ROOT / (k.replace(".", "/") + ".lean"): v for k, v in selected.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--write", action="store_true", help="replace the selected files")
    args = parser.parse_args()
    expected = modules(args.archive)
    if args.write:
        for path, data in expected.items():
            if path.is_file() and path.read_bytes() == data:
                continue
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    present = set((ROOT / "ANNS").rglob("*.lean")) | {ROOT / "LICENSE-ANNS"}
    changed = {path for path in expected if not path.is_file() or path.read_bytes() != expected[path]}
    if changed or present != set(expected):
        raise SystemExit("Unexpected files: " + ", ".join(
            str(p.relative_to(ROOT)) for p in sorted(changed | (present ^ set(expected)))))
    print(f"Verified {len(expected) - 1} ANNS modules and their license at {REV}.")


if __name__ == "__main__":
    main()
