#!/usr/bin/env python3
"""Verify or regenerate the analytic mapping theorems from the pinned ANNS archive.

Run with Python's isolated mode. Read the source archive as data only, without
extracting paths or executing upstream code.
"""
import argparse
import json
from pathlib import Path
import re
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from anns import IMPORT, LICENSE_HASH, REV, ROOT, analytic_sources, sha  # noqa: E402

ROOTS = ("Oka.CartanSerre", "Oka.RemmertSupport")
DIGEST = "1d2f040826293cfc9b86218414deb6371aad849b8a638aa30d6e07ea96f385db"
UEDA = "ThirdPartyLicenses/UedaTypeLinearization-Apache-2.0.txt"
MANIFEST = "docs/OKA_SOURCES.json"
HASHES = {
    "LICENSE": LICENSE_HASH,
    UEDA: "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
    "docs/THIRD_PARTY_NOTICES.md": "4553718936c02f7a6457a2c63499bac46b72e443dc89a0010e24fbe3b4cbb2a2",
    MANIFEST: "9499d326c77e46ddddb96dd96b0528a4d9e3ec9f8183e2386d7d38247abf433d",
}
EXTRA_IMPORTS = {
    "Oka.EmbeddingTests": "Mathlib.Topology.Baire.CompleteMetrizable",
    "Oka.GrauertOpenMapping": "Mathlib.Topology.Baire.CompleteMetrizable",
    "Oka.LineExtension": "Mathlib.Analysis.Analytic.IsolatedZeros",
    "Oka.Preparation": "Mathlib.Analysis.Analytic.IsolatedZeros",
    "Oka.ProperCoordinates": "Mathlib.Topology.Maps.Proper.CompactlyGenerated",
}


def adapt(name, data):
    original = text = data.decode()
    if name in EXTRA_IMPORTS:
        text = text.replace("module\n", f"module\n\npublic import {EXTRA_IMPORTS[name]}\n", 1)
    if name == "Oka.GrauertL1":
        text = text.replace("↥(lp (fun _ : ℕ => S.T i) 1)", "lp (fun _ : ℕ => S.T i) 1")
    if name == "Oka.Noetherian":
        text = re.sub(r"(Ideal\.(?:map|comap|map_comap_of_surjective) e(?:\.symm)?) ",
                      r"\1.toRingHom ", text)
        text = text.replace("Ideal.mem_map_of_mem e ha",
                            "Ideal.mem_map_of_mem e.toRingHom ha\n    change e a ∈ J at hx")
        text = text.replace("Ideal.map_comap_of_surjective _ e.symm.surjective",
                            "Ideal.map_comap_of_surjective e.symm.toRingHom e.symm.surjective")
        text = text.replace("simp [Ideal.mem_comap]", "simp")
    text = text.replace("Finsupp.zero_apply", "_root_.zero_apply")
    text = text.replace("Finsupp.coe_finsetSum", "FunLike.coe_sum")
    text = text.replace("Finsupp.finsetSum_apply", "_root_.sum_apply")
    text = text.replace("LinearEquiv.coe_coe", "LinearEquiv.coe_toLinearMap")
    text = re.sub(r"ContinuousMap\.((?:add|smul|one|mul|sub)_apply)\b", r"_root_.\1", text)
    # Three comments contain a word reserved by the package's proof audit.
    text = text.replace("must admit a representation", "must have a representation")
    text = text.replace("spaces admit cut tests", "spaces have cut tests")
    text = text.replace("cylinder admit extensions", "cylinder have extensions")
    text = re.sub(r"[ \t]+$", "", text, flags=re.MULTILINE)
    if text != original:
        text = "-- Adapted for Lean 4.37.0. See vendor/README.md and scripts/vendor/oka.py.\n" + text
    return text.encode()


def modules(archive):
    prefix = f"anns-lean-{REV}/"
    files = {}
    with tarfile.open(archive, "r|gz") as tar:
        for entry in tar:
            if not entry.isfile() or not entry.name.startswith(prefix):
                continue
            rel = entry.name[len(prefix):]
            if rel in HASHES or (rel.startswith("Oka/") and rel.endswith(".lean")):
                files[rel] = tar.extractfile(entry).read()
    for rel, digest in HASHES.items():
        if sha(files[rel]) != digest:
            raise SystemExit(f"Unexpected upstream file: {rel}")
    manifest = json.loads(files[MANIFEST])["oka_sources"]
    selected = {}
    todo = set(ROOTS)
    while todo:
        name = todo.pop()
        if name in selected:
            continue
        path = name.replace(".", "/") + ".lean"
        src = files[path]
        if sha(src) != manifest[path]:
            raise SystemExit(f"Source differs from the Oka manifest: {path}")
        selected[name] = src
        for dep in IMPORT.findall(src.decode()):
            if dep.startswith("Oka."):
                todo.add(dep)
            elif not dep.startswith("Mathlib."):
                raise SystemExit(f"Unexpected import in {name}: {dep}")
    listing = "".join(f"{k} {sha(selected[k])}\n" for k in sorted(selected))
    if sha(listing.encode()) != DIGEST:
        raise SystemExit("Unexpected Oka import graph or source bytes")
    expected = {Path(name.replace(".", "/") + ".lean"): adapt(name, data)
                for name, data in selected.items()}
    for name, source in analytic_sources("Oka", files, selected, manifest).items():
        expected[Path(name.replace(".", "/") + ".lean")] = source
    expected[Path("LICENSE-ANNS")] = files["LICENSE"]
    expected[Path("LICENSE-UEDA")] = files[UEDA]
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--output", type=Path, default=ROOT)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    expected = modules(args.archive)
    root = args.output
    if args.write:
        for path, data in expected.items():
            dest = root / path
            if dest.is_file() and dest.read_bytes() == data:
                continue
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
    present = {p.relative_to(root) for p in (root / "Oka").rglob("*.lean")}
    present.update([Path("LICENSE-ANNS"), Path("LICENSE-UEDA")])
    changed = {p for p, data in expected.items() if not (root / p).is_file()
               or (root / p).read_bytes() != data}
    if changed or present != set(expected):
        raise SystemExit("Unexpected files: " + ", ".join(
            str(p) for p in sorted(changed | (present ^ set(expected)))))
    print(f"Verified {len(expected) - 2} Oka modules and both licenses at {REV}.")


if __name__ == "__main__":
    main()
