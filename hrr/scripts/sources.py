"""Verify the optional index library and reproduce it from a pinned archive."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
VENDOR = HERE.parent / "vendor"
REVISION = "687bb244144ef6153199ae953fc63610221267e4"
ARCHIVE = "d95531531e2a4fd8c2bf398abf05e6da7998ad1d866de58136c99f1be28b8c83"
INVENTORY = "204227ef133f8e2a4b1efe1e832af3a9a5a034dde2561e25cad6a4ed11e60ed1"
PATCH = "a146654debc41cc1bb5de26bdab926f30989d2d955725f8f8087b73b09ff352c"
LICENSE = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
LICENSES = {"LICENSE", "AtiyahSinger/Reuse/Poincare/LICENSE"}


def check_file(path, expected):
    if path.is_symlink() or not path.is_file() or sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"Missing or changed input: {path}")


def inventory():
    source = VENDOR / "SOURCE.txt"
    check_file(source, INVENTORY)
    check_file(HERE / "port.patch", PATCH)
    rows = source.read_text(encoding="utf-8").splitlines()
    if not rows[0].endswith("/" + REVISION):
        raise ValueError("Unexpected upstream revision")
    previous = {name: LICENSE for name in LICENSES}
    current = previous.copy()
    for row in rows[rows.index("status original_sha256 vendored_sha256 path") + 1:]:
        status, original, final, name = row.split()
        if (not re.fullmatch(r"AtiyahSinger/(?:\w+/)*\w+\.lean", name) or name in previous
                or (status == "unchanged") != (original == final)):
            raise ValueError(f"Unexpected entry: {name}")
        previous[name] = original
        current[name] = final
    return previous, current


def verify(root, expected, extras=()):
    paths = list(root.rglob("*"))
    names = {p.relative_to(root).as_posix() for p in paths if not p.is_dir()}
    if root.is_symlink() or any(p.is_symlink() for p in paths) or names != expected.keys() | set(extras):
        raise ValueError("Unexpected vendored file tree")
    for name, digest in expected.items():
        check_file(root / name, digest)


def reproduce(archive, dest, previous, current):
    check_file(archive, ARCHIVE)
    with tarfile.open(archive, "r|gz") as tar:
        for entry in tar:
            name = entry.name.partition("/")[2]
            if not entry.isfile():
                continue
            if Path(name).stem.upper() in {"LICENSE", "NOTICE"} and name not in LICENSES:
                raise ValueError(f"Review upstream notices in {name}")
            if name in previous:
                path = dest / name
                path.parent.mkdir(parents=True, exist_ok=True)
                with path.open("xb") as out:
                    out.write(tar.extractfile(entry).read())
    verify(dest, previous)
    # The patch omits context. Every preimage and result is checked byte for byte.
    subprocess.run(["git", "apply", "--unidiff-zero", str(HERE / "port.patch")],
                   check=True, cwd=dest)
    verify(dest, current)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, nargs="?",
                        help="reproduce the vendored files from the upstream tar.gz")
    args = parser.parse_args()
    previous, current = inventory()
    verify(VENDOR, current, ["SOURCE.txt"])
    count = len(current) - len(LICENSES)
    print(f"Verified {count} Lean files and both licenses")
    if args.archive:
        with TemporaryDirectory() as temp:
            reproduce(args.archive, Path(temp), previous, current)
        print(f"Reproduced {count} Lean files and both licenses")


if __name__ == "__main__":
    main()
