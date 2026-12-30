"""Cache names for the optional workspace. Lake still validates all build traces."""

from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
CONFIG = ("lean-toolchain", "lake-manifest.json", "hrr/lakefile.toml", "hrr/lake-manifest.json")
SOURCE = "hrr/vendor/SOURCE.txt"
PINS = (*CONFIG, "lakefile.toml", SOURCE, "hrr/lean-toolchain")
IMPORT = re.compile(rb"^(?:public +)?(?:meta +)?import +(?:all +)?([\w.]+)", re.M)


def sources(root):
    """Only the local libraries. Exclude build outputs, tests and installed dependencies."""
    for name in PINS:
        yield name, (root / name).read_bytes()
    for base in ("ComplexGeometry", "vendor", "hrr/ComplexGeometryHRR"):
        folder = root / base
        for path in folder.rglob("*.lean"):
            yield path.relative_to(root).as_posix(), path.read_bytes()
        entry = folder.with_suffix(".lean")
        if entry.is_file():
            yield entry.relative_to(root).as_posix(), entry.read_bytes()


def project_inputs(files):
    """An import estimate for reuse only. An approximate match cannot skip a check."""
    todo = [p for p in files if p == "hrr/ComplexGeometryHRR.lean"
            or (p.startswith("hrr/ComplexGeometryHRR/") and p.endswith(".lean"))]
    seen = set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        for module in IMPORT.findall(files[path]):
            name = module.decode().replace(".", "/") + ".lean"
            for candidate in (name, "vendor/" + name):
                if candidate in files:
                    todo.append(candidate)
    return seen


def keys(files):
    def digest(paths):
        return sha256(b"".join(sha256(files[p]).digest() for p in paths)).hexdigest()

    # The verified order of the original hashFiles inputs is significant.
    prefix = f"index-{digest(CONFIG)}-"
    port = prefix + digest([SOURCE]) + "-"
    project = sha256()
    for path in sorted(project_inputs(files) | {"lakefile.toml"}):
        project.update(path.encode() + b"\0")
        project.update(sha256(files[path]).digest())
    result = {"key": port + project.hexdigest(), "port": port, "prefix": prefix}

    # One migration from the index-only package, with the same pins, port and index options.
    target = digest(sorted((*CONFIG, "lakefile.toml", SOURCE)))
    if (target == "8f159ba88c5d8b2ce1b74ce06100d1120f58c645ec29fcbad937df42d0d5a0b2"
            and files["hrr/lean-toolchain"] == files["lean-toolchain"]):
        result["previous"] = (
            "index-63575395908c34529169e8b18fc9e25163da6a66ef22da98ffda98bd19a40279-"
            "3b1806039f307598937a62f03e2ab2b11e845c43a6f35b721e6a0f580697dd4a")
    return result


if __name__ == "__main__":
    for name, key in keys(dict(sources(ROOT))).items():
        print(f"{name}={key}")
