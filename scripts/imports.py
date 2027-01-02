"""Bound how far a change to the public part of a module spreads through the core.

Lake rebuilds a file that begins with `module` when the public part of a module changes that the
file imports, directly or through `public import`. Edits of proofs and comments leave the public
part unchanged and rebuild one module. This script reads only the import lines. Without arguments
it prints the mean over all core modules. With module names it prints the count for each of them.
"""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CORE = "ComplexGeometry"
IMPORT = re.compile(r"^(public +)?(?:meta +)?import +(?:all +)?([\w.]+)", re.M)


def read_graph(root):
    """Map each core module, without the package root, to its direct imports within the core."""
    files = {".".join(p.relative_to(root).with_suffix("").parts): p for p in (root / CORE).rglob("*.lean")}
    graph = {}
    for name, path in files.items():
        source = path.read_text(encoding="utf-8")
        # A license notice may come first. Without `module` every import would be visible.
        first = re.search(r"^(module|(?:public +)?(?:meta +)?import)\b", source, re.M)
        if not first or first[1] != "module":
            raise ValueError(f"Expected `module` before the imports of {name}")
        graph[name] = [(bool(public), target) for public, target in IMPORT.findall(source)
                       if target.startswith(CORE + ".")]
        if missing := [target for _, target in graph[name] if target not in files]:
            raise ValueError(f"Missing imports in {name}: {missing}")
    return graph


def downstream(graph):
    """Count the other core modules rebuilt when the public part of each module changes."""
    names = sorted(graph)
    bit = {name: 1 << i for i, name in enumerate(names)}
    visible, state = {}, {}
    for start in names:
        stack = [(start, False)]
        while stack:
            name, ready = stack.pop()
            if ready:
                seen = bit[name]
                for public, target in graph[name]:
                    if public:
                        seen |= visible[target]
                visible[name], state[name] = seen, 2
            elif state.get(name) is None:
                state[name] = 1
                stack.append((name, True))
                for _, target in graph[name]:
                    if state.get(target) == 1:
                        raise ValueError(f"Import cycle through {target}")
                    if state.get(target) is None:
                        stack.append((target, False))
    counts = [0] * len(names)
    for name in names:
        read = 0
        for _, target in graph[name]:
            read |= visible[target]
        while read:
            low = read & -read
            counts[low.bit_length() - 1] += 1
            read ^= low
    return dict(zip(names, counts))


def check_imports(root=ROOT):
    counts = downstream(read_graph(root))
    mean = sum(counts.values()) / len(counts)
    limit = json.loads((root / "Tests/imports.json").read_text(encoding="utf-8"))["meanRebuiltLimit"]
    if type(limit) not in (int, float) or limit <= 0:
        raise ValueError(f"Invalid limit for rebuilt modules: {limit}")
    if mean > limit:
        raise ValueError(f"A public change rebuilds {mean:.1f} core modules on average, above {limit}. "
                         "Use `import` instead of `public import` for modules that only proofs need. "
                         "`lake shake` lists candidates. See \"Keep rebuilds small\" in CONTRIBUTING.md.")
    print(f"A public change rebuilds {mean:.1f} core modules on average. The limit is {limit}.")
    return mean


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="core modules to report instead of the check")
    args = parser.parse_args()
    if args.modules:
        result = downstream(read_graph(ROOT))
        for module in args.modules:
            print(result[module], module)
    else:
        check_imports()
