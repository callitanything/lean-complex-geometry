"""Audit the named interface and the definitions used in its statements.

Run this after the build. Use --snapshot to print a candidate for review,
first for the optional package and then for the core. No files are modified.
"""

import argparse
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

CORE = "ComplexGeometry"
HRR = "ComplexGeometryHRR"
FLAGS = ("coordinate", "derivableInstance", "letBinding", "shortVendorName",
         "splitting", "undocumented", "unusedArgument", "unusedData")
UNKNOWN = {"name", "instance", "binder", "typeHash", "reason"}
EXCLUDED = {"foreignOwner", "duplicate", "internalOrPrivate", "otherKind", "reserved", "generatedUnranged"}
FIELDS = {"name", "module", "kind", "line", "endLine", "deps", "flags", "binders", "coreDeps",
          "shortVendorNames"}
EXTRA_IMPORTS = ("import ComplexGeometryHRR\nimport ComplexGeometryHRR.LineExamples\n"
                 "import ComplexGeometryHRR.NumericalHRRExamples\n")

# Pin each reviewed assumption independently of the editable diagnostics.
# A resolved search can be removed without changing any other entry.
REVIEWED_TIMEOUTS = frozenset({
    "509238e182e3dfba9aa78a7ba7e9423dbb9db5a7f590da8df044197a6f302d21",
    "27ef97ca72329f29da5175e5a2fcdf8f4f89445f87d995559cae0bdedadd198e",
    "dbd5221f3ed47596b7faceeb8f99e56d65ab82c176fff496733253da86921e96",
    "77b7e0437501c8d1c478dbb22cfe30bb94e23551216a3811238726ab6b3a342b",
    "d97690679636957616f3bf8e9cb2cfd4100327fc7a18372bc975db457c0d1adf",
    "53c88d3efd55d2b183bd36300ce169ca71e5e88c5f4e31507fc2bef324144f8d",
    "e74f6a36b0224fdb3ed60ba772e002010e383ab7d1507e85fe5b80dbd1db02d8",
    "7918418a141d334c92c88e508d67334b30fb55b5562700e400fee61b370cdfa4",
    "0508e3cdca1e75f093a390474a06fe6ee7f7643020060ce20fbe10cfed060d5b",
    "8bb7f765c7e61523222cb0fd9c2ac6b742a64eaf6ada0b94a492faaf087a5dce",
    "df7d55fa4aff9cd1d0e077c1a3afab08b0d4c8786293ceb887b48b5abda491dd",
    "80f60ed517734f55e36269f8b4215463d676e8feb210b6ac1034def2fcd854f0",
    "e3b1277d461e940ebe921e53be74cc1cd26377f2a9cd9ba83d5bbe9e9edabbf8",
    "ae56a0d6b304248677639718042695ca569f1a1711f610798ebf652de41213e0",
    "c7b90c5ac236814b9750887444468f64de6b43a2a31a188907f727142e02018b",
    "43859e35d32fe6c4149814573be30a7ea976d6e87ffef24578c75c77a53397e0",
    "5c5ede0ebd1c84e0cb1c4a0dfb3a28e9199eb91975755c65860a21b86420d66a",
    "ca41baccd138b7bf2ad8fa065de4037fdbc2f8aa5e766a5a0399ddf0049ebba1",
    "83bc0ef636066749f32fc008640b97f2611d12b23eeeddf61b5b25b46ef55350",
    "75f7e16fb707a8934a2c212bd7e4bad78e5b5cd864f7fb438f5a923eefd043f2",
    "1182d8cabcf161f8d66238f77139cf250f3a41dc6ebf5652f268af2bb9ae5eff",
    "88060df97a85e3019cb44f0548fea397f92ea18c7f0fcf4081762ddbee18242c",
})


def names(values, label, *, ordered=False):
    if (not isinstance(values, list) or any(type(v) is not str or not v or v.strip() != v
                                           or "\n" in v for v in values)
            or len(set(values)) != len(values) or (ordered and values != sorted(values))):
        raise ValueError(f"Invalid or duplicate names in {label}")
    return set(values)


def read_roots(path):
    roots = names(path.read_text(encoding="utf-8").splitlines(), path, ordered=True)
    if not roots:
        raise ValueError(f"Empty public interface in {path}")
    return roots


def unique_object(items):
    data = dict(items)
    if len(items) != len(data):
        raise ValueError("Duplicate JSON key")
    return data


def unknown_key(item):
    """Name a specific class assumption, preserving the reported type and its binder."""
    if (type(item) is not dict or item.keys() != UNKNOWN or
            type(item["binder"]) is not int or item["binder"] < 0 or
            any(not isinstance(item[k], str) or not item[k].strip()
                for k in ("name", "instance", "typeHash")) or
            not re.fullmatch(r"[0-9]+", item["typeHash"]) or
            item["reason"] != "typeclass heartbeat timeout"):
        raise ValueError(f"Invalid unresolved instance search: {item}")
    return item["name"], item["binder"]


def assumption_digest(row):
    canonical = json.dumps(row, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def check_unknown(root, records, public, *, hrr):
    # Review these entries separately. A routine snapshot update cannot
    # authorize an extra timeout or conceal one by changing the roots.
    found = sorted((u for r in records.values() for u in r.get("unknown", [])), key=unknown_key)
    for item in found:
        if item["name"] in public:
            raise ValueError(f"Unresolved public assumption: {item}")
    expected = [] if hrr else json.loads(
        (root / "Tests/interface-unresolved.json").read_text(encoding="utf-8"),
        object_pairs_hook=unique_object)
    if type(expected) is not list:
        raise ValueError("Expected a list of unresolved internal assumptions")
    keys = [unknown_key(row) for row in expected]
    if keys != sorted(set(keys)):
        raise ValueError("Unsorted or repeated unresolved assumption")
    for row in expected:
        if assumption_digest(row) not in REVIEWED_TIMEOUTS:
            raise ValueError(f"Unreviewed assumption in timeout list: {row}")
    if found != expected:
        new = [u for u in found if u not in expected]
        stale = [u for u in expected if u not in found]
        raise ValueError(f"Unresolved internal assumptions: new {new}, remove {stale}")
    if found:
        print(f"Unresolved internal instance searches: {len(found)} (see Tests/interface-unresolved.json)",
              file=sys.stderr)


def read_exceptions(root):
    """Map each approved short name to the declarations it is approved for, or to None for all."""
    path = root / "Tests/interface-exceptions.json"
    rows = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
    if (type(rows) is not list or any(type(r) is not dict or r.keys() - {"declarations"} != {"name", "reason"}
            or type(r["reason"]) is not str or not r["reason"].strip() for r in rows)):
        raise ValueError("Expected a name, a reason and optional declarations for each approved short name")
    names([r["name"] for r in rows], path, ordered=True)
    allowed = {}
    for row in rows:
        scope = row.get("declarations")
        if "declarations" in row and not names(scope, row["name"], ordered=True):
            raise ValueError(f"Empty list of declarations for {row['name']}")
        allowed[row["name"]] = None if "declarations" not in row else frozenset(scope)
    return allowed


def approved(allowed, short, name):
    return short in allowed and (allowed[short] is None or name in allowed[short])


def apply_exceptions(records, allowed):
    """Drop the finding only when every short name in the statement is approved for the declaration."""
    for name, item in records.items():
        short = item["shortVendorNames"]
        if short and all(approved(allowed, k, name) for k in short):
            item["flags"].remove("shortVendorName")


def check_exceptions(records, public, allowed):
    """Require a use of every approval, in each declaration to which it is limited."""
    used = {(k, name) for name in public for k in records[name]["shortVendorNames"]}
    for short, scope in allowed.items():
        stale = ([name for name in sorted(scope) if (short, name) not in used] if scope is not None
                 else [] if any(k == short for k, _ in used) else ["any public statement"])
        if stale:
            raise ValueError(f"Approved short name {short} not used in {stale}")


def source_modules(root, library):
    files = [root / (library + ".lean"), *(root / library).rglob("*.lean")]
    return {".".join(p.relative_to(root).with_suffix("").parts) for p in files}


def parse(output, library, expected_modules=None):
    records = {}
    total = None
    modules = None
    excluded = None
    unknown_total = None
    unknown = {}
    for line in output.splitlines():
        if line.startswith("iface-unknown-total ") and unknown_total is None and total is None:
            unknown_total = int(line.removeprefix("iface-unknown-total "))
            continue
        if line.startswith("iface-unknown ") and total is None:
            item = json.loads(line.removeprefix("iface-unknown "), object_pairs_hook=unique_object)
            key = unknown_key(item)
            if key in unknown:
                raise ValueError(f"Repeated unresolved assumption {key}")
            unknown[key] = item
            continue
        if line.startswith("iface-modules ") and modules is None and total is None:
            modules = names(json.loads(line.removeprefix("iface-modules ")), "module inventory")
            continue
        if line.startswith("iface-excluded ") and excluded is None and total is None:
            excluded = json.loads(line.removeprefix("iface-excluded "), object_pairs_hook=unique_object)
            if (type(excluded) is not dict or excluded.keys() != EXCLUDED | {"scanned"}
                    or any(type(n) is not int or n < 0 for n in excluded.values())):
                raise ValueError("Invalid interface exclusion counts")
            continue
        if line.startswith("iface-total ") and total is None:
            total = int(line.removeprefix("iface-total "))
            continue
        if not line.startswith("iface ") or total is not None:
            raise ValueError(f"Unexpected interface output: {line[:500]}")
        item = json.loads(line.removeprefix("iface "), object_pairs_hook=unique_object)
        if type(item) is not dict or set(item) != FIELDS:
            raise ValueError(f"Invalid interface record: {line[:500]}")
        name, module = item["name"], item["module"]
        names([name], library)
        if (name in records or not isinstance(module, str) or module.partition(".")[0] != library
                or not re.fullmatch(r"[\w]+(?:\.[\w]+)*", module)
                or item["kind"] not in ("theorem", "field", "definition", "inductive")
                or any(type(item[k]) is not int for k in ("line", "endLine"))
                or not 0 < item["line"] <= item["endLine"]):
            raise ValueError(f"Invalid or repeated declaration {name}")
        if not isinstance(item["binders"], list) or any(not isinstance(k, str) for k in item["binders"]):
            raise ValueError(f"Invalid binders for {name}")
        local = names(item["deps"], name)
        core = names(item["coreDeps"], name)
        if (library == CORE and core) or local & core:
            raise ValueError(f"Invalid dependency ownership in {name}")
        if names(item["flags"], name) - set(FLAGS):
            raise ValueError(f"Unknown flag for {name}")
        short = names(item["shortVendorNames"], name)
        if bool(short) != ("shortVendorName" in item["flags"]):
            raise ValueError(f"Inconsistent short vendored names for {name}")
        records[name] = item
    if not records or total != len(records):
        raise ValueError(f"Incomplete {library} inventory: expected {total}, received {len(records)}")
    if unknown_total != len(unknown):
        raise ValueError(f"Incomplete unresolved assumption inventory: {unknown_total} vs {len(unknown)}")
    for (name, _), detail in unknown.items():
        if name not in records:
            raise ValueError(f"Unresolved assumption in missing declaration {name}")
        records[name].setdefault("unknown", []).append(detail)
    if not excluded or excluded["scanned"] != total + sum(excluded[k] for k in EXCLUDED):
        raise ValueError("Incomplete accounting of declaration exclusions")
    if not modules or any(r["module"] not in modules for r in records.values()):
        raise ValueError("Incomplete module inventory")
    if expected_modules is not None and modules != expected_modules:
        raise ValueError(f"Interface modules differ from source: {sorted(expected_modules ^ modules)}")
    return records


# letI may disappear during elaboration. Mask strings, quoted names, and
# nested comments while keeping source offsets and line breaks intact.
LITERAL = re.compile(r"(?<![\w'])'(?:\\(?:u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|.)|[^'\\\n])'|"
                     r'/-|--[^\n]*|"(?:(?:\\.)|[^"\\])*"|«[^»]*»')
COMMENT = re.compile(r"/-|-/")
BINDING = re.compile(r"(?<![\w'.])letI?(?![\w'!?])")
TOKEN = re.compile(BINDING.pattern + r"|(?<![\w'.])(?:match|where|haveI?|suffices)(?![\w'!?])|:=|"
                   r"[(){}\[\]⟨⟩⦃⦄]|^[ \t]*\|(?=[^|\n]*=>)", re.M)
COMMAND = re.compile(r"^[ \t]*(?:(?:noncomputable|public|private|meta) +)*"
                     r"(section|namespace|end|variable)\b", re.M)
OPEN = "([{⟨⦃"
CLOSE = ")]}⟩⦄"


def mask_literals(source):
    output, start = [], 0
    while match := LITERAL.search(source, start):
        output.append(source[start:match.start()])
        start = match.end()
        if match[0] == "/-":
            level = 1
            while level:
                marker = COMMENT.search(source, start)
                if not marker:
                    raise ValueError("Unclosed block comment")
                level += 1 if marker[0] == "/-" else -1
                start = marker.end()
        output.append(re.sub(r"[^\n]", " ", source[match.start():start]))
    return "".join(output) + source[start:]


def has_binding(code, name):
    """Inspect a masked declaration, stopping before its proof."""
    depth = 0
    match_seen = False
    assignments = 0
    for match in TOKEN.finditer(code):
        word = match[0].strip()
        if word in ("let", "letI"):
            return True
        if depth == 0:
            if word in ("have", "haveI", "suffices"):
                assignments += 1
            if word == ":=" and assignments:
                assignments -= 1
                continue
            if word in (":=", "where") or (word == "|" and not match_seen):
                return False
            if word == "match":
                match_seen = True
        if word in OPEN:
            depth += 1
        elif word in CLOSE:
            depth -= 1
            if depth < 0:
                break
    raise ValueError(f"Cannot locate the end of the statement of {name}")


def variable_bindings(code, start):
    """Return section variable names whose types contain a binding."""
    result = set()
    while True:
        while start < len(code) and code[start].isspace():
            start += 1
        if start >= len(code) or code[start] not in OPEN:
            return result, bool(re.match(r"in\b", code[start:start + 3]))
        depth = 1
        end = start + 1
        while depth and end < len(code):
            depth += (code[end] in OPEN) - (code[end] in CLOSE)
            end += 1
        if depth:
            raise ValueError("Unclosed variable binder")
        binder = code[start + 1:end - 1]
        if BINDING.search(binder):
            ids, sep, _ = binder.partition(":")
            if not sep or not re.fullmatch(r"[\w'\s]+", ids) or not ids.strip():
                raise ValueError(f"Unrecognized variable with a let binding: {binder}")
            result.update(ids.split())
        start = end


def uses_section_binding(header, binders, scopes):
    candidates = set(binders).intersection(set().union(*scopes))
    if not candidates:
        return False
    # An explicitly bound argument can shadow a section variable. Restrict
    # this search to the declaration's top-level binders, before its result.
    depth = 0
    for i, char in enumerate(header):
        if not depth and char == ":":
            break
        if char in OPEN:
            if not depth and (ids := re.match(r"([\w'\s]+):", header[i + 1:])):
                candidates.difference_update(ids[1].split())
            depth += 1
        elif char in CLOSE:
            depth -= 1
    return bool(candidates)


def inspect_sources(root, records):
    modules = defaultdict(list)
    for item in records.values():
        modules[item["module"]].append(item)
    for module, items in modules.items():
        path = root / (module.replace(".", "/") + ".lean")
        code = mask_literals(path.read_text(encoding="utf-8"))
        lines = code.split("\n")
        scopes = [set()]
        once = set()
        previous = None
        commands = iter(COMMAND.finditer(code))
        next_command = next(commands, None)
        for item in sorted(items, key=lambda row: row["line"]):
            name = item["name"]
            if item["endLine"] > len(lines):
                raise ValueError(f"Invalid source range for {name}")
            if previous != item["line"]:
                once.clear()
                previous = item["line"]
            while next_command and code.count("\n", 0, next_command.start()) < item["line"]:
                op = next_command[1]
                if op == "variable":
                    ids, temporary = variable_bindings(code, next_command.end())
                    (once if temporary else scopes[-1]).update(ids)
                elif op == "end":
                    if len(scopes) > 1:
                        scopes.pop()
                else:
                    scopes.append(set())
                next_command = next(commands, None)
            if item["kind"] not in ("theorem", "field"):
                continue
            header = "\n".join(lines[item["line"] - 1:item["endLine"]])
            # Proposition-valued projections have no proof in their field
            # declaration. Generated extensionality lemmas may have only
            # the generating attribute as their entire source range.
            if item["kind"] == "field":
                # Some projection ranges end with the field name. Include
                # continuation lines of the type, up to the next field.
                first = lines[item["line"] - 1]
                indent = len(first) - len(first.lstrip())
                end = item["endLine"]
                while end < len(lines):
                    line = lines[end]
                    if line.strip() and len(line) - len(line.lstrip()) <= indent:
                        break
                    end += 1
                header = "\n".join(lines[item["line"] - 1:end]) + " :="
            elif (item["line"] == item["endLine"] and
                  ((name.endswith("_assoc") and
                    re.fullmatch(r"@\[reassoc(?:\s*\(attr\s*:=\s*\w+\))?\]", header.strip())) or
                   (header.strip() == "@[ext]" and name.endswith((".ext", ".ext_iff"))) or
                   (name.endswith(".ext_iff") and
                    re.match(r"\s*@\[ext\]\s+theorem\s+ext\b", header)))):
                continue
            if (has_binding(header, name) or
                    uses_section_binding(header, item["binders"], [*scopes, once])):
                if "letBinding" not in item["flags"]:
                    item["flags"].append("letBinding")


def summarize(records, roots, *, hrr=False):
    missing = roots - records.keys()
    if missing:
        raise ValueError(f"Missing interface declarations: {sorted(missing)}")
    for name, item in records.items():
        if item["coreDeps"] and not hrr:
            raise ValueError(f"Unexpected external dependency in {name}")
        for dep in item["deps"]:
            if dep not in records or records[dep]["kind"] not in ("definition", "inductive"):
                raise ValueError(f"Missing definition in the type of {name}: {dep}")
    public, external = set(roots), set()
    pending = list(public)
    while pending:
        item = records[pending.pop()]
        external.update(item["coreDeps"])
        for dep in item["deps"]:
            if dep not in public:
                public.add(dep)
                pending.append(dep)
    findings = {key: [] for key in FLAGS}
    counts = dict.fromkeys(FLAGS, 0)
    for name in sorted(records):
        for key in records[name]["flags"]:
            if name in public:
                findings[key].append(name)
            else:
                counts[key] += 1
    result = {"public": {name: records[name]["kind"] for name in sorted(public)},
              "findings": findings, "internalLimits": counts}
    if hrr:
        result["coreDependencies"] = sorted(external)
    return result


def load_snapshot(root):
    path = root / "Tests/interface.json"
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)


def compare(expected, actual, *, strict=False):
    # Reports have no visibility count. check_visible compares it after the separate probe.
    if type(expected) is dict:
        expected = {key: value for key, value in expected.items() if key != "visibleInternal"}
    if type(expected) is not dict or expected.keys() != actual.keys():
        raise ValueError("Unexpected interface snapshot fields")
    errors = []
    public = expected["public"]
    if type(public) is not dict:
        raise ValueError("Expected a public declaration inventory")
    for name in sorted(public.keys() | actual["public"].keys()):
        old, new = public.get(name), actual["public"].get(name)
        if old != new or old is None:
            errors.append(f"Public declaration {name}: {old} -> {new}")
    if "coreDependencies" in actual:
        old = names(expected["coreDependencies"], "core dependencies", ordered=True)
        new = set(actual["coreDependencies"])
        if old != new:
            errors.append(f"Core dependencies: added {sorted(new - old)}, removed {sorted(old - new)}")
    for key in ("findings", "internalLimits"):
        if type(expected[key]) is not dict or set(expected[key]) != set(FLAGS):
            raise ValueError(f"Unexpected rules in {key}")
    for key in FLAGS:
        old = names(expected["findings"][key], key, ordered=True)
        new = set(actual["findings"][key])
        if new != old:
            errors.append(f"{key}: added {sorted(new - old)}, removed {sorted(old - new)}")
        if strict and new:
            errors.append(f"Unresolved {key}: {sorted(new)}")
        limit, count = expected["internalLimits"][key], actual["internalLimits"][key]
        if type(limit) is not int or count > limit:
            errors.append(f"Internal {key}: {count} exceeds {limit}")
    if errors:
        raise ValueError("\n".join(errors))


def environment(hrr):
    env = os.environ.copy()
    if hrr:
        env.setdefault("LEAN_NUM_THREADS", "3")
    return env


def collect(root, *, hrr):
    library = HRR if hrr else CORE
    script = "Tests/Interface.lean"
    source = None
    if hrr:
        source = EXTRA_IMPORTS + (root.parent / script).read_text(encoding="utf-8")
    cmd = ["lake", "env", "lean", "--stdin" if hrr else script]
    result = subprocess.run(cmd, cwd=root, text=True, input=source, capture_output=True,
                            env={**environment(hrr), "CG_INTERFACE_ROOT": library})
    if result.stderr:
        print(result.stderr, file=sys.stderr, end="")
    if result.returncode or result.stderr.strip():
        print("\n".join(line for line in result.stdout.splitlines()
                        if not line.startswith("iface ")), file=sys.stderr)
        raise SystemExit(f"Failed {library} interface inspection (exit {result.returncode})")
    records = parse(result.stdout, library, source_modules(root, library))
    inspect_sources(root, records)
    apply_exceptions(records, read_exceptions(root.parent if hrr else root))
    return records


# A user's file begins with `module`, so names reached only through a private import are absent.
PROBE = r"""
set_option maxHeartbeats 2000000 in
run_cmd do
  let some path ← IO.getEnv "CG_VISIBILITY_LIST" | throwError "missing name list"
  let xs ← IO.FS.lines path
  for s in xs do
    let n := s.toName
    unless n.toString == s do throwError "unexpected name {s}"
    let resolutions ← Lean.resolveGlobalName n false
    if resolutions.contains (n, []) then
      IO.println s!"visible {s}"
    else
      IO.println s!"absent {s}"
"""


def visible_names(root, imports, requested, label):
    """Return the requested names that a user of the given imports can resolve."""
    header = "module\nimport Lean\n" + "".join(f"import {m}\n" for m in sorted(imports))
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "names.txt"
        path.write_text("".join(n + "\n" for n in sorted(requested)), encoding="utf-8")
        job = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root, input=header + PROBE,
                             env={**environment(root.name == "hrr"), "CG_VISIBILITY_LIST": str(path)},
                             capture_output=True, text=True)
    rows = {}
    for line in job.stdout.splitlines():
        status, _, name = line.partition(" ")
        if status not in {"visible", "absent"} or name in rows:
            raise ValueError(f"{label} unexpected response {line}")
        rows[name] = status == "visible"
    if job.returncode or job.stderr.strip() or rows.keys() != set(requested):
        raise ValueError(f"{label} incomplete response {job.returncode} {job.stderr}")
    return {name for name, present in rows.items() if present}


def count_visible_internal(root, records, public, *, hrr):
    """Count the unselected names that the root import exposes, and require every selected name."""
    library = HRR if hrr else CORE
    seen = visible_names(root, {library}, records.keys(), library)
    if public - seen:
        raise ValueError(f"Selected names not visible from {library}: {sorted(public - seen)}")
    return len(seen - public)


def check_visible(limit, count):
    if type(limit) is not int or limit < 0:
        raise ValueError(f"Invalid limit for visible internal names: {limit}")
    if count > limit:
        raise ValueError(f"Visible internal names: {count} exceeds {limit}. "
                         "Make new helpers private or import their module without `public`.")
    if count < limit:
        raise ValueError(f"Visible internal names: {count} is below {limit}. "
                         f"Lower visibleInternal to {count} in Tests/interface.json.")


def require_build(root, *, hrr):
    # A standalone invocation cannot assume the imported artifacts match
    # the source ranges. The full check builds these targets itself.
    targets = ([HRR, f"+{HRR}.LineExamples", f"+{HRR}.NumericalHRRExamples",
                f"+{CORE}", "+ANNS.ChapterI.MonoUniversal"] if hrr else [])
    subprocess.run(["lake", "build", "--no-build", *targets], cwd=root,
                   env=environment(hrr), stdout=sys.stderr, check=True)


def check_interface(root, *, hrr=False, snapshot=False, strict=False):
    roots = read_roots(root / "Tests/interface.txt")
    # The core check needs no optional build. Its additional roots are
    # rederived and checked by the optional package, which imports the core.
    if not hrr:
        external = load_snapshot(root / "hrr")["coreDependencies"]
        roots.update(names(external, "HRR core dependencies", ordered=True))
    records = collect(root, hrr=hrr)
    report = summarize(records, roots, hrr=hrr)
    check_unknown(root, records, report["public"], hrr=hrr)
    if not hrr:
        check_exceptions(records, report["public"], read_exceptions(root))
    visible = count_visible_internal(root, records, report["public"].keys(), hrr=hrr)
    if snapshot:
        # Updating public findings must never reset the internal ceilings.
        if (root / "Tests/interface.json").exists():
            old = load_snapshot(root)
            limits = old["internalLimits"]
            compare({**report, "internalLimits": limits}, report)
            report["internalLimits"] = limits
            # A snapshot may lower the count but never raise it.
            check_visible(min(visible, old["visibleInternal"]), visible)
        report["visibleInternal"] = visible
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return
    if hrr:
        core = load_snapshot(root.parent)["public"]
        missing = {name for name in report["coreDependencies"]
                   if core.get(name) not in ("definition", "inductive")}
        if missing:
            raise ValueError(f"Missing core interface dependencies: {sorted(missing)}")
    baseline = load_snapshot(root)
    compare(baseline, report, strict=strict)
    check_visible(baseline.get("visibleInternal"), visible)
    n = len(report["public"])
    print(f"{HRR if hrr else CORE} interface: {n} public, {len(records) - n} internal, {visible} of them visible.")
    for key in FLAGS:
        print(f"  {key}: {len(report['findings'][key])} public, {report['internalLimits'][key]} internal")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hrr", action="store_true", help="check the optional package")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--snapshot", action="store_true", help="print a proposed baseline")
    mode.add_argument("--strict", action="store_true", help="require zero public findings")
    args = parser.parse_args()
    core = Path(__file__).resolve().parents[1]
    root = core / "hrr" if args.hrr else core
    require_build(root, hrr=args.hrr)
    check_interface(root, hrr=args.hrr,
                    snapshot=args.snapshot, strict=args.strict)
