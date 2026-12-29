"""Summarize check stages and the slowest local modules in an Actions build."""

from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from libraries import LIBRARIES  # noqa: E402

BUILT = re.compile(r"\[\d+/\d+\] (?:Built|Building) ([\w.']+) \((\d+(?:\.\d+)?)(ms|s)\)")
STAGE = re.compile(r"^check-stage (\w+) (started|(?:passed|failed) \d+(?:\.\d+)?s)$", re.M)
AUDIT = re.compile(r"^Checked (\d+) declarations in (\d+) modules and (\d+) named axiom reports\.", re.M)
SHOWN = 20


def main(path):
    log = Path(path).read_text(errors="replace")
    print("## Lean check\n")
    stages = dict(STAGE.findall(log))
    if stages:
        print("| Stage | Result | Seconds |\n| --- | --- | ---: |")
        for name, event in stages.items():
            status, _, seconds = event.partition(" ")
            if status == "started":
                status = "no final report"
            print(f"| {name} | {status} | {seconds.removesuffix('s')} |")
        print()
    if audit := AUDIT.search(log):
        print(f"Audited {audit[1]} declarations in {audit[2]} modules "
              f"with {audit[3]} named axiom reports.\n")

    # Cache tool targets and native compilation jobs can appear in the same log.
    times = {}
    for module, value, unit in BUILT.findall(log):
        if module.partition(".")[0] in LIBRARIES:
            times[module] = float(value) / (1000 if unit == "ms" else 1)
    if completed := re.search(r"Build completed successfully \((\d+) jobs\)", log):
        print(f"Lake completed {completed[1]} jobs. ", end="")
    elif progress := re.findall(r"\[(\d+)/(\d+)\]", log):
        done, total = progress[-1]
        print(f"Last reported Lake job was {done} of {total}. ", end="")
    print(f"Lake reported times for {len(times)} local modules "
          f"({sum(times.values()) / 60:.1f} minutes summed across jobs).\n")
    if times:
        print("| Slowest modules | Seconds |\n| --- | ---: |")
        for module, seconds in sorted(times.items(), key=lambda item: -item[1])[:SHOWN]:
            print(f"| `{module}` | {seconds:.1f} |")


if __name__ == "__main__":
    main(sys.argv[1])
