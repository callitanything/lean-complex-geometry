"""Print a Markdown summary of a Lake build log, with the slowest modules first."""

from pathlib import Path
import re
import sys

BUILT = re.compile(r"\[\d+/\d+\] (?:Built|Building) (\S+) \(([\d.]+)(ms|s)\)")
SHOWN = 20


def main(path):
    log = Path(path).read_text(errors="replace")
    times = {}
    for module, value, unit in BUILT.findall(log):
        times[module] = float(value) / (1000 if unit == "ms" else 1)
    progress = re.findall(r"\[(\d+)/(\d+)\]", log)
    print("## Lean build\n")
    if progress:
        done, total = max(progress, key=lambda item: int(item[0]))
        print(f"Last reported job: {done} of {total}. ", end="")
    print(f"Modules built in this run: {len(times)}, {sum(times.values()) / 60:.1f} minutes in total "
          "over all parallel jobs.\n")
    if times:
        print("| Slowest modules | Seconds |\n| --- | ---: |")
        for module, seconds in sorted(times.items(), key=lambda item: -item[1])[:SHOWN]:
            print(f"| `{module}` | {seconds:.1f} |")


if __name__ == "__main__":
    main(sys.argv[1])
