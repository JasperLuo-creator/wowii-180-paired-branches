"""Run Lean on the source, check the exit code and inspect transitive axioms."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
EXPECTED = {"counterexample", "tile_weight", "joint_attainment"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(output):
    seen = set()
    pattern = r"'PairedBranches\.(\w+)' depends on axioms:\s*\[([^\]]*)\]"
    for theorem, deps in re.findall(pattern, output):
        if theorem not in EXPECTED:
            continue
        unexpected = {item.strip() for item in deps.split(",")} - ALLOWED
        if unexpected:
            raise ValueError(f"{theorem}: unexpected axioms {sorted(unexpected)}")
        seen.add(theorem)
    if seen != EXPECTED:
        raise ValueError(f"Missing Lean axiom reports for {sorted(EXPECTED - seen)}")


if __name__ == "__main__":
    run = subprocess.run(["lean", "Obstruction.lean"], cwd=ROOT, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf-8", timeout=600)
    print(run.stdout, end="")
    if run.returncode:
        sys.exit(run.returncode)
    audit(run.stdout)
    print("PASS: Lean exited successfully. All three dependency reports passed.")
