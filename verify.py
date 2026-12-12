"""Rebuild the local Lean proof modules sequentially and check the reported axioms."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_axioms(output, expected):
    reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output))
    axiom_free = set(re.findall(r"'([^']+)' does not depend on any axioms", output))
    for theorem, expected_native in expected.items():
        if theorem not in reports and theorem not in axiom_free:
            raise RuntimeError(f"No axiom report for {theorem}")
        actual = {axiom.strip() for axiom in reports.get(theorem, "").split(",") if axiom.strip()}
        native = actual - STANDARD_AXIOMS
        expected_names = {name.split("._native.", 1)[0] for name in native if "._native." in name}
        if len(native) != len(expected_native) or expected_names != set(expected_native):
            raise RuntimeError(f"Unexpected axioms for {theorem}: {sorted(actual)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch-cache", action="store_true", help="Download the required Mathlib cache before building.")
    parser.add_argument("--timeout", type=int, default=3600, help="Hard timeout in seconds for each Lean module.")
    args = parser.parse_args()
    if args.timeout < 1:
        parser.error("--timeout must be positive")

    proof = json.loads((ROOT / "verification.json").read_text(encoding="utf-8"))
    source_dir = ROOT / "Lean"
    expected_files = {f"{module}.lean" for module in proof["modules"]}
    if {source.name for source in source_dir.glob("*.lean")} != expected_files:
        raise RuntimeError("The Lean source set differs from verification.json")

    if args.fetch_cache:
        subprocess.run(["lake", "exe", "cache", "get", *proof["mathlibImports"]], cwd=ROOT, check=True, timeout=3600)

    result = subprocess.run(
        ["lake", "env", "lean", "--print-prefix"], cwd=ROOT, check=True, capture_output=True,
        text=True, encoding="utf-8", timeout=120
    )
    lean = Path(result.stdout.strip()) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    result = subprocess.run(
        ["lake", "env", sys.executable, "-c", "import json, os; print(json.dumps(dict(os.environ)))"],
        cwd=ROOT, check=True, capture_output=True, text=True, encoding="utf-8", timeout=120
    )
    environment = json.loads(result.stdout)

    with tempfile.TemporaryDirectory(prefix="lean-proof-") as build_dir:
        environment["LEAN_PATH"] = os.pathsep.join([build_dir, environment["LEAN_PATH"]])
        environment["LEAN_NUM_THREADS"] = "1"
        command_options = {"creationflags": subprocess.BELOW_NORMAL_PRIORITY_CLASS} if os.name == "nt" else {}
        reports = []
        for module in proof["modules"]:
            print(f"Checking {module}", flush=True)
            output = subprocess.run(
                [str(lean), "-o", str(Path(build_dir) / f"{module}.olean"), f"{module}.lean"],
                cwd=source_dir, env=environment, timeout=args.timeout,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8",
                errors="replace", **command_options
            )
            print(output.stdout, end="", flush=True)
            output.check_returncode()
            if "sorryAx" in output.stdout or re.search(r"\buses ['\x60]?sorry\b", output.stdout):
                raise RuntimeError(f"Unfinished proof in {module}")
            reports.append(output.stdout)

        check_axioms("\n".join(reports), proof["axioms"])
    print(f"Verified {len(proof['modules'])} modules and {len(proof['axioms'])} final axiom reports.")


if __name__ == "__main__":
    main()
