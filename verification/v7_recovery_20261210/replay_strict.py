#!/usr/bin/env python3
"""Replay the frozen v7 terminal modules without changing their propositions.

Run from the repository with the locked compiler on PATH after building the
roots in replay_roots.json. The output is new evidence, never an inherited CI
claim. Only the three usual foundational axioms are accepted.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
from pathlib import Path
import re
import subprocess
from datetime import datetime
from zoneinfo import ZoneInfo

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(module: str, log_dir: Path) -> dict:
    source = ROOT / (module.replace(".", "/") + ".lean")
    log = log_dir / (module + ".log")
    command = ["lean", "--trust=0", "-DwarningAsError=true", str(source.relative_to(ROOT))]
    with log.open("w") as out:
        result = subprocess.run(command, cwd=ROOT, stdout=out, stderr=subprocess.STDOUT)
    data = log.read_text()
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", data)
    ax = {name: sorted({a.strip() for a in names.split(",") if a.strip()}) for name, names in reports}
    clean = bool(reports) and all(set(v) <= ALLOWED for v in ax.values())
    expected = None
    if module == "HBL.V7.RecoveredBaselineAudit":
        expected = json.loads((HERE / "baseline_axiom_targets.json").read_text())["targets"]
        clean = clean and set(ax) == set(expected) and len(reports) == len(expected)
    return {
        "module": module,
        "command": command,
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "log": str(log.relative_to(ROOT)),
        "exit_code": result.returncode,
        "axiom_reports": ax,
        "expected_axiom_targets": len(expected) if expected is not None else None,
        "observed_axiom_reports": len(reports),
        "strict_pass": result.returncode == 0 and clean,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--module", action="append")
    args = parser.parse_args()
    modules = args.module or json.loads((HERE / "replay_roots.json").read_text())["audit_modules"]
    log_dir = HERE / "strict_logs"
    log_dir.mkdir(exist_ok=True)
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending = {pool.submit(audit, module, log_dir): module for module in modules}
        for f in concurrent.futures.as_completed(pending):
            r = f.result()
            results.append(r)
            print(r["module"], "PASS" if r["strict_pass"] else "FAIL", flush=True)
            (HERE / "strict_replay_result.json").write_text(json.dumps({
                "timestamp_Asia_Shanghai": datetime.now(ZoneInfo("Asia/Shanghai")).isoformat(),
                "compiler": subprocess.check_output(["lean", "--version"], text=True).strip(),
                "base_commit": "00123d64e1498f83f6e31d22bc7ef0f1633ee427",
                "all_requested_finished": len(results) == len(modules),
                "results": sorted(results, key=lambda x: x["module"]),
            }, indent=2, ensure_ascii=False) + "\n")
    if not all(r["strict_pass"] for r in results):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
