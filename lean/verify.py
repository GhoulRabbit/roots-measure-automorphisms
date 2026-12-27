"""Recheck the single Lean file in an isolated directory. Requires Lean and built mathlib 4.19.0."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = "Roots.lean"
FLAGS = ["-j", "1", "-DwarningAsError=true", "-o", "Roots.olean", SOURCE]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, reason):
    if not condition:
        raise SystemExit(reason)


def digest(data):
    return sha256(data).hexdigest()


def inspect(src, log):
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|run_cmd|set_option)\b", src),
            "Unexpected admission, override, or external command")
    expected = re.findall(r"^#print axioms (\S+)$", src, re.M)
    actual = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", log, re.M)
    require(len(set(expected)) == len(expected) and len(expected) >= 84, "Incomplete audit list")
    require([a for a, _ in actual] == expected, "Lean audit differs from source")
    require(len(log.strip().splitlines()) == len(expected), "Unexpected compiler output")
    for name, axioms in actual:
        require(set(axioms.split(", ")) <= ALLOWED, f"Unexpected dependencies in {name}")
    return len(actual)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("ROOTS_LEAN", "lean"))
    parser.add_argument("--mathlib", default=os.environ.get("ROOTS_MATHLIB"))
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument("--record", action="store_true", help="refresh the bundled record")
    actions.add_argument("--check-log", action="store_true", help="only check the bundled record")
    args = parser.parse_args()
    source = (HERE / SOURCE).read_bytes()
    src = source.decode("utf-8")
    if args.check_log:
        data = (HERE / "Roots.log").read_bytes()
        audit = json.loads((HERE / "verified.json").read_text(encoding="utf-8"))
        require(audit["source_sha256"] == digest(source), "Source hash mismatch")
        require(audit["log_sha256"] == digest(data), "Log hash mismatch")
        require(audit["flags"] == FLAGS, "Compiler flags mismatch")
        require(inspect(src, data.decode("utf-8")) == audit["checks"], "Incorrect count")
        print("Saved log and source validated.")
        return
    require(args.mathlib, "Supply --mathlib PATH or set ROOTS_MATHLIB.")
    base = Path(args.mathlib).resolve()
    toolchain = (base / "lean-toolchain").read_text(encoding="utf-8").strip()
    require(toolchain == "leanprover/lean4:v4.19.0", "Expected mathlib for Lean 4.19.0")
    lean = shutil.which(args.lean)
    require(lean is not None, "Supply the path to a Lean 4.19.0 executable.")
    roots = [base, *sorted((base / ".lake/packages").iterdir())]
    deps = [p / ".lake/build/lib/lean" for p in roots if p.is_dir()]
    env = os.environ.copy()
    env.update(LEAN_PATH=os.pathsep.join(map(str, deps)), LEAN_NUM_THREADS="1")
    cf = subprocess.CREATE_NO_WINDOW | subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name == "nt" else 0
    with tempfile.TemporaryDirectory(prefix="roots-check-") as tmp:
        root = Path(tmp)
        (root / SOURCE).write_bytes(source)
        (root / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
        version = subprocess.check_output([lean, "--version"], cwd=tmp, env=env, creationflags=cf).decode().strip()
        require("version 4.19.0" in version, version)
        result = subprocess.run([lean, *FLAGS], cwd=tmp, env=env, creationflags=cf,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = result.stdout.decode("utf-8").replace("\r\n", "\n")
        require(result.returncode == 0, log)
        count = inspect(src, log)
        info = dict(source=SOURCE, flags=FLAGS, compiler=version, toolchain=toolchain,
                    source_sha256=digest(source), log_sha256=digest(log.encode("utf-8")),
                    object_sha256=digest((root / "Roots.olean").read_bytes()),
                    checks=count, allowed_axioms=sorted(ALLOWED),
                    timestamp_utc=datetime.now(timezone.utc).isoformat())
        print(version)
        print(f"{count} dependency checks passed.")
        if args.record:
            (HERE / "Roots.log").write_bytes(log.encode("utf-8"))
            (HERE / "verified.json").write_bytes((json.dumps(info, indent=2) + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
