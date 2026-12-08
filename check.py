"""Replay the Top-K constructions, finite lower-bound checks and Lean proofs."""
from pathlib import Path
import os
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent


def run(*cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8")
    print(p.stdout.rstrip(), flush=True)
    p.check_returncode()
    return p.stdout


def audit(output, *names):
    for theorem in names:
        matches = re.findall(rf"'{re.escape(theorem)}' depends on axioms: \[(.*?)\]", output)
        if len(matches) != 1 or set(matches[0].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"unexpected axiom report for {theorem}")


def proof(exe):
    lake = str(Path(exe).with_name("lake" + Path(exe).suffix))
    run(lake, "build")
    report = run(lake, "env", "lean", "-DwarningAsError=true", "Audit.lean")
    audit(report, "Review.fourLargest", "TopK.optimalValues", "TopK.runVal_perm",
          "TopK.upper_standard", "TopK.lower", "TopK.impossible3", "TopK.impossible4",
          *(f"TopK.Finite.blocked{i}" for i in range(15)))


def baseline():
    nums = list(map(int, (ROOT / "sorting/baseline14.txt").read_text().split()))
    gates = list(zip(nums[::2], nums[1::2]))
    if len(nums) != 102 or any(not 0 <= a < b < 14 for a, b in gates):
        raise ValueError("invalid 14-wire baseline")
    return gates


def top3(exe):
    from sorting.top3 import top3 as generate, check
    layers = generate(14)
    model = (ROOT / "sorting/Top3.lean").read_text(encoding="utf-8")
    body = model.split("def layers", 1)[1].split("theorem size_depth", 1)[0]
    spec = [[(int(a), int(b)) for a,b in re.findall(r"\((\d+),(\d+)\)", row)]
            for row in body.splitlines() if "(" in row and ")" in row and ":=" not in row]
    if spec != layers or check(14, layers) != 470:
        raise ValueError("unexpected top-three network")
    need, keep = {11,12,13}, []
    for gate in reversed(baseline()):
        if need.intersection(gate):
            need.update(gate)
            keep.append(gate)
    depth = [0]*14
    for i,j in reversed(keep):
        depth[i] = depth[j] = max(depth[i],depth[j])+1
    if (len(keep),max(depth)) != (36,8):
        raise ValueError("changed baseline")
    audit(run(exe, "-DwarningAsError=true", "sorting/Top3.lean"),
          "Top3.size_depth", "Top3.correct", "Top3.ordered_correct")


def top4(exe):
    from sorting.topfour import depth, network, verify
    gates = network(14)
    model = (ROOT / "sorting/Select4.lean").read_text(encoding="utf-8")
    body = model.split("def network", 1)[1].split("def level", 1)[0]
    spec = [(int(a), int(b)) for a,b in re.findall(r"\((\d+),(\d+)\)", body)]
    if spec != gates or (len(gates), depth(14,gates)) != (32,10):
        raise ValueError("unexpected top-four network")
    verify(14,gates)
    run("node", "sorting/selector42.js")
    run("node", "sorting/selector-direct.js")
    run(sys.executable, "-I", "sorting/selector-independent.py")
    audit(run(exe, "-DwarningAsError=true", "sorting/Select4.lean"),
          "Select4.size_depth", "Select4.correct", "Select4.ordered_correct")
    output = run(exe, "-DwarningAsError=true", "sorting/TopFour.lean")
    for name in ("merge", "five", "six", "add", "finish"):
        if f"'TopFour.{name}_checked' does not depend on any axioms" not in output:
            raise ValueError(f"unexpected axiom report for {name}")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    checks = {"proof": proof, "top3": top3, "top4": top4}
    names = sys.argv[1:] or list(checks)
    if any(name not in checks for name in names):
        raise SystemExit("usage: python check.py [proof] [top3] [top4]")
    if not __debug__:
        raise SystemExit("Run Python without -O to keep assertions enabled.")
    exe = os.environ.get("LEAN", "lean")
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {version}," not in run(exe, "--version"):
        raise SystemExit(f"Expected Lean {version}.")
    for name in names:
        checks[name](exe)
        print(name, "passed")
