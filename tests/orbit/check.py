"""Run the kit's unmodified partial checker on the orbit modules.

From lean/, after building Ruliology.CellularAutomata.Rule30Orbit, run
    lake env python3 ../tests/orbit/check.py
Pass module basenames to select a subset, for example Forks Slide.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LIB = ROOT / "lean"
PREFIX = "Ruliology.CellularAutomata.Rule30Orbit"
SOURCES = LIB / PREFIX.replace(".", "/")


def headlines(source):
    # These modules put public theorem commands at column zero and use
    # explicitly named namespaces. The checker validates each inferred name.
    stack = []
    for line in source.read_text(encoding="utf-8").splitlines():
        match = re.match(r"^(namespace|end|theorem) (\S+)", line)
        if not match:
            continue
        command, name = match.groups()
        if command == "namespace":
            stack.append(name)
        elif command == "end":
            if stack.pop() != name:
                raise ValueError(line)
        else:
            yield ".".join(stack + [name])
    if stack:
        raise ValueError(stack)


def replay(source, temp):
    names = list(headlines(source))
    if not names or len(names) != len(set(names)):
        raise ValueError(f"Check headline selection for {source}")
    env = dict(os.environ)
    if source.parent == HERE:
        module = source.stem
        subprocess.run(["lean", "-o", temp / (module + ".olean"), source.name],
                       cwd=HERE, env=env, check=True)
        env["LEAN_PATH"] = str(temp) + os.pathsep + env["LEAN_PATH"]
    else:
        module = PREFIX + "." + source.stem
    command = ["lean", "--run", ROOT / "Check.lean", module, "--claim", "partial"]
    for name in names:
        command.extend(["--headline", name])
    result = subprocess.run(command, cwd=LIB, env=env, text=True, stdout=subprocess.PIPE)
    lines = [line for line in result.stdout.splitlines() if line.startswith("{")]
    if len(lines) != 1:
        raise SystemExit(f"{module} exited with {result.returncode}\n{result.stdout[-1200:]}")
    report = json.loads(lines[0])
    if (result.returncode or report["verdict"] != "pass" or report["newAxioms"]
            or not report["replay"]["ok"] or not report["importsStatements"]
            or len(report["headlines"]) != len(names)
            or any(not item["standardAxioms"] for item in report["declared"])):
        print(report["replay"], report["reasons"], report.get("newAxioms"))
        for item in report.get("headlines", []):
            if item.get("problem") or not item.get("found"):
                print(item)
        raise SystemExit(f"Partial check failed for {module}")
    print(f"{source.stem}  {len(names)} headlines", flush=True)
    return len(names)


def main():
    sources = sorted(SOURCES.glob("*.lean")) + [HERE / "OrbitExamples.lean"]
    if sys.argv[1:]:
        by_name = {s.stem: s for s in sources}
        sources = [by_name[arg] for arg in sys.argv[1:]]
    with tempfile.TemporaryDirectory() as temp:
        total = sum(replay(source, Path(temp)) for source in sources)
    print(f"Passed {total} partial headlines in {len(sources)} modules, including helpers.")


if __name__ == "__main__":
    main()
