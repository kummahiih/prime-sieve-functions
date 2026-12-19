"""Rebuild the selected Lean signatures from a built checkout, using Python 3.

From the project directory, after running bash check-lean.sh:
python3 -I -S -B evidence/declaration_index.py
"""
from pathlib import Path
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
PROJECT = Path.cwd()
SCRIPT = HERE / "Declarations.lean"


def main():
    names = re.findall(r"^#(check|print) ([\w.]+)$", SCRIPT.read_text(encoding="utf-8"), flags=re.M)
    signatures = subprocess.check_output(
        ["lake", "env", "lean", str(SCRIPT)], cwd=PROJECT, text=True, encoding="utf-8"
    )
    lines = signatures.splitlines()
    axioms = {
        nm: ax.split(", ") if ax else []
        for nm, ax in re.findall(r"^'([\w.]+)' depends on axioms: \[(.*)\]$", signatures, flags=re.M)
    }
    for nm in re.findall(r"^'([\w.]+)' does not depend on any axioms$", signatures, flags=re.M):
        axioms[nm] = []
    assert set(axioms) == {nm for k, nm in names if k == "check"}
    assert all(set(lst) <= {"propext", "Classical.choice", "Quot.sound"} for lst in axioms.values())
    start = [
        next(i for i, line in enumerate(lines) if re.match(
            r"^(?:def |inductive |structure )?" + re.escape(nm) + r" ", line))
        for _, nm in names
    ]
    start.append(next(i for i, line in enumerate(lines) if line.startswith("'")))
    assert all(a < b for a, b in zip(start, start[1:]))
    result = []
    for i, (kind, nm) in enumerate(names):
        short = nm.split(".")[-1]
        candidates = []
        for path in sorted((PROJECT / "lean").rglob("*.lean")):
            contents = path.read_text(encoding="utf-8")
            if ("namespace " + nm.rsplit(".", 1)[0]) not in contents.splitlines():
                continue
            for idx, line in enumerate(contents.splitlines(), 1):
                if re.match(r"^(theorem|inductive|structure|def) " + re.escape(short) + r"(?:\s|$)", line):
                    candidates.append((path, idx))
        if len(candidates) != 1:
            raise ValueError(f"{nm} has ambiguous source locations: {candidates}")
        path, idx = candidates[0]
        row = dict(name=nm, file=path.relative_to(PROJECT).as_posix(), line=idx,
                   source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                   query=f"#{kind} {nm}", output="\n".join(lines[start[i]:start[i+1]]))
        if kind == "check":
            row["axioms"] = axioms[nm]
        result.append(row)
    data = dict(toolchain=(PROJECT / "lean-toolchain").read_text().strip(),
                description="Imported Lean signatures, including hypotheses. The analytic passage to the graph laws is described in the manuscript.",
                declarations=result)
    (HERE/"declarations.txt").write_text(signatures, encoding="utf-8")
    (HERE/"declarations.json").write_text(json.dumps(data, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
    print(f"Recorded {len(axioms)} theorem signatures and {len(names)-len(axioms)} definitions.")


if __name__ == "__main__":
    main()
