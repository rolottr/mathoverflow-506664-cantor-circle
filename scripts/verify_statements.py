#!/usr/bin/env python3
"""Verify verbatim statement and definition identity against the vendored upstream file.

Checks:
1. upstream/506664.lean.txt matches the pinned SHA-256 and Git blob SHA-1 from
   google-deepmind/formal-conjectures commit 2512c4587496855544953c73874432e58fa3ab6d.
2. The non-comment declaration blocks for `def ternary` and `def solutions` in both
   Challenge.lean and MO506664.lean match upstream/506664.lean.txt verbatim.
3. The theorem signature `theorem mathoverflow_506664 : solutions.Infinite` in both
   Challenge.lean and Solution.lean matches upstream/506664.lean.txt verbatim.
4. comparator.json compares `Mathoverflow506664.mathoverflow_506664` with standard axioms only.
"""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UPSTREAM_PATH = ROOT / "upstream" / "506664.lean.txt"
EXPECTED_SHA256 = "3b0c7086d0be253c813ac2a985b903e4d14b07813a2ab4d3754f00eaae93efd1"
EXPECTED_GIT_BLOB = "e1ba0c125e668c80820ab44e785e437a4f21a65d"


def git_blob_sha1(data: bytes) -> str:
    header = f"blob {len(data)}\0".encode("ascii")
    return hashlib.sha1(header + data).hexdigest()


def extract_decl_block(text: str, prefix: str, path_label: str) -> str:
    """Extract a top-level declaration block starting at a line beginning with `prefix`
    (outside block comments) through the next blank line."""
    lines = text.splitlines()
    in_comment = 0
    for i, line in enumerate(lines):
        stripped = line.strip()
        if in_comment > 0:
            in_comment += line.count("/-") - line.count("-/")
            continue
        if stripped.startswith("/-"):
            in_comment += line.count("/-") - line.count("-/")
            continue
        if line.startswith(prefix):
            block = []
            for j in range(i, len(lines)):
                if j > i and lines[j].strip() == "":
                    break
                block.append(lines[j])
            return "\n".join(block)
    raise SystemExit(f"FAIL: could not find declaration starting with {prefix!r} in {path_label}")


def main() -> int:
    raw = UPSTREAM_PATH.read_bytes()
    sha256 = hashlib.sha256(raw).hexdigest()
    blob = git_blob_sha1(raw)
    if sha256 != EXPECTED_SHA256:
        raise SystemExit(f"FAIL: upstream SHA-256 mismatch: {sha256} != {EXPECTED_SHA256}")
    if blob != EXPECTED_GIT_BLOB:
        raise SystemExit(f"FAIL: upstream Git blob mismatch: {blob} != {EXPECTED_GIT_BLOB}")

    up_text = raw.decode("utf-8")
    up_ternary = extract_decl_block(up_text, "def ternary ", "upstream/506664.lean.txt")
    up_solutions = extract_decl_block(up_text, "def solutions ", "upstream/506664.lean.txt")
    up_thm_line = extract_decl_block(
        up_text, "theorem mathoverflow_506664 :", "upstream/506664.lean.txt"
    ).splitlines()[0]
    expected_sig = "theorem mathoverflow_506664 : solutions.Infinite :="
    if not up_thm_line.startswith(expected_sig):
        raise SystemExit(f"FAIL: unexpected upstream theorem line: {up_thm_line!r}")

    for rel in ("Challenge.lean", "MO506664.lean"):
        txt = (ROOT / rel).read_text(encoding="utf-8")
        got_ternary = extract_decl_block(txt, "def ternary ", rel)
        got_solutions = extract_decl_block(txt, "def solutions ", rel)
        if got_ternary != up_ternary:
            raise SystemExit(f"FAIL: `def ternary` in {rel} differs from upstream")
        if got_solutions != up_solutions:
            raise SystemExit(f"FAIL: `def solutions` in {rel} differs from upstream")

    for rel in ("Challenge.lean", "Solution.lean"):
        txt = (ROOT / rel).read_text(encoding="utf-8")
        got_thm_line = extract_decl_block(txt, "theorem mathoverflow_506664 :", rel).splitlines()[0]
        if not got_thm_line.startswith(expected_sig):
            raise SystemExit(f"FAIL: theorem signature in {rel} differs: {got_thm_line!r}")

    comp = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    if comp.get("challenge_module") != "Challenge" or comp.get("solution_module") != "Solution":
        raise SystemExit("FAIL: comparator.json module names unexpected")
    if comp.get("theorem_names") != ["Mathoverflow506664.mathoverflow_506664"]:
        raise SystemExit(f"FAIL: comparator.json theorem_names unexpected: {comp.get('theorem_names')}")
    if set(comp.get("permitted_axioms", [])) != {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(f"FAIL: comparator.json permitted_axioms unexpected: {comp.get('permitted_axioms')}")

    print(f"PASS: upstream/506664.lean.txt sha256={sha256} git-blob={blob}")
    print("PASS: Challenge.lean, MO506664.lean, and Solution.lean match upstream definitions and theorem signature verbatim")
    return 0


if __name__ == "__main__":
    sys.exit(main())
