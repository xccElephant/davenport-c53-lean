#!/usr/bin/env python3
"""
Source Hygiene and Axiom Audit Script for `davenport-c53-lean`.

Checks:
1. `--source-only` (default): scans all 11 Lean 4 source files (outside comments)
   for forbidden proof escape hatches (`sorry`, `admit`, `axiom`, `native_decide`,
   `unsafe`, `@[extern`, `@[implemented_by`, `sorryAx`, `Lean.ofReduceBool`,
   `Lean.trustCompiler`) and checks that no local absolute filesystem paths are
   embedded in repository text files.
2. `--check-axioms <log_file>`: parses the output of `lake env lean VerifyAxioms.lean`
   and asserts that all 22 core theorems and lemmas are present and depend strictly
   on subsets of the three standard Lean axioms `{propext, Classical.choice, Quot.sound}`.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

EXPECTED_LEAN_FILES = [
    "DavenportC53.lean",
    "VerifyAxioms.lean",
    "DavenportC53/Defs.lean",
    "DavenportC53/GroupRingOlson.lean",
    "DavenportC53/FreezeSchmid.lean",
    "DavenportC53/DoubleDavenport.lean",
    "DavenportC53/HanZhang.lean",
    "DavenportC53/SmallPrimes.lean",
    "DavenportC53/EtaFive.lean",
    "DavenportC53/Telescoping.lean",
    "DavenportC53/Main.lean",
]

EXPECTED_DECLARATIONS = [
    "Constant53.c53_lower_bound",
    "Constant53.c53_upper_bound",
    "Constant53.c53_le_56_div_17",
    "Constant53.c53_le_115_div_34",
    "Constant53.c53_le_58_div_17",
    "Constant53.c53_le_233_div_71_of_eta5_le_33",
    "Constant53.c53_le_471_div_142_of_eta5_le_33",
    "Constant53.c53_le_of_A5",
    "Constant53.c53_def_bridge",
    "DavenportC53.augIdeal_cube_pow_eq_bot",
    "DavenportC53.davenportConstant_prime_pow",
    "DavenportC53.davenportConstant_mul_le",
    "DavenportC53.kDavenport_succ_le",
    "DavenportC53.kDavenport_two_le",
    "DavenportC53.sLeConstant_bsp_le",
    "DavenportC53.sConstant_cube_le",
    "DavenportC53.etaConstant_cube_le",
    "DavenportC53.sLeConstant_j2_interp_le",
    "DavenportC53.sLeConstant_three_four_le",
    "DavenportC53.etaConstant_three_le",
    "DavenportC53.etaConstant_five_cube_le_53",
    "DavenportC53.kDavenport_universal_phase2",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_LEAN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom declaration", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.MULTILINE)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("@[extern", re.compile(r"@\[[^\]]*\bextern\b")),
    ("@[implemented_by", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
    ("Lean.trustCompiler", re.compile(r"\bLean\.trustCompiler\b")),
]

PATH_LEAK_RE = re.compile(r"(/Users/[A-Za-z0-9._-]+|/home/[A-Za-z0-9._-]+)")


def strip_lean_comments(src: str) -> str:
    """Remove Lean block comments `/- ... -/` (with nesting) and line comments `-- ...`."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def audit_lean_sources() -> int:
    errors = 0
    total_lines = 0
    for rel in EXPECTED_LEAN_FILES:
        p = REPO_ROOT / rel
        if not p.is_file():
            print(f"[FAIL] Missing expected Lean file: {rel}")
            errors += 1
            continue
        raw = p.read_text(encoding="utf-8")
        lines = raw.splitlines()
        total_lines += len(lines)
        stripped = strip_lean_comments(raw)
        for label, pat in FORBIDDEN_LEAN_PATTERNS:
            for m in pat.finditer(stripped):
                line_no = stripped.count("\n", 0, m.start()) + 1
                print(f"[FAIL] Forbidden Lean token '{label}' in {rel}:{line_no}")
                errors += 1
        for m in PATH_LEAK_RE.finditer(raw):
            line_no = raw.count("\n", 0, m.start()) + 1
            print(f"[FAIL] Local filesystem path leak '{m.group(0)}' in {rel}:{line_no}")
            errors += 1

    for path in sorted(REPO_ROOT.rglob("*")):
        if not path.is_file():
            continue
        if ".lake" in path.parts or ".git" in path.parts:
            continue
        if path.suffix in {".pdf", ".zip", ".gz", ".png"}:
            continue
        if path == pathlib.Path(__file__).resolve():
            continue
        try:
            text = path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        for m in PATH_LEAK_RE.finditer(text):
            line_no = text.count("\n", 0, m.start()) + 1
            rel = path.relative_to(REPO_ROOT)
            print(f"[FAIL] Local filesystem path leak '{m.group(0)}' in {rel}:{line_no}")
            errors += 1

    if errors == 0:
        print(
            f"[PASS] Lean source hygiene: {len(EXPECTED_LEAN_FILES)} files, "
            f"{total_lines:,} lines, 0 forbidden tokens, 0 path leaks."
        )
    return errors


def audit_axioms_log(log_path: pathlib.Path) -> int:
    if not log_path.is_file():
        print(f"[FAIL] Axiom log file not found: {log_path}")
        return 1
    text = log_path.read_text(encoding="utf-8")
    found: dict[str, set[str]] = {}
    pat_deps = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$")
    pat_none = re.compile(r"^'([^']+)' does not depend on any axioms\s*$")
    for line in text.splitlines():
        m = pat_deps.match(line.strip())
        if m:
            decl = m.group(1)
            axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
            found[decl] = axioms
            continue
        m2 = pat_none.match(line.strip())
        if m2:
            found[m2.group(1)] = set()

    errors = 0
    for decl in EXPECTED_DECLARATIONS:
        if decl not in found:
            print(f"[FAIL] Missing #print axioms entry for '{decl}'")
            errors += 1
            continue
        bad = found[decl] - ALLOWED_AXIOMS
        if bad:
            print(f"[FAIL] Non-standard axioms for '{decl}': {sorted(bad)}")
            errors += 1

    if errors == 0:
        print(
            f"[PASS] Axiom audit: all {len(EXPECTED_DECLARATIONS)}/22 declarations verified; "
            f"axioms strictly subset of {sorted(ALLOWED_AXIOMS)}."
        )
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Audit Lean source hygiene and axiom dependencies.")
    parser.add_argument(
        "--check-axioms",
        type=pathlib.Path,
        default=None,
        help="Path to captured stdout from `lake env lean VerifyAxioms.lean`.",
    )
    args = parser.parse_args()

    errs = audit_lean_sources()
    if args.check_axioms is not None:
        errs += audit_axioms_log(args.check_axioms)
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
