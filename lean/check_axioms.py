#!/usr/bin/env python3
"""Strict whitelist verifier for Lean 4.36.0 #print axioms output."""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Quot.sound"}


def main() -> None:
    lean_dir = Path(__file__).resolve().parent
    proc = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "AuditAxioms.lean"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print("FAIL: lake env lean AuditAxioms.lean returned nonzero:", proc.returncode)
        print(proc.stdout)
        print(proc.stderr)
        sys.exit(1)

    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    checked = 0
    for ln in lines:
        m_no = re.match(r"^'([^']+)' does not depend on any axioms$", ln)
        m_yes = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", ln)
        if m_no:
            checked += 1
            continue
        if m_yes:
            decl = m_yes.group(1)
            axs = {a.strip() for a in m_yes.group(2).split(",") if a.strip()}
            disallowed = axs - ALLOWED_AXIOMS
            if disallowed:
                print(f"FAIL: {decl} uses disallowed axioms: {sorted(disallowed)}")
                sys.exit(1)
            checked += 1
            continue
        print(f"FAIL: unexpected output line: {ln}")
        sys.exit(1)

    # Also verify exact count matches AuditAxioms.lean #print axioms directives
    audit_src = (lean_dir / "AuditAxioms.lean").read_text(encoding="utf-8")
    expected = len([ln for ln in audit_src.splitlines() if ln.strip().startswith("#print axioms ")])
    if checked != expected:
        print(f"FAIL: expected {expected} audited declarations, got {checked}")
        sys.exit(1)

    print(f"OK: all {checked} Lean 4.36.0 theorems verified axiom-clean (whitelist={sorted(ALLOWED_AXIOMS)})")


if __name__ == "__main__":
    main()
