#!/usr/bin/env bash
set -euo pipefail
lake build
if grep -nE '\b(sorry|admit|axiom|native_decide)\b' Median.lean Audit.lean; then exit 1; fi
lake env lean Audit.lean | tee .lake/audit.txt
python3 - <<'PY'
import re
from pathlib import Path
expected=set(re.findall(r'^theorem (\w+)',Path('Median.lean').read_text(),re.M))
seen=set()
for line in Path('.lake/audit.txt').read_text().splitlines():
    match=re.match(r"'Median\.(\w+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)$",line)
    assert match,line
    seen.add(match[1])
    if match[2]:
        assert set(match[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
assert expected==seen and seen
PY
python3 checks.py
