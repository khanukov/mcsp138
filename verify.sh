#!/usr/bin/env bash
set -euo pipefail
lake build
lake env lean Audit.lean | tee .lake/audit.txt
python3 audit.py
python3 checks.py
