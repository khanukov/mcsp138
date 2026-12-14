#!/usr/bin/env bash
set -euo pipefail
(cd vendor/pnp2 && sha256sum -c SHA256SUMS)
lake build
lake env lean Audit.lean | tee .lake/audit.txt
python3 audit.py
lake env lean --run Smoke.lean
python3 checks.py
