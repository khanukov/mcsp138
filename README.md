# Proper one-pass search-MCSP with a linear number of circuit selections

Research draft 0.1.0 · [Five-page manuscript](paper.pdf) · [Proof ledger and novelty audit](AUDIT.md)

For L-bit circuit descriptions, the proposed deterministic algorithm uses at most 3L+1 selections and O(L²) one-bit level-three PH queries. Nested isolation gives an expected O(L²) level-two variant. A matching order lower bound holds for changes by prefix-consistent predictors in the stated regime. This is a restricted oracle result. It gives no P versus NP conclusion.

## Reproduce

Use Lean 4.19.0 through elan and Python 3.10 or later. Run `bash verify.sh` in this directory. It builds the Lean library, checks the reported axioms of each theorem and runs finite tests. The proofs use only Std bundled with Lean. No mathlib download is required. The local reference run is in verification.txt. GitHub Actions is configured separately.

For the optional PDF build install `typst==0.15.2` with pip and run `python3 build_paper.py`. Fonts can affect pagination.

## What is certified

Median.lean verifies a mathematical relation on lists of Boolean tables. Theorems start, exactSearch and budget cover existence, correctness and selection count. The complete PH algorithms and their machine costs are human-readable arguments. See AUDIT.md before citing. No external review, DOI or publication is claimed.

## Release

Dmitry Khanukov coordinated the project. Confirm contributors, author approval and licensing before archival release. The AI-assisted draft has no inferred licensing grant. ZENODO.md contains proposed deposit fields. Keep the draft version distinct from any later reviewed release.
