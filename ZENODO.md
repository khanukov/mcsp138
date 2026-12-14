# Archival record for 0.4.0

| Field | Value |
|---|---|
| Title | Proper one-pass search-MCSP with a linear number of circuit selections |
| Type | Publication / Preprint |
| Language | English |
| Version | 0.4.0 |
| Project lead | Dmitry Khanukov |
| Related software | https://github.com/khanukov/mcsp138 |
| Keywords | minimum circuit size problem, online prediction, streaming algorithms, polynomial hierarchy, isolation, formal verification, Lean 4 |

## Description

A one-pass procedure for exact search-MCSP represents a prefix by a single consistent circuit. Lexicographic balance gives at most 3L+1 deterministic selections for L-bit descriptions. A Las Vegas alternative uses a single nested Toeplitz hash per attempt. Both have quadratic bounds in L on the total number of one-bit oracle calls, in expectation for Las Vegas. For proper prediction in a subexponential regime a matching order lower bound holds on circuit changes. The accompanying Lean 4 project checks the fixed binary query languages, serialization and channel costs, streaming correctness, almost-sure termination and expected costs under an independent product measure, and the change lower bound. The PH characterization and the full one-work-tape time and space analysis are given on paper. No complexity-class separation is claimed.

## Deposit checklist

1. Confirm the final creator list, accountability for the manuscript and the rights for the new text and code. The current title page credits project leadership. Use only confirmed names, affiliations and identifiers. The thirteen imported Lean modules from khanukov/p-np2 retain Apache 2.0. Keep their LICENSE, README and SHA256SUMS with the deposit. No DOI has been assigned by this project.
2. For the preprint record use MCSP-138-preprint-0.4.0.pdf, MCSP-138-source-0.4.0.zip and SHA256SUMS-0.4.0.txt. The archive contains the exact public revision, Lean sources, pinned manifest, paper source, verified PDF and reference run. Add the precise GitHub commit as a related URL. Use the actual date of publication.
3. If a byline or rights change requires a file edit, rebuild the PDF, verify the sources and regenerate both archive and digests for the revised commit before uploading. Any reserved DOI must be taken from the deposit interface. It is optional to include it in the file itself.
4. Review the record before publication. A distinct software deposit may be linked separately if desired. Avoid duplicate deposits for the same preprint.

[Record guide](https://help.zenodo.org/docs/deposit/about-records/) · [Software metadata guide](https://help.zenodo.org/docs/vcs/describe-software/)
