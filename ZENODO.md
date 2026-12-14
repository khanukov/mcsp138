# Archival record for 0.4.1

| Field | Value |
|---|---|
| Title | Proper one-pass search-MCSP with a linear number of circuit selections |
| Type | Publication / Preprint |
| Language | English |
| Version | 0.4.1 |
| Creator | Khanukov, Dmitry |
| Publication date | 14 December 2026 |
| Preprint license | Creative Commons Attribution 4.0 International (CC-BY-4.0) |
| Original code license | MIT |
| Imported modules | Apache-2.0 for vendor/pnp2 |
| Related software | https://github.com/khanukov/mcsp138 |
| Keywords | minimum circuit size problem, online prediction, streaming algorithms, polynomial hierarchy, isolation, formal verification, Lean 4 |

## Description

A one-pass procedure for exact search-MCSP represents a prefix by a single consistent circuit. Lexicographic balance gives at most 3L+1 deterministic selections for L-bit descriptions. A Las Vegas alternative uses a single nested Toeplitz hash per attempt. Both have quadratic bounds in L on the total number of one-bit oracle calls, in expectation for Las Vegas. For proper prediction in a subexponential regime a matching order lower bound holds on circuit changes. The accompanying Lean 4 project checks the fixed binary query languages, serialization and channel costs, streaming correctness, almost-sure termination and expected costs under an independent product measure, and the change lower bound. The PH characterization and the full one-work-tape time and space analysis are given on paper.

The author used Astra 6.3 for assistance with mathematical development, Lean formalization, drafting and checking. The preprint is licensed under CC BY 4.0. The original code is licensed under MIT. The imported p-np2 modules retain Apache 2.0.

## Deposit checklist

1. Create a preprint record with Dmitry Khanukov as the sole personal creator. Enter Khanukov as the family name and Dmitry as the given name. The manuscript reports the use of Astra 6.3 in the acknowledgments.
2. Upload MCSP-138-preprint-0.4.1.pdf, MCSP-138-source-0.4.1.zip and SHA256SUMS-0.4.1.txt. The source archive includes the paper, Lean project, verification log, license texts and citation metadata. Include the precise GitHub commit as a related URL.
3. Set CC BY 4.0 for the preprint. Preserve the software terms in the record description and the [license map](LICENSE.md). The original code is MIT-licensed. The thirteen imported modules retain Apache 2.0.
4. Review the files, creator, date and identifiers before publication. Use a DOI only if assigned or reserved for this record.

[Record guide](https://help.zenodo.org/docs/deposit/about-records/) · [Software metadata guide](https://help.zenodo.org/docs/vcs/describe-software/)
