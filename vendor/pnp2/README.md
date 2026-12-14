# Imported circuit and machine definitions

The thirteen Lean sources in this directory are verbatim copies of the dependency closure of [PpolyDAG.lean](https://github.com/khanukov/p-np2/blob/88f8c84eb0026a2f991640a7cc45c337ee2251c0/pnp3/Complexity/Uniform/V1/PpolyDAG.lean) in khanukov/p-np2 at commit `88f8c84eb0026a2f991640a7cc45c337ee2251c0`. Paths under Complexity/ are relative to the upstream pnp3/ directory. The upstream Apache 2.0 license is included unchanged. Its scope here is the imported material. The local build tests these files with Lean 4.19.0.

The dependency provides finite acyclic circuits, shared-gate composition, multiplexer gadgets and a deterministic clocked machine compiler. Its wider research program is outside the dependencies of this proof. All adaptations, including the MCSP serialization and the instances with fixed input bits, live under Median/.

Run `sha256sum -c SHA256SUMS` in this directory to check the snapshot.
