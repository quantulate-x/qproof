# Quantulate-X QProof

QProof is the platform-wide formal verification foundation for Quantulate-X. It provides machine-checked mathematical semantics, reusable lemmas, invariant statements, and versioned theorem evidence. QOpt is one consumer; QShrink, QCI, QSim/QCUDA, QPlanner, and QOrchestrator can also use its formal contracts when their mappings and preconditions are established.

## Current scope

The initial single-qubit operator identities and arbitrary-width circuit-context proofs passed Lean compilation and the explicit axiom-audit policy in [run 47476612215](https://github.com/quantulate-x/qproof/actions/runs/47476612215). The controlled-gate context extension then passed the same checks in [run 47478814844](https://github.com/quantulate-x/qproof/actions/runs/47478814844): Lake compiled 6,378 jobs, and the new controlled-context theorem declarations were included in `QProof/AxiomAudit.lean`. The accepted axiom set remains `propext`, `Classical.choice`, and `Quot.sound`.

The initial Lean foundation formalizes exact single-qubit operators as 2×2 complex matrices and proves:

- Pauli X, Y, and Z are involutions.
- S and Sdg are mutual inverses.
- S squared is Z.
- Hadamard squared is identity using the QCI 1.0 normalization coefficient.
- Exact matrix equality is distinct from equality up to a unit-modulus global phase; negative identity is a concrete counterexample to the converse.

Stable rewrite identifiers, version 1 descriptors, theorem references, and the Lean-side catalog are defined in `QProof/Rules.lean`. The repository also exports a runtime-free Rust crate, `quantulate-x-qproof-catalog`, which provides the canonical stable IDs, ordered gate patterns, replacements, theorem references, preconditions, and equivalence kinds to QOpt and QShrink. The crate has no Lean/Mathlib runtime dependency; CI checks that each exported theorem name exists in the Lean source, while the separate Lean job kernel-checks the proof declarations and axiom audit. QCI v1 gate mapping, operation-array order, and positive/negative control representation fixtures pass alongside the Lean build in [run 47480991905](https://github.com/quantulate-x/qproof/actions/runs/47480991905). Rust catalog CI also pins QCI as a dev-only test dependency and checks the supported QCI gate-to-Lean operator mapping, operation-array order, and positive/negative control representation. This is an initial conformance layer, not yet an exhaustive proof of the Rust-to-Lean semantic correspondence.

## Arbitrary-width semantics

Computational-basis states are functions over `Fin n → Bool`. A 2×2 operator is applied at any selected qubit by summing over that bit's two possible input values. Verified lemmas cover exact-matrix congruence, the embedded identity action, embedded-operator composition, sequence concatenation, and lifting each v1 adjacent-pair rewrite through arbitrary preceding/following operations.

The six v1 rewrites are proven in arbitrary-width contexts for both:
- circuits composed of uncontrolled, parameter-free I/X/Y/Z/H/S/Sdg single-qubit gates;
- circuits composed of the same single-qubit gate subset where each operation may have positive or negative controls, provided every control is disjoint from that operation's target.

For controlled rewrites, the two adjacent gates must use the same target and identical ordered control predicates. The proof includes both S/Sdg orders. The controlled context theorem permits arbitrary supported controlled or uncontrolled operations before and after the rewritten pair. QCI validation supplies the target/control disjointness precondition.

The controlled semantics and six rule-specific controlled-context theorems passed Lean build and axiom audit in [run 47478814844](https://github.com/quantulate-x/qproof/actions/runs/47478814844). The build compiled 6,378 Lake jobs. The audit explicitly prints the six new controlled-context theorem dependencies, all within the accepted axiom set.

This is not a proof of arbitrary circuit equivalence. T/Tdg, arbitrary-angle rotations, multi-qubit gate operators such as CZ/SWAP, measurement, reset, noise, and dynamic classical control remain outside this formalized subset.

## Toolchain and dependencies

- Lean 4.36.0 (lean-toolchain)
- Mathlib4 pinned to commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842
- The QProof library has no runtime dependency on QCI or QSim.

## Build

```sh
lake exe cache get
lake build
cargo fmt --all -- --check
cargo test --all-targets
```

The Lean kernel checks the proof terms produced by tactics. Do not use sorry, admit, new axioms, or unchecked native evaluation as proof substitutes.
