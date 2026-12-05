# Quantulate-X QProof

QProof is the formal-semantics and rewrite-proof component of Quantulate-X.

## Current scope

**Lean CI:** The first genuine build passed in [run 47459520974](https://github.com/quantulate-x/qproof/actions/runs/47459520974): Lake compiled 6,378 jobs, including `QProof.Semantics`, `QProof.Rules`, and `QProof.AxiomAudit`. The audit reported only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` dependencies for the reviewed theorem set. A follow-up commit enables CI's explicit sorry/axiom policy and includes both S/Sdg inverse directions in the exported rule theorem; that stricter CI run is [run 47460865442](https://github.com/quantulate-x/qproof/actions/runs/47460865442) and is pending.

The initial Lean foundation formalizes exact single-qubit operators as 2×2
complex matrices and proves:

- Pauli X, Y, and Z are involutions.
- S and Sdg are mutual inverses.
- S squared is Z.
- Hadamard squared is identity using the QCI 1.0 normalization coefficient.
- Exact matrix equality is distinct from equality up to a unit-modulus global
  phase; negative identity is a concrete counterexample to the converse.

Stable rewrite identifiers, version 1 descriptors, theorem references, and an explicit catalog are defined in
QProof/Rules.lean. `QProof/AxiomAudit.lean` prints the axiom dependencies of the public theorem set for review.

This is not a proof of arbitrary circuit equivalence. Multi-qubit composition,
controlled gates, T/Tdg, arbitrary rotations, measurement, reset, and dynamic
control remain out of scope.

## Toolchain and dependencies

- Lean 4.36.0 (lean-toolchain)
- Mathlib4 pinned to commit
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842
- The QProof library has no runtime dependency on QCI or QSim.

## Build

```sh
lake exe cache get
lake build
```

The Lean kernel checks the proof terms produced by tactics. Do not use sorry,
admit, new axioms, or unchecked native evaluation as proof substitutes.
