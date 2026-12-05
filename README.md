# Quantulate-X QProof

QProof is the formal-semantics and rewrite-proof component of Quantulate-X.

## Current scope

**Lean CI:** The corrected build and explicit axiom audit passed in [run 47460865442](https://github.com/quantulate-x/qproof/actions/runs/47460865442). Lake compiled 6,378 jobs; the axiom-audit tool inspected 161 declarations under the `QProof` module prefix and accepted only `propext`, `Classical.choice`, and `Quot.sound`. Both S/Sdg inverse directions and the algebraic single-qubit context-preservation theorem are included in the verified source.

A follow-up source extension now formalizes the QCI 1.0 single-qubit gate subset and proves that the v1 rewrites preserve any surrounding one-qubit gate sequence in QCI array order. This new extension is pending verification in [run 47461773458](https://github.com/quantulate-x/qproof/actions/runs/47461773458); do not treat its context theorem references as verified until the Lean build and axiom audit pass.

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
