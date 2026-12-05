# Quantulate-X QProof

QProof is the formal-semantics and rewrite-proof component of Quantulate-X.

## Current scope

**Lean CI:** The initial single-qubit circuit-context extension passed in [run 47461773458](https://github.com/quantulate-x/qproof/actions/runs/47461773458). The arbitrary-width embedding foundation and its sequence-context lifting lemmas then passed Lean build and explicit axiom audit in [run 47476066137](https://github.com/quantulate-x/qproof/actions/runs/47476066137): Lake compiled 6,378 jobs, and the audit inspected 280 declarations under the `QProof` module prefix. Only `propext`, `Classical.choice`, and `Quot.sound` were accepted.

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

The arbitrary-width statevector foundation is now Lean-verified:
computational-basis states are functions over `Fin n → Bool`, and a 2×2
operator is applied at any selected qubit by summing over that bit's two input
values. Verified lemmas cover exact-matrix congruence, the embedded identity
action, execution of concatenated operation lists, and lifting a
state-preserving adjacent-pair action through arbitrary preceding/following
embedded gate sequences. The last theorem is conditional on the local pair
action; the embedded-operator composition law that discharges this condition
is still future work. Therefore QProof does **not yet** expose verified
multi-qubit instances of the v1 rewrite rules.

This is not a proof of arbitrary circuit equivalence. Controlled gates,
T/Tdg, arbitrary rotations, measurement, reset, and dynamic control remain
out of scope.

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
