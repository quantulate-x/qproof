# Quantulate-X QProof

QProof is the formal-semantics and rewrite-proof component of Quantulate-X.

## Current scope

**Lean CI:** The initial single-qubit circuit-context extension passed in [run 47461773458](https://github.com/quantulate-x/qproof/actions/runs/47461773458). The arbitrary-width statevector foundation and all six v1 rule-specific context proofs then passed Lean build and explicit axiom audit in [run 47476612215](https://github.com/quantulate-x/qproof/actions/runs/47476612215): Lake compiled 6,378 jobs, and the audit inspected 289 declarations under the `QProof` module prefix. Only `propext`, `Classical.choice`, and `Quot.sound` were accepted.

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

The arbitrary-width statevector foundation and v1 context proofs are now
Lean-verified in [run 47476612215](https://github.com/quantulate-x/qproof/actions/runs/47476612215):
computational-basis states are functions over `Fin n → Bool`, and a 2×2
operator is applied at any selected qubit by summing over that bit's two input
values. Verified lemmas cover exact-matrix congruence, the embedded identity
action, embedded-operator composition, sequence concatenation, and lifting
each v1 adjacent-pair rewrite through arbitrary preceding/following sequences
of embedded single-qubit gates. All six v1 rule descriptors now reference
arbitrary-width context theorems, including both S/Sdg orders. The build
compiled 6,378 Lake jobs; the axiom audit inspected 289 declarations and
allowed only `propext`, `Classical.choice`, and `Quot.sound`.

This does **not** formalize multi-qubit gate operators or controlled-gate
semantics. The verified context subset is arbitrary-width, but every operation
in the context must still be one uncontrolled, parameter-free single-qubit
gate from I/X/Y/Z/H/S/Sdg.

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
