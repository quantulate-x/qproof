import QProof.Rules

/-!
This module intentionally prints the axioms used by the public v1 theorem set.
Review this output when changing imports, tactics, or the Lean toolchain.
The CI action additionally enforces the project's allowed axiom set.
-/

#print axioms QuantulateX.QProof.pauliXRule_sound
#print axioms QuantulateX.QProof.pauliYRule_sound
#print axioms QuantulateX.QProof.pauliZRule_sound
#print axioms QuantulateX.QProof.phaseSAdjointInverseRule_sound
#print axioms QuantulateX.QProof.phaseSAdjointInverseRule_sound_reverse
#print axioms QuantulateX.QProof.phaseSSquareZRule_sound
#print axioms QuantulateX.QProof.hadamardInvolutionRule_sound
#print axioms QuantulateX.QProof.exact_operator_equality_implies_global_phase
#print axioms QuantulateX.QProof.exact_operator_equality_implies_single_qubit_context
#print axioms QuantulateX.QProof.negative_identity_is_global_phase_equivalent
#print axioms QuantulateX.QProof.negative_identity_is_not_exactly_equal

#print axioms QuantulateX.QProof.pauliXRule_qci_context
#print axioms QuantulateX.QProof.pauliYRule_qci_context
#print axioms QuantulateX.QProof.pauliZRule_qci_context
#print axioms QuantulateX.QProof.phaseSAdjointInverseRule_qci_context
#print axioms QuantulateX.QProof.phaseSAdjointInverseRule_qci_context_reverse
#print axioms QuantulateX.QProof.phaseSAdjointInverseRule_qci_context_both_orders
#print axioms QuantulateX.QProof.phaseSSquareZRule_qci_context
#print axioms QuantulateX.QProof.hadamardInvolutionRule_qci_context

#print axioms QuantulateX.QProof.applyEmbedded_matrix_congr
#print axioms QuantulateX.QProof.applyEmbedded_identity
#print axioms QuantulateX.QProof.applyEmbeddedSequence_append
#print axioms QuantulateX.QProof.applyEmbeddedSequence_context_rewrite
#print axioms QuantulateX.QProof.updateQubit_self
#print axioms QuantulateX.QProof.updateQubit_update
#print axioms QuantulateX.QProof.applyEmbedded_mul
#print axioms QuantulateX.QProof.qciEmbeddedPair_context_rewrite
#print axioms QuantulateX.QProof.pauliXRule_qci_embedded_context
#print axioms QuantulateX.QProof.pauliYRule_qci_embedded_context
#print axioms QuantulateX.QProof.pauliZRule_qci_embedded_context
#print axioms QuantulateX.QProof.phaseSAdjointInverseRule_qci_embedded_context_both_orders
#print axioms QuantulateX.QProof.phaseSSquareZRule_qci_embedded_context
#print axioms QuantulateX.QProof.hadamardInvolutionRule_qci_embedded_context
