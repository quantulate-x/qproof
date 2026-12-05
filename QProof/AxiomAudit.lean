import QProof.Rules

/-!
This module intentionally prints the axioms used by the public v1 theorem set.
Review this output when changing imports, tactics, or the Lean toolchain.
The CI action additionally enforces the project's allowed axiom set.
-/

#print axioms Quosep.QProof.pauliXRule_sound
#print axioms Quosep.QProof.pauliYRule_sound
#print axioms Quosep.QProof.pauliZRule_sound
#print axioms Quosep.QProof.phaseSAdjointInverseRule_sound
#print axioms Quosep.QProof.phaseSAdjointInverseRule_sound_reverse
#print axioms Quosep.QProof.phaseSSquareZRule_sound
#print axioms Quosep.QProof.hadamardInvolutionRule_sound
#print axioms Quosep.QProof.exact_operator_equality_implies_global_phase
#print axioms Quosep.QProof.exact_operator_equality_implies_single_qubit_context
#print axioms Quosep.QProof.negative_identity_is_global_phase_equivalent
#print axioms Quosep.QProof.negative_identity_is_not_exactly_equal

#print axioms Quosep.QProof.pauliXRule_qci_context
#print axioms Quosep.QProof.pauliYRule_qci_context
#print axioms Quosep.QProof.pauliZRule_qci_context
#print axioms Quosep.QProof.phaseSAdjointInverseRule_qci_context
#print axioms Quosep.QProof.phaseSAdjointInverseRule_qci_context_reverse
#print axioms Quosep.QProof.phaseSAdjointInverseRule_qci_context_both_orders
#print axioms Quosep.QProof.phaseSSquareZRule_qci_context
#print axioms Quosep.QProof.hadamardInvolutionRule_qci_context

#print axioms Quosep.QProof.applyEmbedded_matrix_congr
#print axioms Quosep.QProof.applyEmbedded_identity
#print axioms Quosep.QProof.applyEmbeddedSequence_append
#print axioms Quosep.QProof.applyEmbeddedSequence_context_rewrite
#print axioms Quosep.QProof.updateQubit_self
#print axioms Quosep.QProof.updateQubit_update
#print axioms Quosep.QProof.applyEmbedded_mul
#print axioms Quosep.QProof.qciEmbeddedPair_context_rewrite
#print axioms Quosep.QProof.pauliXRule_qci_embedded_context
#print axioms Quosep.QProof.pauliYRule_qci_embedded_context
#print axioms Quosep.QProof.pauliZRule_qci_embedded_context
#print axioms Quosep.QProof.phaseSAdjointInverseRule_qci_embedded_context_both_orders
#print axioms Quosep.QProof.phaseSSquareZRule_qci_embedded_context
#print axioms Quosep.QProof.hadamardInvolutionRule_qci_embedded_context

#print axioms Quosep.QProof.pauliXRule_qci_controlled_embedded_context
#print axioms Quosep.QProof.pauliYRule_qci_controlled_embedded_context
#print axioms Quosep.QProof.pauliZRule_qci_controlled_embedded_context
#print axioms Quosep.QProof.phaseSAdjointInverseRule_qci_controlled_embedded_context_both_orders
#print axioms Quosep.QProof.phaseSSquareZRule_qci_controlled_embedded_context
#print axioms Quosep.QProof.hadamardInvolutionRule_qci_controlled_embedded_context
