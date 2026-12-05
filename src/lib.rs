//! Runtime-free Rust export of the versioned rule catalog defined by QProof.
//!
//! The Lean declarations remain the proof authority. This crate exposes stable
//! identifiers and theorem metadata to Rust consumers without linking Lean or
//! Mathlib. Its tests ensure every exported theorem reference names a Lean
//! declaration in the same repository; the Lean CI job separately kernel-checks
//! those declarations and runs the axiom audit.

/// Stable identifiers exported to downstream rewrite tooling.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RuleId {
    PauliXInvolution,
    PauliYInvolution,
    PauliZInvolution,
    PhaseSAdjointInverse,
    PhaseSSquareZ,
    HadamardInvolution,
}

impl RuleId {
    pub const fn stable_name(self) -> &'static str {
        match self {
            Self::PauliXInvolution => "pauli.x.involution",
            Self::PauliYInvolution => "pauli.y.involution",
            Self::PauliZInvolution => "pauli.z.involution",
            Self::PhaseSAdjointInverse => "phase.s.adjoint-inverse",
            Self::PhaseSSquareZ => "phase.s.square-z",
            Self::HadamardInvolution => "hadamard.involution",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EquivalenceKind {
    ExactOperator,
    UpToGlobalPhase,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RuleDescriptor {
    pub id: RuleId,
    pub version: u32,
    pub equivalence: EquivalenceKind,
    pub theorem_ref: &'static str,
    pub circuit_context_theorem_ref: &'static str,
    pub controlled_circuit_context_theorem_ref: &'static str,
    pub precondition: &'static str,
}

/// Semantic version of the exported catalog schema and rule set.
pub const CATALOG_REVISION: &str = "qproof-catalog-v1";

/// The canonical, ordered QProof v1 rule catalog.
///
/// Update this table only alongside the matching Lean declarations and
/// successful Lean build + axiom audit. Changing a rule's preconditions or
/// equivalence strength requires a new rule version.
pub const RULES_V1: &[RuleDescriptor] = &[
    RuleDescriptor {
        id: RuleId::PauliXInvolution,
        version: 1,
        equivalence: EquivalenceKind::ExactOperator,
        theorem_ref: "QuantulateX.QProof.pauliXRule_sound",
        circuit_context_theorem_ref: "QuantulateX.QProof.pauliXRule_qci_embedded_context",
        controlled_circuit_context_theorem_ref: "QuantulateX.QProof.pauliXRule_qci_controlled_embedded_context",
        precondition: "two adjacent X gates with identical controls on the same target",
    },
    RuleDescriptor {
        id: RuleId::PauliYInvolution,
        version: 1,
        equivalence: EquivalenceKind::ExactOperator,
        theorem_ref: "QuantulateX.QProof.pauliYRule_sound",
        circuit_context_theorem_ref: "QuantulateX.QProof.pauliYRule_qci_embedded_context",
        controlled_circuit_context_theorem_ref: "QuantulateX.QProof.pauliYRule_qci_controlled_embedded_context",
        precondition: "two adjacent Y gates with identical controls on the same target",
    },
    RuleDescriptor {
        id: RuleId::PauliZInvolution,
        version: 1,
        equivalence: EquivalenceKind::ExactOperator,
        theorem_ref: "QuantulateX.QProof.pauliZRule_sound",
        circuit_context_theorem_ref: "QuantulateX.QProof.pauliZRule_qci_embedded_context",
        controlled_circuit_context_theorem_ref: "QuantulateX.QProof.pauliZRule_qci_controlled_embedded_context",
        precondition: "two adjacent Z gates with identical controls on the same target",
    },
    RuleDescriptor {
        id: RuleId::PhaseSAdjointInverse,
        version: 1,
        equivalence: EquivalenceKind::ExactOperator,
        theorem_ref: "QuantulateX.QProof.phaseSAdjointInverseRule_sound",
        circuit_context_theorem_ref: "QuantulateX.QProof.phaseSAdjointInverseRule_qci_embedded_context_both_orders",
        controlled_circuit_context_theorem_ref: "QuantulateX.QProof.phaseSAdjointInverseRule_qci_controlled_embedded_context_both_orders",
        precondition: "adjacent S and Sdg gates in either order with identical controls on the same target",
    },
    RuleDescriptor {
        id: RuleId::PhaseSSquareZ,
        version: 1,
        equivalence: EquivalenceKind::ExactOperator,
        theorem_ref: "QuantulateX.QProof.phaseSSquareZRule_sound",
        circuit_context_theorem_ref: "QuantulateX.QProof.phaseSSquareZRule_qci_embedded_context",
        controlled_circuit_context_theorem_ref: "QuantulateX.QProof.phaseSSquareZRule_qci_controlled_embedded_context",
        precondition: "two adjacent S gates with identical controls on the same target",
    },
    RuleDescriptor {
        id: RuleId::HadamardInvolution,
        version: 1,
        equivalence: EquivalenceKind::ExactOperator,
        theorem_ref: "QuantulateX.QProof.hadamardInvolutionRule_sound",
        circuit_context_theorem_ref: "QuantulateX.QProof.hadamardInvolutionRule_qci_embedded_context",
        controlled_circuit_context_theorem_ref: "QuantulateX.QProof.hadamardInvolutionRule_qci_controlled_embedded_context",
        precondition: "two adjacent H gates with identical controls on the same target",
    },
];

#[cfg(test)]
mod tests {
    use super::*;

    const LEAN_RULES: &str = include_str!("../QProof/Rules.lean");

    #[test]
    fn catalog_has_unique_stable_ids_and_rule_versions() {
        for (index, rule) in RULES_V1.iter().enumerate() {
            assert_eq!(rule.version, 1);
            assert!(!rule.id.stable_name().is_empty());
            assert!(RULES_V1[index + 1..]
                .iter()
                .all(|other| other.id != rule.id));
        }
    }

    #[test]
    fn every_exported_theorem_reference_exists_in_lean_source() {
        for rule in RULES_V1 {
            for theorem in [
                rule.theorem_ref,
                rule.circuit_context_theorem_ref,
                rule.controlled_circuit_context_theorem_ref,
            ] {
                let declaration = theorem.rsplit('.').next().unwrap();
                assert!(
                    LEAN_RULES.contains(&format!("theorem {declaration}")),
                    "Lean declaration missing for {}: {theorem}",
                    rule.id.stable_name()
                );
            }
        }
    }

    #[test]
    fn v1_rules_are_exact_operator_equalities() {
        assert_eq!(RULES_V1.len(), 6);
        assert!(RULES_V1
            .iter()
            .all(|rule| rule.equivalence == EquivalenceKind::ExactOperator));
    }
}
