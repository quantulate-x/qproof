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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GateSymbol {
    I,
    X,
    Y,
    Z,
    H,
    S,
    Sdg,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RulePattern {
    pub left: GateSymbol,
    pub right: GateSymbol,
    pub replacement: GateSymbol,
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
    pub patterns: &'static [RulePattern],
}

/// Semantic version of the exported catalog schema and rule set.
pub const CATALOG_REVISION: &str = "qproof-catalog-v1";

const XX: &[RulePattern] = &[RulePattern {
    left: GateSymbol::X,
    right: GateSymbol::X,
    replacement: GateSymbol::I,
}];
const YY: &[RulePattern] = &[RulePattern {
    left: GateSymbol::Y,
    right: GateSymbol::Y,
    replacement: GateSymbol::I,
}];
const ZZ: &[RulePattern] = &[RulePattern {
    left: GateSymbol::Z,
    right: GateSymbol::Z,
    replacement: GateSymbol::I,
}];
const SS_DG: &[RulePattern] = &[
    RulePattern {
        left: GateSymbol::S,
        right: GateSymbol::Sdg,
        replacement: GateSymbol::I,
    },
    RulePattern {
        left: GateSymbol::Sdg,
        right: GateSymbol::S,
        replacement: GateSymbol::I,
    },
];
const SS: &[RulePattern] = &[RulePattern {
    left: GateSymbol::S,
    right: GateSymbol::S,
    replacement: GateSymbol::Z,
}];
const HH: &[RulePattern] = &[RulePattern {
    left: GateSymbol::H,
    right: GateSymbol::H,
    replacement: GateSymbol::I,
}];

/// Finds a canonical v1 rewrite pattern by ordered gate symbols.
pub fn match_pattern(
    left: GateSymbol,
    right: GateSymbol,
) -> Option<(&'static RuleDescriptor, GateSymbol)> {
    RULES_V1.iter().find_map(|rule| {
        rule.patterns
            .iter()
            .find(|pattern| pattern.left == left && pattern.right == right)
            .map(|pattern| (rule, pattern.replacement))
    })
}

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
        patterns: XX,
    },
    RuleDescriptor {
        id: RuleId::PauliYInvolution,
        version: 1,
        equivalence: EquivalenceKind::ExactOperator,
        theorem_ref: "QuantulateX.QProof.pauliYRule_sound",
        circuit_context_theorem_ref: "QuantulateX.QProof.pauliYRule_qci_embedded_context",
        controlled_circuit_context_theorem_ref: "QuantulateX.QProof.pauliYRule_qci_controlled_embedded_context",
        precondition: "two adjacent Y gates with identical controls on the same target",
        patterns: YY,
    },
    RuleDescriptor {
        id: RuleId::PauliZInvolution,
        version: 1,
        equivalence: EquivalenceKind::ExactOperator,
        theorem_ref: "QuantulateX.QProof.pauliZRule_sound",
        circuit_context_theorem_ref: "QuantulateX.QProof.pauliZRule_qci_embedded_context",
        controlled_circuit_context_theorem_ref: "QuantulateX.QProof.pauliZRule_qci_controlled_embedded_context",
        precondition: "two adjacent Z gates with identical controls on the same target",
        patterns: ZZ,
    },
    RuleDescriptor {
        id: RuleId::PhaseSAdjointInverse,
        version: 1,
        equivalence: EquivalenceKind::ExactOperator,
        theorem_ref: "QuantulateX.QProof.phaseSAdjointInverseRule_sound",
        circuit_context_theorem_ref: "QuantulateX.QProof.phaseSAdjointInverseRule_qci_embedded_context_both_orders",
        controlled_circuit_context_theorem_ref: "QuantulateX.QProof.phaseSAdjointInverseRule_qci_controlled_embedded_context_both_orders",
        precondition: "adjacent S and Sdg gates in either order with identical controls on the same target",
        patterns: SS_DG,
    },
    RuleDescriptor {
        id: RuleId::PhaseSSquareZ,
        version: 1,
        equivalence: EquivalenceKind::ExactOperator,
        theorem_ref: "QuantulateX.QProof.phaseSSquareZRule_sound",
        circuit_context_theorem_ref: "QuantulateX.QProof.phaseSSquareZRule_qci_embedded_context",
        controlled_circuit_context_theorem_ref: "QuantulateX.QProof.phaseSSquareZRule_qci_controlled_embedded_context",
        precondition: "two adjacent S gates with identical controls on the same target",
        patterns: SS,
    },
    RuleDescriptor {
        id: RuleId::HadamardInvolution,
        version: 1,
        equivalence: EquivalenceKind::ExactOperator,
        theorem_ref: "QuantulateX.QProof.hadamardInvolutionRule_sound",
        circuit_context_theorem_ref: "QuantulateX.QProof.hadamardInvolutionRule_qci_embedded_context",
        controlled_circuit_context_theorem_ref: "QuantulateX.QProof.hadamardInvolutionRule_qci_controlled_embedded_context",
        precondition: "two adjacent H gates with identical controls on the same target",
        patterns: HH,
    },
];

#[cfg(test)]
mod tests {
    use super::*;

    const LEAN_RULES: &str = include_str!("../QProof/Rules.lean");
    const LEAN_SEMANTICS: &str = include_str!("../QProof/Semantics.lean");

    fn qci_gate_symbol(gate: quantulate_x_qci::Gate) -> Option<GateSymbol> {
        use quantulate_x_qci::Gate as QciGate;
        Some(match gate {
            QciGate::I => GateSymbol::I,
            QciGate::X => GateSymbol::X,
            QciGate::Y => GateSymbol::Y,
            QciGate::Z => GateSymbol::Z,
            QciGate::H => GateSymbol::H,
            QciGate::S => GateSymbol::S,
            QciGate::Sdg => GateSymbol::Sdg,
            QciGate::T
            | QciGate::Tdg
            | QciGate::Rx
            | QciGate::Ry
            | QciGate::Rz
            | QciGate::Cz
            | QciGate::Swap => return None,
        })
    }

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
    fn stable_rule_ids_and_versions_match_the_lean_catalog() {
        assert!(LEAN_RULES.contains("def RuleId.version (_ : RuleId) : Nat := 1"));
        for rule in RULES_V1 {
            assert!(
                LEAN_RULES.contains(&format!("=> \"{}\"", rule.id.stable_name())),
                "Lean stable RuleId mapping missing: {}",
                rule.id.stable_name()
            );
            assert_eq!(rule.version, 1);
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
    fn qci_v1_gate_mapping_matches_the_lean_formal_subset() {
        use quantulate_x_qci::Gate as QciGate;

        let supported = [
            (QciGate::I, GateSymbol::I, "I", "Matrix2.identity"),
            (QciGate::X, GateSymbol::X, "X", "Matrix2.pauliX"),
            (QciGate::Y, GateSymbol::Y, "Y", "Matrix2.pauliY"),
            (QciGate::Z, GateSymbol::Z, "Z", "Matrix2.pauliZ"),
            (QciGate::H, GateSymbol::H, "H", "Matrix2.hadamard"),
            (QciGate::S, GateSymbol::S, "S", "Matrix2.phaseS"),
            (QciGate::Sdg, GateSymbol::Sdg, "Sdg", "Matrix2.phaseSdg"),
        ];

        for (qci_gate, symbol, lean_constructor, operator) in supported {
            assert_eq!(qci_gate_symbol(qci_gate), Some(symbol));
            assert!(
                LEAN_SEMANTICS.contains(&format!("  | {lean_constructor}\n")),
                "Lean gate constructor missing: {lean_constructor}"
            );
            assert!(
                LEAN_SEMANTICS.contains(&format!(".{lean_constructor} => {operator}")),
                "Lean operator mapping missing for {lean_constructor}"
            );
        }

        for unsupported in [
            QciGate::T,
            QciGate::Tdg,
            QciGate::Rx,
            QciGate::Ry,
            QciGate::Rz,
            QciGate::Cz,
            QciGate::Swap,
        ] {
            assert_eq!(qci_gate_symbol(unsupported), None);
        }
    }

    #[test]
    fn qci_operation_order_and_control_fields_match_the_lean_model() {
        use quantulate_x_qci::{Circuit, Control, GateOperation, Operation};

        let mut circuit = Circuit::new(3);
        let mut controlled_x = GateOperation::new(quantulate_x_qci::Gate::X, vec![0]);
        controlled_x.controls = vec![
            Control {
                qubit: 1,
                value: true,
            },
            Control {
                qubit: 2,
                value: false,
            },
        ];
        circuit.operations.push(Operation::Gate(controlled_x));
        circuit.operations.push(Operation::Gate(GateOperation::new(
            quantulate_x_qci::Gate::H,
            vec![2],
        )));
        circuit.validate().unwrap();

        let mapped: Vec<_> = circuit
            .operations
            .iter()
            .map(|operation| {
                let Operation::Gate(gate) = operation else {
                    panic!("fixture contains only gates");
                };
                (
                    qci_gate_symbol(gate.gate).unwrap(),
                    gate.targets[0],
                    gate.controls
                        .iter()
                        .map(|control| (control.qubit, control.value))
                        .collect::<Vec<_>>(),
                )
            })
            .collect();

        assert_eq!(
            mapped,
            vec![
                (GateSymbol::X, 0, vec![(1, true), (2, false)]),
                (GateSymbol::H, 2, vec![]),
            ]
        );
        assert!(LEAN_SEMANTICS.contains("abbrev QciControl (n : Nat) := Fin n × Bool"));
        assert!(LEAN_SEMANTICS.contains("basis control.1 = control.2"));
        assert!(LEAN_SEMANTICS.contains("operations.foldl"));
        assert!(LEAN_SEMANTICS.contains("controls : List (QciControl n)"));
    }

    #[test]
    fn v1_rules_are_exact_operator_equalities() {
        assert_eq!(RULES_V1.len(), 6);
        assert_eq!(
            match_pattern(GateSymbol::Sdg, GateSymbol::S).unwrap().1,
            GateSymbol::I
        );
        assert_eq!(
            match_pattern(GateSymbol::S, GateSymbol::S).unwrap().1,
            GateSymbol::Z
        );
        assert!(match_pattern(GateSymbol::X, GateSymbol::Y).is_none());
        assert!(RULES_V1
            .iter()
            .all(|rule| rule.equivalence == EquivalenceKind::ExactOperator));
    }
}
