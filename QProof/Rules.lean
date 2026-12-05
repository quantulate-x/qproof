import QProof.Semantics

namespace QuantulateX.QProof

/-- Stable identifiers exported to downstream rewrite tooling. -/
inductive RuleId
  | pauliXInvolution
  | pauliYInvolution
  | pauliZInvolution
  | phaseSAdjointInverse
  | phaseSSquareZ
  | hadamardInvolution
deriving DecidableEq, Repr

def RuleId.stableName : RuleId → String
  | .pauliXInvolution => "pauli.x.involution"
  | .pauliYInvolution => "pauli.y.involution"
  | .pauliZInvolution => "pauli.z.involution"
  | .phaseSAdjointInverse => "phase.s.adjoint-inverse"
  | .phaseSSquareZ => "phase.s.square-z"
  | .hadamardInvolution => "hadamard.involution"

/-- Rule versions are independent of Lean declaration names. -/
def RuleId.version (_ : RuleId) : Nat := 1

inductive EquivalenceKind
  | exactOperator
  | upToGlobalPhase
deriving DecidableEq, Repr

structure RuleDescriptor where
  id : RuleId
  version : Nat
  equivalence : EquivalenceKind
  theoremRef : String
  circuitContextTheoremRef : String
  controlledCircuitContextTheoremRef : String
  precondition : Prop

def pauliXRule : RuleDescriptor :=
  ⟨.pauliXInvolution, 1, .exactOperator, "QuantulateX.QProof.pauliXRule_sound", "QuantulateX.QProof.pauliXRule_qci_embedded_context", "QuantulateX.QProof.pauliXRule_qci_controlled_embedded_context", True⟩

def pauliYRule : RuleDescriptor :=
  ⟨.pauliYInvolution, 1, .exactOperator, "QuantulateX.QProof.pauliYRule_sound", "QuantulateX.QProof.pauliYRule_qci_embedded_context", "QuantulateX.QProof.pauliYRule_qci_controlled_embedded_context", True⟩

def pauliZRule : RuleDescriptor :=
  ⟨.pauliZInvolution, 1, .exactOperator, "QuantulateX.QProof.pauliZRule_sound", "QuantulateX.QProof.pauliZRule_qci_embedded_context", "QuantulateX.QProof.pauliZRule_qci_controlled_embedded_context", True⟩

def phaseSAdjointInverseRule : RuleDescriptor :=
  ⟨.phaseSAdjointInverse, 1, .exactOperator, "QuantulateX.QProof.phaseSAdjointInverseRule_sound", "QuantulateX.QProof.phaseSAdjointInverseRule_qci_embedded_context_both_orders", "QuantulateX.QProof.phaseSAdjointInverseRule_qci_controlled_embedded_context_both_orders", True⟩

def phaseSSquareZRule : RuleDescriptor :=
  ⟨.phaseSSquareZ, 1, .exactOperator, "QuantulateX.QProof.phaseSSquareZRule_sound", "QuantulateX.QProof.phaseSSquareZRule_qci_embedded_context", "QuantulateX.QProof.phaseSSquareZRule_qci_controlled_embedded_context", True⟩

def hadamardInvolutionRule : RuleDescriptor :=
  ⟨.hadamardInvolution, 1, .exactOperator, "QuantulateX.QProof.hadamardInvolutionRule_sound", "QuantulateX.QProof.hadamardInvolutionRule_qci_embedded_context", "QuantulateX.QProof.hadamardInvolutionRule_qci_controlled_embedded_context", True⟩

theorem pauliXRule_sound :
    ExactOperatorEq (Matrix2.mul Matrix2.pauliX Matrix2.pauliX) Matrix2.identity :=
  Matrix2.pauliX_sq

theorem pauliYRule_sound :
    ExactOperatorEq (Matrix2.mul Matrix2.pauliY Matrix2.pauliY) Matrix2.identity :=
  Matrix2.pauliY_sq

theorem pauliZRule_sound :
    ExactOperatorEq (Matrix2.mul Matrix2.pauliZ Matrix2.pauliZ) Matrix2.identity :=
  Matrix2.pauliZ_sq

theorem phaseSAdjointInverseRule_sound :
    ExactOperatorEq (Matrix2.mul Matrix2.phaseS Matrix2.phaseSdg) Matrix2.identity ∧
    ExactOperatorEq (Matrix2.mul Matrix2.phaseSdg Matrix2.phaseS) Matrix2.identity :=
  ⟨Matrix2.phaseS_mul_phaseSdg, Matrix2.phaseSdg_mul_phaseS⟩

theorem phaseSAdjointInverseRule_sound_reverse :
    ExactOperatorEq (Matrix2.mul Matrix2.phaseSdg Matrix2.phaseS) Matrix2.identity :=
  Matrix2.phaseSdg_mul_phaseS

theorem phaseSSquareZRule_sound :
    ExactOperatorEq (Matrix2.mul Matrix2.phaseS Matrix2.phaseS) Matrix2.pauliZ :=
  Matrix2.phaseS_sq

theorem hadamardInvolutionRule_sound :
    ExactOperatorEq (Matrix2.mul Matrix2.hadamard Matrix2.hadamard) Matrix2.identity :=
  Matrix2.hadamard_sq


/-- Pauli X involution is valid in every one-qubit QCI gate context. -/
theorem pauliXRule_qci_context (before after : List QciSingleQubitGate) :
    qciCircuitOperator (before ++ [.X, .X] ++ after) =
      qciCircuitOperator (before ++ [.I] ++ after) := by
  apply qciCircuit_context_rewrite
  simpa [QciSingleQubitGate.operator] using Matrix2.pauliX_sq

/-- Pauli Y involution is valid in every one-qubit QCI gate context. -/
theorem pauliYRule_qci_context (before after : List QciSingleQubitGate) :
    qciCircuitOperator (before ++ [.Y, .Y] ++ after) =
      qciCircuitOperator (before ++ [.I] ++ after) := by
  apply qciCircuit_context_rewrite
  simpa [QciSingleQubitGate.operator] using Matrix2.pauliY_sq

/-- Pauli Z involution is valid in every one-qubit QCI gate context. -/
theorem pauliZRule_qci_context (before after : List QciSingleQubitGate) :
    qciCircuitOperator (before ++ [.Z, .Z] ++ after) =
      qciCircuitOperator (before ++ [.I] ++ after) := by
  apply qciCircuit_context_rewrite
  simpa [QciSingleQubitGate.operator] using Matrix2.pauliZ_sq

/-- S followed by Sdg is valid in every one-qubit QCI gate context. -/
theorem phaseSAdjointInverseRule_qci_context
    (before after : List QciSingleQubitGate) :
    qciCircuitOperator (before ++ [.S, .Sdg] ++ after) =
      qciCircuitOperator (before ++ [.I] ++ after) := by
  apply qciCircuit_context_rewrite
  simpa [QciSingleQubitGate.operator] using Matrix2.phaseSdg_mul_phaseS

/-- Sdg followed by S is valid in every one-qubit QCI gate context. -/
theorem phaseSAdjointInverseRule_qci_context_reverse
    (before after : List QciSingleQubitGate) :
    qciCircuitOperator (before ++ [.Sdg, .S] ++ after) =
      qciCircuitOperator (before ++ [.I] ++ after) := by
  apply qciCircuit_context_rewrite
  simpa [QciSingleQubitGate.operator] using Matrix2.phaseS_mul_phaseSdg

/-- S squared equals Z in every one-qubit QCI gate context. -/
theorem phaseSSquareZRule_qci_context (before after : List QciSingleQubitGate) :
    qciCircuitOperator (before ++ [.S, .S] ++ after) =
      qciCircuitOperator (before ++ [.Z] ++ after) := by
  apply qciCircuit_context_rewrite
  simpa [QciSingleQubitGate.operator] using Matrix2.phaseS_sq

/-- Hadamard involution is valid in every one-qubit QCI gate context. -/
theorem hadamardInvolutionRule_qci_context
    (before after : List QciSingleQubitGate) :
    qciCircuitOperator (before ++ [.H, .H] ++ after) =
      qciCircuitOperator (before ++ [.I] ++ after) := by
  apply qciCircuit_context_rewrite
  simpa [QciSingleQubitGate.operator] using Matrix2.hadamard_sq


/-- Both S/Sdg inverse orders preserve arbitrary one-qubit QCI gate contexts. -/
theorem phaseSAdjointInverseRule_qci_context_both_orders
    (before after : List QciSingleQubitGate) :
    (qciCircuitOperator (before ++ [.S, .Sdg] ++ after) =
      qciCircuitOperator (before ++ [.I] ++ after)) ∧
    (qciCircuitOperator (before ++ [.Sdg, .S] ++ after) =
      qciCircuitOperator (before ++ [.I] ++ after)) :=
  ⟨phaseSAdjointInverseRule_qci_context before after,
   phaseSAdjointInverseRule_qci_context_reverse before after⟩

/-- Pauli X involution preserves arbitrary-width QCI contexts. -/
theorem pauliXRule_qci_embedded_context {n : Nat} (qubit : Fin n)
    (before after : List (QciEmbeddedOperation n)) (initial : QubitState n) :
    applyQciEmbeddedSequence
      (before ++ [⟨qubit, .X⟩, ⟨qubit, .X⟩] ++ after) initial =
    applyQciEmbeddedSequence
      (before ++ [⟨qubit, .I⟩] ++ after) initial := by
  exact qciEmbeddedPair_context_rewrite qubit .X .X .I
    (by simpa [QciSingleQubitGate.operator] using Matrix2.pauliX_sq)
    before after initial

/-- Pauli Y involution preserves arbitrary-width QCI contexts. -/
theorem pauliYRule_qci_embedded_context {n : Nat} (qubit : Fin n)
    (before after : List (QciEmbeddedOperation n)) (initial : QubitState n) :
    applyQciEmbeddedSequence
      (before ++ [⟨qubit, .Y⟩, ⟨qubit, .Y⟩] ++ after) initial =
    applyQciEmbeddedSequence
      (before ++ [⟨qubit, .I⟩] ++ after) initial := by
  exact qciEmbeddedPair_context_rewrite qubit .Y .Y .I
    (by simpa [QciSingleQubitGate.operator] using Matrix2.pauliY_sq)
    before after initial

/-- Pauli Z involution preserves arbitrary-width QCI contexts. -/
theorem pauliZRule_qci_embedded_context {n : Nat} (qubit : Fin n)
    (before after : List (QciEmbeddedOperation n)) (initial : QubitState n) :
    applyQciEmbeddedSequence
      (before ++ [⟨qubit, .Z⟩, ⟨qubit, .Z⟩] ++ after) initial =
    applyQciEmbeddedSequence
      (before ++ [⟨qubit, .I⟩] ++ after) initial := by
  exact qciEmbeddedPair_context_rewrite qubit .Z .Z .I
    (by simpa [QciSingleQubitGate.operator] using Matrix2.pauliZ_sq)
    before after initial

/-- Both S/Sdg inverse orders preserve arbitrary-width QCI contexts. -/
theorem phaseSAdjointInverseRule_qci_embedded_context_both_orders
    {n : Nat} (qubit : Fin n) (before after : List (QciEmbeddedOperation n))
    (initial : QubitState n) :
    (applyQciEmbeddedSequence
      (before ++ [⟨qubit, .S⟩, ⟨qubit, .Sdg⟩] ++ after) initial =
      applyQciEmbeddedSequence
        (before ++ [⟨qubit, .I⟩] ++ after) initial) ∧
    (applyQciEmbeddedSequence
      (before ++ [⟨qubit, .Sdg⟩, ⟨qubit, .S⟩] ++ after) initial =
      applyQciEmbeddedSequence
        (before ++ [⟨qubit, .I⟩] ++ after) initial) := by
  constructor
  · exact qciEmbeddedPair_context_rewrite qubit .S .Sdg .I
      (by simpa [QciSingleQubitGate.operator] using Matrix2.phaseSdg_mul_phaseS)
      before after initial
  · exact qciEmbeddedPair_context_rewrite qubit .Sdg .S .I
      (by simpa [QciSingleQubitGate.operator] using Matrix2.phaseS_mul_phaseSdg)
      before after initial

/-- S squared equals Z in arbitrary-width QCI contexts. -/
theorem phaseSSquareZRule_qci_embedded_context {n : Nat} (qubit : Fin n)
    (before after : List (QciEmbeddedOperation n)) (initial : QubitState n) :
    applyQciEmbeddedSequence
      (before ++ [⟨qubit, .S⟩, ⟨qubit, .S⟩] ++ after) initial =
    applyQciEmbeddedSequence
      (before ++ [⟨qubit, .Z⟩] ++ after) initial := by
  exact qciEmbeddedPair_context_rewrite qubit .S .S .Z
    (by simpa [QciSingleQubitGate.operator] using Matrix2.phaseS_sq)
    before after initial

/-- Hadamard involution preserves arbitrary-width QCI contexts. -/
theorem hadamardInvolutionRule_qci_embedded_context {n : Nat} (qubit : Fin n)
    (before after : List (QciEmbeddedOperation n)) (initial : QubitState n) :
    applyQciEmbeddedSequence
      (before ++ [⟨qubit, .H⟩, ⟨qubit, .H⟩] ++ after) initial =
    applyQciEmbeddedSequence
      (before ++ [⟨qubit, .I⟩] ++ after) initial := by
  exact qciEmbeddedPair_context_rewrite qubit .H .H .I
    (by simpa [QciSingleQubitGate.operator] using Matrix2.hadamard_sq)
    before after initial


/-- Pauli X involution preserves arbitrary-width contexts with identical,
target-disjoint positive or negative controls. -/
theorem pauliXRule_qci_controlled_embedded_context {n : Nat}
    (qubit : Fin n) (controls : List (QciControl n))
    (disjoint : ∀ control, control ∈ controls → control.1 ≠ qubit)
    (before after : List (QciControlledOperation n)) (initial : QubitState n) :
    applyQciControlledSequence
      (before ++ [⟨qubit, .X, controls⟩, ⟨qubit, .X, controls⟩] ++ after) initial =
    applyQciControlledSequence
      (before ++ [⟨qubit, .I, controls⟩] ++ after) initial := by
  exact qciControlledPair_context_rewrite qubit controls .X .X .I disjoint
    (by simpa [QciSingleQubitGate.operator] using Matrix2.pauliX_sq)
    before after initial

/-- Pauli Y involution preserves arbitrary-width contexts with identical,
target-disjoint positive or negative controls. -/
theorem pauliYRule_qci_controlled_embedded_context {n : Nat}
    (qubit : Fin n) (controls : List (QciControl n))
    (disjoint : ∀ control, control ∈ controls → control.1 ≠ qubit)
    (before after : List (QciControlledOperation n)) (initial : QubitState n) :
    applyQciControlledSequence
      (before ++ [⟨qubit, .Y, controls⟩, ⟨qubit, .Y, controls⟩] ++ after) initial =
    applyQciControlledSequence
      (before ++ [⟨qubit, .I, controls⟩] ++ after) initial := by
  exact qciControlledPair_context_rewrite qubit controls .Y .Y .I disjoint
    (by simpa [QciSingleQubitGate.operator] using Matrix2.pauliY_sq)
    before after initial

/-- Pauli Z involution preserves arbitrary-width contexts with identical,
target-disjoint positive or negative controls. -/
theorem pauliZRule_qci_controlled_embedded_context {n : Nat}
    (qubit : Fin n) (controls : List (QciControl n))
    (disjoint : ∀ control, control ∈ controls → control.1 ≠ qubit)
    (before after : List (QciControlledOperation n)) (initial : QubitState n) :
    applyQciControlledSequence
      (before ++ [⟨qubit, .Z, controls⟩, ⟨qubit, .Z, controls⟩] ++ after) initial =
    applyQciControlledSequence
      (before ++ [⟨qubit, .I, controls⟩] ++ after) initial := by
  exact qciControlledPair_context_rewrite qubit controls .Z .Z .I disjoint
    (by simpa [QciSingleQubitGate.operator] using Matrix2.pauliZ_sq)
    before after initial

/-- Both S/Sdg inverse orders preserve arbitrary-width contexts with identical,
target-disjoint positive or negative controls. -/
theorem phaseSAdjointInverseRule_qci_controlled_embedded_context_both_orders
    {n : Nat} (qubit : Fin n) (controls : List (QciControl n))
    (disjoint : ∀ control, control ∈ controls → control.1 ≠ qubit)
    (before after : List (QciControlledOperation n)) (initial : QubitState n) :
    (applyQciControlledSequence
      (before ++ [⟨qubit, .S, controls⟩, ⟨qubit, .Sdg, controls⟩] ++ after) initial =
      applyQciControlledSequence
        (before ++ [⟨qubit, .I, controls⟩] ++ after) initial) ∧
    (applyQciControlledSequence
      (before ++ [⟨qubit, .Sdg, controls⟩, ⟨qubit, .S, controls⟩] ++ after) initial =
      applyQciControlledSequence
        (before ++ [⟨qubit, .I, controls⟩] ++ after) initial) := by
  constructor
  · exact qciControlledPair_context_rewrite qubit controls .S .Sdg .I disjoint
      (by simpa [QciSingleQubitGate.operator] using Matrix2.phaseSdg_mul_phaseS)
      before after initial
  · exact qciControlledPair_context_rewrite qubit controls .Sdg .S .I disjoint
      (by simpa [QciSingleQubitGate.operator] using Matrix2.phaseS_mul_phaseSdg)
      before after initial

/-- S squared equals Z in arbitrary-width contexts with identical,
target-disjoint positive or negative controls. -/
theorem phaseSSquareZRule_qci_controlled_embedded_context {n : Nat}
    (qubit : Fin n) (controls : List (QciControl n))
    (disjoint : ∀ control, control ∈ controls → control.1 ≠ qubit)
    (before after : List (QciControlledOperation n)) (initial : QubitState n) :
    applyQciControlledSequence
      (before ++ [⟨qubit, .S, controls⟩, ⟨qubit, .S, controls⟩] ++ after) initial =
    applyQciControlledSequence
      (before ++ [⟨qubit, .Z, controls⟩] ++ after) initial := by
  exact qciControlledPair_context_rewrite qubit controls .S .S .Z disjoint
    (by simpa [QciSingleQubitGate.operator] using Matrix2.phaseS_sq)
    before after initial

/-- Hadamard involution preserves arbitrary-width contexts with identical,
target-disjoint positive or negative controls. -/
theorem hadamardInvolutionRule_qci_controlled_embedded_context {n : Nat}
    (qubit : Fin n) (controls : List (QciControl n))
    (disjoint : ∀ control, control ∈ controls → control.1 ≠ qubit)
    (before after : List (QciControlledOperation n)) (initial : QubitState n) :
    applyQciControlledSequence
      (before ++ [⟨qubit, .H, controls⟩, ⟨qubit, .H, controls⟩] ++ after) initial =
    applyQciControlledSequence
      (before ++ [⟨qubit, .I, controls⟩] ++ after) initial := by
  exact qciControlledPair_context_rewrite qubit controls .H .H .I disjoint
    (by simpa [QciSingleQubitGate.operator] using Matrix2.hadamard_sq)
    before after initial

/-- The complete v1 catalog, in stable presentation order. -/
def ruleDescriptors : List RuleDescriptor :=
  [pauliXRule, pauliYRule, pauliZRule, phaseSAdjointInverseRule,
   phaseSSquareZRule, hadamardInvolutionRule]

end QuantulateX.QProof

