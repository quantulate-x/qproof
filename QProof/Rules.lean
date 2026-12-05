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
  precondition : Prop

def pauliXRule : RuleDescriptor :=
  ⟨.pauliXInvolution, 1, .exactOperator, "QuantulateX.QProof.pauliXRule_sound", "QuantulateX.QProof.pauliXRule_qci_context", True⟩

def pauliYRule : RuleDescriptor :=
  ⟨.pauliYInvolution, 1, .exactOperator, "QuantulateX.QProof.pauliYRule_sound", "QuantulateX.QProof.pauliYRule_qci_context", True⟩

def pauliZRule : RuleDescriptor :=
  ⟨.pauliZInvolution, 1, .exactOperator, "QuantulateX.QProof.pauliZRule_sound", "QuantulateX.QProof.pauliZRule_qci_context", True⟩

def phaseSAdjointInverseRule : RuleDescriptor :=
  ⟨.phaseSAdjointInverse, 1, .exactOperator, "QuantulateX.QProof.phaseSAdjointInverseRule_sound", "QuantulateX.QProof.phaseSAdjointInverseRule_qci_context_both_orders", True⟩

def phaseSSquareZRule : RuleDescriptor :=
  ⟨.phaseSSquareZ, 1, .exactOperator, "QuantulateX.QProof.phaseSSquareZRule_sound", "QuantulateX.QProof.phaseSSquareZRule_qci_context", True⟩

def hadamardInvolutionRule : RuleDescriptor :=
  ⟨.hadamardInvolution, 1, .exactOperator, "QuantulateX.QProof.hadamardInvolutionRule_sound", "QuantulateX.QProof.hadamardInvolutionRule_qci_context", True⟩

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

/-- The complete v1 catalog, in stable presentation order. -/
def ruleDescriptors : List RuleDescriptor :=
  [pauliXRule, pauliYRule, pauliZRule, phaseSAdjointInverseRule,
   phaseSSquareZRule, hadamardInvolutionRule]

end QuantulateX.QProof

