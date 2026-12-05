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
  precondition : Prop

def pauliXRule : RuleDescriptor :=
  ⟨.pauliXInvolution, 1, .exactOperator, "QuantulateX.QProof.pauliXRule_sound", True⟩

def pauliYRule : RuleDescriptor :=
  ⟨.pauliYInvolution, 1, .exactOperator, "QuantulateX.QProof.pauliYRule_sound", True⟩

def pauliZRule : RuleDescriptor :=
  ⟨.pauliZInvolution, 1, .exactOperator, "QuantulateX.QProof.pauliZRule_sound", True⟩

def phaseSAdjointInverseRule : RuleDescriptor :=
  ⟨.phaseSAdjointInverse, 1, .exactOperator, "QuantulateX.QProof.phaseSAdjointInverseRule_sound", True⟩

def phaseSSquareZRule : RuleDescriptor :=
  ⟨.phaseSSquareZ, 1, .exactOperator, "QuantulateX.QProof.phaseSSquareZRule_sound", True⟩

def hadamardInvolutionRule : RuleDescriptor :=
  ⟨.hadamardInvolution, 1, .exactOperator, "QuantulateX.QProof.hadamardInvolutionRule_sound", True⟩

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
    ExactOperatorEq (Matrix2.mul Matrix2.phaseS Matrix2.phaseSdg) Matrix2.identity :=
  Matrix2.phaseS_mul_phaseSdg

theorem phaseSAdjointInverseRule_sound_reverse :
    ExactOperatorEq (Matrix2.mul Matrix2.phaseSdg Matrix2.phaseS) Matrix2.identity :=
  Matrix2.phaseSdg_mul_phaseS

theorem phaseSSquareZRule_sound :
    ExactOperatorEq (Matrix2.mul Matrix2.phaseS Matrix2.phaseS) Matrix2.pauliZ :=
  Matrix2.phaseS_sq

theorem hadamardInvolutionRule_sound :
    ExactOperatorEq (Matrix2.mul Matrix2.hadamard Matrix2.hadamard) Matrix2.identity :=
  Matrix2.hadamard_sq

end QuantulateX.QProof

/-- The complete v1 catalog, in stable presentation order. -/
def ruleDescriptors : List RuleDescriptor :=
  [pauliXRule, pauliYRule, pauliZRule, phaseSAdjointInverseRule,
   phaseSSquareZRule, hadamardInvolutionRule]

theorem ruleDescriptors_all_exact :
    ∀ descriptor ∈ ruleDescriptors, descriptor.equivalence = .exactOperator := by
  intro descriptor h
  simp [ruleDescriptors, pauliXRule, pauliYRule, pauliZRule,
    phaseSAdjointInverseRule, phaseSSquareZRule, hadamardInvolutionRule] at h
  subst descriptor
  rfl
