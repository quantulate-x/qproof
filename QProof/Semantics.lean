import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

namespace QuantulateX.QProof

/-- A concrete 2×2 matrix over the complex numbers. -/
structure Matrix2 where
  m00 : ℂ
  m01 : ℂ
  m10 : ℂ
  m11 : ℂ

namespace Matrix2

@[ext]
theorem ext {left right : Matrix2}
    (h00 : left.m00 = right.m00)
    (h01 : left.m01 = right.m01)
    (h10 : left.m10 = right.m10)
    (h11 : left.m11 = right.m11) : left = right := by
  cases left
  cases right
  simp_all

/-- Ordinary matrix multiplication in row-major form. -/
def mul (left right : Matrix2) : Matrix2 where
  m00 := left.m00 * right.m00 + left.m01 * right.m10
  m01 := left.m00 * right.m01 + left.m01 * right.m11
  m10 := left.m10 * right.m00 + left.m11 * right.m10
  m11 := left.m10 * right.m01 + left.m11 * right.m11

/-- Scalar multiplication, used to define global phase. -/
def scale (scalar : ℂ) (matrix : Matrix2) : Matrix2 where
  m00 := scalar * matrix.m00
  m01 := scalar * matrix.m01
  m10 := scalar * matrix.m10
  m11 := scalar * matrix.m11

def identity : Matrix2 := ⟨1, 0, 0, 1⟩
def pauliX : Matrix2 := ⟨0, 1, 1, 0⟩
def pauliY : Matrix2 := ⟨0, -Complex.I, Complex.I, 0⟩
def pauliZ : Matrix2 := ⟨1, 0, 0, -1⟩
def phaseS : Matrix2 := ⟨1, 0, 0, Complex.I⟩
def phaseSdg : Matrix2 := ⟨1, 0, 0, -Complex.I⟩

/-- Hadamard matrix parameterized by its normalization coefficient. -/
def hadamardScaled (coefficient : ℂ) : Matrix2 :=
  ⟨coefficient, coefficient, coefficient, -coefficient⟩

/-- The QCI 1.0 Hadamard coefficient 1 / sqrt(2). -/
noncomputable def hadamard : Matrix2 :=
  hadamardScaled (↑((Real.sqrt 2)⁻¹) : ℂ)

theorem mul_assoc (a b c : Matrix2) :
    mul (mul a b) c = mul a (mul b c) := by
  ext <;> simp [mul] <;> ring

theorem identity_mul (a : Matrix2) : mul identity a = a := by
  ext <;> simp [mul, identity]

theorem mul_identity (a : Matrix2) : mul a identity = a := by
  ext <;> simp [mul, identity]

theorem pauliX_sq : mul pauliX pauliX = identity := by
  ext <;> simp [mul, pauliX, identity]

theorem pauliY_sq : mul pauliY pauliY = identity := by
  ext <;> simp [mul, pauliY, identity]

theorem pauliZ_sq : mul pauliZ pauliZ = identity := by
  ext <;> simp [mul, pauliZ, identity]

theorem phaseS_mul_phaseSdg : mul phaseS phaseSdg = identity := by
  ext <;> simp [mul, phaseS, phaseSdg, identity]

theorem phaseSdg_mul_phaseS : mul phaseSdg phaseS = identity := by
  ext <;> simp [mul, phaseS, phaseSdg, identity]

theorem phaseS_sq : mul phaseS phaseS = pauliZ := by
  ext <;> simp [mul, phaseS, pauliZ]

theorem hadamardScaled_mul_self (coefficient : ℂ) :
    mul (hadamardScaled coefficient) (hadamardScaled coefficient) =
      ⟨2 * coefficient * coefficient, 0, 0, 2 * coefficient * coefficient⟩ := by
  ext <;> simp [mul, hadamardScaled] <;> ring

theorem hadamardScaled_sq_of_normalized (coefficient : ℂ)
    (normalization : 2 * coefficient * coefficient = 1) :
    mul (hadamardScaled coefficient) (hadamardScaled coefficient) = identity := by
  rw [hadamardScaled_mul_self]
  simp [identity, normalization]

theorem standard_hadamard_coefficient_normalized :
    2 * (↑((Real.sqrt 2)⁻¹) : ℂ) * ↑((Real.sqrt 2)⁻¹) = 1 := by
  have hroot : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  have hsquare : Real.sqrt (2 : ℝ) ^ 2 = 2 := by
    rw [Real.sq_sqrt]
    norm_num
  have hreal : 2 * (Real.sqrt (2 : ℝ))⁻¹ * (Real.sqrt (2 : ℝ))⁻¹ = 1 := by
    field_simp [hroot]
    nlinarith [hsquare]
  exact_mod_cast hreal

theorem hadamard_sq : mul hadamard hadamard = identity := by
  exact hadamardScaled_sq_of_normalized _ standard_hadamard_coefficient_normalized

end Matrix2

/-- Equality as exact complex matrices. -/
def ExactOperatorEq (left right : Matrix2) : Prop := left = right

/-- Equality after multiplication by a unit-modulus global scalar. -/
def UpToGlobalPhase (left right : Matrix2) : Prop :=
  ∃ phase : ℂ, phase * star phase = 1 ∧ left = Matrix2.scale phase right

theorem exact_operator_equality_implies_global_phase
    {left right : Matrix2} (h : ExactOperatorEq left right) :
    UpToGlobalPhase left right := by
  cases h
  refine ⟨1, by simp, ?_⟩
  ext <;> simp [Matrix2.scale]


/-- Equality preserved when the same single-qubit operator context is
composed before and after both sides. This is an algebraic 2×2 context,
not yet a multi-qubit QCI circuit-context theorem. -/
def SingleQubitContextEq (left right : Matrix2) : Prop :=
  ∀ leftContext rightContext : Matrix2,
    Matrix2.mul (Matrix2.mul leftContext left) rightContext =
      Matrix2.mul (Matrix2.mul leftContext right) rightContext

theorem exact_operator_equality_implies_single_qubit_context
    {left right : Matrix2} (h : ExactOperatorEq left right) :
    SingleQubitContextEq left right := by
  intro leftContext rightContext
  rw [h]


/-- Composes a single-qubit operation sequence in QCI array order.
Each later operation multiplies the accumulated operator from the left. -/
def circuitOperator (operations : List Matrix2) : Matrix2 :=
  operations.foldr (fun operation accumulated => Matrix2.mul accumulated operation)
    Matrix2.identity

theorem circuitOperator_append (left right : List Matrix2) :
    circuitOperator (left ++ right) =
      Matrix2.mul (circuitOperator right) (circuitOperator left) := by
  induction left with
  | nil =>
      simp [circuitOperator, Matrix2.mul_identity]
  | cons head tail ih =>
      change Matrix2.mul (circuitOperator (tail ++ right)) head =
        Matrix2.mul (circuitOperator right) (Matrix2.mul (circuitOperator tail) head)
      rw [ih, Matrix2.mul_assoc]

/-- Splits a circuit sequence into before, middle, and after contexts. -/
theorem circuitOperator_context
    (before middle after : List Matrix2) :
    circuitOperator (before ++ middle ++ after) =
      Matrix2.mul (circuitOperator after)
        (Matrix2.mul (circuitOperator middle) (circuitOperator before)) := by
  rw [circuitOperator_append, circuitOperator_append]

/-- Replacing an adjacent pair by an exactly equal product preserves every
single-qubit circuit context. -/
def CircuitContextEq (left right replacement : Matrix2) : Prop :=
  ∀ before after : List Matrix2,
    circuitOperator (before ++ [left, right] ++ after) =
      circuitOperator (before ++ [replacement] ++ after)

theorem exact_pair_rewrite_implies_circuit_context
    {left right replacement : Matrix2}
    (h : Matrix2.mul right left = replacement) :
    CircuitContextEq left right replacement := by
  intro before after
  rw [circuitOperator_context, circuitOperator_context]
  have hpair : circuitOperator [left, right] = replacement := by
    simp [circuitOperator, Matrix2.identity_mul, h]
  have hreplacement : circuitOperator [replacement] = replacement := by
    simp [circuitOperator, Matrix2.identity_mul]
  rw [hpair, hreplacement]

/-- The one-qubit gate subset whose QCI matrix mapping is formalized in v1. -/
inductive QciSingleQubitGate
  | I
  | X
  | Y
  | Z
  | H
  | S
  | Sdg
  deriving DecidableEq, Repr

noncomputable def QciSingleQubitGate.operator : QciSingleQubitGate → Matrix2
  | .I => Matrix2.identity
  | .X => Matrix2.pauliX
  | .Y => Matrix2.pauliY
  | .Z => Matrix2.pauliZ
  | .H => Matrix2.hadamard
  | .S => Matrix2.phaseS
  | .Sdg => Matrix2.phaseSdg

/-- Total operator for a QCI single-qubit gate sequence in array order. -/
noncomputable def qciCircuitOperator (operations : List QciSingleQubitGate) : Matrix2 :=
  circuitOperator (operations.map QciSingleQubitGate.operator)

theorem qciCircuit_context_rewrite
    {left right replacement : QciSingleQubitGate}
    (h : Matrix2.mul right.operator left.operator = replacement.operator)
    (before after : List QciSingleQubitGate) :
    qciCircuitOperator (before ++ [left, right] ++ after) =
      qciCircuitOperator (before ++ [replacement] ++ after) := by
  simpa [qciCircuitOperator, List.map_append] using
    exact_pair_rewrite_implies_circuit_context h
      (before.map QciSingleQubitGate.operator)
      (after.map QciSingleQubitGate.operator)

/-- A computational-basis assignment for an n-qubit register. -/
abbrev QubitBasis (n : Nat) := Fin n → Bool

/-- A pure n-qubit state in the computational basis. -/
abbrev QubitState (n : Nat) := QubitBasis n → ℂ

/-- Change exactly one bit of a computational-basis assignment. -/
def updateQubit {n : Nat} (basis : QubitBasis n) (qubit : Fin n)
    (value : Bool) : QubitBasis n :=
  fun index => if index = qubit then value else basis index

@[simp]
theorem updateQubit_same {n : Nat} (basis : QubitBasis n)
    (qubit : Fin n) (value : Bool) :
    updateQubit basis qubit value qubit = value := by
  simp [updateQubit]

@[simp]
theorem updateQubit_other {n : Nat} (basis : QubitBasis n)
    (qubit index : Fin n) (different : index ≠ qubit) (value : Bool) :
    updateQubit basis qubit value index = basis index := by
  simp [updateQubit, different]

/-- Replacing a basis bit by its current value leaves the basis unchanged. -/
theorem updateQubit_self {n : Nat} (basis : QubitBasis n) (qubit : Fin n) :
    updateQubit basis qubit (basis qubit) = basis := by
  funext index
  by_cases same : index = qubit
  · subst index
    simp [updateQubit]
  · simp [updateQubit, same]

/-- Read a 2×2 matrix entry using Boolean row/column indices. -/
def Matrix2.entry (matrix : Matrix2) (row column : Bool) : ℂ :=
  match row, column with
  | false, false => matrix.m00
  | false, true => matrix.m01
  | true, false => matrix.m10
  | true, true => matrix.m11

/-- Apply a single-qubit operator at an arbitrary register position.
The output amplitude is the sum over the two possible input values of
the selected qubit; every other basis bit is unchanged. -/
def applyEmbedded {n : Nat} (matrix : Matrix2) (qubit : Fin n)
    (state : QubitState n) : QubitState n :=
  fun output =>
    ∑ input : Bool,
      Matrix2.entry matrix (output qubit) input *
        state (updateQubit output qubit input)

/-- Updating the same qubit twice is equivalent to keeping only the
last update. -/
theorem updateQubit_update {n : Nat} (basis : QubitBasis n) (qubit : Fin n)
    (first second : Bool) :
    updateQubit (updateQubit basis qubit first) qubit second =
      updateQubit basis qubit second := by
  funext index
  by_cases same : index = qubit <;> simp [updateQubit, same]

/-- Exact equality of local matrices lifts to equality of their embedded
state-vector transformations at every qubit position. -/
theorem applyEmbedded_matrix_congr {n : Nat} {left right : Matrix2}
    (same : left = right) (qubit : Fin n) (state : QubitState n) :
    applyEmbedded left qubit state = applyEmbedded right qubit state := by
  subst right
  rfl

/-- Applying two local operators successively at the same qubit is
equivalent to applying their ordinary 2×2 matrix product. -/
theorem applyEmbedded_mul {n : Nat} (left right : Matrix2) (qubit : Fin n)
    (state : QubitState n) :
    applyEmbedded left qubit (applyEmbedded right qubit state) =
      applyEmbedded (Matrix2.mul left right) qubit state := by
  funext output
  cases h : output qubit <;>
    simp [applyEmbedded, Matrix2.entry, Matrix2.mul, h, updateQubit_update] <;>
    ring

/-- A QCI control predicate: the indexed qubit must have the requested
computational-basis value. -/
abbrev QciControl (n : Nat) := Fin n × Bool

/-- All control predicates must match the computational-basis assignment. -/
def controlsMatch {n : Nat} (controls : List (QciControl n))
    (basis : QubitBasis n) : Prop :=
  ∀ control, control ∈ controls → basis control.1 = control.2

/-- Changing the target bit cannot change a disjoint set of control predicates. -/
theorem controlsMatch_updateQubit {n : Nat}
    (controls : List (QciControl n)) (basis : QubitBasis n)
    (target : Fin n) (value : Bool)
    (disjoint : ∀ control, control ∈ controls → control.1 ≠ target) :
    controlsMatch controls (updateQubit basis target value) ↔
      controlsMatch controls basis := by
  constructor <;> intro hmatch control member
  · have different := disjoint control member
    simpa [updateQubit, different] using hmatch control member
  · have different := disjoint control member
    simpa [updateQubit, different] using hmatch control member

/-- Apply a single-qubit matrix only when every positive/negative QCI
control predicate matches. Otherwise the operation is identity. -/
noncomputable def applyControlledEmbedded {n : Nat} (matrix : Matrix2) (target : Fin n)
    (controls : List (QciControl n)) (state : QubitState n) : QubitState n := by
  classical
  exact fun output =>
    if controlsMatch controls output then
      ∑ input : Bool,
        Matrix2.entry matrix (output target) input *
          state (updateQubit output target input)
    else
      state output

/-- An empty control list is exactly the ordinary local operator embedding. -/
theorem applyControlledEmbedded_nil {n : Nat} (matrix : Matrix2)
    (target : Fin n) (state : QubitState n) :
    applyControlledEmbedded matrix target [] state =
      applyEmbedded matrix target state := by
  classical
  funext output
  simp [applyControlledEmbedded, controlsMatch, applyEmbedded]

/-- Two controlled local operators with identical, target-disjoint controls
compose by multiplying their ordinary 2×2 matrices. This includes negative
controls because each predicate stores its required Boolean value. -/
theorem applyControlledEmbedded_mul {n : Nat}
    (left right : Matrix2) (target : Fin n)
    (controls : List (QciControl n)) (state : QubitState n)
    (disjoint : ∀ control, control ∈ controls → control.1 ≠ target) :
    applyControlledEmbedded left target controls
        (applyControlledEmbedded right target controls state) =
      applyControlledEmbedded (Matrix2.mul left right) target controls state := by
  classical
  funext output
  by_cases active : controlsMatch controls output
  · have activeAfter : ∀ input : Bool,
        controlsMatch controls (updateQubit output target input) := by
      intro input
      exact (controlsMatch_updateQubit controls output target input disjoint).2 active
    simpa [applyControlledEmbedded, applyEmbedded, active, activeAfter,
      updateQubit_update] using
      congrFun (applyEmbedded_mul left right target state) output
  · simp [applyControlledEmbedded, active]

/-- A circuit operation consisting of a one-qubit gate and QCI control
predicates. The target and controls are distinct for validated QCI input. -/
structure QciControlledOperation (n : Nat) where
  qubit : Fin n
  gate : QciSingleQubitGate
  controls : List (QciControl n)
  deriving DecidableEq, Repr

/-- Apply one controlled or uncontrolled QCI single-qubit operation. -/
noncomputable def applyQciControlledGate {n : Nat}
    (operation : QciControlledOperation n) (state : QubitState n) :
    QubitState n :=
  applyControlledEmbedded operation.gate.operator operation.qubit
    operation.controls state

/-- Execute controlled and uncontrolled single-qubit operations in array order. -/
noncomputable def applyQciControlledSequence {n : Nat}
    (operations : List (QciControlledOperation n)) (initial : QubitState n) :
    QubitState n :=
  operations.foldl (fun state operation => applyQciControlledGate operation state)
    initial

/-- Controlled sequence concatenation follows QCI operation-array order. -/
theorem applyQciControlledSequence_append {n : Nat}
    (before after : List (QciControlledOperation n)) (initial : QubitState n) :
    applyQciControlledSequence (before ++ after) initial =
      applyQciControlledSequence after (applyQciControlledSequence before initial) := by
  simp [applyQciControlledSequence, List.foldl_append]

/-- A locally state-preserving controlled adjacent-pair rewrite remains valid
under arbitrary preceding/following controlled or uncontrolled gate sequences. -/
theorem applyQciControlledSequence_context_rewrite {n : Nat}
    {left right replacement : QciControlledOperation n}
    (pairPreserved : ∀ state : QubitState n,
      applyQciControlledGate right (applyQciControlledGate left state) =
        applyQciControlledGate replacement state)
    (before after : List (QciControlledOperation n)) (initial : QubitState n) :
    applyQciControlledSequence (before ++ [left, right] ++ after) initial =
      applyQciControlledSequence (before ++ [replacement] ++ after) initial := by
  rw [applyQciControlledSequence_append (before ++ [left, right]) after initial]
  rw [applyQciControlledSequence_append (before ++ [replacement]) after initial]
  apply congrArg (applyQciControlledSequence after)
  rw [applyQciControlledSequence_append before [left, right] initial]
  rw [applyQciControlledSequence_append before [replacement] initial]
  simpa [applyQciControlledSequence] using
    pairPreserved (applyQciControlledSequence before initial)

/-- An exact gate-pair identity lifts to arbitrary-width contexts with the
same target and the same target-disjoint positive/negative control predicates. -/
theorem qciControlledPair_context_rewrite {n : Nat}
    (qubit : Fin n) (controls : List (QciControl n))
    (left right replacement : QciSingleQubitGate)
    (disjoint : ∀ control, control ∈ controls → control.1 ≠ qubit)
    (product : Matrix2.mul right.operator left.operator = replacement.operator)
    (before after : List (QciControlledOperation n)) (initial : QubitState n) :
    applyQciControlledSequence
      (before ++ [⟨qubit, left, controls⟩, ⟨qubit, right, controls⟩] ++ after) initial =
    applyQciControlledSequence
      (before ++ [⟨qubit, replacement, controls⟩] ++ after) initial := by
  apply applyQciControlledSequence_context_rewrite
  intro state
  change applyControlledEmbedded right.operator qubit controls
      (applyControlledEmbedded left.operator qubit controls state) =
    applyControlledEmbedded replacement.operator qubit controls state
  rw [applyControlledEmbedded_mul, product]
  exact disjoint

/-- A QCI 1.0 single-qubit gate placed at a concrete register position. -/
structure QciEmbeddedOperation (n : Nat) where
  qubit : Fin n
  gate : QciSingleQubitGate
  deriving DecidableEq, Repr

/-- Apply one embedded QCI gate to an n-qubit state. -/
noncomputable def applyQciEmbeddedGate {n : Nat}
    (operation : QciEmbeddedOperation n) (state : QubitState n) :
    QubitState n :=
  applyEmbedded operation.gate.operator operation.qubit state

/-- Apply embedded QCI gates in source-array order. -/
noncomputable def applyQciEmbeddedSequence {n : Nat}
    (operations : List (QciEmbeddedOperation n)) (initial : QubitState n) :
    QubitState n :=
  operations.foldl (fun state operation => applyQciEmbeddedGate operation state)
    initial

/-- Executing a concatenated gate list is equivalent to executing
the first list and then the second list. -/
theorem applyEmbeddedSequence_append {n : Nat}
    (before after : List (QciEmbeddedOperation n)) (initial : QubitState n) :
    applyQciEmbeddedSequence (before ++ after) initial =
      applyQciEmbeddedSequence after (applyQciEmbeddedSequence before initial) := by
  simp [applyQciEmbeddedSequence, List.foldl_append]

/-- A locally state-preserving adjacent-pair rewrite remains valid under
arbitrary preceding and following embedded QCI gate sequences. This theorem
isolates the context-lifting step from the still-to-be-proved local
embedded-operator composition law. -/
theorem applyEmbeddedSequence_context_rewrite {n : Nat}
    {left right replacement : QciEmbeddedOperation n}
    (pairPreserved : ∀ state : QubitState n,
      applyQciEmbeddedGate right (applyQciEmbeddedGate left state) =
        applyQciEmbeddedGate replacement state)
    (before after : List (QciEmbeddedOperation n)) (initial : QubitState n) :
    applyQciEmbeddedSequence (before ++ [left, right] ++ after) initial =
      applyQciEmbeddedSequence (before ++ [replacement] ++ after) initial := by
  rw [applyEmbeddedSequence_append (before ++ [left, right]) after initial]
  rw [applyEmbeddedSequence_append (before ++ [replacement]) after initial]
  apply congrArg (applyQciEmbeddedSequence after)
  rw [applyEmbeddedSequence_append before [left, right] initial]
  rw [applyEmbeddedSequence_append before [replacement] initial]
  simpa [applyQciEmbeddedSequence] using
    pairPreserved (applyQciEmbeddedSequence before initial)

/-- An exact single-qubit gate-pair identity lifts to an arbitrary-width
QCI circuit context when both gates act on the same register position.
The surrounding sequence may contain gates on any register positions. -/
theorem qciEmbeddedPair_context_rewrite {n : Nat}
    (qubit : Fin n) (left right replacement : QciSingleQubitGate)
    (product : Matrix2.mul right.operator left.operator = replacement.operator)
    (before after : List (QciEmbeddedOperation n)) (initial : QubitState n) :
    applyQciEmbeddedSequence
      (before ++ [⟨qubit, left⟩, ⟨qubit, right⟩] ++ after) initial =
    applyQciEmbeddedSequence
      (before ++ [⟨qubit, replacement⟩] ++ after) initial := by
  apply applyEmbeddedSequence_context_rewrite
  intro state
  change applyEmbedded right.operator qubit
      (applyEmbedded left.operator qubit state) =
    applyEmbedded replacement.operator qubit state
  rw [applyEmbedded_mul, product]

/-- Embedding the identity matrix at any register position leaves the
entire n-qubit state unchanged. -/
theorem applyEmbedded_identity {n : Nat} (qubit : Fin n)
    (state : QubitState n) :
    applyEmbedded Matrix2.identity qubit state = state := by
  funext output
  cases h : output qubit <;>
    simp [applyEmbedded, Matrix2.entry, Matrix2.identity, h] <;>
    rw [← h, updateQubit_self]

theorem negative_identity_is_global_phase_equivalent :
    UpToGlobalPhase (Matrix2.scale (-1) Matrix2.identity) Matrix2.identity := by
  refine ⟨-1, by simp, ?_⟩
  rfl

theorem negative_identity_is_not_exactly_equal :
    ¬ ExactOperatorEq (Matrix2.scale (-1) Matrix2.identity) Matrix2.identity := by
  intro h
  have h00 := congrArg Matrix2.m00 h
  have impossible : (-1 : ℂ) = 1 := by
    simpa [Matrix2.scale, Matrix2.identity] using h00
  exact (by norm_num : (-1 : ℂ) ≠ 1) impossible

end QuantulateX.QProof
