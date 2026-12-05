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
