module

public import LeanPool.C113.AppendixF.C113CenteredResetKMS

@[expose] public section


/-! The genuine bounded-operator exponential of the reset alone is CPTP.
This is an ingredient, not a CP/mixing proof for the full DRE13 base K. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.Elementwise
namespace C113
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Actual reset-only bounded-operator exponential, with its operator codomain explicit. -/
def pureResetChannel (ρ : Matrix n n ℂ) (t a : ℝ) :
    Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  NormedSpace.exp ((t : ℂ) • ((a : ℂ) • (resetProjection ρ - 1)))

/-- Exact exponential of the actual reset alone. -/
theorem pure_reset_exponential (ρ : Matrix n n ℂ) (hρ : Matrix.trace ρ = 1)
    (t a : ℝ) :
    pureResetChannel ρ t a =
      (Real.exp (-a * t) : ℂ) • (1 : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) +
        (1 - (Real.exp (-a * t) : ℂ)) • resetProjection ρ := by
  let : NormedAlgebra ℚ (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have he : NormedSpace.exp (-(a : ℂ) * (t : ℂ)) = (Real.exp (-a * t) : ℂ) := by
    rw [← Complex.exp_eq_exp_ℂ]
    simpa only [Complex.ofReal_mul, Complex.ofReal_neg] using (Complex.ofReal_exp (-a * t)).symm
  have h := exp_reset_split (K := (0 : Matrix n n ℂ →L[ℂ] Matrix n n ℂ))
    (resetProjection_idempotent hρ) (by simp) (by simp) (t : ℂ) (a : ℂ)
  have hz : (t : ℂ) • (0 : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) = 0 := by
    apply ContinuousLinearMap.ext
    intro X
    ext i j
    simp
  have hzero : NormedSpace.exp ((t : ℂ) • (0 : Matrix n n ℂ →L[ℂ] Matrix n n ℂ)) = 1 := by
    rw [hz, NormedSpace.exp_zero]
  rw [hzero] at h
  simpa only [pureResetChannel, zero_add, he] using h

@[simp] theorem pure_reset_exponential_apply (ρ : Matrix n n ℂ) (hρ : Matrix.trace ρ = 1)
    (t a : ℝ) (X : Matrix n n ℂ) :
    pureResetChannel ρ t a X =
      (Real.exp (-a * t) : ℂ) • X +
        (1 - (Real.exp (-a * t) : ℂ)) • (Matrix.trace X • ρ) := by
  rw [pure_reset_exponential ρ hρ]
  rfl

/-- The exponential is the same convex reset mixture at every finite ancilla. -/
theorem pure_reset_amplification [Nonempty n] {m : Type*}
    (β : ℝ) (E : n → ℝ) (t a : ℝ) (X : Matrix (n × m) (n × m) ℂ) :
    matrixAmplification (pureResetChannel (diagonalGibbs β E) t a) X =
      (Real.exp (-a * t) : ℂ) • X + (1 - (Real.exp (-a * t) : ℂ)) •
        matrixAmplification (resetProjection (diagonalGibbs β E)) X := by
  ext b c
  simp only [matrixAmplification, pure_reset_exponential_apply _ (diagonalGibbs_trace β E),
    Matrix.add_apply, Matrix.smul_apply]
  rfl

/-- Actual pure reset exponential CPTP at all finite ancilla dimensions. -/
theorem pure_gibbs_reset_exponential_cptp [Nonempty n] {m : Type*}
    [Fintype m] [DecidableEq m] (β : ℝ) (E : n → ℝ) {t a : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosSemidef) :
    (matrixAmplification (pureResetChannel (diagonalGibbs β E) t a) X).PosSemidef ∧
    Matrix.trace (matrixAmplification (pureResetChannel (diagonalGibbs β E) t a) X) = Matrix.trace X := by
  rw [pure_reset_amplification]
  have he : 0 ≤ (Real.exp (-a * t) : ℂ) := by exact_mod_cast (Real.exp_pos (-a*t)).le
  have he1 : 0 ≤ 1 - (Real.exp (-a * t) : ℂ) := by
    have hle : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact_mod_cast sub_nonneg.mpr hle
  constructor
  · exact (hX.smul he).add ((gibbs_reset_amplification_posSemidef β E hX).smul he1)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      resetProjection_amplification_trace _ (diagonalGibbs_trace β E)]
    simp only [smul_eq_mul]
    ring

/-- Exact state deviation for reset alone: all genuine matrix norms may be
applied to this algebraic identity, but no trace-norm API is asserted here. -/
theorem pure_reset_deviation (ρ : Matrix n n ℂ) (hρ : Matrix.trace ρ = 1)
    (t a : ℝ) (X : Matrix n n ℂ) (hX : Matrix.trace X = 1) :
    pureResetChannel ρ t a X - ρ =
      (Real.exp (-a * t) : ℂ) • (X - ρ) := by
  rw [pure_reset_exponential_apply ρ hρ, hX, one_smul]
  module

/-- Actual centered Gibbs reset operator is the same reset-only generator. -/
theorem centered_gibbs_reset_operator [Nonempty n] (β : ℝ) (E : n → ℝ) :
    gkslOperator 0 (centeredResetJump (resetGibbsWeights β E)) =
      resetProjection (diagonalGibbs β E) - 1 := by
  apply ContinuousLinearMap.ext
  intro X
  exact gibbs_centered_reset_actual_gksl β E X

end C113
