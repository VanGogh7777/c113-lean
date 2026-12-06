module

public import LeanPool.C113.AppendixF.C113DiagonalGibbs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section


/-! The actual matrix reset projection and equation (41), via the bounded
complex-linear operator exponential.  The matrix norm used for boundedness is
the finite entrywise supremum norm; this file makes no trace/diamond norm or
complete-positivity claim. -/

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Elementwise
-- Match Matrix's explicit topology with the topology induced by its chosen norm.
set_option backward.isDefEq.respectTransparency false
namespace C113
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- All complex matrices, with their finite entrywise supremum norm. -/
abbrev resetStateSpace (n : Type*) := Matrix n n ℂ

/-- The genuine complex-linear map X ↦ ρ Tr(X). -/
def resetProjectionLinear (ρ : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := Matrix.trace X • ρ
  map_add' X Y := by simp [Matrix.trace_add, add_smul]
  map_smul' c X := by simp [Matrix.trace_smul, smul_smul]

/-- Boundedness follows from finite dimensionality, with no assumed norm bound. -/
def resetProjection (ρ : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  (resetProjectionLinear ρ).toContinuousLinearMap

@[simp] lemma resetProjection_apply (ρ X : Matrix n n ℂ) :
    resetProjection ρ X = Matrix.trace X • ρ := rfl

theorem resetProjection_idempotent {ρ : Matrix n n ℂ}
    (hρ : Matrix.trace ρ = 1) : resetProjection ρ * resetProjection ρ = resetProjection ρ := by
  ext X
  simp [ContinuousLinearMap.mul_apply, Matrix.trace_smul, hρ]

lemma generator_add {k : Type*} [Fintype k] (B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (X Y : Matrix n n ℂ) :
    generator B L (X + Y) = generator B L X + generator B L Y := by
  simp only [generator, noiseMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib,
    smul_add]
  module

/-- The accepted GKSL state-acting formula as a bounded complex-linear operator. -/
def gkslOperator {k : Type*} [Fintype k] (B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := generator B L
    map_add' := generator_add B L
    map_smul' := generator_smul B L }

@[simp] lemma gkslOperator_apply {k : Type*} [Fintype k]
    (B : Matrix n n ℂ) (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    gkslOperator B L X = generator B L X := rfl

theorem gksl_reset_annihilate {k : Type*} [Fintype k]
    {B ρ : Matrix n n ℂ} (hB : B.IsHermitian) (L : k → Matrix n n ℂ)
    (hstat : generator B L ρ = 0) :
    gkslOperator B L * resetProjection ρ = 0 ∧
      resetProjection ρ * gkslOperator B L = 0 := by
  constructor
  · ext X
    simp [ContinuousLinearMap.mul_apply, generator_smul, hstat]
  · ext X
    simp [ContinuousLinearMap.mul_apply, generator_trace_preserving hB L]

section ExponentialAlgebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

lemma idempotent_pow_succ {P : A} (hP : P * P = P) (m : ℕ) : P ^ (m + 1) = P := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, hP]

/-- Exponential of an idempotent is proved from the convergent exponential series. -/
theorem exp_smul_idempotent {P : A} (hP : P * P = P) (z : ℂ) :
    NormedSpace.exp (z • P) = 1 + (NormedSpace.exp z - 1) • P := by
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • P)
  have hz := NormedSpace.expSeries_summable' (𝕂 := ℂ) z
  have htail : Summable (fun m : ℕ ↦ (↑(m + 1).factorial : ℂ)⁻¹ * z ^ (m + 1)) := by
    simpa only [Function.comp_def, Nat.succ_eq_add_one, smul_eq_mul] using hz.comp_injective Nat.succ_injective
  have htailval : (∑' m : ℕ, (↑(m + 1).factorial : ℂ)⁻¹ * z ^ (m + 1)) =
      NormedSpace.exp z - 1 := by
    have h := hz.tsum_eq_zero_add
    rw [← congrFun (NormedSpace.exp_eq_tsum ℂ) z] at h
    simpa [smul_eq_mul] using (eq_sub_iff_add_eq.mpr (by simpa [add_comm] using h.symm))
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) (z • P), hs.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  congr 1
  simp_rw [smul_pow, idempotent_pow_succ hP, smul_smul]
  rw [htail.tsum_smul_const, htailval]

/-- Generic Banach-algebra reset exponential; both annihilation assumptions are algebraic. -/
theorem exp_reset_split {K P : A} (hP : P * P = P)
    (hKP : K * P = 0) (hPK : P * K = 0) (t a : ℂ) :
    NormedSpace.exp (t • (K + a • (P - 1))) =
      NormedSpace.exp (-a * t) • NormedSpace.exp (t • K) +
        (1 - NormedSpace.exp (-a * t)) • P := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hcomm : Commute K (P - 1) := by
    change K * (P - 1) = (P - 1) * K
    simp [mul_sub, sub_mul, hKP, hPK]
  have hEP : NormedSpace.exp (t • K) * P = P := by
    have h : SemiconjBy P (0 : A) (t • K) := by
      change P * 0 = (t • K) * P
      simp [smul_mul_assoc, hKP]
    simpa only [NormedSpace.exp_zero, mul_one] using h.exp_right.symm
  have hsplit : t • (K + a • (P - 1)) = t • K + (t * a) • (P - 1) := by
    simp [smul_add, smul_smul]
  rw [hsplit, NormedSpace.exp_add_of_commute (hcomm.smul_left t |>.smul_right (t * a))]
  have hid : (t * a) • (P - 1) = (t * a) • P + (-(t * a)) • (1 : A) := by
    simp [smul_sub, sub_eq_add_neg]
  rw [hid, NormedSpace.exp_add_of_commute ((Commute.one_right ((t * a) • P)).smul_right (-(t * a)))]
  rw [exp_smul_idempotent hP]
  have hexpone : NormedSpace.exp ((-(t * a)) • (1 : A)) =
      NormedSpace.exp (-(t * a)) • (1 : A) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := A) (-(t * a))).symm
  rw [hexpone]
  have he : NormedSpace.exp (-(t * a)) * NormedSpace.exp (t * a) = (1 : ℂ) := by
    rw [← NormedSpace.exp_add, neg_add_cancel, NormedSpace.exp_zero]
  simp only [mul_add, add_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hEP]
  rw [mul_comm t a] at he ⊢
  simp only [neg_mul] at *
  module_nf
  simp only [he]
  module

end ExponentialAlgebra

/-- GKSL operator with the actual finite diagonal Gibbs completion. -/
def modularGibbsOperator {k : Type*} [Fintype k] (β : ℝ) (E : n → ℝ)
    (L : k → Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  gkslOperator (thermalCompletion (gibbsMass β E) (jumpIntensity L)) L

theorem modularGibbs_reset_annihilate {k : Type*} [Fintype k]
    (β : ℝ) (E : n → ℝ) (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) :
    modularGibbsOperator β E L * resetProjection (diagonalGibbs β E) = 0 ∧
      resetProjection (diagonalGibbs β E) * modularGibbsOperator β E L = 0 := by
  exact gksl_reset_annihilate
    (thermalCompletion_hermitian _ (jumpIntensity_hermitian L)) L
    (diagonal_gibbs_stationary β E L hL)

/-- A diagonal real reference jump includes the source's onsite Z₁ in its diagonal basis. -/
def diagonalReferenceOperator (d : n → ℝ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  gkslOperator 0 (fun _ : Unit ↦ diagonalHamiltonian d)

theorem diagonal_reference_gibbs_stationary (β : ℝ) (E d : n → ℝ) :
    generator 0 (fun _ : Unit ↦ diagonalHamiltonian d) (diagonalGibbs β E) = 0 := by
  have hZ : (diagonalHamiltonian d)ᴴ = diagonalHamiltonian d :=
    (modularDiagonal_hermitian d).eq
  rw [diagonalGibbs_eq_diagonal]
  simp only [generator, noiseMap, jumpIntensity, Finset.univ_unique, Finset.sum_singleton,
    zero_mul, mul_zero, sub_self, smul_zero, zero_add, hZ, diagonalHamiltonian,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp [smul_eq_mul]
    ring
  · simp [h]

theorem diagonalReference_reset_annihilate (β : ℝ) (E d : n → ℝ) :
    diagonalReferenceOperator d * resetProjection (diagonalGibbs β E) = 0 ∧
      resetProjection (diagonalGibbs β E) * diagonalReferenceOperator d = 0 := by
  exact gksl_reset_annihilate Matrix.isHermitian_zero _
    (diagonal_reference_gibbs_stationary β E d)

/-- The source's base K: diagonal reference GKSL plus a scaled completed modular GKSL. -/
def gibbsResetBase {k : Type*} [Fintype k] (β : ℝ) (E d : n → ℝ)
    (L : k → Matrix n n ℂ) (a : ℝ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  diagonalReferenceOperator d + (a : ℂ) • modularGibbsOperator β E L

theorem gibbsResetBase_annihilate {k : Type*} [Fintype k]
    (β : ℝ) (E d : n → ℝ) (L : k → Matrix n n ℂ) (a : ℝ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) :
    gibbsResetBase β E d L a * resetProjection (diagonalGibbs β E) = 0 ∧
      resetProjection (diagonalGibbs β E) * gibbsResetBase β E d L a = 0 := by
  obtain ⟨h1, h2⟩ := diagonalReference_reset_annihilate β E d
  obtain ⟨h3, h4⟩ := modularGibbs_reset_annihilate β E L hL
  constructor
  · rw [gibbsResetBase, add_mul, h1, zero_add]
    change (((a : ℂ) • modularGibbsOperator β E L).comp
      (resetProjection (diagonalGibbs β E))) = 0
    rw [ContinuousLinearMap.smul_comp]
    change (a : ℂ) • (modularGibbsOperator β E L *
      resetProjection (diagonalGibbs β E)) = 0
    rw [h3]
    ext X i j
    simp
  · rw [gibbsResetBase, mul_add, h2, zero_add]
    change ((resetProjection (diagonalGibbs β E)).comp
      ((a : ℂ) • modularGibbsOperator β E L)) = 0
    rw [ContinuousLinearMap.comp_smul]
    change (a : ℂ) • (resetProjection (diagonalGibbs β E) *
      modularGibbsOperator β E L) = 0
    rw [h4]
    ext X i j
    simp

/-- The actual reset-added operator, acting on matrix states. -/
def gibbsResetGenerator {k : Type*} [Fintype k] (β : ℝ) (E d : n → ℝ)
    (L : k → Matrix n n ℂ) (a : ℝ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  gibbsResetBase β E d L a + (a : ℂ) • (resetProjection (diagonalGibbs β E) - 1)

@[simp] theorem gibbsResetGenerator_apply {k : Type*} [Fintype k]
    (β : ℝ) (E d : n → ℝ) (L : k → Matrix n n ℂ) (a : ℝ)
    (X : Matrix n n ℂ) :
    gibbsResetGenerator β E d L a X =
      generator 0 (fun _ : Unit ↦ diagonalHamiltonian d) X +
      (a : ℂ) • generator (thermalCompletion (gibbsMass β E) (jumpIntensity L)) L X +
      (a : ℂ) • (Matrix.trace X • diagonalGibbs β E - X) := by
  rfl

/-- Equation (41), with a genuine normalized Gibbs state, actual GKSL base and
the actual bounded-operator exponential. All projection/annihilation premises
of the generic algebra helper are discharged from the matrix construction. -/
theorem gibbs_reset_semigroup_identity [Nonempty n] {k : Type*} [Fintype k]
    (β : ℝ) (E d : n → ℝ) (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) (t a : ℝ) :
    NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) =
      (Real.exp (-a * t) : ℂ) • NormedSpace.exp ((t : ℂ) • gibbsResetBase β E d L a) +
      (1 - (Real.exp (-a * t) : ℂ)) • resetProjection (diagonalGibbs β E) := by
  obtain ⟨hKP, hPK⟩ := gibbsResetBase_annihilate β E d L a hL
  have h := exp_reset_split (A := Matrix n n ℂ →L[ℂ] Matrix n n ℂ)
    (resetProjection_idempotent (diagonalGibbs_trace β E))
    hKP hPK (t : ℂ) (a : ℂ)
  have he : NormedSpace.exp (-(a : ℂ) * (t : ℂ)) = (Real.exp (-a * t) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.exp_eq_exp_ℂ,
      ← Complex.ofReal_exp]
  simpa only [gibbsResetGenerator, he] using h

/-- The operator identity evaluated on an arbitrary matrix, with the actual trace reset. -/
theorem gibbs_reset_semigroup_action [Nonempty n] {k : Type*} [Fintype k]
    (β : ℝ) (E d : n → ℝ) (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) (t a : ℝ) (X : Matrix n n ℂ) :
    NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) X =
      (Real.exp (-a * t) : ℂ) •
        NormedSpace.exp ((t : ℂ) • gibbsResetBase β E d L a) X +
      (1 - (Real.exp (-a * t) : ℂ)) • (Matrix.trace X • diagonalGibbs β E) := by
  rw [gibbs_reset_semigroup_identity β E d L hL t a]
  rfl

/-- For the accepted positive-square-root centered lift, modular closure itself
is derived, so the exponential identity requires only the positive intensity. -/
theorem positive_intensity_reset_semigroup_identity [Nonempty n]
    (β : ℝ) (E d : n → ℝ) {Q : Matrix n n ℂ} (hQ : Q.PosDef) (t a : ℝ) :
    let L := fun _ : Unit ↦ centeredLift (modularDiagonal (gibbsMass β E)) Q
    NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) =
      (Real.exp (-a * t) : ℂ) • NormedSpace.exp ((t : ℂ) • gibbsResetBase β E d L a) +
      (1 - (Real.exp (-a * t) : ℂ)) • resetProjection (diagonalGibbs β E) := by
  dsimp only
  exact gibbs_reset_semigroup_identity β E d _
    (fun _ ↦ centeredLift_modular
      (modularDiagonal_posDef (gibbsMass β E) (fun i ↦ Real.exp_pos _)) hQ.posSemidef) t a


end
end C113
