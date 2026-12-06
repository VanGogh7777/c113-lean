module

public import LeanPool.C113.AppendixF.C113SpatialForwardBound
public import LeanPool.C113.AppendixF.C113ChainGeometry

@[expose] public section


/-! Exact transport of actual GKSL exponentials across a finite basis
reindexing, for the literal physical-chain untouched-site witness. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.Elementwise
namespace C113.ReindexDynamics
variable {n m k : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype k]

lemma generator_submatrix (e : m ≃ n) (B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    C113.generator (B.submatrix e e) (fun a => (L a).submatrix e e)
      (X.submatrix e e) = (C113.generator B L X).submatrix e e := by
  let φ := C113.ChainGeometry.reindexHom e
  have hs (A : Matrix n n ℂ) : φ Aᴴ = (φ A)ᴴ := rfl
  change C113.generator (φ B) (fun a => φ (L a)) (φ X) = φ (C113.generator B L X)
  simp only [C113.generator, C113.noiseMap, C113.jumpIntensity,
    map_sub, map_add, map_smul, map_mul, map_sum, hs]


/-- Exact exponential transport; no asserted dynamics similarity premise. -/
theorem channel_submatrix (e : m ≃ n) (B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) :
    C113.gkslChannel (B.submatrix e e) (fun a => (L a).submatrix e e) t
      (X.submatrix e e) = (C113.gkslChannel B L t X).submatrix e e := by
  let P : Matrix n n ℂ ≃L[ℂ] Matrix m m ℂ :=
    (Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm).toContinuousLinearEquiv
  let F := P.conjContinuousAlgEquiv
  let A := Matrix n n ℂ →L[ℂ] Matrix n n ℂ
  let D := Matrix m m ℂ →L[ℂ] Matrix m m ℂ
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let : NormedAlgebra ℚ D := NormedAlgebra.restrictScalars ℚ ℂ D
  have hG : F (C113.gkslOperator B L) =
      C113.gkslOperator (B.submatrix e e) (fun a => (L a).submatrix e e) := by
    apply ContinuousLinearMap.ext
    intro Y
    change (C113.generator B L (Y.submatrix e.symm e.symm)).submatrix e e =
      C113.generator (B.submatrix e e) (fun a => (L a).submatrix e e) Y
    rw [← generator_submatrix]
    simp [Matrix.submatrix_submatrix]
  have he : F (C113.gkslChannel B L t) =
      C113.gkslChannel (B.submatrix e e) (fun a => (L a).submatrix e e) t := by
    rw [C113.gkslChannel, NormedSpace.map_exp F F.continuous,
      map_smul, hG]
    rfl
  have hv := congrArg (fun G : D => G (P X)) he
  change P (C113.gkslChannel B L t (P.symm (P X))) =
    C113.gkslChannel (B.submatrix e e) (fun a => (L a).submatrix e e) t (P X) at hv
  rw [P.symm_apply_apply] at hv
  exact hv.symm

end C113.ReindexDynamics
