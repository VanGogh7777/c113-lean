module

public import LeanPool.C113.AppendixF.C113GKSLEuler

@[expose] public section


/-! Actual finite-ancilla complete positivity is closed under operator-norm
limits. This is an analytic interface; a supplied convergence hypothesis must
be proved before an exponential CP conclusion is made. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Filter Set
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.Elementwise Topology
namespace C113
variable {n : Type*} [Fintype n] [DecidableEq n]

def amplifiedEvaluation {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix (n × m) (n × m) ℂ) :
    (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) →L[ℂ] Matrix (n × m) (n × m) ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun F => matrixAmplification F X
    map_add' := by intros; ext a b; rfl
    map_smul' := by intros; ext a b; rfl }

omit [DecidableEq n] in
theorem tendsto_matrixAmplification {ι m : Type*} [Fintype m] [DecidableEq m]
    {l : Filter ι} {F : ι → Matrix n n ℂ →L[ℂ] Matrix n n ℂ}
    {G : Matrix n n ℂ →L[ℂ] Matrix n n ℂ} (hF : Tendsto F l (𝓝 G))
    (X : Matrix (n × m) (n × m) ℂ) :
    Tendsto (fun i => matrixAmplification (F i) X) l (𝓝 (matrixAmplification G X)) :=
  ((amplifiedEvaluation X).continuous.tendsto G).comp hF

omit [DecidableEq n] in
theorem posSemidef_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {F : ι → Matrix n n ℂ} {G : Matrix n n ℂ} (hF : Tendsto F l (𝓝 G))
    (hpos : ∀ᶠ i in l, (F i).PosSemidef) : G.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have hc : IsClosed {A : Matrix n n ℂ | A.IsHermitian} := by
      change IsClosed {A : Matrix n n ℂ | Aᴴ = A}
      exact isClosed_eq (by fun_prop) continuous_id
    exact hc.mem_of_tendsto hF (hpos.mono fun _ h => h.isHermitian)
  · intro x
    have hc : Continuous (fun A : Matrix n n ℂ => star x ⬝ᵥ (A *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact ge_of_tendsto (hc.tendsto G |>.comp hF)
      (hpos.mono fun _ h => h.dotProduct_mulVec_nonneg x)

omit [DecidableEq n] in
/-- Genuine matrix amplification and positivity pass to an actual bounded-
operator limit, for every chosen finite ancilla including the empty ancilla. -/
theorem amplification_posSemidef_of_tendsto {ι m : Type*}
    [Fintype m] [DecidableEq m] {l : Filter ι} [NeBot l]
    {F : ι → Matrix n n ℂ →L[ℂ] Matrix n n ℂ}
    {G : Matrix n n ℂ →L[ℂ] Matrix n n ℂ} (hF : Tendsto F l (𝓝 G))
    {X : Matrix (n × m) (n × m) ℂ}
    (hpos : ∀ᶠ i in l, (matrixAmplification (F i) X).PosSemidef) :
    (matrixAmplification G X).PosSemidef :=
  posSemidef_of_tendsto (tendsto_matrixAmplification hF X) hpos

end C113
