module

public import LeanPool.C113.AppendixF.C113ChainGeometry

@[expose] public section


/-! Exact real-time support and a literal excluded-site tensor factor.
This connects general finite heterogeneous spin geometry to UntouchedSite.
-/
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set
open scoped Kronecker Matrix.Norms.L2Operator BigOperators
namespace C113.ChainGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (L : ι → Type*) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
  [∀ i, Nonempty (L i)]
local instance (S : Set ι) : DecidablePred (· ∈ S) := Classical.decPred _
local instance (S : Set ι) : Fintype S := Fintype.ofFinite S
local instance (S : Set ι) : DecidableEq (Coords L S) := Classical.decEq _

lemma Supports.smul {S : Set ι} {A : Matrix (Config L) (Config L) ℂ}
    (hA : Supports L S A) (z : ℂ) : Supports L S (z • A) := by
  obtain ⟨a,rfl⟩ := hA
  exact ⟨z • a, (map_smul (extendHom L S) z a).symm⟩

/-- The concrete local algebra homomorphism preserves actual matrix exponentials. -/
lemma extend_exp (S : Set ι) (A : Matrix (Coords L S) (Coords L S) ℂ) :
    extend L S (NormedSpace.exp A) = NormedSpace.exp (extend L S A) := by
  letI : NormedAlgebra ℚ (Matrix (Coords L S) (Coords L S) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix (Config L) (Config L) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (extendHom L S)
    (extendHom L S).toLinearMap.toContinuousLinearMap.continuous A

lemma Supports.exp {S : Set ι} {A : Matrix (Config L) (Config L) ℂ}
    (hA : Supports L S A) : Supports L S (NormedSpace.exp A) := by
  obtain ⟨a,rfl⟩ := hA
  exact ⟨NormedSpace.exp a, (extend_exp L S a).symm⟩

lemma Supports.timeExp {S : Set ι} {H : Matrix (Config L) (Config L) ℂ}
    (hH : Supports L S H) (t : ℝ) : Supports L S (C113.ThermalSpectral.timeExp H t) :=
  (hH.smul L ((t : ℂ) * Complex.I)).exp L

/-- Exact finite-spin support of actual exponential Hamiltonian evolution. -/
lemma Supports.tau {S : Set ι} {H Q : Matrix (Config L) (Config L) ℂ}
    (hH : Supports L S H) (hQ : Supports L S Q) (t : ℝ) :
    Supports L S (C113.ThermalSpectral.tau H t Q) :=
  ((hH.timeExp L t).mul L hQ).mul L (hH.timeExp L (-t))

/-- All sites other than x, with their original heterogeneous local types. -/
def rest (x : ι) : Set ι := {i | i ≠ x}

/-- Put the excluded factor last, as required by UntouchedSite.lift. -/
def siteSplit (x : ι) : Config L ≃ Coords L (rest x) × L x :=
  (Equiv.piSplitAt x L).trans (Equiv.prodComm _ _)

@[simp] lemma siteSplit_apply (x : ι) (p : Config L) :
    siteSplit L x p = (restrict L (rest x) p, p x) := rfl

@[simp] lemma siteSplit_restrict (x : ι) (p : Coords L (rest x) × L x) :
    restrict L (rest x) ((siteSplit L x).symm p) = p.1 :=
  congrArg Prod.fst ((siteSplit L x).apply_symm_apply p)

@[simp] lemma siteSplit_site (x : ι) (p : Coords L (rest x) × L x) :
    (siteSplit L x).symm p x = p.2 :=
  congrArg Prod.snd ((siteSplit L x).apply_symm_apply p)

lemma reindex_extend_rest (x : ι) (A : Matrix (Coords L (rest x)) (Coords L (rest x)) ℂ) :
    reindexHom (siteSplit L x).symm (extend L (rest x) A) =
      C113.UntouchedSite.lift A := by
  ext p q
  have hc : restrict L (rest x)ᶜ ((siteSplit L x).symm p) =
      restrict L (rest x)ᶜ ((siteSplit L x).symm q) ↔ p.2 = q.2 := by
    rw [restrict_eq_iff]
    constructor
    · intro h
      simpa only [siteSplit_site] using h x (by simp [rest])
    · intro h i hi
      have hix : i = x := by simpa [rest] using hi
      subst i
      simpa only [siteSplit_site] using h
  change extend L (rest x) A ((siteSplit L x).symm p) ((siteSplit L x).symm q) = _
  calc
    _ = if restrict L (rest x)ᶜ ((siteSplit L x).symm p) =
        restrict L (rest x)ᶜ ((siteSplit L x).symm q) then A p.1 q.1 else 0 := by
      simpa only [siteSplit_restrict] using extend_apply L (rest x) A ((siteSplit L x).symm p) ((siteSplit L x).symm q)
    _ = _ := by
      change _ = A p.1 q.1 * (if p.2 = q.2 then 1 else 0)
      by_cases h : p.2 = q.2
      · rw [if_pos (hc.mpr h), if_pos h, mul_one]
      · rw [if_neg (fun hn => h (hc.mp hn)), if_neg h, mul_zero]

/-- A supported physical operator literally acts as identity at an excluded site. -/
lemma Supports.factor_site {S : Set ι} {A : Matrix (Config L) (Config L) ℂ}
    (hA : Supports L S A) {x : ι} (hx : x ∉ S) :
    ∃ a : Matrix (Coords L (rest x)) (Coords L (rest x)) ℂ,
      reindexHom (siteSplit L x).symm A = C113.UntouchedSite.lift a := by
  have hS : S ⊆ rest x := by
    intro i hi hix
    subst i
    exact hx hi
  obtain ⟨a,rfl⟩ := hA.mono L hS
  exact ⟨a, reindex_extend_rest L x a⟩

/-- Joint literal factorization of a Hermitian Hamiltonian and every supported jump.
No desired generator factorization is used as a hypothesis. -/
theorem factor_hamiltonian_jumps {κ : Type*} {S : Set ι}
    {H : Matrix (Config L) (Config L) ℂ} (hH : H.IsHermitian)
    (hHS : Supports L S H) (K : κ → Matrix (Config L) (Config L) ℂ)
    (hK : ∀ a, Supports L S (K a)) {x : ι} (hx : x ∉ S) :
    ∃ B : Matrix (Coords L (rest x)) (Coords L (rest x)) ℂ,
      ∃ J : κ → Matrix (Coords L (rest x)) (Coords L (rest x)) ℂ,
      B.IsHermitian ∧
      reindexHom (siteSplit L x).symm H = C113.UntouchedSite.lift B ∧
      ∀ a, reindexHom (siteSplit L x).symm (K a) = C113.UntouchedSite.lift (J a) := by
  have hS : S ⊆ rest x := by
    intro i hi hix
    subst i
    exact hx hi
  obtain ⟨B,hB⟩ := hHS.mono L hS
  have hrep : B.IsHermitian := (extend_hermitian_iff L (rest x) B).mp (hB ▸ hH)
  have hkrep : ∀ a, ∃ j : Matrix (Coords L (rest x)) (Coords L (rest x)) ℂ,
      K a = extend L (rest x) j := fun a => (hK a).mono L hS
  choose J hJ using hkrep
  refine ⟨B,J,hrep,?_,?_⟩
  · rw [hB]
    exact reindex_extend_rest L x B
  · intro a
    rw [hJ a]
    exact reindex_extend_rest L x (J a)

end C113.ChainGeometry
