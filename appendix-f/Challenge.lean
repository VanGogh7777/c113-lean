module

public import Mathlib

@[expose] public section

/-! # C113 Appendix F
Thermal restriction and a single-jump common-output time bound.
The support convention is a literal identity extension from a half-open
interval of sites. The norm is the matrix L² operator norm.
-/

noncomputable section
open Matrix Finset
open scoped BigOperators Kronecker

namespace C113AppendixF

variable {N : ℕ}
variable (L : Fin N → Type*) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

abbrev Config := ∀ i, L i
abbrev Coords (S : Set (Fin N)) := ∀ i : S, L i

local instance (S : Set (Fin N)) : DecidablePred (· ∈ S) := Classical.decPred _
local instance (S : Set (Fin N)) : Fintype S := Fintype.ofFinite S
local instance (S : Set (Fin N)) : DecidableEq (Coords L S) := Classical.decEq _

def interval (l u : ℕ) : Set (Fin N) := {i | l ≤ i.val ∧ i.val < u}
def site (i : ℕ) : Set (Fin N) := {j | j.val = i}
def edge (i : ℕ) : Set (Fin N) := {j | j.val = i ∨ j.val = i + 1}

def extend (S : Set (Fin N)) (A : Matrix (Coords L S) (Coords L S) ℂ) :
    Matrix (Config L) (Config L) ℂ :=
  (A ⊗ₖ (1 : Matrix (Coords L Sᶜ) (Coords L Sᶜ) ℂ)).submatrix
    (Equiv.piEquivPiSubtypeProd (· ∈ S) L) (Equiv.piEquivPiSubtypeProd (· ∈ S) L)

def Supports (S : Set (Fin N)) (Q : Matrix (Config L) (Config L) ℂ) : Prop :=
  ∃ A : Matrix (Coords L S) (Coords L S) ℂ, Q = extend L S A

variable {L}

structure Chain where
  onsite : (i : Fin N) → Matrix (Coords L (site i.val)) (Coords L (site i.val)) ℂ
  bond : (i : Fin N) → Matrix (Coords L (edge i.val)) (Coords L (edge i.val)) ℂ
  onsiteHermitian : ∀ i, (onsite i).IsHermitian
  bondHermitian : ∀ i, (bond i).IsHermitian

def Chain.onsiteAt (D : Chain (L := L)) (i : ℕ) : Matrix (Config L) (Config L) ℂ :=
  if hi : i < N then extend L (site i) (D.onsite ⟨i, hi⟩) else 0

def Chain.bondAt (D : Chain (L := L)) (i : ℕ) : Matrix (Config L) (Config L) ℂ :=
  if hi : i + 1 < N then extend L (edge i) (D.bond ⟨i, by omega⟩) else 0

def Chain.restrictedH (D : Chain (L := L)) (l u : ℕ) : Matrix (Config L) (Config L) ℂ :=
  (∑ i ∈ Ico l u, D.onsiteAt i) + (∑ i ∈ Ico l (u - 1), D.bondAt i)

private lemma extend_hermitian (S : Set (Fin N))
    {A : Matrix (Coords L S) (Coords L S) ℂ} (hA : A.IsHermitian) :
    (extend L S A).IsHermitian := by
  unfold Matrix.IsHermitian at hA ⊢
  rw [extend, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, hA]

def Chain.restrictedH_hermitian (D : Chain (L := L)) (l u : ℕ) :
    (D.restrictedH l u).IsHermitian := by
  have hOnsite (i : ℕ) : (D.onsiteAt i).IsHermitian := by
    unfold Chain.onsiteAt
    split_ifs
    · exact extend_hermitian _ (D.onsiteHermitian _)
    · simp [Matrix.IsHermitian]
  have hBond (i : ℕ) : (D.bondAt i).IsHermitian := by
    unfold Chain.bondAt
    split_ifs
    · exact extend_hermitian _ (D.bondHermitian _)
    · simp [Matrix.IsHermitian]
  change (D.restrictedH l u)ᴴ = _
  rw [Chain.restrictedH, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_sum]
  rw [show (∑ i ∈ Ico l u, (D.onsiteAt i)ᴴ) = ∑ i ∈ Ico l u, D.onsiteAt i from
    Finset.sum_congr rfl (fun i _ ↦ (hOnsite i).eq),
    show (∑ i ∈ Ico l (u - 1), (D.bondAt i)ᴴ) = ∑ i ∈ Ico l (u - 1), D.bondAt i from
    Finset.sum_congr rfl (fun i _ ↦ (hBond i).eq)]

/-- (i/2) tanh((β/4) ad H) in a Hermitian eigenbasis. -/
def thermalCompletion {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) (Q : Matrix n n ℂ) :
    Matrix n n ℂ :=
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let Q' := Uᴴ * Q * U
  let E := hH.eigenvalues
  let spectral : Matrix n n ℂ := fun i j ↦
    (Complex.I / 2) * (Real.tanh (β * (E i - E j) / 4) : ℂ) * Q' i j
  U * spectral * Uᴴ

/-- The two-cut constant from Eq. (F.1). -/
def thermalTail (R : ℕ) (θ : ℝ) : ℝ :=
  (8 / (3 * Real.pi * R)) * (4 : ℝ)⁻¹ ^ R +
    (2 / Real.pi) * Real.log (Real.cosh (Real.pi * R / (8 * Real.exp 1 * θ)) /
      Real.sinh (Real.pi * R / (8 * Real.exp 1 * θ)))

open scoped Matrix.Norms.L2Operator in
/-- Appendix F, Eq. (F.1), with arbitrary Hermitian onsite terms. -/
theorem physical_restriction_bound [∀ i, Nonempty (L i)] (D : Chain (L := L))
    {Q : Matrix (Config L) (Config L) ℂ} {l u R : ℕ}
    (hlu : l < u) (huN : u ≤ N) (hQ : Supports L (interval l u) Q)
    {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J)
    (hbound : ∀ i, ‖D.bondAt i‖ ≤ J) (hR : 1 ≤ R) :
    ‖thermalCompletion (D.restrictedH_hermitian 0 N) β Q -
      thermalCompletion (D.restrictedH_hermitian (l - (R - 1)) (u + (R - 1))) β Q‖ ≤
      ‖Q‖ * thermalTail R (β * J) := by
  sorry

section SingleJump
variable {m : Type*} [Fintype m] [DecidableEq m]
local notation "Mat" => Matrix m m ℂ

/-- The state-acting single-jump GKSL generator from (2). -/
def singleForward (B j X : Mat) : Mat :=
  -Complex.I • (B * X - X * B) + j * X * jᴴ -
    (1 / 2 : ℂ) • ((jᴴ * j) * X + X * (jᴴ * j))

/-- The trace adjoint in the Hermitian drift gauge. -/
def singleAdjoint (B j X : Mat) : Mat :=
  Complex.I • (B * X - X * B) + jᴴ * X * j -
    (1 / 2 : ℂ) • ((jᴴ * j) * X + X * (jᴴ * j))

/-- Strict KMS in the equivalent state-acting form of §2. -/
def singleStrictKMS (M B j : Mat) : Prop :=
  ∀ X : Mat, singleForward B j X =
    M * singleAdjoint B j (M⁻¹ * X * M⁻¹) * M

section Channel
open scoped Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false in
def singleOperator (B j : Mat) : Mat →L[ℂ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := singleForward B j
    map_add' := by
      intro X Y
      simp only [singleForward, Matrix.mul_add, Matrix.add_mul, smul_add]
      module
    map_smul' := by
      intro a X
      change singleForward B j (a • X) = a • singleForward B j X
      simp only [singleForward, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add, smul_smul]
      module }

set_option backward.isDefEq.respectTransparency false in
/-- Unnormalized forward evolution, with no division of the generator by S. -/
def singleChannel (B j : Mat) (t : ℝ) : Mat →L[ℂ] Mat :=
  NormedSpace.exp ((t : ℂ) • singleOperator B j)
end Channel

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
/-- Infimum over times admitting one density matrix for all density-matrix inputs.
The trace norm is Tr|X| without a factor 1/2. The empty infimum is +∞. -/
def ordinaryCommonTime (B j : Mat) (α : ℝ) : EReal :=
  sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | 0 ≤ t ∧
    ∃ σ : Mat, σ.PosSemidef ∧ Matrix.trace σ = 1 ∧
      ∀ X : Mat, X.PosSemidef → Matrix.trace X = 1 →
        (Matrix.trace (CFC.abs (singleChannel B j t X - σ))).re ≤ α})
end SingleJump

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
/-- Appendix F, Eq. (F.4). For a zero denominator the right-hand
time is infinite. The last spin is nontrivial (automatic for qubits). -/
theorem single_jump_common_time_lower_bound [∀ i, Nonempty (L i)]
    (D : Chain (L := L)) {B j : Matrix (Config L) (Config L) ℂ}
    (hB : B.IsHermitian) (hcentered : Matrix.trace j = 0)
    {β J α : ℝ} (hβ : 0 < β) (hJ : 0 < J) (hα : 0 < α ∧ α < 1)
    (hbound : ∀ i, ‖D.bondAt i‖ ≤ J)
    (hkms : singleStrictKMS (NormedSpace.exp ((-β / 2 : ℂ) • D.restrictedH 0 N)) B j)
    {k : ℕ} (hk : 1 ≤ k) (hkN : k < N) (hsupp : Supports L (interval 0 k) j)
    (x : Fin N) (hlast : x.val + 1 = N) [Nontrivial (L x)] :
    let d := 2 * ‖j‖ ^ 2 * thermalTail (N-k) (β*J)
    (if d = 0 then (⊤ : EReal) else (((1-α)/d : ℝ) : EReal)) ≤ ordinaryCommonTime B j α := by

  sorry

end C113AppendixF
