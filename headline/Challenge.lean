/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib

/-! Theorem 1 of C113 v0.5. Sites are numbered 0 through n, so the
chain length is n + 1 and there are n nearest-neighbor bonds.
The matrices act on the full computational-basis spin tensor product. -/

@[expose] public section

open Filter Matrix NormedSpace
open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology

noncomputable section
namespace C113

/-- The phase-free binary label of one Jordan–Wigner Majorana at a physical site.
The labels of I, X, Z, and Y are respectively (0,0), (1,0), (0,1), and (1,1).
Labels add when Pauli matrices are multiplied modulo scalar phases. -/
def majoranaPauliLabel (r s : ℕ) : ZMod 2 × ZMod 2 :=
  ((if r = 2 * s then 1 else 0) + (if r = 2 * s + 1 then 1 else 0),
    if 2 * s + 1 ≤ r then 1 else 0)

/-- A computational-basis spin word with one binary coordinate per site. -/
abbrev SpinConfig (n : ℕ) := Fin n → ZMod 2

/-- Binary dot product used to put the Z phase on computational-basis columns. -/
def spinDot {n : ℕ} (z v : SpinConfig n) : ZMod 2 :=
  ∑ s, z s * v s

/-- The complex sign specified by one binary coordinate. -/
noncomputable def binarySign (t : ZMod 2) : ℂ :=
  if t = 0 then 1 else -1

/-- The product of site factors X^x Z^z, written at computational-basis
coordinates. Multiplication by i provides the usual Y when x = z = 1. -/
noncomputable def pauliWordMatrix {n : ℕ} (x z : SpinConfig n) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  fun u v ↦ if u = x + v then binarySign (spinDot z v) else 0

/-- X label of the physical Jordan–Wigner Majorana. -/
def jwMajoranaX {n : ℕ} (r : Fin (2 * n)) : SpinConfig n :=
  fun s ↦ (majoranaPauliLabel r.val s.val).1

/-- Z label of the physical Jordan–Wigner Majorana. -/
def jwMajoranaZ {n : ℕ} (r : Fin (2 * n)) : SpinConfig n :=
  fun s ↦ (majoranaPauliLabel r.val s.val).2

/-- The phase that converts the terminal XZ into the standard Y factor. -/
noncomputable def jwMajoranaPhase {n : ℕ} (r : Fin (2 * n)) : ℂ :=
  if r.val % 2 = 1 then Complex.I else 1

/-- Physical spin realization of the Jordan–Wigner Majoranas in (15). -/
noncomputable def jwMajoranaMatrix (n : ℕ) (r : Fin (2 * n)) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  jwMajoranaPhase r • pauliWordMatrix (jwMajoranaX r) (jwMajoranaZ r)

abbrev PauliLabel (n : ℕ) := SpinConfig n × SpinConfig n

/-- The unnormalized Pauli coordinate extracted from an arbitrary spin matrix. -/
noncomputable def pauliRawCoord {n : ℕ} (p : PauliLabel n) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ →ₗ[ℂ] ℂ where
  toFun M := ∑ v, binarySign (spinDot p.2 v) * M (p.1 + v) v
  map_add' M N := by
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [RingHom.id_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
    congr 1
    funext v
    ring

/-- Computational-basis configurations on a set of physical sites. -/
abbrev LocalSpinConfig {n : ℕ} (S : Set (Fin n)) := S → ZMod 2

/-- Outside the physical support, the identity spin factors require agreement
of the two computational-basis configurations. -/
def spinExteriorMatch {n : ℕ} (S : Set (Fin n)) (u v : SpinConfig n) : Prop :=
  ∀ s, s ∉ S → u s = v s

/-- Physical tensor embedding of a local spin matrix, with identity factors
on all sites outside its support. -/
noncomputable def spinLocalLift {n : ℕ} (S : Set (Fin n)) :
    Matrix (LocalSpinConfig S) (LocalSpinConfig S) ℂ →ₗ[ℂ]
      Matrix (SpinConfig n) (SpinConfig n) ℂ := by
  classical
  exact
    { toFun := fun A u v ↦ if spinExteriorMatch S u v then A (fun s ↦ u s) (fun s ↦ v s) else 0
      map_add' := fun A B ↦ by
        ext u v
        change (if spinExteriorMatch S u v then (A + B) (fun s ↦ u s) (fun s ↦ v s) else 0) =
          (if spinExteriorMatch S u v then A (fun s ↦ u s) (fun s ↦ v s) else 0) +
          (if spinExteriorMatch S u v then B (fun s ↦ u s) (fun s ↦ v s) else 0)
        by_cases h : spinExteriorMatch S u v <;> simp [h]
      map_smul' := fun a A ↦ by
        ext u v
        change (if spinExteriorMatch S u v then (a • A) (fun s ↦ u s) (fun s ↦ v s) else 0) =
          a * (if spinExteriorMatch S u v then A (fun s ↦ u s) (fun s ↦ v s) else 0)
        by_cases h : spinExteriorMatch S u v <;> simp [h] }

/-- The physical support subspace on S. -/
noncomputable def spinLocalSubspace {n : ℕ} (S : Set (Fin n)) :
    Submodule ℂ (Matrix (SpinConfig n) (SpinConfig n) ℂ) :=
  LinearMap.range (spinLocalLift S)

/-- A Pauli label is supported where its local tensor factors can differ from the identity. -/
def spinLabelSupported {n : ℕ} (S : Set (Fin n)) (p : PauliLabel n) : Prop :=
  ∀ s, s ∉ S → p.1 s = 0 ∧ p.2 s = 0

/-- The physical interval with zero-based site indices in the half-open range. -/
def spinInterval (n a b : ℕ) : Set (Fin n) :=
  {s | a ≤ s.val ∧ s.val < b}

/-- Pauli-string width is the length of its physical interval hull. -/
def spinLabelFitsWidth {n : ℕ} (k : ℕ) (p : PauliLabel n) : Prop :=
  ∃ a, spinLabelSupported (spinInterval n a (a + k)) p

/-- Reverse the physical site order in the computational basis. -/
def spinReflectConfig (n : ℕ) : SpinConfig n ≃ SpinConfig n where
  toFun v s := v s.rev
  invFun v s := v s.rev
  left_inv v := by funext s; exact congrArg v (Fin.rev_rev s)
  right_inv v := by funext s; exact congrArg v (Fin.rev_rev s)

/-- Physical reflection as an algebra equivalence on the full spin matrix algebra. -/
def spinReflection (n : ℕ) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ ≃ₐ[ℂ] Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (spinReflectConfig n)

namespace JW

abbrev SpinMatrix (n : ℕ) := Matrix (SpinConfig n) (SpinConfig n) ℂ

def siteBit {n : ℕ} (s : Fin n) : SpinConfig n :=
  fun t => if t = s then 1 else 0

def siteX {n : ℕ} (s : Fin n) : SpinMatrix n :=
  pauliWordMatrix (siteBit s) 0

def siteZ {n : ℕ} (s : Fin n) : SpinMatrix n :=
  pauliWordMatrix 0 (siteBit s)

/-- Physical open transverse-field Ising Hamiltonian from equation (11). -/
def physicalHamiltonian {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) : SpinMatrix (n + 1) :=
  -(∑ s, (h s : ℂ) • siteZ s) - ∑ s, (J s : ℂ) • (siteX s.castSucc * siteX s.succ)

theorem physicalMajorana_index_count (n : ℕ) : 2 * n + 1 + 1 = 2 * (n + 1) :=
  (Nat.mul_succ 2 n).symm

/-- Zero-based reindexing of the physical CAR chain for the one-more-vertex edge model. -/
def physicalMajorana (n : ℕ) (r : Fin (2 * n + 1 + 1)) : SpinMatrix (n + 1) :=
  jwMajoranaMatrix (n + 1) (Fin.cast (physicalMajorana_index_count n) r)

def majoranaCombination {ι B : Type*} [Fintype ι] [AddCommMonoid B] [Module ℂ B]
    (c : ι → B) (v : ι → ℂ) : B :=
  ∑ i, v i • c i

/-- The physical right-string Majoranas are obtained by reversing the physical
site order, so the terminal X or Y is followed by the Z string to its right. -/
noncomputable def rightPhysicalMajorana (n : ℕ) (r : Fin (2 * n + 1 + 1)) :
    SpinMatrix (n + 1) :=
  spinReflection (n + 1) (physicalMajorana n r)

end JW

section GKSL
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

noncomputable def jumpIntensity (L : k → Matrix n n ℂ) : Matrix n n ℂ := ∑ a, (L a)ᴴ * L a

noncomputable def noiseMap (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a, L a * X * (L a)ᴴ

noncomputable def noiseAdjoint (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a, (L a)ᴴ * X * L a

noncomputable def gamma (M X : Matrix n n ℂ) : Matrix n n ℂ := M * X * M

/-- Actual state-acting finite GKSL expression (no semigroup assertion). -/
noncomputable def generator (B : Matrix n n ℂ) (L : k → Matrix n n ℂ)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  -Complex.I • (B * X - X * B) + noiseMap L X -
    (1 / 2 : ℂ) • (jumpIntensity L * X + X * jumpIntensity L)

/-- Actual trace-Hilbert-Schmidt adjoint expression, under Hermitian B. -/
noncomputable def generatorAdjoint (B : Matrix n n ℂ) (L : k → Matrix n n ℂ)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  Complex.I • (B * X - X * B) + noiseAdjoint L X -
    (1 / 2 : ℂ) • (jumpIntensity L * X + X * jumpIntensity L)

end GKSL

section Vec
open Module
variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def matrixVecBasis : Basis (n × n) ℂ (Matrix n n ℂ) :=
  (Matrix.stdBasis ℂ n n).reindex (Equiv.prodComm n n)

end Vec

section Flow
variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Fintype k]

/-- The source Schrödinger GKSL expression as a linear endomorphism. -/
noncomputable def stateGeneratorLinear (B : Matrix ι ι ℂ)
    (J : k → Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := generator B J
  map_add' X Y := by
    simp only [generator, noiseMap, Matrix.mul_add, Matrix.add_mul,
      Finset.sum_add_distrib, smul_add]
    module
  map_smul' a X := by
    change generator B J (a • X) = a • generator B J X
    simp only [generator, noiseMap, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, smul_add, smul_sub]
    module

/-- Physical Schrödinger generator in column-major matrix coordinates. -/
noncomputable def stateGeneratorVecCoordinate (B : Matrix ι ι ℂ)
    (J : k → Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  LinearMap.toMatrix (matrixVecBasis (n := ι)) (matrixVecBasis (n := ι))
    (stateGeneratorLinear B J)

end Flow

namespace KMSCovariance
variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Op" => Matrix d d ℂ

/-- Ordinary trace centering in physical spin dimension. -/
def center (J : Op) : Op :=
  J - (J.trace / (Fintype.card d : ℂ)) • 1

/-- The actual Gibbs half weight in Eq. (1), before state normalization. -/
def gibbsWeight (β : ℝ) (H : Op) : Op := exp ((-β / 2) • H)

end KMSCovariance

section Width
variable {n : ℕ} {q : Type*} [Fintype q]

/-- Every jump separately fits some k-site interval of the physical chain. -/
def SpinJumpsAtMost (k : ℕ) (L : q → JW.SpinMatrix n) : Prop :=
  ∀ b, ∃ a, a + k ≤ n ∧ L b ∈ spinLocalSubspace (spinInterval n a (a + k))

/-- The centered noise strength from the manuscript's normalized covariance trace. -/
def centeredNoiseStrength (L : q → JW.SpinMatrix n) : ℝ :=
  (∑ b, ((KMSCovariance.center (L b))ᴴ * KMSCovariance.center (L b)).trace.re) /
    (Fintype.card (SpinConfig n) : ℝ)

/-- The strict KMS intertwining condition for the physical Gibbs half weight. -/
def StrictPhysicalKMS (M B : JW.SpinMatrix n) (L : q → JW.SpinMatrix n) : Prop :=
  ∀ X, generator B L (gamma M X) = gamma M (generatorAdjoint B L X)

/-- Primitivity in the physical spin space, expressed using the exact generator exponential. -/
def ConvergesToGibbs (M B : JW.SpinMatrix n) (L : q → JW.SpinMatrix n) : Prop :=
  ∀ Y : JW.SpinMatrix n, Y.PosSemidef → Y.trace = 1 →
    Tendsto (fun t : ℝ => NormedSpace.exp ((t : ℂ) • stateGeneratorVecCoordinate B L) *ᵥ Matrix.vec Y)
      atTop (𝓝 (Matrix.vec (((M * M).trace)⁻¹ • (M * M))))

end Width

/-- Width bounds attainable by any complete strict-KMS jump family with positive centered noise. -/
def physicalNoiseWidths {n : ℕ} (M : JW.SpinMatrix n) : Set ℕ :=
  {k | ∃ q : Type, ∃ e : Fintype q,
    let _ := e
    ∃ (B : JW.SpinMatrix n) (L : q → JW.SpinMatrix n),
      B.IsHermitian ∧ SpinJumpsAtMost k L ∧ StrictPhysicalKMS M B L ∧ 0 < centeredNoiseStrength L}

/-- Width bounds attainable by any complete strict-KMS jump family with full-spin convergence. -/
def physicalPrimitiveWidths {n : ℕ} (M : JW.SpinMatrix n) : Set ℕ :=
  {k | ∃ q : Type, ∃ e : Fintype q,
    let _ := e
    ∃ (B : JW.SpinMatrix n) (L : q → JW.SpinMatrix n),
      B.IsHermitian ∧ SpinJumpsAtMost k L ∧ StrictPhysicalKMS M B L ∧ ConvergesToGibbs M B L}

end C113
end
end

@[expose] public section

open Filter Matrix NormedSpace
open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology

namespace C113.Palomar
open JW

/-- A normalized, centered, self-reversed linear-Majorana jump on a physical
boundary interval with its canonical Hermitian Sylvester completion.
The completed generator is strict KMS, fixes the Gibbs weight squared, and
converges to the normalized Gibbs matrix from every trace-one matrix. -/
noncomputable def PrimitiveBoundaryJump {n : ℕ} (M : SpinMatrix (n + 1))
    (a k : ℕ) (majorana : Fin (2 * n + 1 + 1) → SpinMatrix (n + 1)) : Prop :=
  ∃ (v : Fin (2 * n + 1 + 1) → ℂ) (B : SpinMatrix (n + 1)),
    let L := majoranaCombination majorana v
    let jumps : PUnit.{1} → SpinMatrix (n + 1) := fun _ ↦ L
    (∀ i, 2 * k ≤ i.val → v i = 0) ∧ L ≠ 0 ∧
    L ∈ spinLocalSubspace (spinInterval (n + 1) a (a + k)) ∧
    L.trace = 0 ∧ Real.sqrt ((Lᴴ * L).trace.re / (2 : ℝ) ^ (n + 1)) = 1 ∧
    L * Lᴴ + Lᴴ * L = (2 : ℂ) • (1 : SpinMatrix (n + 1)) ∧ ‖L‖ ≤ Real.sqrt 2 ∧
    M * Lᴴ = L * M ∧ B.IsHermitian ∧
    B * M + M * B =
      (Complex.I / 2) • (jumpIntensity jumps * M - M * jumpIntensity jumps) ∧
    StrictPhysicalKMS M B jumps ∧ generator B jumps (M * M) = 0 ∧
    (∀ Y : SpinMatrix (n + 1), Y.trace = 1 →
      Tendsto (fun t : ℝ ↦ exp ((t : ℂ) • stateGeneratorVecCoordinate B jumps) *ᵥ Matrix.vec Y)
        atTop (𝓝 (Matrix.vec ((M * M).trace⁻¹ • (M * M)))))

end C113.Palomar

end

@[expose] public section

open Filter Matrix NormedSpace
open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology

namespace C113.Palomar
open JW

/-- Theorem 1, equation (12). The least attainable bounds on the widths of
complete strict-KMS jump families coincide for nonzero noise and for
full-spin convergence. The coherent matrix is unrestricted in support. -/
theorem sharp_jump_width {n : ℕ} (hn : 2 ≤ n + 1)
    (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (hh : ∀ s, 0 < h s) (hJ : ∀ s, 0 < J s) (hβ : 0 < β) :
    let M := KMSCovariance.gibbsWeight β (physicalHamiltonian h J)
    IsLeast (physicalNoiseWidths M) ((n + 1) / 2 + 1) ∧
      IsLeast (physicalPrimitiveWidths M) ((n + 1) / 2 + 1) := by
  sorry

/-- Theorem 1, equation (13). The tests use the explicit physical-spin Pauli
coordinates and require all coefficients above the interval-width bound to
vanish. Every complex traceless input on every physical interval is covered. -/
theorem physical_interval_tail_injective {n a k : ℕ}
    {h : Fin (n + 1) → ℝ} {J : Fin n → ℝ} {β : ℝ}
    (hh : ∀ s, 0 < h s) (hJ : ∀ s, 0 < J s) (hβ : 0 < β)
    (hn : 2 * k ≤ n + 1) (hi : a + k ≤ n + 1) (X : SpinMatrix (n + 1))
    (hX : X ∈ spinLocalSubspace (spinInterval (n + 1) a (a + k))) (htr : X.trace = 0)
    (hTail : let M := KMSCovariance.gibbsWeight β (physicalHamiltonian h J)
      ∀ p, ¬ spinLabelFitsWidth k p → pauliRawCoord p (M * X * M⁻¹) = 0) :
    X = 0 := by
  sorry

/-- Theorem 1, equation (14) and attainment on the left at every eligible width. -/
theorem left_boundary_attainment {n k : ℕ}
    (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (hh : ∀ i, 0 < h i) (hJ : ∀ i, 0 < J i) (hβ : 0 < β)
    (hcut : k ≤ n + 1) (hwide : n + 1 < 2 * k) :
    let M := KMSCovariance.gibbsWeight β (physicalHamiltonian h J)
    PrimitiveBoundaryJump M 0 k (physicalMajorana n) := by
  sorry

/-- Theorem 1, equation (14) and attainment on the right at every eligible width. -/
theorem right_boundary_attainment {n k : ℕ}
    (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (hh : ∀ i, 0 < h i) (hJ : ∀ i, 0 < J i) (hβ : 0 < β)
    (hcut : k ≤ n + 1) (hwide : n + 1 < 2 * k) :
    let M := KMSCovariance.gibbsWeight β (physicalHamiltonian h J)
    PrimitiveBoundaryJump M (n + 1 - k) k (rightPhysicalMajorana n) := by
  sorry

end C113.Palomar

end
