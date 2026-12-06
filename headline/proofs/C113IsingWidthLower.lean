/- Copyright AbPh contributors. SPDX-License-Identifier: Apache-2.0 -/
module

public import C113PalomarModel
public import C113PhysicalWidthInjectivity
public import C113PhysicalSpinTests
public import C113WidthObstruction
public import C113GibbsSylvester
public import C113ZeroNoise

@[expose] public section

/-! The lower width bound over all complete finite physical GKSL representations. -/

open Matrix Filter
open scoped BigOperators Matrix ComplexOrder MatrixOrder Topology

noncomputable section

namespace C113

variable {n : ℕ} {q : Type*} [Fintype q]

/-- Positive centered noise is witnessed by a nonzero trace-centered jump. -/
theorem centeredNoiseStrength_pos_iff (L : q → JW.SpinMatrix n) :
    0 < centeredNoiseStrength L ↔ ∃ b, KMSCovariance.center (L b) ≠ 0 := by
  classical
  have hd : (0 : ℝ) < Fintype.card (SpinConfig n) := by exact_mod_cast Fintype.card_pos
  unfold centeredNoiseStrength
  rw [div_pos_iff_of_pos_right hd]
  constructor
  · intro hp
    by_contra! hz
    simp [hz] at hp
  · rintro ⟨b, hb⟩
    have hnn (i : q) : 0 ≤ ((KMSCovariance.center (L i))ᴴ * KMSCovariance.center (L i)).trace :=
      (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
    have hbt : ((KMSCovariance.center (L b))ᴴ * KMSCovariance.center (L b)).trace ≠ 0 :=
      fun h => hb (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)
    exact Finset.sum_pos' (fun i _ => (Complex.nonneg_iff.mp (hnn i)).1)
      ⟨b, Finset.mem_univ b, (Complex.pos_iff.mp (lt_of_le_of_ne (hnn b) hbt.symm)).1⟩

/-- Every narrow strictly KMS jump representation has zero centered jumps, for every drift. -/
theorem physical_ising_narrow_jumps_center_zero
    {h : Fin (n + 1) → ℝ} {J : Fin n → ℝ} {β : ℝ} (hh : ∀ s, 0 < h s)
    (hJ : ∀ s, 0 < J s) (hβ : 0 < β) {k : ℕ} (hk : 2 * k ≤ n + 1)
    (B : JW.SpinMatrix (n + 1)) (hB : B.IsHermitian) (L : q → JW.SpinMatrix (n + 1))
    (hwidth : SpinJumpsAtMost k L)
    (hK : StrictPhysicalKMS (KMSCovariance.gibbsWeight β (JW.physicalHamiltonian h J)) B L) :
    ∀ b, KMSCovariance.center (L b) = 0 := by
  let M := KMSCovariance.gibbsWeight β (JW.physicalHamiltonian h J)
  let S (i : { a : ℕ // a + k ≤ n + 1 }) := spinLocalSubspace (spinInterval (n + 1) i (i + k))
  have hM : M.PosDef := KMSCovariance.gibbsWeight_posDef β (JW.physicalHamiltonian_hermitian h J)
  apply centered_zero_of_thermal_tail_injective hM (drift B (jumpIntensity L)) L S (spinForbiddenTest k)
  · intro i
    exact spinLocalSubspace_one _
  · intro i A hA
    exact spinLocalSubspace_conjTranspose _ A hA
  · exact spinForbiddenTest_one k
  · intro i u A hA
    exact spinForbiddenTest_of_local_interval k u A hA
  · intro i A hA ht htest
    exact physical_forward_tail_injective hh hJ hβ hk i.prop A hA ht
      ((spinForbiddenTailZero_iff_tests k (M * A * M⁻¹)).mpr htest)
  · intro b
    obtain ⟨a, ha, hb⟩ := hwidth b
    exact ⟨⟨a, ha⟩, hb⟩
  · intro X
    simpa only [generator_drift hB, generatorAdjoint_drift hB, gamma,
      KMSCovariance.modularSandwich, KMSCovariance.driftGenerator, KMSCovariance.sandwich,
      Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      noiseMap, noiseAdjoint] using hK X

end C113
