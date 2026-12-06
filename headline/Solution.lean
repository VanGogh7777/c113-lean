/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
module

public import C113PalomarModel
public import C113IsingTheoremOne
public import C113PhysicalWidthInjectivity
public import C113PhysicalIsingRightUpper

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
  exact physical_ising_sharp_jump_width hn h J β hh hJ hβ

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
  apply physical_forward_tail_injective hh hJ hβ hn hi X hX htr
  apply (spinForbiddenTailZero_iff_pauli k _).mpr
  intro p hp
  have hc := hTail p hp
  rw [pauliRawCoord_eq_card_mul_repr] at hc
  exact (mul_eq_zero.mp hc).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Theorem 1, equation (14) and attainment on the left at every eligible width. -/
theorem left_boundary_attainment {n k : ℕ}
    (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (hh : ∀ i, 0 < h i) (hJ : ∀ i, 0 < J i) (hβ : 0 < β)
    (hcut : k ≤ n + 1) (hwide : n + 1 < 2 * k) :
    let M := KMSCovariance.gibbsWeight β (physicalHamiltonian h J)
    PrimitiveBoundaryJump M 0 k (physicalMajorana n) := by
  obtain ⟨L, B, v, rfl, hv⟩ := exists_physical_ising_primitive_boundary h J β hh hJ hβ hcut hwide
  refine ⟨v, B, ?_⟩
  simpa only [Nat.zero_add, KMSCovariance.gibbsWeight, StrictPhysicalKMS] using hv

/-- Theorem 1, equation (14) and attainment on the right at every eligible width. -/
theorem right_boundary_attainment {n k : ℕ}
    (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (hh : ∀ i, 0 < h i) (hJ : ∀ i, 0 < J i) (hβ : 0 < β)
    (hcut : k ≤ n + 1) (hwide : n + 1 < 2 * k) :
    let M := KMSCovariance.gibbsWeight β (physicalHamiltonian h J)
    PrimitiveBoundaryJump M (n + 1 - k) k (rightPhysicalMajorana n) := by
  simpa only [PrimitiveBoundaryJump, Nat.sub_add_cancel hcut, KMSCovariance.gibbsWeight,
    StrictPhysicalKMS] using
    exists_physical_ising_primitive_right_boundary h J β hh hJ hβ hcut hwide

end C113.Palomar

end
