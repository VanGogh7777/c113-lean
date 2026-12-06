/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import C113PalomarModel
public import C113SpinSupport
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Concrete spin matrices in the computational basis. -/

@[expose] public section

namespace C113

open scoped BigOperators

theorem spinDot_add_right {n : ℕ} (z u v : SpinConfig n) :
    spinDot z (u + v) = spinDot z u + spinDot z v := by
  simp only [spinDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem spinDot_add_left {n : ℕ} (z w v : SpinConfig n) :
    spinDot (z + w) v = spinDot z v + spinDot w v := by
  simp only [spinDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem spinDot_zero_left {n : ℕ} (v : SpinConfig n) :
    spinDot 0 v = 0 := by simp [spinDot]

@[simp] theorem spinDot_zero_right {n : ℕ} (z : SpinConfig n) :
    spinDot z 0 = 0 := by simp [spinDot]

@[simp] theorem binarySign_zero : binarySign 0 = 1 := by simp [binarySign]

@[simp] theorem binarySign_one : binarySign 1 = -1 := by simp [binarySign]

@[simp] theorem binarySign_ne_zero (t : ZMod 2) : binarySign t ≠ 0 := by
  unfold binarySign
  split <;> simp

theorem binarySign_add (a b : ZMod 2) : binarySign (a + b) = binarySign a * binarySign b := by
  fin_cases a <;> fin_cases b <;>
    first
    | change binarySign (0 + 0) = binarySign 0 * binarySign 0
    | change binarySign (0 + 1) = binarySign 0 * binarySign 1
    | change binarySign (1 + 0) = binarySign 1 * binarySign 0
    | change binarySign (1 + 1) = binarySign 1 * binarySign 1
  all_goals simp [CharTwo.add_self_eq_zero]

@[simp] theorem pauliWordMatrix_zero (n : ℕ) :
    pauliWordMatrix (0 : SpinConfig n) 0 = 1 := by
  ext u v
  simp [pauliWordMatrix, Matrix.one_apply]

theorem pauliWordMatrix_mul {n : ℕ} (x z y w : SpinConfig n) :
    pauliWordMatrix x z * pauliWordMatrix y w =
      binarySign (spinDot z y) • pauliWordMatrix (x + y) (z + w) := by
  ext u v
  rw [Matrix.mul_apply, Finset.sum_eq_single (y + v)]
  · by_cases h : u = x + y + v
    · simp only [pauliWordMatrix, ← add_assoc, h, eq_self, ite_true, Matrix.smul_apply, smul_eq_mul]
      rw [spinDot_add_right, binarySign_add, spinDot_add_left, binarySign_add]
      ring
    · have h' : u ≠ x + (y + v) := by simpa only [add_assoc] using h
      simp [pauliWordMatrix, h, h']
  · intro t _ ht
    simp [pauliWordMatrix, ht]
  · simp

/-- The site on which a Majorana has its unique X bit. -/
def jwMajoranaSite {n : ℕ} (r : Fin (2 * n)) : Fin n :=
  ⟨r.val / 2, by have := r.isLt; omega⟩

theorem jwMajoranaX_apply {n : ℕ} (r : Fin (2 * n)) (s : Fin n) :
    jwMajoranaX r s = if s = jwMajoranaSite r then 1 else 0 := by
  change (if r.val = 2 * s.val then 1 else 0) +
    (if r.val = 2 * s.val + 1 then 1 else 0) = _
  by_cases h : s = jwMajoranaSite r
  · have hdiv : s.val = r.val / 2 := congrArg Fin.val h
    have hs : r.val = 2 * s.val ∨ r.val = 2 * s.val + 1 := by omega
    rcases hs with he | ho
    · simp [he, h]
    · simp [ho, h]
  · have hdiv : s.val ≠ r.val / 2 := fun he ↦ h (Fin.ext he)
    have he : r.val ≠ 2 * s.val := by omega
    have ho : r.val ≠ 2 * s.val + 1 := by omega
    simp [he, ho, h]

theorem jwMajoranaZ_apply {n : ℕ} (r : Fin (2 * n)) (s : Fin n) :
    jwMajoranaZ r s = if 2 * s.val + 1 ≤ r.val then 1 else 0 := rfl

theorem spinDot_jwMajorana {n : ℕ} (z : SpinConfig n) (r : Fin (2 * n)) :
    spinDot z (jwMajoranaX r) = z (jwMajoranaSite r) := by
  unfold spinDot
  rw [Finset.sum_eq_single (jwMajoranaSite r)]
  · simp [jwMajoranaX_apply]
  · intro s _ hs
    simp [jwMajoranaX_apply, hs]
  · simp

private theorem spinConfig_add_self {n : ℕ} (x : SpinConfig n) : x + x = 0 := by
  funext s
  exact CharTwo.add_self_eq_zero (x s)

/-- The concrete generators square to the identity on the entire spin space. -/
theorem jwMajoranaMatrix_sq {n : ℕ} (r : Fin (2 * n)) :
    jwMajoranaMatrix n r * jwMajoranaMatrix n r = 1 := by
  rw [jwMajoranaMatrix, smul_mul_assoc, mul_smul_comm, pauliWordMatrix_mul,
    spinConfig_add_self, spinConfig_add_self, pauliWordMatrix_zero,
    spinDot_jwMajorana, jwMajoranaZ_apply]
  have he : 2 * (jwMajoranaSite r).val + 1 ≤ r.val ↔ r.val % 2 = 1 := by
    change 2 * (r.val / 2) + 1 ≤ r.val ↔ _
    omega
  by_cases h : r.val % 2 = 1
  · simp [h, he.mpr h, jwMajoranaPhase, smul_smul, Complex.I_mul_I]
  · simp [h, mt he.mp h, jwMajoranaPhase]

private theorem jwMajoranaMatrix_anticommute_lt {n : ℕ} {r t : Fin (2 * n)}
    (h : r < t) :
    jwMajoranaMatrix n r * jwMajoranaMatrix n t = - (jwMajoranaMatrix n t * jwMajoranaMatrix n r) := by
  have hval : r.val < t.val := h
  have hr : ¬ 2 * (jwMajoranaSite t).val + 1 ≤ r.val := by
    change ¬ 2 * (t.val / 2) + 1 ≤ r.val
    omega
  have ht : 2 * (jwMajoranaSite r).val + 1 ≤ t.val := by
    change 2 * (r.val / 2) + 1 ≤ t.val
    omega
  simp only [jwMajoranaMatrix, smul_mul_assoc, mul_smul_comm, pauliWordMatrix_mul,
    spinDot_jwMajorana, jwMajoranaZ_apply, hr, ht, ite_true, ite_false,
    binarySign_zero, binarySign_one, one_smul, neg_one_smul, smul_neg, neg_neg]
  rw [add_comm (jwMajoranaX r) (jwMajoranaX t), add_comm (jwMajoranaZ r) (jwMajoranaZ t),
    smul_comm]

/-- The full physical Jordan–Wigner system satisfies the distinct-index CAR. -/
theorem jwMajoranaMatrix_anticommute {n : ℕ} {r t : Fin (2 * n)} (h : r ≠ t) :
    jwMajoranaMatrix n r * jwMajoranaMatrix n t = - (jwMajoranaMatrix n t * jwMajoranaMatrix n r) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact jwMajoranaMatrix_anticommute_lt hlt
  · exact neg_eq_iff_eq_neg.mp (jwMajoranaMatrix_anticommute_lt hgt).symm

end C113

end
