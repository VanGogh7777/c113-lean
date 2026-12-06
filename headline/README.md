# Open Ising jump-width threshold

This Lean 4.36.0 formalization accompanies Theorem 1 of Mark Gladden's
*Exact jump support and mixing in KMS-symmetric spin-chain thermalization*,
C113 v0.5. It covers Eqs. (11)–(14) in the included manuscript.

| Declaration | Manuscript claim |
| --- | --- |
| `C113.Palomar.sharp_jump_width` | The least maximum jump width is `⌊N/2⌋ + 1` for positive centered noise and for primitive thermalization, over arbitrary complete finite jump lists. |
| `C113.Palomar.physical_interval_tail_injective` | At or below half-chain width, the forbidden physical Pauli coordinates of the Gibbs conjugate detect every traceless input on any physical interval. |
| `C113.Palomar.left_boundary_attainment` | A single normalized, self-reversed linear-Majorana jump on the leftmost eligible interval has a canonical strict-KMS completion with full-spin convergence. |
| `C113.Palomar.right_boundary_attainment` | The corresponding right-string jump attains the same result on the rightmost interval. |

Every theorem uses the physical spin tensor product, the open Ising target
with strictly positive fields and bonds, and positive inverse temperature.
The minimum theorem assumes `N ≥ 2`. The proofs of boundary attainment
include convergence from every trace-one matrix.

`Challenge.lean` is standalone. `Solution.lean` proves the same statements,
using the model definitions in `C113PalomarModel.lean` and the proof library.
At the threshold, `IsLeast` certifies a bound that is attained. For Eq. (13),
the Pauli coordinates are unnormalized and the proof uses their vanishing
equivalence to the normalized basis coefficients. The boundary statements
specify the canonical coherent correction through its Sylvester equation.

Build the solution and axiom audit with `lake build Solution Audit`.
`comparator.json` selects all four claims with Lean and NanoDa and an empty
definition allowance list. The included manuscript has SHA-256
`8a2b197954fee14940bb0de9b92d649898c07bf852bb428166615ea468a6761b`.

Research and maintenance by Mark Gladden (VanGogh7777), EQP AI.
AI systems assisted the research and wrote Lean proofs under human direction.
The included manuscript and AbPh-owned code are licensed Apache-2.0.
