# C113 v0.5 Appendix F proof scope

**Eq. (F.1), p. 15.** The setting is a finite nearest-neighbor chain with
nonempty finite site spaces, arbitrary Hermitian onsite matrices, and
Hermitian two-site bonds with operator norm at most J > 0. The input Q is
any matrix that is an identity extension from the nonempty interval [l,u).
The inverse temperature β is positive and the integer radius R is at least
one. The retained window extends [l,u) by R−1 sites on each side, clipped
to the chain. The window Hamiltonian keeps only the onsite terms and the
bonds entirely inside it.

The norm is the L² operator norm. In a Hermitian eigenbasis for H, the
thermal map multiplies each entry Qᵢⱼ by (i/2) tanh(β(Eᵢ−Eⱼ)/4) and
conjugates the resulting matrix back to the original basis. The scalar
factor is exactly 8·4⁻ᴿ/(3πR) + (2/π) log coth(πR/(8eβJ)).
The Solution uses the accepted equality between the Gibbs-ratio formula
and this spectral multiplier. Its chain constructor and tensor support
use the same restrictions as the accepted theorem.

The accepted Lean declaration is
`C113.ChainGeometry.LocalData.physical_restriction_bound` in
`C113PhysicalThermalRestriction.lean`. Its proof uses the two physical
cuts and the exact thermal tail bound.

**Eq. (F.4), p. 15.** The jump is centered and supported on the first
1 ≤ k < N sites. The last spin is nontrivial, which holds for qubits.
The original Hermitian coherent drift and the jump obey the full strict-KMS
reversal equality of §2, with M = exp(−βH/2). The semigroup is the
unnormalized exponential of the original single-jump GKSL generator.
At a common-output time, one density matrix must be within the full trace
norm tolerance 0 < α < 1 for every evolved density input. The infimum is
over nonnegative times in the extended reals.

The Solution uses identical singleton jump families. The exact reversal
and CP-map defects both vanish, leaving precisely the denominator
2 ‖j‖² f_(N−k)(βJ). The accepted positive-denominator result gives the
quotient, and the accepted zero-denominator obstruction rules out all
finite admissible times. The adapter uses the accepted declarations
`C113.ChainGeometry.LocalData.source_spatial_time_lower_bound` and
`C113.ChainGeometry.LocalData.robust_spatial_zero_no_convergence` in
`C113PhysicalRobustSpatial.lean`.

Equation (F.5) and the paper's main physical results retain their existing
analytic scope. The BR12 result retains its separate validated package.
