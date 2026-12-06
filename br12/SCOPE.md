# Statement fidelity

The manuscript is *Exact jump support and mixing in KMS-symmetric spin-chain thermalization*, C113 v0.5, the editorial revision of DOT Pass B. The exact locator is §1 “Analytic and formal coverage” of the reproducibility supplement. The paper’s analytic four-theorem package has wider scope.

The Challenge theorem `C113Pilot.exists_base_bridge_scalar_kernel_and_gap_of_sector_i16` mirrors the accepted `C113.WeakBridge.exists_base_bridge_scalar_kernel_and_gap_of_sector_i16`. Its Mathlib-only interface spells out the matrix adjoint generator, column-major vectorization, the metric \(M^{\mathsf T}\otimes M\), strict-KMS similarity, actual block jumps, and the weak bridge. The 14 concrete helper definitions match the accepted formulas. Solution applies the accepted theorem directly.

The finite bulk index is nonempty and has decidable equality. Both sector matrices are positive definite and both jumps obey their respective modular equation. In each sector the same Hermitian completion satisfies the Sylvester equation and the scalar fixed-algebra condition. The plus jump obeys the specified CAR identity, and the real bridge amplitude is nonzero.

The theorem gives Hermitian base and bridge witnesses and the bridge Sylvester equation. Its explicit kernel conclusion sends a null vector of the strict-KMS Dirichlet sum in metric-weighted coordinates to a scalar matrix. The fixed-input gap is a positive existential Rayleigh lower bound on the unit vectors orthogonal to the metric-weighted identity. The underlying proof chooses the given I16 witnesses and proves additional intermediate identities.

Separate analytic results include physical all-length Ising and I16 realization, spin support, conditional response, chain-uniform or quantitative gap, perturbative comparison, endpoint-resource estimates, trace-norm mixing, and faithful reset exclusion.
