# A scalar strict-KMS kernel and a positive gap for a conditional two-sector bridge

This Lean formalization accompanies v0.5 of *Exact jump support and mixing in KMS-symmetric spin-chain thermalization*. Section 1, “Analytic and formal coverage,” of the reproducibility supplement gives the precise source claim. [Article](paper/c113_manuscript.pdf) · [Reproducibility supplement](paper/reproducibility.pdf)

The theorem assumes two positive definite finite-dimensional sector matrices with modular jumps and one Hermitian completion per sector that satisfies both its Sylvester equation and a scalar fixed-algebra condition. It also assumes the plus-sector canonical anticommutation identity and a nonzero real bridge amplitude. It gives Hermitian base and bridge witnesses and the bridge Sylvester equation. Every vector in the kernel of the combined strict-KMS Dirichlet form corresponds to a scalar matrix, which rules out off-diagonal fixed blocks. For each fixed set of input data there is a positive Rayleigh lower bound on unit vectors orthogonal to the metric-weighted identity. The paper treats physical Ising realization, quantitative and chain-uniform gaps, and mixing analytically. [Statement and scope](SCOPE.md)

## Build and comparison

- Toolchain `leanprover/lean4:v4.36.0`
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in the locked Lake manifest
- `lake build C113Proofs Solution Audit` checks the 14-module library and the separate proof and axiom targets
- `lake comparator --config comparator.json` compares the selected theorem and all 14 concrete interface definitions under Bubblewrap using Lean and NanoDa

`Challenge.lean` uses only Mathlib and states the theorem with a designated proof hole. `Solution.lean` applies the accepted BR12 theorem. A fresh local build with pinned prebuilt dependencies and a sandboxed Lean and NanoDa comparison passed. The separate audit matched the 84 historical declaration and axiom reports and checked the wrapper. The v0.5 supplement distinguishes this check from the older historical environment and cites the evidence paths in the larger reproducibility companion. This repository supplies the portable build for the selected theorem.

## Provenance and license

Mark Gladden directed the AbPh research and manuscript project through EQP AI and maintains this formalization. AI systems contributed to the mathematics and manuscript, wrote the Lean proofs, and performed the internal statement-fidelity review. Apache-2.0 covers the Lean code and both companion PDFs. [License](LICENSE)
