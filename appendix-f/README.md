# C113 Appendix F

This Lean project checks the thermal restriction estimate and a common-output time bound in C113
v0.5, Appendix F, p. 15, Eqs. (F.1) and (F.4). The source paper is included under
`paper/`. See [scope](SCOPE.md) for the hypotheses and exact source
correspondence.

The project pins Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Its proof library contains
71 accepted Mathlib-only source modules in the joined dependency closure, including
the 59 modules used by `C113.ChainGeometry.LocalData.physical_restriction_bound`.

Run `lake build C113AppendixFProofs Solution Audit` for the proof and
axiom audit. Run `lake comparator --config comparator.json` with standard
Bubblewrap support to compare the Mathlib-only Challenge and Solution
using Lean and NanoDa. The two Challenge placeholders are intentional.

The Lean code and the included article are licensed under Apache-2.0.
