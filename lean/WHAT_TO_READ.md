# Reading the dimensional phase transition, Krylov mirror diameter, Laguerre-optimal 3D spectrum, and rational `SO(3, ℚ)` design theorem

[BTensorMRITarget.btensor_mri_phase_transition_laguerre_and_rational_designs](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes the three core unconditional theorems of Sections 2–4 of [*Twelve Added Directions Close a 12-Dimensional Blind Spot in Three-Shape Brain Diffusion MRI*](https://doi.org/10.5281/zenodo.25184950). See the [public v1.02 source](https://github.com/david44hello/paper_btensor-diffusion-mri/blob/d153b6d84f4a42978f50df5fbb70519fa5d1565e/tex/goel_btensor_dtd_mri_v1.02.tex) (sole parent `main` `d153b6d84f4a42978f50df5fbb70519fa5d1565e`; annotated `v1.02` peels to `e111629d1e332e673b4e06e3c6ca29dcaec4b99a`), Section 2 (Theorem 1(2)–(3), Eqs. (3)–(4), lines 363–427), Section 3 (Theorem 2(1), Eq. (7), lines 428–504), and Section 4 (Theorem 3(1)–(3), Eq. (8), lines 505–621).

## Setting and Mathlib primitives

The compared statement in [RegistryChallenge.lean](RegistryChallenge.lean) imports only Mathlib (`Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Analysis.Complex.Basic`, `Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Mathlib.Data.Matrix.Basic`, `Mathlib.Data.Multiset.Basic`, `Mathlib.Data.Rat.Defs`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.Symmetric`, `Mathlib.LinearAlgebra.Matrix.Trace`) and uses zero custom definitions, zero custom interface structures, and zero custom axioms.

The [proof](RegistrySolution.lean) uses the same nine Mathlib public imports and privately imports only the unconditional modules `BTensorMRI.Proofs.PhaseTransitionAndTwins`, `BTensorMRI.Proofs.MirrorDiameterAndLaguerre`, and `BTensorMRI.Proofs.CubicRankAndRationalDesigns` (backed by `BTensorMRI.Defs.Core`).

## Structure of the theorem and proof

1. **Sharp double dimensional phase transition and `K_4` minimality (`PhaseTransitionAndTwins`, §2, Theorem 1(2)–(3), Eqs. (3)–(4)).**
   - Proves linear independence of distinct simple poles `(z - r_i)⁻¹` (`d ≤ 3`) and constructs an explicit positive-weight 1-vs.-2 twin for every `0 ≤ a < b < c` and arbitrary extra eigenvalues (`d ≥ 4`).
   - Proves linear independence of distinct fixed-sum monic quadratics (`d ≤ 5`), certifies the explicit positive-definite 5-spectrum `d = 6` trace-24 twin (`8784/5 ≠ 8928/5`) and 3-spectrum `d = 8` trace-28 twin, rules out 2-spectrum ambiguity in every degree `k`, and proves the sharp `5 ≤ m` lower bound for nontrivial fixed-sum degree-3 rational relations via the `K_4` equal-vertex-sum obstruction.
2. **All-dimension Krylov determinant AM–GM bound, Householder reflection blindness, and 3D Laguerre-optimal spectrum (`MirrorDiameterAndLaguerre`, §3, Theorem 2(1), Eq. (7)).**
   - Proves `|J_v(diag(λ))| = V(λ) ∏ |v_l| ≤ d^{-d/2} V(λ)` for unit `v` with equality at `v_l = d^{-1/2}`.
   - For every `d ≥ 2`, symmetric `B` with a repeated eigenvalue (`u_1 ⊥ u_2`), and vector `v`, constructs a unit vector `w ⊥ v` whose Householder reflection `M_w = I - 2 w wᵀ` satisfies `M_w² = 1`, `M_wᵀ = M_w`, `det M_w = -1`, `M_w v = v`, `M_w B M_w = B`, `Tr(B(M_w D M_w)) = Tr(B D)`, and `J_v(M_w D M_w) = -J_v(D)`.
   - Proves `(λ_1 - λ_2)² (λ_2 - λ_3)² (λ_1 - λ_3)² ≤ 1 / 108` on the trace-1 simplex with unique equality at `(1 - g_*, g_*, 0)` (`g_* = (3 - √3) / 6`, ratio `2 + √3`), yielding the exact 3D mirror-orbit diameter `τ³ / 27`.
3. **3D Fourier–Bessel Krylov identity, axial blindness, and rational `SO(3, ℚ)` cubic and sextic designs (`MirrorDiameterAndLaguerre` & `CubicRankAndRationalDesigns`, §4, Theorem 3(1)–(3), Eq. (8)).**
   - Establishes `J_{e_3}(X) = Im(h_X · conj(w_X)²)` for every `3 × 3` symmetric `X`, universal axial blindness `J_v(Q) = 0` and `discUV3(Q) = 0`, existence of `7` explicit rational rotation frames `R : Fin 7 → SO(3, ℚ)` whose `7 × 7` harmonic cubic evaluation matrix has determinant `469540012032 / 476837158203125 ≠ 0` over `ℚ`, and nonsingularity of the `6 × 6` axial degree-6 evaluation matrix (`det = 25 / 22039921152 ≠ 0`) paired with `discUV3(diag(1 - g_*, g_*, 0)) = 1 / 108`.

## Scope boundary

Continuous spherical measure integration (Theorem 1(1)), continuous isotropic twin measures (Theorem 1(4)), adaptive bounded-strength Gaussian and Rician minimax rates (Section 5, Theorems 4–5), and empirical human brain MRI protocol diagnostics (Section 6) remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the sole compared theorem together with 12 unconditional component declarations in `BTensorMRI`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning (line 92 / line 208) and is excluded from proof replay; the solution and component library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 6 proof modules (`BTensorMRI`, its 4 submodules `Defs.Core`, `Proofs.PhaseTransitionAndTwins`, `Proofs.MirrorDiameterAndLaguerre`, `Proofs.CubicRankAndRationalDesigns`, and `RegistrySolution`; 5 replayed modules and 1 confirmed declaration-free parent `BTensorMRI`). All 191 requested safe names (189 distinct safe names; 99 private) were covered with 0 missing and 0 skipped unsafe or partial declarations.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (22,060 declarations), `con-leche` (22,063 declarations), `con-ron` (22,063 declarations), and bundled NanoDa (23,389 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `BTensorMRI_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `2a069776f5bab1f6be382cfa542e66fdbd2ae7ffdeac41d978b32e2d958f92b5` (22,063 declaration records, 138,850,408 bytes). Both versions of NanoDa reported 23,389 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly (`13` declarations all use `[propext, Classical.choice, Quot.sound]`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
