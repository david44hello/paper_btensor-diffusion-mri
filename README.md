# Twelve Added Directions Close a 12-Dimensional Blind Spot in Three-Shape Brain Diffusion MRI

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/ALMYW.LYACI  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25797153  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25184950  
**Hexagon Math:** https://hexagonmath.org/2612.02009

## Abstract

Three-shape tensor-valued brain diffusion MRI (linear, planar, and spherical tensor encodings) is mathematically blind to a twelve-dimensional third-order tissue-geometry space (44/56) and loses scalar sensitivity at fourth order (3/4). Across all dimensions d ≥ 2 on the symmetric positive-definite cone, this paper establishes exact identifiability thresholds, minimal-count designs, and statistical minimax laws for restricted matrix Laplace inverse problems. Finite spectral mixtures obey a sharp double phase transition: powder rank-one probes identify them if and only if d ≤ 3, whereas axisymmetric or fixed-trace probes identify them if and only if d ≤ 5, breaking above with minimal five-spectrum (d = 6,7) and three-spectrum (d ≥ 8) counterexamples. It proves the exact all-dimension repeated-eigenvalue mirror-orbit diameter (ratio (2+√3):1:0 in 3D), lifts the open-access human brain protocol metadata to full 56/56 cubic rank via twelve added angular directions (five intermediate axial plus seven triaxial), and proves sharp bounded-strength Gaussian and known-σ Rician minimax rates plus exact 1/2 threshold-indicator error.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_btensor-diffusion-mri/tree/main/lean (preserved verbatim from tag `v2.01`; checked with Lean 4, lake comparator, and nanoda). This is a partial formalization covering the core unconditional Theorems 1(2)–(3), 2(1), and 3(1)–(3) (13 mapped declarations in `BTensorMRI`, with no custom Lean axioms). Continuous spherical measure integration (Theorem 1(1)), continuous isotropic twin measures (Theorem 1(4)), minimax rates (Theorems 4–5), and Section 6 empirical human brain MRI protocol diagnostics are not formalized here. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_btensor-diffusion-mri/

## Contents

- `paper/goel_btensor_dtd_mri_v3.pdf`: the paper (v3, 21 pages).
- `paper/goel_btensor_dtd_mri_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- The companion reproducibility archive (`btensor-dtd-replay-v3.tar.gz`) remains available at GitHub tag `v1.02` and with Zenodo versions `v1` (`10.5281/zenodo.25184951`) and `v2` (`10.5281/zenodo.25349580`).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 15:35:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982328** (`2026-12-30 16:38:35 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
