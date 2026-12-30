# Twelve Added Directions Close a 12-Dimensional Blind Spot in Three-Shape Brain Diffusion MRI

Author: Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Paper (`v1.02`)

- **Standalone paper (`v1.02`, 21 pages, 3 figures, 4 tables, dated December 14, 2026):**
  - Proves that three-shape tensor-valued brain diffusion MRI (`LTE+PTE+STE`) is mathematically blind to a twelve-dimensional third-order tissue-geometry space ($44/56$) and loses scalar sensitivity at fourth order ($3/4$), while even continuous axisymmetric scans still miss a seven-dimensional cubic space ($49/56$) and the degree-six triaxiality discriminant ($6/7$).
  - Establishes the sharp double identifiability phase transition across all dimensions $d \ge 2$ on the symmetric positive-definite cone: powder rank-one probes identify finite spectral mixtures if and only if $d \le 3$, whereas axisymmetric or fixed-trace probes identify them if and only if $d \le 5$, breaking above with minimal five-spectrum ($d = 6, 7$) and three-spectrum ($d \ge 8$) counterexamples.
  - Proves the exact all-dimension repeated-eigenvalue mirror-orbit diameter (attained in 3D at the Laguerre-optimal ratio $(2+\sqrt{3}):1:0$), lifts the recorded open-access human brain protocol metadata (Szczepankiewicz et al., 2019) to full $56/56$ cubic rank via twelve added angular directions (five intermediate axial plus seven triaxial, condition number $243.80$), and proves sharp bounded-strength Gaussian and known-$\sigma$ Rician minimax rates plus exact $1/2$ threshold-indicator error.
  - **Preprints:** Zenodo Concept DOI [`https://doi.org/10.5281/zenodo.25184950`](https://doi.org/10.5281/zenodo.25184950) (`v1.02` record `10.5281/zenodo.25184951`); Hexagon [`https://hexagonmath.org/2612.02009`](https://hexagonmath.org/2612.02009) (`hexagon:2612.02009`).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_btensor-diffusion-mri/tree/main/lean (preserved verbatim from tag `v2.01`; checked with Lean 4, lake comparator, and nanoda). This is a partial formalization covering the core unconditional Theorems 1(2)–(3), 2(1), and 3(1)–(3) (13 mapped declarations in `BTensorMRI`, with no custom Lean axioms). Continuous spherical measure integration (Theorem 1(1)), continuous isotropic twin measures (Theorem 1(4)), minimax rates (Theorems 4–5), and Section 6 empirical human brain MRI protocol diagnostics are not formalized here. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope.

Theorem numbers as in version 1 of the paper.

## What is in this repository

- `paper/Goel_btensor_dtd_mri.pdf` — frozen PDF of `v1.02` (MD5 `da72cf3155274c710e40d894a11586ae`, SHA-256 `ed101245693258f25e8ff19a90f87852f408090848966e46640a2e6407ccfeb6`).
- `tex/goel_btensor_dtd_mri_v1.02.tex` — standalone public LaTeX source (MD5 `47b2321905b6aba4f7c0b99529b6b90c`, SHA-256 `ca453b6156b0068730a72f40bdfc604103693b5dbd4274c41a566a69af771939`, compiles cleanly with `pdflatex` with all figures inlined).
- `reproducibility/btensor-dtd-replay-v3.tar.gz` — verified standalone reproducibility archive (SHA-256 `61cd5706f6b5f31e781e7733846ca193b08c9c821ec8786cfbe76311b75359fd`, 18 files with `SHA256SUMS`) reproducing all symbolic, numerical, protocol-metadata, and Monte Carlo tables and figures.
- `lean/` — Partial Lean 4 formalization (`BTensorMRI`; preserved verbatim from tag `v2.01`).

## Rights

- **Paper, LaTeX source, and reproducibility archive (`paper/`, `tex/`, `reproducibility/`):** Copyright (C) Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
