# Dimensional phase transitions, all-dimension Krylov mirror diameter, Laguerre-optimal 3D spectrum, and rational `SO(3, ℚ)` cubic and sextic designs for B-tensor diffusion MRI

The [single compared theorem](RegistryChallenge.lean) proves the sharp double dimensional phase transition (`d ≤ 3` vs. `d ≥ 4` and `d ≤ 5` vs. `d ≥ 6`) with exact `K_4` minimality `m ≥ 5` (§2, Theorem 1(2)–(3), Eqs. (3)–(4)), the all-dimension diagonal Krylov AM–GM bound, repeated-eigenvalue Householder reflection blindness, and unique 3D Laguerre-optimal `(2 + √3) : 1 : 0` spectrum attaining `Disc ≤ 1/108` and diameter `τ³ / 27` (§3, Theorem 2(1), Eq. (7)), and the 3D Fourier–Bessel Krylov identity, axial blindness, existential rational `SO(3, ℚ)` `7`-frame harmonic cubic completion, and `7`-orbit sextic invariant design (§4, Theorem 3(1)–(3), Eq. (8)), formalizing the three core unconditional theorems of [*Twelve Added Directions Close a 12-Dimensional Blind Spot in Three-Shape Brain Diffusion MRI*](https://doi.org/10.5281/zenodo.25184950) in Lean `v4.35.0`.

The [statement](RegistryChallenge.lean) imports only Mathlib and uses zero custom definitions, zero custom interface structures, and zero custom axioms. The [proof](RegistrySolution.lean) imports Mathlib together with the unconditional modules `BTensorMRI.Proofs.PhaseTransitionAndTwins`, `BTensorMRI.Proofs.MirrorDiameterAndLaguerre`, and `BTensorMRI.Proofs.CubicRankAndRationalDesigns` (backed by `BTensorMRI.Defs.Core`, with zero conditional interfaces). The [guide](WHAT_TO_READ.md) explains the proofs and kernel-replay checks, and lists the [13 mapped declarations](CLAIM_MAP.tsv). Continuous spherical measure integration (Theorem 1(1)), continuous isotropic twin measures (Theorem 1(4)), adaptive bounded-strength Gaussian and Rician minimax rates (Section 5, Theorems 4–5), and empirical human brain MRI protocol diagnostics (Section 6) remain outside the comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and component library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 13 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
