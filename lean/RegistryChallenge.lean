-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Dimensional Phase Transitions, All-Dimension Krylov Mirror Diameter, Laguerre-Optimal 3D Spectrum, and Rational SO(3, Q) Cubic and Sextic Designs for B-Tensor Diffusion MRI

Zero-custom-definition pure-Mathlib `v4.35.0` standalone target for the three
core unconditional theorems of Sections 2–4 (Theorem 1(2)–(3), Eqs. (3)–(4);
Theorem 2(1), Eq. (7); and Theorem 3(1)–(3), Eq. (8)) of *Twelve Added
Directions Close a 12-Dimensional Blind Spot in Three-Shape Brain Diffusion
MRI*.

With zero custom definitions, zero custom interface structures, and zero custom
axioms, it establishes three coupled pure-Mathlib theorems:

1. **Sharp double dimensional phase transition (`d ≤ 3` vs. `d ≥ 4` and
   `d ≤ 5` vs. `d ≥ 6`) and exact `K_4` minimality obstruction (`m ≥ 5` in
   `d = 6, 7`, `m ≥ 3` in `d ≥ 8`) (Section 2, Theorem 1(2)–(3), Eqs. (3)–(4)):**
   - Distinct simple poles `(z - r_i)⁻¹` are linearly independent over `ℝ`
     (`d ≤ 3` uniqueness), whereas for every `0 ≤ a < b < c` and arbitrary
     extra eigenvalues, an explicit positive-weight 1-vs.-2 twin matches the
     inverse-determinant transform identically (`d ≥ 4` non-uniqueness).
   - Distinct fixed-sum monic quadratics `((z - r_i)(z - (S - r_i)))⁻¹` are
     linearly independent over `ℝ` (`d ≤ 5` fixed-trace uniqueness), whereas
     explicit positive-definite 5-spectrum (`d = 6`, trace 24, expected
     determinants `8784/5 ≠ 8928/5`, Eq. (3)) and 3-spectrum (`d = 8`,
     trace 28, Eq. (4)) rational twins exist above the threshold.
   - No 2-spectrum ambiguity exists in any degree `k`, and every nontrivial
     fixed-sum degree-3 rational relation with pairwise distinct unordered
     triples satisfies `5 ≤ m` (via the `K_4` equal-vertex-sum obstruction).

2. **All-dimension Krylov determinant AM–GM sharp bound, repeated-eigenvalue
   Householder reflection blindness, and unique 3D Laguerre-optimal
   `(2 + √3) : 1 : 0` spectrum (Section 3, Theorem 2(1), Eq. (7)):**
   - For every `d > 0`, diagonal `D = diag(λ)`, and unit vector `v`, the Krylov
     determinant `J_v(D) = det [v, D v, ..., D^{d-1} v]` satisfies
     `|J_v(D)| = (∏_{i < j} |λ_i - λ_j|) · ∏ |v_l| ≤ d^{-d/2} ∏_{i < j} |λ_i - λ_j|`,
     attained at `v_l = d^{-1/2}`.
   - For every `d ≥ 2`, symmetric `B` with a repeated eigenvalue witnessed by
     orthonormal eigenvectors `u_1 ⊥ u_2`, and vector `v`, there exists a unit
     vector `w ⊥ v` whose Householder reflection `M_w = I - 2 w wᵀ` satisfies
     `M_w² = I`, `M_wᵀ = M_w`, `det M_w = -1`, `M_w v = v`, `M_w B M_w = B`,
     `Tr(B (M_w D M_w)) = Tr(B D)`, and `J_v(M_w D M_w) = -J_v(D)` for every
     `D`.
   - On the trace-1 simplex `0 ≤ λ_3 ≤ λ_2 ≤ λ_1`, `λ_1 + λ_2 + λ_3 = 1`, the
     3D discriminant `(λ_1 - λ_2)² (λ_2 - λ_3)² (λ_1 - λ_3)² ≤ 1 / 108`, with
     equality if and only if `(λ_1, λ_2, λ_3) = (1 - g_*, g_*, 0)` where
     `g_* = (3 - √3) / 6` (ratio `(1 - g_*) / g_* = 2 + √3`), yielding exact 3D
     mirror-orbit diameter `τ³ / 27`.

3. **3D Fourier–Bessel Krylov identity, axial blindness, explicit rational
   `SO(3, ℚ)` `7`-frame cubic completion, and `7`-orbit degree-6 invariant
   design (Section 4, Theorem 3(1)–(3), Eq. (8)):**
   - For every `3 × 3` symmetric matrix `X`, `J_{e_3}(X) = Im(h_X · conj(w_X)²)`
     where `w_X = X_{02} + i X_{12}` and `h_X = (X_{00} - X_{11})/2 + i X_{01}`,
     while `J_v(Q) = 0` and `discUV3(Q) = 0` for every unit-trace axial tensor
     `Q = (1/3) I + s (n nᵀ - (1/3) I)` (`‖n‖ = 1`) and every probe `v`.
   - There exist `7` rational orthogonal frames `R : Fin 7 → SO(3, ℚ)` whose
     `7 × 7` cubic harmonic evaluation matrix is nonsingular over `ℚ`.
   - The `6 × 6` axial sextic evaluation matrix at `s ∈ {0, 1/6, ..., 5/6}` on
     `{1, s², s³, s⁴, s⁵, s⁶}` is nonsingular over `ℚ`, while the triaxial
     Laguerre-optimal spectrum `diag(1 - g_*, g_*, 0)` has `discUV3 = 1 / 108 ≠ 0`.

Continuous-time spherical measure integration (Theorem 1(1)), continuous
isotropic twin measures (Theorem 1(4)), adaptive bounded-strength Gaussian and
Rician minimax rates (Sections 5, Theorems 4–5), and empirical human brain MRI
protocol diagnostics (Section 6) remain outside this comparison.
-/

@[expose] public section

namespace BTensorMRITarget

open scoped BigOperators Matrix

/-- Unified zero-custom-definition theorem: sharp double dimensional phase
transition (`d ≤ 3` vs. `d ≥ 4`, `d ≤ 5` vs. `d ≥ 6`) and `K_4` minimality
obstruction (Theorem 1(2)–(3), Eqs. (3)–(4)), all-dimension Krylov determinant
AM–GM bound, Householder reflection blindness, and unique 3D Laguerre-optimal
`(2 + √3) : 1 : 0` spectrum (Theorem 2(1), Eq. (7)), and 3D Fourier–Bessel
Krylov identity, axial blindness, rational `SO(3, ℚ)` `7`-frame harmonic cubic
completion, and `7`-orbit sextic invariant design (Theorem 3(1)–(3), Eq. (8)). -/
theorem btensor_mri_phase_transition_laguerre_and_rational_designs :
    let specVandermonde : {d : ℕ} → (Fin d → ℝ) → ℝ := fun {d} lam =>
      ∏ i : Fin d, ∏ j : Fin d, if i < j then |lam i - lam j| else 1
    let krylovDet : {d : ℕ} → Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → ℝ := fun {d} X v =>
      Matrix.det (Matrix.of fun i (j : Fin d) => (X ^ j.val).mulVec v i)
    let rankOneMat : {d : ℕ} → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun {d} u =>
      Matrix.of fun i j => u i * u j
    let axialQ3 : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun s n =>
      ((1 : ℝ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        s • (rankOneMat n - ((1 : ℝ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    let discUV3 : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun B =>
      let B0 : Matrix (Fin 3) (Fin 3) ℝ :=
        B - (Matrix.trace B / (3 : ℝ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      ((1 : ℝ) / 2) * (Matrix.trace (B0 * B0)) ^ 3 - 3 * (Matrix.trace (B0 * B0 * B0)) ^ 2
    let laguerreOptG : ℝ := (3 - Real.sqrt 3) / 6
    let harmonicCubicRow : Matrix (Fin 3) (Fin 3) ℚ → Fin 7 → ℚ := fun R =>
      let a0 := R 0 0; let b0 := R 0 1; let c0 := R 0 2
      let a1 := R 1 0; let b1 := R 1 1; let c1 := R 1 2
      let a2 := R 2 0; let b2 := R 2 1; let c2 := R 2 2
      ![a0 * b0 * c0,
        a1 * b1 * c1,
        a2 * b2 * c2,
        a0 * b0 * c1 + a0 * b1 * c0 + a1 * b0 * c0,
        a0 * b0 * c2 + a0 * b2 * c0 + a2 * b0 * c0,
        a1 * b1 * c0 + a1 * b0 * c1 + a0 * b1 * c1,
        a0 * b1 * c2 + a0 * b2 * c1 + a1 * b0 * c2 +
          a1 * b2 * c0 + a2 * b0 * c1 + a2 * b1 * c0]
    -- Part 1: Sharp Double Dimensional Phase Transition & K_4 Minimality (Theorem 1(2)–(3), Eqs. (3)–(4))
    ((∀ {m : ℕ} (r w : Fin m → ℝ), Function.Injective r →
        (∃ Z : ℝ, ∀ z : ℝ, Z < z → (∑ i : Fin m, w i / (z - r i)) = 0) →
        ∀ i : Fin m, w i = 0) ∧
      (∀ (a b c : ℝ), 0 ≤ a → a < b → b < c →
        let w1 := (b - a) / (c - a)
        let w2 := (c - b) / (c - a)
        0 < w1 ∧ 0 < w2 ∧ w1 + w2 = 1 ∧
        ∀ (k : ℕ) (extra : Fin k → ℝ) (z : ℝ), c < z → (∀ j, extra j < z) →
          let tail := ∏ j : Fin k, (z - extra j) ^ (-(1 / 2 : ℝ))
          ((z - a) * (z - c))⁻¹ * tail =
            (w1 * ((z - a) * (z - b))⁻¹ + w2 * ((z - b) * (z - c))⁻¹) * tail) ∧
      (∀ {m : ℕ} (S : ℝ) (r w : Fin m → ℝ),
        (∀ i j : Fin m, i ≠ j → r i ≠ r j ∧ r i ≠ S - r j) →
        (∃ Z : ℝ, ∀ z : ℝ, Z < z →
          (∑ i : Fin m, w i / ((z - r i) * (z - (S - r i)))) = 0) →
        ∀ i : Fin m, w i = 0) ∧
      ((∀ z : ℝ, z ≠ 1 → z ≠ 2 → z ≠ 3 → z ≠ 4 → z ≠ 5 → z ≠ 6 → z ≠ 7 →
          (9 / 25 : ℝ) / ((z - 1) * (z - 4) * (z - 7)) +
            (16 / 25 : ℝ) / ((z - 2) * (z - 4) * (z - 6)) =
          (10 / 25 : ℝ) / ((z - 1) * (z - 5) * (z - 6)) +
            (10 / 25 : ℝ) / ((z - 2) * (z - 3) * (z - 7)) +
            (5 / 25 : ℝ) / ((z - 3) * (z - 4) * (z - 5))) ∧
        (9 : ℝ) / 25 * (1 ^ 2 * 4 ^ 2 * 7 ^ 2) + (16 : ℝ) / 25 * (2 ^ 2 * 4 ^ 2 * 6 ^ 2) ≠
          (10 : ℝ) / 25 * (1 ^ 2 * 5 ^ 2 * 6 ^ 2) + (10 : ℝ) / 25 * (2 ^ 2 * 3 ^ 2 * 7 ^ 2) +
            (5 : ℝ) / 25 * (3 ^ 2 * 4 ^ 2 * 5 ^ 2) ∧
        (∀ z : ℝ, z ≠ 1 → z ≠ 2 → z ≠ 3 → z ≠ 4 → z ≠ 5 → z ≠ 6 →
          (1 / 3 : ℝ) / ((z - 2) * (z - 3) * (z - 4) * (z - 5)) +
            (2 / 3 : ℝ) / ((z - 1) * (z - 2) * (z - 5) * (z - 6)) =
          1 / ((z - 1) * (z - 3) * (z - 4) * (z - 6)))) ∧
      (∀ {k : ℕ} (a b : Fin k → ℝ) (w₁ w₂ : ℝ), w₁ ≠ 0 → w₂ ≠ 0 →
        (∃ Z : ℝ, ∀ z : ℝ, Z < z →
          w₁ / (∏ i : Fin k, (z - a i)) + w₂ / (∏ i : Fin k, (z - b i)) = 0) →
        w₁ + w₂ = 0 ∧ ∀ z : ℝ, (∏ i : Fin k, (z - a i)) = ∏ i : Fin k, (z - b i)) ∧
      (∀ {m : ℕ} (S : ℝ) (a b c w : Fin m → ℝ),
        0 < m →
        (∀ i, w i ≠ 0) →
        (∀ i, a i + b i + c i = S) →
        (∀ i j : Fin m, i ≠ j →
          ({a i, b i, c i} : Multiset ℝ) ≠ {a j, b j, c j}) →
        (∃ Z : ℝ, ∀ z : ℝ, Z < z →
          (∑ i : Fin m, w i / ((z - a i) * (z - b i) * (z - c i))) = 0) →
        5 ≤ m)) ∧
    -- Part 2: All-d Krylov AM–GM Bound, Householder Reflection Blindness, & 3D Laguerre-Optimal Spectrum (Theorem 2(1), Eq. (7))
    ((∀ {d : ℕ} (lam v : Fin d → ℝ),
        |krylovDet (Matrix.diagonal lam) v| = specVandermonde lam * ∏ l : Fin d, |v l|) ∧
      (∀ {d : ℕ} (lam v : Fin d → ℝ), 0 < d → (∑ l : Fin d, (v l) ^ 2) = 1 →
        |krylovDet (Matrix.diagonal lam) v| ≤
          ((d : ℝ) ^ (-(d : ℝ) / 2)) * specVandermonde lam) ∧
      (∀ {d : ℕ} (lam : Fin d → ℝ), 0 < d →
        let v0 : Fin d → ℝ := fun _ => 1 / Real.sqrt (d : ℝ)
        (∑ l : Fin d, (v0 l) ^ 2) = 1 ∧
        |krylovDet (Matrix.diagonal lam) v0| =
          ((d : ℝ) ^ (-(d : ℝ) / 2)) * specVandermonde lam) ∧
      (∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (v u₁ u₂ : Fin d → ℝ) (μ : ℝ),
        2 ≤ d → B.IsSymm →
        dotProduct u₁ u₁ = 1 → dotProduct u₂ u₂ = 1 → dotProduct u₁ u₂ = 0 →
        B.mulVec u₁ = μ • u₁ → B.mulVec u₂ = μ • u₂ →
        ∃ w : Fin d → ℝ,
          dotProduct w w = 1 ∧ dotProduct w v = 0 ∧
          let Mw : Matrix (Fin d) (Fin d) ℝ :=
            (1 : Matrix (Fin d) (Fin d) ℝ) - (2 : ℝ) • rankOneMat w
          Mw * Mw = 1 ∧ Mwᵀ = Mw ∧ Matrix.det Mw = -1 ∧
          Mw.mulVec v = v ∧ Mw * B * Mw = B ∧
          ∀ D : Matrix (Fin d) (Fin d) ℝ,
            Matrix.trace (B * (Mw * D * Mw)) = Matrix.trace (B * D) ∧
            krylovDet (Mw * D * Mw) v = -krylovDet D v) ∧
      (∀ (lam1 lam2 lam3 : ℝ),
        0 ≤ lam3 → lam3 ≤ lam2 → lam2 ≤ lam1 → lam1 + lam2 + lam3 = 1 →
        (lam1 - lam2) ^ 2 * (lam2 - lam3) ^ 2 * (lam1 - lam3) ^ 2 ≤ 1 / 108 ∧
        ((lam1 - lam2) ^ 2 * (lam2 - lam3) ^ 2 * (lam1 - lam3) ^ 2 = 1 / 108 ↔
          lam1 = 1 - laguerreOptG ∧ lam2 = laguerreOptG ∧ lam3 = 0)) ∧
      ((1 - laguerreOptG) / laguerreOptG = 2 + Real.sqrt 3 ∧
        ∀ τ : ℝ, 2 * τ ^ 3 * ((3 : ℝ) ^ (-(3 : ℝ) / 2)) *
          (|(1 - laguerreOptG) - laguerreOptG| * |laguerreOptG - 0| * |(1 - laguerreOptG) - 0|) =
          τ ^ 3 / 27)) ∧
    -- Part 3: 3D Fourier–Bessel Krylov Identity, Axial Blindness, & Rational SO(3, ℚ) Cubic/Sextic Designs (Theorem 3(1)–(3), Eq. (8))
    ((∀ X : Matrix (Fin 3) (Fin 3) ℝ, X.IsSymm →
        let wX : ℂ := ⟨X 0 2, X 1 2⟩
        let hX : ℂ := ⟨(X 0 0 - X 1 1) / 2, X 0 1⟩
        krylovDet X ![0, 0, 1] = (hX * (starRingEnd ℂ wX) ^ 2).im) ∧
      (∀ (s : ℝ) (n v : Fin 3 → ℝ), (∑ i : Fin 3, (n i) ^ 2) = 1 →
        krylovDet (axialQ3 s n) v = 0 ∧ discUV3 (axialQ3 s n) = 0) ∧
      (∃ R : Fin 7 → Matrix (Fin 3) (Fin 3) ℚ,
        (∀ k : Fin 7, R k * (R k)ᵀ = 1 ∧ Matrix.det (R k) = 1) ∧
        Matrix.det (Matrix.of fun k j => harmonicCubicRow (R k) j) ≠ 0) ∧
      (let exps : Fin 6 → ℕ := ![0, 2, 3, 4, 5, 6]
       Matrix.det (Matrix.of fun (i j : Fin 6) => ((i.val : ℚ) / 6) ^ exps j) ≠ 0 ∧
       discUV3 (Matrix.diagonal ![1 - laguerreOptG, laguerreOptG, 0]) = 1 / 108)) := by
  sorry

end BTensorMRITarget
