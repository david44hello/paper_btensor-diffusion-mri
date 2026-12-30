/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Core Pure-Mathlib Definitions for Restricted Matrix Laplace Inverse Problems on the SPD Cone

Shared pure-Mathlib definitions for:
- Spectral Vandermonde `specVandermonde`, discriminant `specDisc`, and rational inverse-determinant
  mixture transforms (Theorem 1).
- Krylov determinant `krylovMat`, `krylovDet`, Householder reflection `householderRefl`,
  Laguerre optimal spectrum & mirror-orbit diameter formulas, traceless axial/three-shape
  tensors and cubic blind polynomials `threeShapeH`, and dimension formulas (Theorem 2).
- 3D Fourier--Bessel invariants, explicit rational `SO(3, ℚ)` triaxial frames, uniform-aperture
  split frames, and 7-orbit degree-6 invariant matrices (Theorem 3).
- Rician triangular moment recursion, Chebyshev/Laurent lower-bound polynomials, effective
  two-width aperture formulas, and fixed-trace shifted probes (Theorems 4–5).
-/

noncomputable section

namespace BTensorMRI

open scoped BigOperators

/-! ### Section 2: Spectral Vandermonde, Discriminant, & Rational Transforms -/

/-- Pair-count degree `m_d = d (d - 1) / 2`. -/
def pairCount (d : ℕ) : ℕ := d * (d - 1) / 2

/-- Spectral Vandermonde product `V(λ) = ∏_{i < j} |λ_i - λ_j|`. -/
def specVandermonde {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, ∏ j : Fin d, if i < j then |lam i - lam j| else 1

/-- Spectral discriminant `Disc_d(λ) = V(λ)²`. -/
def specDisc {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  (specVandermonde lam) ^ 2

/-- Three-eigenvalue Vandermonde `V(a, b, c) = |a - b| |b - c| |a - c|`. -/
def vand3 (a b c : ℝ) : ℝ := |a - b| * |b - c| * |a - c|

/-- Three-eigenvalue discriminant `Disc(a, b, c) = (a - b)² (b - c)² (a - c)²`. -/
def disc3 (a b c : ℝ) : ℝ := (a - b) ^ 2 * (b - c) ^ 2 * (a - c) ^ 2

/-- Characteristic polynomial factor `∏_i (z - r_i)` for a tuple of roots `r : Fin k → ℝ`. -/
def rootProd {k : ℕ} (r : Fin k → ℝ) (z : ℝ) : ℝ :=
  ∏ i : Fin k, (z - r i)

/-- Frobenius inner product `⟨A, B⟩ = Tr(A B)` on `n × n` real matrices. -/
def frobInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (A * B)

/-- Squared Frobenius norm `‖A‖_F² = ∑_{i, j} A_{ij}²`. -/
def frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2

/-- Traceless part `X₀ = X - (Tr(X) / d) I` of a `d × d` real matrix. -/
def tracelessPart {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  X - (Matrix.trace X / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Rank-1 outer product `u uᵀ` for `u : Fin d → ℝ`. -/
def rankOneMat {d : ℕ} (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => u i * u j

/-- Unit-trace 3D axial tensor `Q(s, n) = (1/3) I + s (n nᵀ - (1/3) I)`. -/
def axialQ3 (s : ℝ) (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((1 : ℝ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    s • (rankOneMat n - ((1 : ℝ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

/-- Second traceless invariant `u(B) = Tr(B₀²)`. -/
def invU3 (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Matrix.trace (tracelessPart B * tracelessPart B)

/-- Third traceless invariant `v(B) = Tr(B₀³)`. -/
def invV3 (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Matrix.trace (tracelessPart B * tracelessPart B * tracelessPart B)

/-- 3D discriminant formula `(1/2) u(B)³ - 3 v(B)²`. -/
def discUV3 (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ((1 : ℝ) / 2) * (invU3 B) ^ 3 - 3 * (invV3 B) ^ 2

/-- 5D three-shape blind cubic matrix polynomial `H(B) = (3 u(B) - Tr(B)²) B₀ - 3 Tr(B) (B₀²)₀`. -/
def threeShapeH (B : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (3 * invU3 B - (Matrix.trace B) ^ 2) • tracelessPart B -
    (3 * Matrix.trace B) • tracelessPart (tracelessPart B * tracelessPart B)

/-! ### Section 3: Krylov Determinant, Householder Reflections, & Laguerre Formula -/

/-- Krylov matrix `K_{i, j} = (X^j v)_i` for `X : Matrix (Fin d) (Fin d) ℝ` and `v : Fin d → ℝ`. -/
def krylovMat {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (X ^ j.val).mulVec v i

/-- Krylov determinant `J_v(X) = det [v, X v, ..., X^{d-1} v]`. -/
def krylovDet {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  Matrix.det (krylovMat X v)

/-- Householder reflection matrix `M_w = I - 2 w wᵀ`. -/
def householderRefl {d : ℕ} (w : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) - (2 : ℝ) • rankOneMat w

/-- Closed-form all-dimension Laguerre mirror-orbit diameter at trace `τ`:
`2 τ^{m_d} (∏_{j=1}^{d-1} j^j) / [d (d - 1)]^{m_d}`. -/
def laguerreMirrorDiam (d : ℕ) (τ : ℝ) : ℝ :=
  2 * τ ^ pairCount d *
    (∏ j ∈ Finset.range (d - 1), (((j + 1 : ℕ) : ℝ) ^ (j + 1))) /
    ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) ^ pairCount d

/-- Exact 3D Laguerre-optimal rank-2 eigenvalue parameter `g_* = (3 - √3) / 6`. -/
def laguerreOptG : ℝ := (3 - Real.sqrt 3) / 6

/-- Exact `N_{AXI, d}(k) = (∑_{j=0}^k C(d + 2j - 1, 2j)) - 1`. -/
def nAxiDim (d k : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (k + 1), Nat.choose (d + 2 * j - 1) (2 * j)) - 1

/-- Explicit `|J_{e₃}|`-attaining 3D symmetric matrix with eigenvalues `(c + Δ, c, c - Δ)`. -/
def besselAttainMat (c Δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![c, Δ / Real.sqrt 3, Real.sqrt (2 / 3) * Δ],
    ![Δ / Real.sqrt 3, c, 0],
    ![Real.sqrt (2 / 3) * Δ, 0, c]]

/-! ### Section 4: Rational `SO(3, ℚ)` Frames, Split Frames, & Degree-6 Orbits -/

/-- Explicit rational orthogonal matrix `R₀ ∈ SO(3, ℚ)` of Theorem 3(2). -/
def ratR0 : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![3 / 5, 16 / 25, 12 / 25],
    ![4 / 5, -12 / 25, -9 / 25],
    ![0, 3 / 5, -4 / 5]]

/-- Cyclic row permutation of a `3 × 3` matrix. -/
def cycRows (R : Matrix (Fin 3) (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j => R ⟨(i.val + 1) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩ j

/-- The `7` explicit rational orthogonal frames of Theorem 3(2). -/
def ratTriaxialFrame (k : Fin 7) : Matrix (Fin 3) (Fin 3) ℚ :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => ![![1, 0, 0], ![0, 3 / 5, -4 / 5], ![0, 4 / 5, 3 / 5]]
  | ⟨2, _⟩ => ![![3 / 5, 0, 4 / 5], ![0, 1, 0], ![-4 / 5, 0, 3 / 5]]
  | ⟨3, _⟩ => ![![3 / 5, -4 / 5, 0], ![4 / 5, 3 / 5, 0], ![0, 0, 1]]
  | ⟨4, _⟩ => ratR0
  | ⟨5, _⟩ => cycRows ratR0
  | ⟨6, _⟩ => cycRows (cycRows ratR0)

/-- The `7` cubic harmonic coordinate coefficients `[x³, y³, z³, x²y, x²z, y²x, xyz]`
of the product `∏_{m=0}^2 (Rᵀ v)_m` for a `3 × 3` matrix `R` over `ℚ`. -/
def harmonicCubicRow (R : Matrix (Fin 3) (Fin 3) ℚ) : Fin 7 → ℚ :=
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

/-- `7 × 7` harmonic cubic evaluation matrix of the `7` rational triaxial frames. -/
def ratTriaxialEvalMat : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of fun k j => harmonicCubicRow (ratTriaxialFrame k) j

/-- Unnormalized `(n, w)` split-frame pairs of Theorem 3(2) (columns are `n`, `w`, `n × w`). -/
def splitFrameMat (k : Fin 7) : Matrix (Fin 3) (Fin 3) ℚ :=
  match k with
  | ⟨0, _⟩ => ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  | ⟨1, _⟩ => ![![0, 1, -1], ![0, 1, 1], ![1, 0, 0]]
  | ⟨2, _⟩ => ![![1, 0, -1], ![0, 1, 0], ![1, 0, 1]]
  | ⟨3, _⟩ => ![![0, 1, 0], ![1, 0, 1], ![1, 0, -1]]
  | ⟨4, _⟩ => ![![1, 1, -1], ![0, 1, 2], ![1, -1, 1]]
  | ⟨5, _⟩ => ![![0, 1, -2], ![1, 1, 1], ![1, -1, -1]]
  | ⟨6, _⟩ => ![![1, 1, -1], ![1, 0, 2], ![1, -1, -1]]

/-- `7 × 7` harmonic cubic evaluation matrix of the `7` split frames. -/
def splitTriaxialEvalMat : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of fun k j => harmonicCubicRow (splitFrameMat k) j

/-- The `5` intermediate axial directions `e₃, (1,0,1), (0,1,1), (1,1,1), e₁` evaluated on
the `5`D traceless symmetric coordinate basis `(A₁₁, A₂₂, A₁₂, A₁₃, A₂₃)`. -/
def fiveAxialEvalMat : Matrix (Fin 5) (Fin 5) ℚ :=
  ![![-1 / 3, -1 / 3, 0, 0, 0],
    ![1 / 6, -1 / 3, 0, 1 / 2, 0],
    ![-1 / 3, 1 / 6, 0, 0, 1 / 2],
    ![0, 0, 1 / 3, 1 / 3, 1 / 3],
    ![2 / 3, -1 / 3, 0, 0, 0]]

/-- The `6 × 6` axial degree-6 invariant evaluation matrix at `s ∈ {0, 1/6, 2/6, 3/6, 4/6, 5/6}`
on `{1, s², s³, s⁴, s⁵, s⁶}`. -/
def sixAxialDeg6Mat : Matrix (Fin 6) (Fin 6) ℚ :=
  let exps : Fin 6 → ℕ := ![0, 2, 3, 4, 5, 6]
  Matrix.of fun i j => ((i.val : ℚ) / 6) ^ exps j

/-! ### Sections 5–6: Rician Recovery & Effective Two-Width Aperture -/

/-- Recursive single-tensor moment recovery `M_j = (1/2)(C_j - ∑_{l=1}^{j-1} C(j,l) M_l M_{j-l})`
from doubled-tensor moments `C_j` with `M_0 = 1` (eq. 10). -/
def ricianRecoverM (C : ℕ → ℝ) (n : ℕ) : ℝ :=
  Nat.strongRecOn n fun k rec =>
    match k with
    | 0 => 1
    | j + 1 =>
      ((1 : ℝ) / 2) *
        (C (j + 1) -
          ∑ l : Fin j,
            (Nat.choose (j + 1) (l.val + 1) : ℝ) *
              rec (l.val + 1) (Nat.succ_lt_succ l.isLt) *
              rec (j - l.val) (Nat.lt_succ_of_le (Nat.sub_le j l.val)))

/-- Effective two-width aperture `w(δ, ε; S) = min_{(i, j) ∈ S} max(δ^i, ε^j)` for a finite
nonempty set `S` of active divisibility pairs `(i, j)`. -/
def effWidth (δ ε : ℝ) (pairs : Finset (ℕ × ℕ)) (h : pairs.Nonempty) : ℝ :=
  pairs.inf' h (fun p => max (δ ^ p.1) (ε ^ p.2))

/-- Single-family repeated-eigenvalue aperture width `w_rep(ε; S) = min_{j ∈ S} ε^j`. -/
def repWidth (ε : ℝ) (exps : Finset ℕ) (h : exps.Nonempty) : ℝ :=
  exps.inf' h (fun j => ε ^ j)

end BTensorMRI
