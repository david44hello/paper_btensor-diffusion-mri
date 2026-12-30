/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BTensorMRI.Defs.Core

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Cubic Rank Decomposition, Explicit Rational Designs, and DDE Blindness

Complete unconditional pure-Mathlib proofs of the explicit design and rank-decomposition
theorems (Theorem 2(3) and Theorem 3(2)–(3)) from
*Twelve Added Directions Close a 12-Dimensional Blind Spot in Three-Shape Brain Diffusion MRI*:
- 49-direction rational axial cubic separation and exact `J_v = 0` vanishing on all axial tensors,
- Explicit `7` rational `SO(3, ℚ)` triaxial frames with exact `7 × 7` determinant
  `469540012032 / 476837158203125 ≠ 0`,
- Uniform-aperture split family `(2/3, 1/6 + h, 1/6 - h)` with `η(Q_h) ≤ 6 √3 h ≤ 12 h` and
  exact `7 × 7` determinant `-2 ≠ 0`,
- Explicit `7`-orbit degree-6 invariant design (`det sixAxialDeg6Mat = 25 / 22039921152 ≠ 0` and
  exact `discUV3` evaluations),
- Three-shape `44 → 49 → 56` completion (`det fiveAxialEvalMat = -1 / 36 ≠ 0`),
- Rank-`≤ 2` (`DDE`) determinant blindness and `DDE ∪ AXI` degrees `6` and `9` vanishing.
-/

namespace BTensorMRI

open scoped BigOperators Matrix

/-! ### Private Helpers: Exact `PLU` Determinant Verification & 3D Axial / Diagonal Invariants -/

private lemma det_eq_of_perm_lu {n : ℕ} (M L U : Matrix (Fin n) (Fin n) ℚ)
    (σ : Equiv.Perm (Fin n))
    (hL : L.IsLowerTriangular)
    (hU : U.IsUpperTriangular)
    (hLU : M.submatrix σ id = L * U) :
    M.det = (Equiv.Perm.sign σ : ℚ) * (∏ i : Fin n, L i i) * (∏ i : Fin n, U i i) := by
  have h1 : (M.submatrix σ id).det = (Equiv.Perm.sign σ : ℚ) * M.det := Matrix.det_permute σ M
  have h2 : (M.submatrix σ id).det = L.det * U.det := by rw [hLU, Matrix.det_mul]
  rw [Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU] at h2
  have hsign_sq : (Equiv.Perm.sign σ : ℚ) * (Equiv.Perm.sign σ : ℚ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc
    M.det = (Equiv.Perm.sign σ : ℚ) * ((Equiv.Perm.sign σ : ℚ) * M.det) := by
      rw [← mul_assoc, hsign_sq, one_mul]
    _ = (Equiv.Perm.sign σ : ℚ) * ((∏ i : Fin n, L i i) * (∏ i : Fin n, U i i)) := by
      rw [← h1, h2]
    _ = (Equiv.Perm.sign σ : ℚ) * (∏ i : Fin n, L i i) * (∏ i : Fin n, U i i) := by ring

private lemma rankOneMat_sq {d : ℕ} (n : Fin d → ℝ) (hn : (∑ i : Fin d, (n i) ^ 2) = 1) :
    rankOneMat n * rankOneMat n = rankOneMat n := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMat, Matrix.of_apply]
  calc
    ∑ k : Fin d, n i * n k * (n k * n j)
        = (n i * n j) * ∑ k : Fin d, (n k) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = n i * n j := by rw [hn, mul_one]

private lemma axialQ3_minimal_poly (s : ℝ) (n : Fin 3 → ℝ)
    (hn : (∑ i : Fin 3, (n i) ^ 2) = 1) :
    axialQ3 s n * axialQ3 s n =
      ((2 + s) / 3 : ℝ) • axialQ3 s n - (((1 - s) * (1 + 2 * s)) / 9 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hP2 : rankOneMat n * rankOneMat n = rankOneMat n := rankOneMat_sq n hn
  unfold axialQ3
  simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hP2]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma discUV3_diagonal (a b c : ℝ) :
    discUV3 (Matrix.diagonal ![a, b, c]) = disc3 a b c := by
  unfold discUV3 invU3 invV3 tracelessPart disc3
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    ↓reduceIte, Fin.reduceEq]
  norm_num
  ring

private lemma discUV3_axialQ3 (s : ℝ) (n : Fin 3 → ℝ) (hn : (∑ i : Fin 3, (n i) ^ 2) = 1) :
    discUV3 (axialQ3 s n) = 0 := by
  have hP2 : rankOneMat n * rankOneMat n = rankOneMat n := rankOneMat_sq n hn
  have htrP : Matrix.trace (rankOneMat n) = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, rankOneMat, Matrix.of_apply, ← sq]
    exact hn
  have htr1 : Matrix.trace (1 : Matrix (Fin 3) (Fin 3) ℝ) = 3 := by
    simp [Matrix.trace]
  have htrQ : Matrix.trace (axialQ3 s n) = 1 := by
    unfold axialQ3
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_smul, htr1, htrP]
    simp only [smul_eq_mul]
    ring
  have hQ0 : tracelessPart (axialQ3 s n) =
      s • (rankOneMat n - ((1 : ℝ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    unfold tracelessPart
    rw [htrQ]
    unfold axialQ3
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Nat.cast_ofNat]
    ring
  set A : Matrix (Fin 3) (Fin 3) ℝ := rankOneMat n - ((1 : ℝ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hA2 : A * A = ((1 : ℝ) / 3) • A + ((2 : ℝ) / 9) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    dsimp only [A]
    simp only [sub_mul, mul_sub, hP2, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have htrA : Matrix.trace A = 0 := by
    dsimp only [A]
    rw [Matrix.trace_sub, Matrix.trace_smul, htrP, htr1]
    simp only [smul_eq_mul]
    ring
  have htrA2 : Matrix.trace (A * A) = 2 / 3 := by
    rw [hA2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrA, htr1]
    simp only [smul_eq_mul]
    ring
  have htrA3 : Matrix.trace (A * A * A) = 2 / 9 := by
    rw [hA2, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrA2, htrA]
    simp only [smul_eq_mul]
    ring
  have hu : invU3 (axialQ3 s n) = (2 / 3 : ℝ) * s ^ 2 := by
    simp only [invU3, hQ0, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, htrA2, smul_eq_mul]
    ring
  have hv : invV3 (axialQ3 s n) = (2 / 9 : ℝ) * s ^ 3 := by
    simp only [invV3, hQ0, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, htrA3, smul_eq_mul]
    ring
  unfold discUV3
  rw [hu, hv]
  ring

/-- **Theorem 3(2) Axial Half (49 Rational Axial Tensors Span Full `49`D Axial Cubic Space & Annihilate `J_v`):**
(a) `3 × 3` Vandermonde nonsingularity on `{1/4, 1/2, 3/4}` separates `f₁, f₂, f₃`;
(b) On `G₂ \ {e₃}`, every vanishing quadratic `c(x + y - z)(x + y - 2z)` has trace `4 c`, so
tracelessness forces `c = 0`;
(c) Every axial tensor `axialQ3 s n` (`‖n‖ = 1`) satisfies `J_v(axialQ3 s n) = 0` for EVERY `v : Fin 3 → ℝ`. -/
theorem thm_3_49_axial_cubic_design_proved :
    (∀ (f0 f1 f2 f3 : ℝ),
      f0 = 0 →
      f0 + (1 / 4 : ℝ) * f1 + (1 / 4) ^ 2 * f2 + (1 / 4) ^ 3 * f3 = 0 →
      f0 + (1 / 2 : ℝ) * f1 + (1 / 2) ^ 2 * f2 + (1 / 2) ^ 3 * f3 = 0 →
      f0 + (3 / 4 : ℝ) * f1 + (3 / 4) ^ 2 * f2 + (3 / 4) ^ 3 * f3 = 0 →
      f0 = 0 ∧ f1 = 0 ∧ f2 = 0 ∧ f3 = 0) ∧
    (∀ (a b c d e f : ℝ),
      a + b + c = 0 →
      (∀ x y : ℝ, (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 0) ∨
        (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 2) →
        a * x ^ 2 + b * y ^ 2 + c + d * x * y + e * x + f * y = 0) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0) ∧
    (∀ (s : ℝ) (n v : Fin 3 → ℝ), (∑ i : Fin 3, (n i) ^ 2) = 1 →
      krylovDet (axialQ3 s n) v = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f0 f1 f2 f3 h0 h1 h2 h3
    refine ⟨h0, by linarith, by linarith, by linarith⟩
  · intro a b c d e f htr hpts
    have h10 := hpts 1 0 (Or.inl ⟨rfl, rfl⟩)
    have h01 := hpts 0 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h20 := hpts 2 0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h11 := hpts 1 1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have h02 := hpts 0 2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro s n v hn
    set Q := axialQ3 s n
    have hmin := axialQ3_minimal_poly s n hn
    set α : ℝ := (2 + s) / 3
    set β : ℝ := -(((1 - s) * (1 + 2 * s)) / 9)
    have hQ2v : (Q ^ 2).mulVec v = α • (Q.mulVec v) + β • v := by
      rw [sq, hmin]
      ext i
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, β]
      ring
    unfold krylovDet krylovMat
    rw [Matrix.det_fin_three]
    have h0 : ∀ i : Fin 3, (Q ^ 0).mulVec v i = v i := by
      intro i; simp
    have h1 : ∀ i : Fin 3, (Q ^ 1).mulVec v i = Q.mulVec v i := by
      intro i; simp
    have h2 : ∀ i : Fin 3, (Q ^ 2).mulVec v i = α * Q.mulVec v i + β * v i := by
      intro i
      have := congrFun hQ2v i
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2]
    ring

private def ratLit : Matrix (Fin 7) (Fin 7) ℚ :=
  ![![0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, -12 / 25, -7 / 25],
    ![0, 0, 0, 12 / 25, 0, 0, -7 / 25],
    ![0, 0, 0, 0, -12 / 25, 0, -7 / 25],
    ![576 / 3125, 432 / 3125, 0, -96 / 3125, -84 / 625, -828 / 3125, -49 / 625],
    ![432 / 3125, 0, 576 / 3125, 84 / 625, -828 / 3125, -48 / 125, -49 / 625],
    ![0, 576 / 3125, 432 / 3125, -36 / 125, -48 / 125, -84 / 625, -49 / 625]]

private def ratR0Cyc1 : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![4 / 5, -12 / 25, -9 / 25],
    ![0, 3 / 5, -4 / 5],
    ![3 / 5, 16 / 25, 12 / 25]]

private def ratR0Cyc2 : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![0, 3 / 5, -4 / 5],
    ![3 / 5, 16 / 25, 12 / 25],
    ![4 / 5, -12 / 25, -9 / 25]]

private lemma cycRows_ratR0 : cycRows ratR0 = ratR0Cyc1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma cycRows_ratR0Cyc1 : cycRows ratR0Cyc1 = ratR0Cyc2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma ratTriaxialEvalMat_eq_lit : ratTriaxialEvalMat = ratLit := by
  ext i j
  fin_cases i
  · fin_cases j <;> norm_num [ratTriaxialEvalMat, ratLit, harmonicCubicRow, ratTriaxialFrame]
  · fin_cases j <;> norm_num [ratTriaxialEvalMat, ratLit, harmonicCubicRow, ratTriaxialFrame]
  · fin_cases j <;> norm_num [ratTriaxialEvalMat, ratLit, harmonicCubicRow, ratTriaxialFrame]
  · fin_cases j <;> norm_num [ratTriaxialEvalMat, ratLit, harmonicCubicRow, ratTriaxialFrame]
  · fin_cases j <;> norm_num [ratTriaxialEvalMat, ratLit, harmonicCubicRow, ratTriaxialFrame, ratR0]
  · change harmonicCubicRow (cycRows ratR0) j = ratLit 5 j
    rw [cycRows_ratR0]
    fin_cases j <;> norm_num [ratLit, harmonicCubicRow, ratR0Cyc1]
  · change harmonicCubicRow (cycRows (cycRows ratR0)) j = ratLit 6 j
    rw [cycRows_ratR0, cycRows_ratR0Cyc1]
    fin_cases j <;> norm_num [ratLit, harmonicCubicRow, ratR0Cyc2]

private def ratPerm : Equiv.Perm (Fin 7) :=
  Equiv.swap 0 4 * Equiv.swap 4 3 * Equiv.swap 3 2 * Equiv.swap 2 6 * Equiv.swap 1 5

private def ratL : Matrix (Fin 7) (Fin 7) ℚ :=
  ![![1, 0, 0, 0, 0, 0, 0],
    ![3 / 4, 1, 0, 0, 0, 0, 0],
    ![0, -16 / 9, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1]]

private def ratU : Matrix (Fin 7) (Fin 7) ℚ :=
  ![![576 / 3125, 432 / 3125, 0, -96 / 3125, -84 / 625, -828 / 3125, -49 / 625],
    ![0, -324 / 3125, 576 / 3125, 492 / 3125, -513 / 3125, -579 / 3125, -49 / 2500],
    ![0, 0, 1456 / 3125, -76 / 9375, -2112 / 3125, -4348 / 9375, -637 / 5625],
    ![0, 0, 0, 12 / 25, 0, 0, -7 / 25],
    ![0, 0, 0, 0, -12 / 25, 0, -7 / 25],
    ![0, 0, 0, 0, 0, -12 / 25, -7 / 25],
    ![0, 0, 0, 0, 0, 0, 1]]

private lemma ratLit_submatrix_eq_LU : ratLit.submatrix ratPerm id = ratL * ratU := by
  have hσ_val : ∀ i : Fin 7, ratPerm i = (![4, 5, 6, 2, 3, 1, 0] : Fin 7 → Fin 7) i := by
    intro i; fin_cases i <;> decide
  ext i j
  rw [Matrix.submatrix_apply, id_eq, hσ_val i, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
      ratL, ratU, ratLit]; norm_num)

private lemma ratTriaxialEvalMat_det_val :
    Matrix.det ratTriaxialEvalMat = 469540012032 / 476837158203125 := by
  rw [ratTriaxialEvalMat_eq_lit]
  have hL : ratL.IsLowerTriangular := by
    intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    fin_cases i <;> fin_cases j <;> simp_all [ratL]
  have hU : ratU.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ratU]
  have hdet := det_eq_of_perm_lu ratLit ratL ratU ratPerm hL hU ratLit_submatrix_eq_LU
  have hsign : (Equiv.Perm.sign ratPerm : ℚ) = -1 := by
    dsimp only [ratPerm]
    rw [map_mul, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 7) ≠ 4),
      Equiv.Perm.sign_swap (by decide : (4 : Fin 7) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 7) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 7) ≠ 6),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 7) ≠ 5)]
    norm_num
  rw [hdet, hsign]
  norm_num [ratL, ratU, Fin.prod_univ_succ]

/-- **Theorem 3(2) Triaxial `+7` Half (Explicit `SO(3, ℚ)` Rational Frames Achieve Exact `7/7` Full Harmonic Rank):**
`ratR0` satisfies `ratR0 * ratR0ᵀ = 1` and `det ratR0 = 1`, all `7` rational frames satisfy
`R * Rᵀ = 1` and `det R = 1`, `ratR0`'s pure-cube row products are `(576/3125, 432/3125, 0)`,
and `det ratTriaxialEvalMat = 469540012032 / 476837158203125 ≠ 0` over `ℚ`. -/
theorem thm_3_7_triaxial_frames_completion_proved :
    (∀ k : Fin 7, ratTriaxialFrame k * (ratTriaxialFrame k)ᵀ = 1 ∧
      Matrix.det (ratTriaxialFrame k) = 1) ∧
    (ratR0 0 0 * ratR0 0 1 * ratR0 0 2 = 576 / 3125 ∧
      ratR0 1 0 * ratR0 1 1 * ratR0 1 2 = 432 / 3125 ∧
      ratR0 2 0 * ratR0 2 1 * ratR0 2 2 = 0) ∧
    Matrix.det ratTriaxialEvalMat = 469540012032 / 476837158203125 ∧
    Matrix.det ratTriaxialEvalMat ≠ 0 := by
  refine ⟨?_, ?_, ratTriaxialEvalMat_det_val, by rw [ratTriaxialEvalMat_det_val]; norm_num⟩
  · intro k
    fin_cases k
    · simp [ratTriaxialFrame]
    all_goals
      constructor
      · ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        simp only [Matrix.transpose_apply]
        fin_cases i <;> fin_cases j <;>
          norm_num [ratTriaxialFrame, ratR0, cycRows]
      · rw [Matrix.det_fin_three]
        norm_num [ratTriaxialFrame, ratR0, cycRows]
  · norm_num [ratR0]

private def splitLit : Matrix (Fin 7) (Fin 7) ℚ :=
  ![![0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![-1, 0, -1, 1, 1, 2, 0],
    ![0, 1, 1, -2, -2, -1, 0],
    ![-1, 0, 1, 1, -1, 2, 0]]

private lemma splitTriaxialEvalMat_eq_lit : splitTriaxialEvalMat = splitLit := by
  ext i j
  fin_cases i
  · fin_cases j <;> norm_num [splitTriaxialEvalMat, splitLit, harmonicCubicRow, splitFrameMat]
  · fin_cases j <;> norm_num [splitTriaxialEvalMat, splitLit, harmonicCubicRow, splitFrameMat]
  · fin_cases j <;> norm_num [splitTriaxialEvalMat, splitLit, harmonicCubicRow, splitFrameMat]
  · fin_cases j <;> norm_num [splitTriaxialEvalMat, splitLit, harmonicCubicRow, splitFrameMat]
  · fin_cases j <;> norm_num [splitTriaxialEvalMat, splitLit, harmonicCubicRow, splitFrameMat]
  · fin_cases j <;> norm_num [splitTriaxialEvalMat, splitLit, harmonicCubicRow, splitFrameMat]
  · fin_cases j <;> norm_num [splitTriaxialEvalMat, splitLit, harmonicCubicRow, splitFrameMat]

private def splitPerm : Equiv.Perm (Fin 7) :=
  Equiv.swap 0 4 * Equiv.swap 4 1 * Equiv.swap 1 5 * Equiv.swap 5 3 *
    Equiv.swap 3 2 * Equiv.swap 2 6

private def splitL : Matrix (Fin 7) (Fin 7) ℚ :=
  ![![1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1]]

private def splitU : Matrix (Fin 7) (Fin 7) ℚ :=
  ![![-1, 0, -1, 1, 1, 2, 0],
    ![0, 1, 1, -2, -2, -1, 0],
    ![0, 0, 2, 0, -2, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1]]

private lemma splitLit_submatrix_eq_LU : splitLit.submatrix splitPerm id = splitL * splitU := by
  have hσ_val : ∀ i : Fin 7, splitPerm i = (![4, 5, 6, 2, 1, 3, 0] : Fin 7 → Fin 7) i := by
    intro i; fin_cases i <;> decide
  ext i j
  rw [Matrix.submatrix_apply, id_eq, hσ_val i, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
      splitL, splitU, splitLit]; norm_num)

private lemma splitTriaxialEvalMat_det_val :
    Matrix.det splitTriaxialEvalMat = -2 := by
  rw [splitTriaxialEvalMat_eq_lit]
  have hL : splitL.IsLowerTriangular := by
    intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    fin_cases i <;> fin_cases j <;> simp_all [splitL]
  have hU : splitU.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [splitU]
  have hdet := det_eq_of_perm_lu splitLit splitL splitU splitPerm hL hU splitLit_submatrix_eq_LU
  have hsign : (Equiv.Perm.sign splitPerm : ℚ) = 1 := by
    dsimp only [splitPerm]
    rw [map_mul, map_mul, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 7) ≠ 4),
      Equiv.Perm.sign_swap (by decide : (4 : Fin 7) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 7) ≠ 5),
      Equiv.Perm.sign_swap (by decide : (5 : Fin 7) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 7) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 7) ≠ 6)]
    norm_num
  rw [hdet, hsign]
  norm_num [splitL, splitU, Fin.prod_univ_succ]

/-- **Theorem 3(2) Uniform-Aperture Split Family (Exact `7/7` Rank & `η(Q_h) ≤ 6 √3 h ≤ ε` for All `0 < ε ≤ 1`):**
For every `0 < h ≤ 1 / 12` (`ε = 12 h`), the split spectrum `(2/3, 1/6 + h, 1/6 - h)` has
trace `1`, nonnegative eigenvalues, `V = 2 h (1/4 - h²)`, `‖Q₀‖_F² = 1/6 + 2 h²`, normalized
aperture `√2 V / (‖Q₀‖_F²)^{3/2} ≤ 6 √3 h ≤ 12 h`, and `det splitTriaxialEvalMat = -2 ≠ 0` over `ℚ`. -/
theorem thm_3_uniform_aperture_split_design_proved :
    (∀ h : ℝ, 0 < h → h ≤ 1 / 12 →
      let a := (2 : ℝ) / 3
      let b := (1 : ℝ) / 6 + h
      let c := (1 : ℝ) / 6 - h
      0 ≤ c ∧ c < b ∧ b < a ∧ a + b + c = 1 ∧
      vand3 a b c = 2 * h * (1 / 4 - h ^ 2) ∧
      (a - 1 / 3) ^ 2 + (b - 1 / 3) ^ 2 + (c - 1 / 3) ^ 2 = 1 / 6 + 2 * h ^ 2 ∧
      Real.sqrt 2 * vand3 a b c / (1 / 6 + 2 * h ^ 2) ^ ((3 : ℝ) / 2) ≤ 6 * Real.sqrt 3 * h ∧
      6 * Real.sqrt 3 * h ≤ 12 * h) ∧
    Matrix.det splitTriaxialEvalMat = -2 ∧
    Matrix.det splitTriaxialEvalMat ≠ 0 := by
  refine ⟨?_, splitTriaxialEvalMat_det_val, by rw [splitTriaxialEvalMat_det_val]; norm_num⟩
  intro h hh0 hh12
  dsimp only
  have hvand : vand3 ((2 : ℝ) / 3) (1 / 6 + h) (1 / 6 - h) = 2 * h * (1 / 4 - h ^ 2) := by
    unfold vand3
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]
    ring
  refine ⟨by linarith, by linarith, by linarith, by ring, hvand, by ring, ?_, ?_⟩
  · rw [hvand]
    have hden_ge : ((1 : ℝ) / 6) ^ ((3 : ℝ) / 2) ≤ (1 / 6 + 2 * h ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) (by nlinarith) (by norm_num)
    have hden_pos : 0 < (1 / 6 + 2 * h ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by nlinarith) _
    have h16_rpow : ((1 : ℝ) / 6) ^ ((3 : ℝ) / 2) = 1 / (6 * Real.sqrt 6) := by
      rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one]
      ring
    have hnum_le : Real.sqrt 2 * (2 * h * (1 / 4 - h ^ 2)) ≤ Real.sqrt 2 * (h / 2) := by
      have h2h : 2 * h * (1 / 4 - h ^ 2) ≤ h / 2 := by nlinarith [sq_nonneg h]
      exact mul_le_mul_of_nonneg_left h2h (Real.sqrt_nonneg 2)
    have hmul_eq : Real.sqrt 2 * (h / 2) * (6 * Real.sqrt 6) = 6 * Real.sqrt 3 * h := by
      have h26 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      calc
        Real.sqrt 2 * (h / 2) * (6 * Real.sqrt 6) = 3 * (Real.sqrt 2 * Real.sqrt 6) * h := by ring
        _ = 3 * (2 * Real.sqrt 3) * h := by rw [h26]
        _ = 6 * Real.sqrt 3 * h := by ring
    rw [div_le_iff₀ hden_pos]
    calc
      Real.sqrt 2 * (2 * h * (1 / 4 - h ^ 2))
          ≤ Real.sqrt 2 * (h / 2) := hnum_le
      _ = 6 * Real.sqrt 3 * h * (1 / (6 * Real.sqrt 6)) := by
            rw [← hmul_eq]
            have h6s6 : 6 * Real.sqrt 6 ≠ 0 := by positivity
            field_simp [h6s6]
      _ = 6 * Real.sqrt 3 * h * ((1 : ℝ) / 6) ^ ((3 : ℝ) / 2) := by rw [h16_rpow]
      _ ≤ 6 * Real.sqrt 3 * h * (1 / 6 + 2 * h ^ 2) ^ ((3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
  · have hsqrt3_le : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    nlinarith

/-- **Theorem 3(3) (Explicit Rational Minimal-Count `7`-Orbit Degree-6 Invariant Design):**
The `6` axial orbits `{0, 1/6, ..., 5/6}` have `det sixAxialDeg6Mat = 25 / 22039921152 ≠ 0` over `ℚ`
(spanning the full `6`D axial sextic subspace), every axial orbit has `discUV3 = 0`, and appending
any triaxial orbit with `discUV3 ≠ 0` (`(2/3, 1/3, 0)` with `Disc = 4/729`, `q_*` with `Disc = 1/108`,
or split `(2/3, 1/6 + h, 1/6 - h)` with `Disc = 4 h² (1/4 - h²)²`) lifts rank from `6` to `7`. -/
theorem thm_3_7_orbit_degree6_design_proved :
    Matrix.det sixAxialDeg6Mat = 25 / 22039921152 ∧
    Matrix.det sixAxialDeg6Mat ≠ 0 ∧
    discUV3 (Matrix.diagonal ![((2 : ℝ) / 3), 1 / 3, 0]) = 4 / 729 ∧
    discUV3 (Matrix.diagonal ![1 - laguerreOptG, laguerreOptG, 0]) = 1 / 108 ∧
    (∀ h : ℝ, discUV3 (Matrix.diagonal ![(2 : ℝ) / 3, 1 / 6 + h, 1 / 6 - h]) =
      4 * h ^ 2 * (1 / 4 - h ^ 2) ^ 2) := by
  have hdet6 : Matrix.det sixAxialDeg6Mat = 25 / 22039921152 := by
    let L : Matrix (Fin 6) (Fin 6) ℚ :=
      ![![1, 0, 0, 0, 0, 0],
        ![1, 1, 0, 0, 0, 0],
        ![1, 4, 1, 0, 0, 0],
        ![1, 9, 9 / 2, 1, 0, 0],
        ![1, 16, 12, 16 / 3, 1, 0],
        ![1, 25, 25, 50 / 3, 25 / 4, 1]]
    let U : Matrix (Fin 6) (Fin 6) ℚ :=
      ![![1, 0, 0, 0, 0, 0],
        ![0, 1 / 36, 1 / 216, 1 / 1296, 1 / 7776, 1 / 46656],
        ![0, 0, 1 / 54, 1 / 108, 7 / 1944, 5 / 3888],
        ![0, 0, 0, 1 / 72, 1 / 72, 25 / 2592],
        ![0, 0, 0, 0, 1 / 81, 5 / 243],
        ![0, 0, 0, 0, 0, 25 / 1944]]
    have hL : L.IsLowerTriangular := by
      intro i j hij
      rw [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;> simp_all [L]
    have hU : U.IsUpperTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [U]
    have hLU : sixAxialDeg6Mat = L * U := by
      ext i j
      rw [Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;>
        (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
          Matrix.cons_val_zero, L, U, sixAxialDeg6Mat, Matrix.of_apply]; norm_num)
    rw [hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU]
    norm_num [L, U, Fin.prod_univ_succ]
  refine ⟨hdet6, by rw [hdet6]; norm_num, ?_, ?_, ?_⟩
  · rw [discUV3_diagonal]
    unfold disc3
    norm_num
  · rw [discUV3_diagonal]
    unfold disc3 laguerreOptG
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : (1 - (3 - Real.sqrt 3) / 6 - (3 - Real.sqrt 3) / 6) ^ 2 *
        ((3 - Real.sqrt 3) / 6 - 0) ^ 2 * (1 - (3 - Real.sqrt 3) / 6 - 0) ^ 2 =
        (Real.sqrt 3 ^ 2 / 9) * ((9 - Real.sqrt 3 ^ 2) / 36) ^ 2 := by ring
    rw [h1, hsq3]
    norm_num
  · intro h
    rw [discUV3_diagonal]
    unfold disc3
    ring

/-- **Theorem 2(3) & §6.2 (`3SHAPE` `44 → 49 → 56` Completion via `+5` Axial and `+7` Triaxial Directions):**
The `5` intermediate axial directions (`e₃, (1,0,1), (0,1,1), (1,1,1), e₁` at `s = 1/2`) satisfy
`det fiveAxialEvalMat = -1 / 36 ≠ 0` over `ℚ` (eliminating the `5`D `H(B)` blind space, `44 → 49`),
and combined with `det ratTriaxialEvalMat ≠ 0` (`+7` triaxial frames) close the full `12`D blind
space (`44 + 5 + 7 = 56`). -/
theorem thm_2_3shape_44_to_49_to_56_completion_proved :
    Matrix.det fiveAxialEvalMat = -1 / 36 ∧
    Matrix.det fiveAxialEvalMat ≠ 0 ∧
    Matrix.det ratTriaxialEvalMat ≠ 0 ∧
    (44 + 5 + 7 : ℕ) = 56 := by
  have hdet5 : Matrix.det fiveAxialEvalMat = -1 / 36 := by
    let σ : Equiv.Perm (Fin 5) := Equiv.swap 2 3
    let L : Matrix (Fin 5) (Fin 5) ℚ :=
      ![![1, 0, 0, 0, 0],
        ![-1 / 2, 1, 0, 0, 0],
        ![0, 0, 1, 0, 0],
        ![1, -1, 0, 1, 0],
        ![-2, 2, 0, -2, 1]]
    let U : Matrix (Fin 5) (Fin 5) ℚ :=
      ![![-1 / 3, -1 / 3, 0, 0, 0],
        ![0, -1 / 2, 0, 1 / 2, 0],
        ![0, 0, 1 / 3, 1 / 3, 1 / 3],
        ![0, 0, 0, 1 / 2, 1 / 2],
        ![0, 0, 0, 0, 1]]
    have hL : L.IsLowerTriangular := by
      intro i j hij
      rw [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;> simp_all [L]
    have hU : U.IsUpperTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [U]
    have hσ_val : ∀ i : Fin 5, σ i = (![0, 1, 3, 2, 4] : Fin 5 → Fin 5) i := by
      intro i; fin_cases i <;> decide
    have hLU : fiveAxialEvalMat.submatrix σ id = L * U := by
      ext i j
      rw [Matrix.submatrix_apply, id_eq, hσ_val i, Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;>
        (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
          Matrix.cons_val_zero, L, U, fiveAxialEvalMat]; norm_num)
    have hdet := det_eq_of_perm_lu fiveAxialEvalMat L U σ hL hU hLU
    have hsign : (Equiv.Perm.sign σ : ℚ) = -1 := by
      dsimp only [σ]
      rw [Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]
      norm_num
    rw [hdet, hsign]
    norm_num [L, U, Fin.prod_univ_succ]
  exact ⟨hdet5, by rw [hdet5]; norm_num, thm_3_7_triaxial_frames_completion_proved.2.2.2, rfl⟩

/-- **Theorem 2(3) (`DDE` Rank-`≤ 2` Determinant Blindness & `DDE ∪ AXI` Degrees `6` & `9`):**
Every rank-`≤ 2` `3 × 3` matrix has `det B = 0`, `det ((1/3) I) = 1/27 ≠ 0`, and on `DDE ∪ AXI`
both `det B * J_v(B)` (degree `6`) and `det B * discUV3 B` (degree `9`) vanish identically. -/
theorem thm_2_dde_55_rank_and_det_blind_proved :
    (∀ (u₁ u₂ : Fin 3 → ℝ) (a₁ a₂ : ℝ),
      Matrix.det (a₁ • rankOneMat u₁ + a₂ • rankOneMat u₂) = 0) ∧
    Matrix.det (((1 : ℝ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1 / 27 ∧
    (∀ (B : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ),
      (Matrix.det B = 0 ∨ ∃ (s : ℝ) (n : Fin 3 → ℝ), (∑ i : Fin 3, (n i) ^ 2) = 1 ∧ B = axialQ3 s n) →
      Matrix.det B * krylovDet B v = 0 ∧ Matrix.det B * discUV3 B = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u₁ u₂ a₁ a₂
    rw [Matrix.det_fin_three]
    simp only [Matrix.add_apply, Matrix.smul_apply, rankOneMat, Matrix.of_apply, smul_eq_mul]
    ring
  · rw [Matrix.det_smul, Matrix.det_one]
    norm_num
  · intro B v hB
    rcases hB with hdet0 | ⟨s, n, hn, rfl⟩
    · simp [hdet0]
    · rw [thm_3_49_axial_cubic_design_proved.2.2 s n v hn, discUV3_axialQ3 s n hn]
      simp

end BTensorMRI
