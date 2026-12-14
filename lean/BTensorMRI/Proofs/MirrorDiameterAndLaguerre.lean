/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BTensorMRI.Defs.Core
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Mirror-Orbit Diameter, Householder Reflection Invariance, and Laguerre-Optimal Ratio

Complete unconditional pure-Mathlib proofs of Theorem 2(1) and Theorem 3(1) from
*Twelve Added Directions Close a 12-Dimensional Blind Spot in Three-Shape Brain Diffusion MRI*:
- Diagonal Krylov determinant factorization and sharp AM--GM bound `|J_v(D)| ≤ d^{-d/2} V(D)`
  attained at `v_l = d^{-1/2}`,
- All-`d` repeated-eigenvalue Householder reflection `M_w` fixing `v`, commuting with any
  repeated-eigenvalue symmetric `B`, preserving `⟨B, D⟩`, and negating `J_v(D)`,
- Unique 3D simplex Vandermonde maximizer `q_* = (1 - g_*, g_*, 0)` (`ratio (2 + √3) : 1 : 0`),
  exact diameter `τ³ / 27`, and exact superiority ratios `3 √3 / 4`, `27/16`, `108`,
- All-`d` Laguerre mirror-diameter evaluations (`d = 2..6`), strict boundary-zero reduction on the
  trace-1 simplex, and exact Lagrange multiplier sum `m_d`,
- Exact 3D Fourier--Bessel identity `J_{e₃}(X) = Im(h_X conj(w_X)²)`, `|J_{e₃}|`-attaining matrix
  `besselAttainMat`, and certified `b = 3` contrast lower bound `0.216 e^{-3} > 0.0107`.
-/

namespace BTensorMRI

open scoped BigOperators Matrix

/-- **Theorem 2(1) Part 1 (Krylov Determinant Factorization and Exact AM--GM Bound):**
For diagonal `D = diag(λ)` and unit vector `v`, `|J_v(D)| = V(λ) * ∏ |v_l| ≤ d^{-d/2} V(λ)`,
attained when `v_l = d^{-1/2}`. -/
theorem lem_2_1_krylov_det_and_amgm_bound_proved :
    (∀ {d : ℕ} (lam v : Fin d → ℝ),
      |krylovDet (Matrix.diagonal lam) v| = specVandermonde lam * ∏ l : Fin d, |v l|) ∧
    (∀ {d : ℕ} (lam v : Fin d → ℝ), 0 < d → (∑ l : Fin d, (v l) ^ 2) = 1 →
      |krylovDet (Matrix.diagonal lam) v| ≤
        ((d : ℝ) ^ (-(d : ℝ) / 2)) * specVandermonde lam) ∧
    (∀ {d : ℕ} (lam : Fin d → ℝ), 0 < d →
      let v0 : Fin d → ℝ := fun _ => 1 / Real.sqrt (d : ℝ)
      (∑ l : Fin d, (v0 l) ^ 2) = 1 ∧
      |krylovDet (Matrix.diagonal lam) v0| =
        ((d : ℝ) ^ (-(d : ℝ) / 2)) * specVandermonde lam) := by
  have hfact : ∀ {d : ℕ} (lam v : Fin d → ℝ),
      |krylovDet (Matrix.diagonal lam) v| = specVandermonde lam * ∏ l : Fin d, |v l| := by
    intro d lam v
    have hK : krylovMat (Matrix.diagonal lam) v =
        Matrix.diagonal v * Matrix.vandermonde lam := by
      ext i j
      simp only [krylovMat, Matrix.of_apply, Matrix.diagonal_pow, Matrix.mulVec_diagonal,
        Matrix.diagonal_mul, Matrix.vandermonde_apply, Pi.pow_apply]
      ring
    unfold krylovDet
    rw [hK, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde, abs_mul,
      Finset.abs_prod, Finset.abs_prod]
    rw [mul_comm]
    congr 1
    unfold specVandermonde
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.abs_prod]
    have hfilt : (∏ j : Fin d, if i < j then |lam i - lam j| else 1) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j), |lam i - lam j| := by
      rw [Finset.prod_filter]
    rw [hfilt]
    have hIoi : Finset.Ioi i = Finset.univ.filter (fun j : Fin d => i < j) := by
      ext j; simp
    rw [hIoi]
    refine Finset.prod_congr rfl fun j _ => abs_sub_comm _ _
  have hspec_nonneg : ∀ {d : ℕ} (lam : Fin d → ℝ), 0 ≤ specVandermonde lam := by
    intro d lam
    unfold specVandermonde
    refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
    split_ifs <;> positivity
  have hrpow_sq : ∀ {d : ℕ}, 0 < d →
      (((d : ℝ) ^ (-(d : ℝ) / 2)) ^ 2) = (1 / (d : ℝ)) ^ d := by
    intro d hd
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [← Real.rpow_natCast ((d : ℝ) ^ (-(d : ℝ) / 2)) 2,
      ← Real.rpow_mul hdpos.le,
      show (-(d : ℝ) / 2) * (2 : ℕ) = -(d : ℝ) by push_cast; ring,
      Real.rpow_neg hdpos.le, Real.rpow_natCast, one_div, inv_pow]
  refine ⟨hfact, ?_, ?_⟩
  · intro d lam v hd hunit
    rw [hfact, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hspec_nonneg lam)
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hw_nn : ∀ l ∈ (Finset.univ : Finset (Fin d)), (0 : ℝ) ≤ 1 / (d : ℝ) := fun _ _ => by
      positivity
    have hw_sum : ∑ _l ∈ (Finset.univ : Finset (Fin d)), (1 : ℝ) / (d : ℝ) = 1 := by
      simp [Finset.sum_const, hdpos.ne']
    have hp_nn : ∀ l ∈ (Finset.univ : Finset (Fin d)), (0 : ℝ) ≤ (v l) ^ 2 := fun _ _ =>
      sq_nonneg _
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ => (1 : ℝ) / (d : ℝ)) (fun l => (v l) ^ 2) hw_nn hw_sum hp_nn
    have hrhs : ∑ l : Fin d, (1 / (d : ℝ)) * (v l) ^ 2 = 1 / (d : ℝ) := by
      rw [← Finset.mul_sum, hunit, mul_one]
    rw [hrhs] at hamgm
    have hpow := pow_le_pow_left₀
      (Finset.prod_nonneg fun l _ => Real.rpow_nonneg (sq_nonneg _) _) hamgm d
    have hlhs : (∏ l : Fin d, ((v l) ^ 2) ^ ((1 : ℝ) / (d : ℝ))) ^ d =
        (∏ l : Fin d, |v l|) ^ 2 := by
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← Real.rpow_natCast (((v l) ^ 2) ^ ((1 : ℝ) / (d : ℝ))) d,
        ← Real.rpow_mul (sq_nonneg _),
        show ((1 : ℝ) / (d : ℝ)) * (d : ℝ) = 1 by field_simp [hdpos.ne'],
        Real.rpow_one, sq_abs]
    rw [hlhs, ← hrpow_sq hd] at hpow
    have hnn1 : 0 ≤ ∏ l : Fin d, |v l| := Finset.prod_nonneg fun _ _ => abs_nonneg _
    have hnn2 : 0 ≤ (d : ℝ) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hdpos.le _
    nlinarith
  · intro d lam hd
    dsimp only
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hsq_sum : (∑ _l : Fin d, (1 / Real.sqrt (d : ℝ)) ^ 2) = 1 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div, inv_pow,
        Real.sq_sqrt hdpos.le]
      field_simp [hdpos.ne']
    refine ⟨hsq_sum, ?_⟩
    rw [hfact, mul_comm]
    congr 1
    have hprod : (∏ _l : Fin d, |1 / Real.sqrt (d : ℝ)|) = (1 / Real.sqrt (d : ℝ)) ^ d := by
      simp only [Finset.prod_const, Finset.card_fin]
      rw [abs_of_pos (by positivity)]
    rw [hprod]
    have hsq : ((1 / Real.sqrt (d : ℝ)) ^ d) ^ 2 = ((d : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 := by
      rw [hrpow_sq hd, ← pow_mul, mul_comm d 2, pow_mul, one_div, inv_pow,
        Real.sq_sqrt hdpos.le, one_div, inv_pow]
    have hnn1 : 0 ≤ (1 / Real.sqrt (d : ℝ)) ^ d := by positivity
    have hnn2 : 0 ≤ (d : ℝ) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hdpos.le _
    exact (sq_eq_sq₀ hnn1 hnn2).mp hsq

/-- **Theorem 2(1) Part 2 (Exact Repeated-Eigenvalue Reflection Indistinguishability):**
For every `d ≥ 2`, unit vector `v`, and symmetric matrix `B` with a repeated eigenvalue
(witnessed by orthonormal eigenvectors `u₁, u₂` with the same eigenvalue `μ`), there exists a
unit vector `w ⊥ v` whose Householder reflection `M_w = I - 2 w wᵀ` satisfies `M_w² = I`,
`M_wᵀ = M_w`, `det M_w = -1`, `M_w v = v`, `M_w B M_w = B`, `⟨B, M_w D M_w⟩ = ⟨B, D⟩`, and
`J_v(M_w D M_w) = -J_v(D)` for EVERY `D`. -/
theorem lem_2_2_repeated_eig_reflection_invariance_proved :
    ∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (v u₁ u₂ : Fin d → ℝ) (μ : ℝ),
      2 ≤ d → B.IsSymm →
      dotProduct u₁ u₁ = 1 → dotProduct u₂ u₂ = 1 → dotProduct u₁ u₂ = 0 →
      B.mulVec u₁ = μ • u₁ → B.mulVec u₂ = μ • u₂ →
      ∃ w : Fin d → ℝ,
        dotProduct w w = 1 ∧ dotProduct w v = 0 ∧
        let Mw := householderRefl w
        Mw * Mw = 1 ∧ Mwᵀ = Mw ∧ Matrix.det Mw = -1 ∧
        Mw.mulVec v = v ∧ Mw * B * Mw = B ∧
        ∀ D : Matrix (Fin d) (Fin d) ℝ,
          frobInner B (Mw * D * Mw) = frobInner B D ∧
          krylovDet (Mw * D * Mw) v = -krylovDet D v := by
  intro d B v u₁ u₂ μ _ hBsymm hu1 hu2 hu12 hBu1 hBu2
  have hu21 : dotProduct u₂ u₁ = 0 := by rw [dotProduct_comm]; exact hu12
  have hexw : ∃ w : Fin d → ℝ,
      dotProduct w w = 1 ∧ dotProduct w v = 0 ∧ B.mulVec w = μ • w := by
    set c₁ := dotProduct u₁ v
    set c₂ := dotProduct u₂ v
    by_cases hc : c₁ = 0 ∧ c₂ = 0
    · exact ⟨u₁, hu1, hc.1, hBu1⟩
    · have hr2pos : 0 < c₁ ^ 2 + c₂ ^ 2 := by
        rcases not_and_or.mp hc with h1 | h2
        · have : 0 < c₁ ^ 2 := sq_pos_of_ne_zero h1; linarith [sq_nonneg c₂]
        · have : 0 < c₂ ^ 2 := sq_pos_of_ne_zero h2; linarith [sq_nonneg c₁]
      set r := Real.sqrt (c₁ ^ 2 + c₂ ^ 2)
      have hrpos : 0 < r := Real.sqrt_pos.mpr hr2pos
      have hrsq : r ^ 2 = c₁ ^ 2 + c₂ ^ 2 := Real.sq_sqrt hr2pos.le
      refine ⟨(c₂ / r) • u₁ - (c₁ / r) • u₂, ?_, ?_, ?_⟩
      · simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hu1, hu2, hu12, hu21]
        have : (c₂ / r) * (c₂ / r * 1 - c₁ / r * 0) - (c₁ / r) * (c₂ / r * 0 - c₁ / r * 1) =
            (c₁ ^ 2 + c₂ ^ 2) / r ^ 2 := by ring
        rw [this, hrsq, div_self hr2pos.ne']
      · simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, c₁, c₂]
        ring
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hBu1, hBu2]
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
  obtain ⟨w, hww, hwv, hBw⟩ := hexw
  refine ⟨w, hww, hwv, ?_⟩
  dsimp only
  set Mw := householderRefl w
  have hP2 : rankOneMat w * rankOneMat w = rankOneMat w := by
    ext i j
    simp only [Matrix.mul_apply, rankOneMat, Matrix.of_apply]
    calc
      ∑ k : Fin d, w i * w k * (w k * w j)
          = (w i * w j) * dotProduct w w := by
            unfold dotProduct
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = w i * w j := by rw [hww, mul_one]
  have hMw2 : Mw * Mw = 1 := by
    dsimp only [Mw, householderRefl]
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      hP2, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hMwT : Mwᵀ = Mw := by
    ext i j
    simp only [Mw, householderRefl, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, rankOneMat, Matrix.of_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, mul_comm]
  have hMwDet : Matrix.det Mw = -1 := by
    let A : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ => -2 * w i
    let C : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j => w j
    have hAC : Mw = 1 + A * C := by
      ext i j
      simp only [Mw, householderRefl, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply, rankOneMat, A, C, Matrix.of_apply, Fin.sum_univ_one, smul_eq_mul]
      ring
    rw [hAC, Matrix.det_one_add_mul_comm A C, Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, A, C, Matrix.of_apply]
    have hsum : ∑ k : Fin d, w k * (-2 * w k) = -2 * dotProduct w w := by
      unfold dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, hww]
    ring
  have hMwv : Mw.mulVec v = v := by
    dsimp only [Mw, householderRefl]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, rankOneMat,
      Matrix.of_apply]
    have hsum : ∑ j : Fin d, w i * w j * v j = w i * dotProduct w v := by
      unfold dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, hwv]
    ring
  have hBP : B * rankOneMat w = μ • rankOneMat w := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, rankOneMat, Matrix.of_apply, smul_eq_mul]
    have hBi : (B.mulVec w) i = μ * w i := by
      have := congrFun hBw i
      simpa [Pi.smul_apply, smul_eq_mul] using this
    calc
      ∑ k : Fin d, B i k * (w k * w j) = (B.mulVec w i) * w j := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      _ = μ * (w i * w j) := by rw [hBi]; ring
  have hPB : rankOneMat w * B = μ • rankOneMat w := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, rankOneMat, Matrix.of_apply, smul_eq_mul]
    have hBj : (B.mulVec w) j = μ * w j := by
      have := congrFun hBw j
      simpa [Pi.smul_apply, smul_eq_mul] using this
    calc
      ∑ k : Fin d, w i * w k * B k j
          = w i * ∑ k : Fin d, B j k * w k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by
              have hsym : B k j = B j k := by
                have := congrFun (congrFun hBsymm.eq j) k
                simpa [Matrix.transpose_apply] using this
              rw [hsym]; ring
      _ = w i * (B.mulVec w j) := rfl
      _ = μ * (w i * w j) := by rw [hBj]; ring
  have hMwBMw : Mw * B * Mw = B := by
    have hcomm : Mw * B = B * Mw := by
      dsimp only [Mw, householderRefl]
      rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        hPB, hBP]
    rw [hcomm, Matrix.mul_assoc, hMw2, Matrix.mul_one]
  refine ⟨hMw2, hMwT, hMwDet, hMwv, hMwBMw, ?_⟩
  intro D
  constructor
  · unfold frobInner
    calc
      Matrix.trace (B * (Mw * D * Mw))
          = Matrix.trace ((B * Mw * D) * Mw) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Mw * (B * Mw * D)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Mw * B * Mw) * D) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (B * D) := by rw [hMwBMw]
  · have hpow : ∀ k : ℕ, (Mw * D * Mw) ^ k = Mw * D ^ k * Mw := by
      intro k
      induction k with
      | zero => simp [hMw2]
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        calc
          Mw * D ^ n * Mw * (Mw * D * Mw)
              = Mw * D ^ n * (Mw * Mw) * D * Mw := by simp only [Matrix.mul_assoc]
          _ = Mw * (D ^ n * D) * Mw := by rw [hMw2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hK : krylovMat (Mw * D * Mw) v = Mw * krylovMat D v := by
      ext i j
      simp only [krylovMat, Matrix.of_apply, hpow, Matrix.mul_apply]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMwv]
      rfl
    unfold krylovDet
    rw [hK, Matrix.det_mul, hMwDet]
    ring

/-- **Theorem 2(1) at `d = 3` (Exact 3D Laguerre-Optimal Ratio `(2 + √3) : 1 : 0` — Standalone Headline, eq. 7):**
On the trace-1 simplex `λ₁ ≥ λ₂ ≥ λ₃ ≥ 0, λ₁ + λ₂ + λ₃ = 1`, `V(λ₁, λ₂, λ₃) ≤ 1 / (6 √3)`
(`Disc ≤ 1/108`) with equality AT AND ONLY AT `q_* = (1 - g_*, g_*, 0)` (`g_* = (3 - √3)/6`,
ratio `(2 + √3) : 1 : 0`), yielding exact 3D mirror-orbit diameter `τ³ / 27` (minimax error
`τ³ / 54`) and exact superiority factors `3 √3 / 4` (in `V`) and `27/16` (in `Disc`) over
`(2/3, 1/3, 0)` and `108×` over `(3/6, 2/6, 1/6)`. -/
theorem thm_2_3d_laguerre_optimal_ratio_proved :
    (∀ (lam1 lam2 lam3 : ℝ),
      0 ≤ lam3 → lam3 ≤ lam2 → lam2 ≤ lam1 → lam1 + lam2 + lam3 = 1 →
      disc3 lam1 lam2 lam3 ≤ 1 / 108 ∧
      (disc3 lam1 lam2 lam3 = 1 / 108 ↔
        lam1 = 1 - laguerreOptG ∧ lam2 = laguerreOptG ∧ lam3 = 0)) ∧
    ((1 - laguerreOptG) / laguerreOptG = 2 + Real.sqrt 3 ∧
      vand3 (1 - laguerreOptG) laguerreOptG 0 = 1 / (6 * Real.sqrt 3) ∧
      disc3 (1 - laguerreOptG) laguerreOptG 0 = 1 / 108 ∧
      (∀ τ : ℝ, 2 * τ ^ 3 * ((3 : ℝ) ^ (-(3 : ℝ) / 2)) * (1 / (6 * Real.sqrt 3)) = τ ^ 3 / 27) ∧
      vand3 (1 - laguerreOptG) laguerreOptG 0 / vand3 (2 / 3) (1 / 3) 0 = 3 * Real.sqrt 3 / 4 ∧
      disc3 (1 - laguerreOptG) laguerreOptG 0 / disc3 (2 / 3) (1 / 3) 0 = 27 / 16 ∧
      disc3 (1 - laguerreOptG) laguerreOptG 0 / disc3 (3 / 6) (2 / 6) (1 / 6) = 108) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hg_pos : 0 < laguerreOptG := by
    unfold laguerreOptG; linarith
  have hg_lt_half : laguerreOptG < 1 / 2 := by
    unfold laguerreOptG; linarith
  have hdisc_opt : disc3 (1 - laguerreOptG) laguerreOptG 0 = 1 / 108 := by
    unfold disc3 laguerreOptG
    have h1 : (1 - (3 - Real.sqrt 3) / 6 - (3 - Real.sqrt 3) / 6) ^ 2 *
        ((3 - Real.sqrt 3) / 6 - 0) ^ 2 * (1 - (3 - Real.sqrt 3) / 6 - 0) ^ 2 =
        (Real.sqrt 3 ^ 2 / 9) * ((9 - Real.sqrt 3 ^ 2) / 36) ^ 2 := by ring
    rw [h1, hsq3]; norm_num
  have hvand_opt : vand3 (1 - laguerreOptG) laguerreOptG 0 = 1 / (6 * Real.sqrt 3) := by
    unfold vand3
    rw [sub_zero, sub_zero, abs_of_pos (by linarith), abs_of_pos hg_pos, abs_of_pos (by linarith)]
    unfold laguerreOptG
    have hne : 6 * Real.sqrt 3 ≠ 0 := by positivity
    rw [eq_div_iff hne]
    have h1 : (1 - (3 - Real.sqrt 3) / 6 - (3 - Real.sqrt 3) / 6) *
        ((3 - Real.sqrt 3) / 6) * (1 - (3 - Real.sqrt 3) / 6) * (6 * Real.sqrt 3) =
        Real.sqrt 3 ^ 2 * (9 - Real.sqrt 3 ^ 2) / 18 := by ring
    rw [h1, hsq3]; norm_num
  have hbase_le : ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 2 →
      disc3 (1 - g) g 0 ≤ 1 / 108 ∧ (disc3 (1 - g) g 0 = 1 / 108 ↔ g = laguerreOptG) := by
    intro g hg0 hg12
    set u := g * (1 - g)
    have hu0 : 0 ≤ u := mul_nonneg hg0 (by linarith)
    have hid : 1 / 108 - disc3 (1 - g) g 0 = (1 / 108) * (6 * u - 1) ^ 2 * (12 * u + 1) := by
      unfold disc3
      dsimp only [u]
      ring
    have hle : disc3 (1 - g) g 0 ≤ 1 / 108 := by
      have hnonneg : 0 ≤ (1 / 108 : ℝ) * (6 * u - 1) ^ 2 * (12 * u + 1) := by positivity
      linarith
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      have hzero : (1 / 108 : ℝ) * (6 * u - 1) ^ 2 * (12 * u + 1) = 0 := by linarith
      have h12 : (12 * u + 1 : ℝ) ≠ 0 := by linarith
      have h6u : 6 * u - 1 = 0 := by
        have hsq0 : (6 * u - 1) ^ 2 = 0 := by nlinarith
        exact sq_eq_zero_iff.mp hsq0
      have hquad : (3 - 6 * g) ^ 2 = Real.sqrt 3 ^ 2 := by
        rw [hsq3]
        dsimp only [u] at h6u
        nlinarith
      have h3m6 : 0 ≤ 3 - 6 * g := by linarith
      have hlin : 3 - 6 * g = Real.sqrt 3 := (sq_eq_sq₀ h3m6 hsqrt3_pos.le).mp hquad
      unfold laguerreOptG
      linarith
    · rintro rfl
      exact hdisc_opt
  constructor
  · intro lam1 lam2 lam3 h30 h32 h21 hsum
    by_cases h3eq : 1 - 3 * lam3 = 0
    · have hlam3 : lam3 = 1 / 3 := by linarith
      have hlam2 : lam2 = 1 / 3 := by linarith
      have hlam1 : lam1 = 1 / 3 := by linarith
      have hd0 : disc3 lam1 lam2 lam3 = 0 := by
        rw [hlam1, hlam2, hlam3]; unfold disc3; ring
      rw [hd0]
      refine ⟨by norm_num, ?_⟩
      constructor
      · intro h; norm_num at h
      · rintro ⟨_, _, h0⟩; linarith
    · have hs_pos : 0 < 1 - 3 * lam3 := by
        have : 3 * lam3 ≤ 1 := by linarith
        exact lt_of_le_of_ne (by linarith) (Ne.symm h3eq)
      have hs_le1 : 1 - 3 * lam3 ≤ 1 := by linarith
      set s := 1 - 3 * lam3
      set g := (lam2 - lam3) / s
      have hg0 : 0 ≤ g := div_nonneg (by linarith) hs_pos.le
      have hg12 : g ≤ 1 / 2 := by
        rw [div_le_iff₀ hs_pos]
        linarith
      have h1mg : 1 - g = (lam1 - lam3) / s := by
        dsimp only [g]
        field_simp [hs_pos.ne']
        linarith
      have hscale : disc3 lam1 lam2 lam3 = s ^ 6 * disc3 (1 - g) g 0 := by
        rw [h1mg]
        dsimp only [g]
        unfold disc3
        field_simp [hs_pos.ne']
        ring
      have hs6_le1 : s ^ 6 ≤ 1 := pow_le_one₀ hs_pos.le hs_le1
      have hdisc_nn : 0 ≤ disc3 (1 - g) g 0 := by unfold disc3; positivity
      obtain ⟨hgle, hgiff⟩ := hbase_le g hg0 hg12
      have hle : disc3 lam1 lam2 lam3 ≤ 1 / 108 := by
        rw [hscale]
        nlinarith
      refine ⟨hle, ?_⟩
      constructor
      · intro heq
        have hs6_eq1 : s ^ 6 = 1 := by
          by_contra hne
          have hs6_lt : s ^ 6 < 1 := lt_of_le_of_ne hs6_le1 hne
          have h1 : s ^ 6 * disc3 (1 - g) g 0 ≤ s ^ 6 * (1 / 108) :=
            mul_le_mul_of_nonneg_left hgle (by positivity)
          linarith
        have hs_eq1 : s = 1 := by
          by_contra hne
          have hs_lt : s < 1 := lt_of_le_of_ne hs_le1 hne
          have : s ^ 6 < 1 ^ 6 := pow_lt_pow_left₀ hs_lt hs_pos.le (by norm_num)
          norm_num at this
          linarith
        have hlam3 : lam3 = 0 := by dsimp only [s] at hs_eq1; linarith
        have hdisc_g : disc3 (1 - g) g 0 = 1 / 108 := by
          rw [hscale, hs6_eq1, one_mul] at heq; exact heq
        have hg_eq : g = laguerreOptG := hgiff.mp hdisc_g
        have hlam2 : lam2 = laguerreOptG := by
          dsimp only [g] at hg_eq
          rw [hlam3, hs_eq1, sub_zero, div_one] at hg_eq
          exact hg_eq
        have hlam1 : lam1 = 1 - laguerreOptG := by linarith
        exact ⟨hlam1, hlam2, hlam3⟩
      · rintro ⟨rfl, rfl, rfl⟩
        exact hdisc_opt
  · refine ⟨?_, hvand_opt, hdisc_opt, ?_, ?_, ?_, ?_⟩
    · rw [div_eq_iff hg_pos.ne']
      unfold laguerreOptG
      have h1 : (2 + Real.sqrt 3) * ((3 - Real.sqrt 3) / 6) =
          (6 + Real.sqrt 3 - Real.sqrt 3 ^ 2) / 6 := by ring
      rw [h1, hsq3]
      ring
    · intro τ
      have h3rpow : ((3 : ℝ) ^ (-(3 : ℝ) / 2)) = 1 / (3 * Real.sqrt 3) := by
        rw [show (-(3 : ℝ) / 2) = -(1 + (1 / 2 : ℝ)) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
      rw [h3rpow]
      have h3s3 : 3 * Real.sqrt 3 ≠ 0 := by positivity
      have h6s3 : 6 * Real.sqrt 3 ≠ 0 := by positivity
      field_simp [h3s3, h6s3]
      have hmul : (Real.sqrt 3 * (6 * Real.sqrt 3)) = 6 * Real.sqrt 3 ^ 2 := by ring
      have : τ ^ 3 * 27 * 2 = τ ^ 3 * (3 * Real.sqrt 3 * (6 * Real.sqrt 3)) := by
        have : 3 * Real.sqrt 3 * (6 * Real.sqrt 3) = 18 * Real.sqrt 3 ^ 2 := by ring
        rw [this, hsq3]; ring
      linarith
    · rw [hvand_opt]
      have hv210 : vand3 (2 / 3) (1 / 3) 0 = 2 / 27 := by
        unfold vand3; norm_num
      rw [hv210]
      have hne : Real.sqrt 3 ≠ 0 := hsqrt3_pos.ne'
      field_simp [hne]
      nlinarith [hsq3]
    · rw [hdisc_opt]
      have hd210 : disc3 (2 / 3) (1 / 3) 0 = 4 / 729 := by
        unfold disc3; norm_num
      rw [hd210]
      norm_num
    · rw [hdisc_opt]
      have hd321 : disc3 (3 / 6) (2 / 6) (1 / 6) = 1 / 11664 := by
        unfold disc3; norm_num
      rw [hd321]
      norm_num

/-- **Theorem 2(1) All-`d` Laguerre Mirror-Diameter Formula, Boundary-Zero Reduction, & Exact Values (`d = 2..6`):**
Exact values of `laguerreMirrorDiam d 1` for `d = 2, 3, 4, 5, 6` (`1`, `1/27`, `1/13824`,
`27/5000000000`, `1/83037656250000`), strict upward scaling of `V` when `λ_min > 0` is shifted
to `0` on the trace-1 simplex, and exact Lagrange multiplier sum `μ = m_d`. -/
theorem thm_2_all_d_laguerre_formula_values_proved :
    (laguerreMirrorDiam 2 1 = 1 ∧
      laguerreMirrorDiam 3 1 = 1 / 27 ∧
      laguerreMirrorDiam 4 1 = 1 / 13824 ∧
      laguerreMirrorDiam 5 1 = 27 / 5000000000 ∧
      laguerreMirrorDiam 6 1 = 1 / 83037656250000) ∧
    (∀ {d : ℕ} (lam : Fin d → ℝ) (m : ℝ),
      2 ≤ d → 0 < m → (∀ i, m ≤ lam i) → (∑ i : Fin d, lam i) = 1 →
      0 < specVandermonde lam →
      let lam' : Fin d → ℝ := fun i => (lam i - m) / (1 - (d : ℝ) * m)
      (∀ i, 0 ≤ lam' i) ∧ (∑ i : Fin d, lam' i) = 1 ∧
      specVandermonde lam < specVandermonde lam') ∧
    (∀ d : ℕ, 2 ≤ d → (d - 1) + Nat.choose (d - 1) 2 = pairCount d) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [laguerreMirrorDiam, pairCount, Finset.prod_range_succ]
  · intro d lam m hd hm hge hsum hVpos
    dsimp only
    set i0 : Fin d := ⟨0, by omega⟩
    set i1 : Fin d := ⟨1, by omega⟩
    have hi01 : i0 < i1 := by show (0 : ℕ) < 1; omega
    have hdiff_ne : ∀ i j : Fin d, i < j → lam i ≠ lam j := by
      intro i j hij heq
      have h0 : specVandermonde lam = 0 := by
        unfold specVandermonde
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [hij, heq]
      linarith
    have hne01 : lam i0 ≠ lam i1 := hdiff_ne i0 i1 hi01
    have hex_strict : ∃ i : Fin d, m < lam i := by
      by_contra hall
      push Not at hall
      have h0 : lam i0 = m := le_antisymm (hall i0) (hge i0)
      have h1 : lam i1 = m := le_antisymm (hall i1) (hge i1)
      exact hne01 (h0.trans h1.symm)
    have hdm_lt1 : (d : ℝ) * m < 1 := by
      obtain ⟨iStar, hiStar⟩ := hex_strict
      have hlt : ∑ _i : Fin d, m < ∑ i : Fin d, lam i :=
        Finset.sum_lt_sum (fun i _ => hge i) ⟨iStar, Finset.mem_univ iStar, hiStar⟩
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum] at hlt
      exact hlt
    have hs_pos : 0 < 1 - (d : ℝ) * m := by linarith
    have hs_lt1 : 1 - (d : ℝ) * m < 1 := by
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      nlinarith
    set s := 1 - (d : ℝ) * m
    have hnn : ∀ i : Fin d, 0 ≤ (lam i - m) / s := fun i =>
      div_nonneg (by linarith [hge i]) hs_pos.le
    have hsum' : ∑ i : Fin d, (lam i - m) / s = 1 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      exact div_self hs_pos.ne'
    refine ⟨hnn, hsum', ?_⟩
    unfold specVandermonde
    have hfactor :
        (∏ i : Fin d, ∏ j : Fin d, if i < j then |(lam i - m) / s - (lam j - m) / s| else 1) =
        (∏ i : Fin d, ∏ j : Fin d, if i < j then s⁻¹ else 1) *
          (∏ i : Fin d, ∏ j : Fin d, if i < j then |lam i - lam j| else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs
      · have heq : (lam i - m) / s - (lam j - m) / s = (lam i - lam j) / s := by
          field_simp [hs_pos.ne']; ring
        rw [heq, abs_div, abs_of_pos hs_pos, div_eq_inv_mul]
      · ring
    have hinv_gt1 : 1 < s⁻¹ := (one_lt_inv₀ hs_pos).mpr hs_lt1
    have hge1_entry : ∀ i j : Fin d, (1 : ℝ) ≤ if i < j then s⁻¹ else 1 := by
      intro i j; split_ifs <;> linarith
    have hone_le_prod : ∀ {ι : Type} (S : Finset ι) (f : ι → ℝ),
        (∀ i ∈ S, 1 ≤ f i) → 1 ≤ ∏ i ∈ S, f i := by
      intro ι S f hf
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha]
        have h1 := hf a (Finset.mem_insert_self a S)
        have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        nlinarith
    have hge1_row : ∀ i : Fin d, (1 : ℝ) ≤ ∏ j : Fin d, if i < j then s⁻¹ else 1 := fun i =>
      hone_le_prod Finset.univ _ (fun j _ => hge1_entry i j)
    have hrow0_gt1 : (1 : ℝ) < ∏ j : Fin d, if i0 < j then s⁻¹ else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin d => if i0 < j then s⁻¹ else 1)
        (Finset.mem_univ i1)]
      simp only [hi01, ↓reduceIte]
      have hrest : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i1, if i0 < j then s⁻¹ else 1 :=
        hone_le_prod (Finset.univ.erase i1) _ (fun j _ => hge1_entry i0 j)
      nlinarith
    have hscale_gt1 : (1 : ℝ) < ∏ i : Fin d, ∏ j : Fin d, if i < j then s⁻¹ else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i : Fin d => ∏ j : Fin d, if i < j then s⁻¹ else 1) (Finset.mem_univ i0)]
      have hrest : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase i0,
          ∏ j : Fin d, if i < j then s⁻¹ else 1 :=
        hone_le_prod (Finset.univ.erase i0) _ (fun i _ => hge1_row i)
      nlinarith
    rw [hfactor]
    change specVandermonde lam <
      (∏ i : Fin d, ∏ j : Fin d, if i < j then s⁻¹ else 1) * specVandermonde lam
    nlinarith
  · intro d hd
    rw [Nat.choose_two_right, pairCount]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
    have h1 : k + 2 - 1 = k + 1 := by omega
    have h2 : k + 1 - 1 = k := by omega
    rw [h1, h2]
    have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2), add_comm]

/-- **Theorem 3(1) (3D Fourier--Bessel Invariant Identity, `|J_{e₃}|`-Attaining Matrix, & `b = 3` Lower Bound, eq. 8):**
(a) Exact identity `J_{e₃}(X) = Im(h_X conj(w_X)²)` for every `3 × 3` symmetric matrix `X`;
(b) `besselAttainMat c Δ` is symmetric with trace `3 c`, eigenvalues `(c + Δ, c, c - Δ)`
(characteristic polynomial `(t - c)³ - Δ² (t - c)`), and `J_{e₃}(besselAttainMat c Δ) = 2 Δ³ / (3 √3)`
(attaining `3^{-3/2} V`);
(c) Certified `b = 3` leading-harmonic bound `4 e^{-3} (1.2² / 8) (0.6 / 2) = 0.216 e^{-3} > 0.0107`. -/
theorem thm_3_bessel_leading_bound_and_aperture_proved :
    (∀ X : Matrix (Fin 3) (Fin 3) ℝ, X.IsSymm →
      let wX : ℂ := ⟨X 0 2, X 1 2⟩
      let hX : ℂ := ⟨(X 0 0 - X 1 1) / 2, X 0 1⟩
      krylovDet X ![0, 0, 1] = (hX * (starRingEnd ℂ wX) ^ 2).im) ∧
    (∀ c Δ : ℝ,
      (besselAttainMat c Δ).IsSymm ∧
      Matrix.trace (besselAttainMat c Δ) = 3 * c ∧
      (∀ t : ℝ, Matrix.det (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - besselAttainMat c Δ) =
        (t - (c + Δ)) * (t - c) * (t - (c - Δ))) ∧
      krylovDet (besselAttainMat c Δ) ![0, 0, 1] = 2 * Δ ^ 3 / (3 * Real.sqrt 3)) ∧
    (4 * Real.exp (-3) * ((1.2 : ℝ) ^ 2 / 8) * ((0.6 : ℝ) / 2) = 0.216 * Real.exp (-3) ∧
      (0.0107 : ℝ) < 0.216 * Real.exp (-3)) := by
  have hpart1 : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, X.IsSymm →
      let wX : ℂ := ⟨X 0 2, X 1 2⟩
      let hX : ℂ := ⟨(X 0 0 - X 1 1) / 2, X 0 1⟩
      krylovDet X ![0, 0, 1] = (hX * (starRingEnd ℂ wX) ^ 2).im := by
    intro X hXsym
    dsimp only
    have h10 : X 1 0 = X 0 1 := by
      have := congrFun (congrFun hXsym.eq 0) 1; simpa [Matrix.transpose_apply] using this
    have h20 : X 2 0 = X 0 2 := by
      have := congrFun (congrFun hXsym.eq 0) 2; simpa [Matrix.transpose_apply] using this
    have h21 : X 2 1 = X 1 2 := by
      have := congrFun (congrFun hXsym.eq 1) 2; simpa [Matrix.transpose_apply] using this
    unfold krylovDet krylovMat
    rw [Matrix.det_fin_three]
    have he0 : (![0, 0, 1] : Fin 3 → ℝ) 0 = 0 := rfl
    have he1 : (![0, 0, 1] : Fin 3 → ℝ) 1 = 0 := rfl
    have he2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, sq,
      Matrix.one_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.isValue, he0, he1, he2, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, h10, h20, h21]
    ring
  refine ⟨hpart1, ?_, ?_⟩
  · intro c Δ
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
    have hb00 : besselAttainMat c Δ 0 0 = c := rfl
    have hb01 : besselAttainMat c Δ 0 1 = Δ / Real.sqrt 3 := rfl
    have hb02 : besselAttainMat c Δ 0 2 = Real.sqrt (2 / 3) * Δ := rfl
    have hb10 : besselAttainMat c Δ 1 0 = Δ / Real.sqrt 3 := rfl
    have hb11 : besselAttainMat c Δ 1 1 = c := rfl
    have hb12 : besselAttainMat c Δ 1 2 = 0 := rfl
    have hb20 : besselAttainMat c Δ 2 0 = Real.sqrt (2 / 3) * Δ := rfl
    have hb21 : besselAttainMat c Δ 2 1 = 0 := rfl
    have hb22 : besselAttainMat c Δ 2 2 = c := rfl
    have hsym : (besselAttainMat c Δ).IsSymm := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have htr : Matrix.trace (besselAttainMat c Δ) = 3 * c := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Fin.isValue,
        hb00, hb11, hb22]
      ring
    have hchar : ∀ t : ℝ,
        Matrix.det (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - besselAttainMat c Δ) =
          (t - (c + Δ)) * (t - c) * (t - (c - Δ)) := by
      intro t
      rw [Matrix.det_fin_three]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue,
        ↓reduceIte, Fin.reduceEq, smul_eq_mul, hb00, hb01, hb02, hb10, hb11, hb12,
        hb20, hb21, hb22]
      have hne : Real.sqrt 3 ≠ 0 := by positivity
      calc
        (t * 1 - c) * (t * 1 - c) * (t * 1 - c) - (t * 1 - c) * (t * 0 - 0) * (t * 0 - 0) -
              (t * 0 - Δ / Real.sqrt 3) * (t * 0 - Δ / Real.sqrt 3) * (t * 1 - c) +
            (t * 0 - Δ / Real.sqrt 3) * (t * 0 - 0) * (t * 0 - Real.sqrt (2 / 3) * Δ) +
          (t * 0 - Real.sqrt (2 / 3) * Δ) * (t * 0 - Δ / Real.sqrt 3) * (t * 0 - 0) -
        (t * 0 - Real.sqrt (2 / 3) * Δ) * (t * 1 - c) * (t * 0 - Real.sqrt (2 / 3) * Δ)
            = (t - c) ^ 3 - (t - c) * Δ ^ 2 * (1 / Real.sqrt 3 ^ 2 + Real.sqrt (2 / 3) ^ 2) := by
              field_simp [hne]; ring
        _ = (t - (c + Δ)) * (t - c) * (t - (c - Δ)) := by
              rw [hsq3, hsq23]; ring
    have hJ : krylovDet (besselAttainMat c Δ) ![0, 0, 1] = 2 * Δ ^ 3 / (3 * Real.sqrt 3) := by
      rw [hpart1 (besselAttainMat c Δ) hsym]
      simp only [Fin.isValue, hb00, hb01, hb02, hb11, hb12, sq, Complex.mul_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      have h2 : (c - c) / 2 * ((Real.sqrt (2 / 3) * Δ) * -0 + -0 * (Real.sqrt (2 / 3) * Δ)) +
          Δ / Real.sqrt 3 * ((Real.sqrt (2 / 3) * Δ) * (Real.sqrt (2 / 3) * Δ) - -0 * -0) =
          Real.sqrt (2 / 3) ^ 2 * Δ ^ 3 / Real.sqrt 3 := by ring
      rw [h2, hsq23]
      ring
    exact ⟨hsym, htr, hchar, hJ⟩
  · constructor
    · ring
    · have hexp3_lt : Real.exp 3 < 0.216 / 0.0107 := by
        calc
          Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          _ < (2.7182818286 : ℝ) ^ 3 :=
                pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
          _ < 0.216 / 0.0107 := by norm_num
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos 3)]
      have hlt := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 0.0107)).mp hexp3_lt
      linarith

end BTensorMRI
