/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import BTensorMRI.Defs.Core
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

public section

/-!
# Sharp Double Dimensional Phase Transition, `K_4` Minimality, & All-`d` Axial Blindness

Unconditional pure-Mathlib proofs of `6` core theorems covering Theorem 1 (all parts) and
Theorem 2(2)–(3):
- `thm_1_rank1_phase_transition_proved`
- `thm_1_axial_uniqueness_le_5_proved`
- `thm_1_axial_counterexamples_d6_d8_proved`
- `thm_1_minimality_k4_obstruction_proved`
- `thm_1_continuous_isotropic_twins_algebra_proved`
- `thm_2_rank_formulas_and_quartic_invariant_proved`
-/

namespace BTensorMRI

open scoped BigOperators Matrix
open Polynomial

/-! ### Polynomial Clearing Helper for Rational Identities on `(Z, ∞)` -/

private lemma poly_eq_zero_of_eventually_eval_zero (p : Polynomial ℝ) (Z : ℝ)
    (h : ∀ z : ℝ, Z < z → p.eval z = 0) : p = 0 := by
  by_contra hne
  let S : Finset ℝ := p.roots.toFinset
  let M : ℝ := max Z (if hS : S.Nonempty then S.max' hS else 0)
  have hlt : Z < M + 1 := by
    have : Z ≤ M := le_max_left _ _
    linarith
  have hev : p.eval (M + 1) = 0 := h (M + 1) hlt
  have hmem : M + 1 ∈ S := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hev
  have hle : M + 1 ≤ M := by
    have hSn : S.Nonempty := ⟨M + 1, hmem⟩
    have h1 : M + 1 ≤ S.max' hSn := Finset.le_max' S (M + 1) hmem
    have h2 : S.max' hSn ≤ M := by
      dsimp only [M]
      rw [dite_eq_left hSn]
      exact le_max_right _ _
    exact h1.trans h2
  linarith

private lemma cleared_poly_eq_zero {m : ℕ} (P : Fin m → Polynomial ℝ) (w : Fin m → ℝ)
    (hPne : ∀ i, P i ≠ 0)
    (hZ : ∃ Z : ℝ, ∀ z : ℝ, Z < z → (∑ i : Fin m, w i / (P i).eval z) = 0) :
    (∑ i : Fin m, Polynomial.C (w i) * ∏ j ∈ Finset.univ.erase i, P j) = 0 := by
  rcases hZ with ⟨Z, hZ⟩
  let Q : Polynomial ℝ := ∏ j : Fin m, P j
  have hQne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hPne j
  let S : Finset ℝ := Q.roots.toFinset
  let Z' : ℝ := max Z (if hS : S.Nonempty then S.max' hS else 0)
  refine poly_eq_zero_of_eventually_eval_zero _ Z' fun z hz => ?_
  have hzZ : Z < z := lt_of_le_of_lt (le_max_left _ _) hz
  have hQeval : Q.eval z ≠ 0 := by
    intro h0
    have hmem : z ∈ S := by rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne]; exact h0
    have hSn : S.Nonempty := ⟨z, hmem⟩
    have hle : z ≤ Z' := (Finset.le_max' S z hmem).trans (by
      dsimp only [Z']; rw [dite_eq_left hSn]; exact le_max_right _ _)
    linarith
  have hPev : ∀ i : Fin m, (P i).eval z ≠ 0 := by
    intro i hi
    apply hQeval
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hsum0 := hZ z hzZ
  have hmul0 : Q.eval z * (∑ i : Fin m, w i / (P i).eval z) = 0 := by rw [hsum0, mul_zero]
  rw [Finset.mul_sum] at hmul0
  rw [Polynomial.eval_finsetSum]
  rw [← hmul0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hQsplit : Q.eval z = (P i).eval z * ∏ j ∈ Finset.univ.erase i, (P j).eval z := by
    rw [Polynomial.eval_prod, ← Finset.mul_prod_erase Finset.univ (fun j => (P j).eval z)
      (Finset.mem_univ i)]
  rw [hQsplit]
  have hne := hPev i
  field_simp

/-! ### Theorem 1(2): Variable-Trace Rank-1 Phase Transition (`d ≤ 3` vs. `d ≥ 4`) -/

theorem thm_1_rank1_phase_transition_proved :
    (∀ {m : ℕ} (r w : Fin m → ℝ), Function.Injective r →
      (∃ Z : ℝ, ∀ z : ℝ, Z < z → (∑ i : Fin m, w i / (z - r i)) = 0) →
      ∀ i : Fin m, w i = 0) ∧
    (∀ (a b c : ℝ), 0 ≤ a → a < b → b < c →
      let w1 := (b - a) / (c - a)
      let w2 := (c - b) / (c - a)
      0 < w1 ∧ 0 < w2 ∧ w1 + w2 = 1 ∧
      ∀ (k : ℕ) (extra : Fin k → ℝ) (z : ℝ), c < z → (∀ j, extra j < z) →
        let tail := ∏ j : Fin k, (z - extra j) ^ (-(1 / 2 : ℝ))
        ((z - a) * (z - c))⁻¹ * tail =
          (w1 * ((z - a) * (z - b))⁻¹ + w2 * ((z - b) * (z - c))⁻¹) * tail) := by
  constructor
  · intro m r w hinj hZ i
    let P : Fin m → Polynomial ℝ := fun j => Polynomial.X - Polynomial.C (r j)
    have hPne : ∀ j, P j ≠ 0 := fun j => Polynomial.X_sub_C_ne_zero (r j)
    have hZ' : ∃ Z : ℝ, ∀ z : ℝ, Z < z → (∑ j : Fin m, w j / (P j).eval z) = 0 := by
      rcases hZ with ⟨Z, hZ⟩
      exact ⟨Z, fun z hz => by simpa [P] using hZ z hz⟩
    have hH := cleared_poly_eq_zero P w hPne hZ'
    have hev : (∑ j : Fin m, Polynomial.C (w j) * ∏ k ∈ Finset.univ.erase j, P k).eval (r i) = 0 := by
      rw [hH, Polynomial.eval_zero]
    rw [Polynomial.eval_finsetSum] at hev
    rw [Finset.sum_eq_single i] at hev
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev
      have hprodne : (∏ k ∈ Finset.univ.erase i, (P k).eval (r i)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp only [P, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact sub_ne_zero.mpr (fun heq => hki (hinj heq.symm))
      exact (mul_eq_zero.mp hev).resolve_right hprodne
    · intro j _ hji
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have h0 : (∏ k ∈ Finset.univ.erase j, (P k).eval (r i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩)
          (by simp [P])
      rw [h0, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro a b c _ha hab hbc
    dsimp only
    have hca : 0 < c - a := by linarith
    have hba : 0 < b - a := by linarith
    have hcb : 0 < c - b := by linarith
    refine ⟨div_pos hba hca, div_pos hcb hca, ?_, ?_⟩
    · have hne : c - a ≠ 0 := ne_of_gt hca; field_simp; ring
    · intro k extra z hcz _
      congr 1
      have hza : z - a ≠ 0 := by linarith
      have hzb : z - b ≠ 0 := by linarith
      have hzc : z - c ≠ 0 := by linarith
      have hca' : c - a ≠ 0 := ne_of_gt hca
      field_simp
      ring

/-! ### Theorem 1(3) Positive Side: Axisymmetric / Fixed-Trace Uniqueness for `d ≤ 5` -/

theorem thm_1_axial_uniqueness_le_5_proved :
    (∀ (S r₁ r₂ : ℝ),
      (r₁ = r₂ ∨ r₁ = S - r₂) ↔
        ∀ z : ℝ, (z - r₁) * (z - (S - r₁)) = (z - r₂) * (z - (S - r₂))) ∧
    (∀ {m : ℕ} (S : ℝ) (r w : Fin m → ℝ),
      (∀ i j : Fin m, i ≠ j → r i ≠ r j ∧ r i ≠ S - r j) →
      (∃ Z : ℝ, ∀ z : ℝ, Z < z →
        (∑ i : Fin m, w i / ((z - r i) * (z - (S - r i)))) = 0) →
      ∀ i : Fin m, w i = 0) := by
  constructor
  · intro S r₁ r₂
    constructor
    · rintro (rfl | rfl) z <;> ring
    · intro h
      have h0 := h r₁
      simp only [sub_self, zero_mul] at h0
      rcases mul_eq_zero.mp h0.symm with h1 | h2
      · left; linarith
      · right; linarith
  · intro m S r w hdisj hZ i
    let P : Fin m → Polynomial ℝ := fun j =>
      (Polynomial.X - Polynomial.C (r j)) * (Polynomial.X - Polynomial.C (S - r j))
    have hPne : ∀ j, P j ≠ 0 := fun j =>
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    have hZ' : ∃ Z : ℝ, ∀ z : ℝ, Z < z → (∑ j : Fin m, w j / (P j).eval z) = 0 := by
      rcases hZ with ⟨Z, hZ⟩
      exact ⟨Z, fun z hz => by simpa [P] using hZ z hz⟩
    have hH := cleared_poly_eq_zero P w hPne hZ'
    have hev : (∑ j : Fin m, Polynomial.C (w j) * ∏ k ∈ Finset.univ.erase j, P k).eval (r i) = 0 := by
      rw [hH, Polynomial.eval_zero]
    rw [Polynomial.eval_finsetSum] at hev
    rw [Finset.sum_eq_single i] at hev
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev
      have hprodne : (∏ k ∈ Finset.univ.erase i, (P k).eval (r i)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
        have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
        obtain ⟨h1, h2⟩ := hdisj i k hki
        simp only [P, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)
      exact (mul_eq_zero.mp hev).resolve_right hprodne
    · intro j _ hji
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have h0 : (∏ k ∈ Finset.univ.erase j, (P k).eval (r i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩)
          (by simp [P])
      rw [h0, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-! ### Theorem 1(3) Negative Side: Explicit `d = 6` Trace-24 & `d = 8` Trace-28 Twins -/

theorem thm_1_axial_counterexamples_d6_d8_proved :
    ((9 : ℝ) / 25 + 16 / 25 = 1 ∧
      (10 : ℝ) / 25 + 10 / 25 + 5 / 25 = 1 ∧
      2 * (1 + 4 + 7 : ℝ) = 24 ∧ 2 * (2 + 4 + 6 : ℝ) = 24 ∧
      2 * (1 + 5 + 6 : ℝ) = 24 ∧ 2 * (2 + 3 + 7 : ℝ) = 24 ∧ 2 * (3 + 4 + 5 : ℝ) = 24 ∧
      (9 : ℝ) / 25 * (1 ^ 2 * 4 ^ 2 * 7 ^ 2) + (16 : ℝ) / 25 * (2 ^ 2 * 4 ^ 2 * 6 ^ 2) = 8784 / 5 ∧
      (10 : ℝ) / 25 * (1 ^ 2 * 5 ^ 2 * 6 ^ 2) + (10 : ℝ) / 25 * (2 ^ 2 * 3 ^ 2 * 7 ^ 2) +
        (5 : ℝ) / 25 * (3 ^ 2 * 4 ^ 2 * 5 ^ 2) = 8928 / 5 ∧
      (8784 : ℝ) / 5 ≠ 8928 / 5 ∧
      ∀ z : ℝ, z ≠ 1 → z ≠ 2 → z ≠ 3 → z ≠ 4 → z ≠ 5 → z ≠ 6 → z ≠ 7 →
        (9 / 25 : ℝ) / ((z - 1) * (z - 4) * (z - 7)) +
          (16 / 25 : ℝ) / ((z - 2) * (z - 4) * (z - 6)) =
        (10 / 25 : ℝ) / ((z - 1) * (z - 5) * (z - 6)) +
          (10 / 25 : ℝ) / ((z - 2) * (z - 3) * (z - 7)) +
          (5 / 25 : ℝ) / ((z - 3) * (z - 4) * (z - 5))) ∧
    ((1 : ℝ) / 3 + 2 / 3 = 1 ∧
      2 * (2 + 3 + 4 + 5 : ℝ) = 28 ∧ 2 * (1 + 2 + 5 + 6 : ℝ) = 28 ∧
      2 * (1 + 3 + 4 + 6 : ℝ) = 28 ∧
      ∀ z : ℝ, z ≠ 1 → z ≠ 2 → z ≠ 3 → z ≠ 4 → z ≠ 5 → z ≠ 6 →
        (1 / 3 : ℝ) / ((z - 2) * (z - 3) * (z - 4) * (z - 5)) +
          (2 / 3 : ℝ) / ((z - 1) * (z - 2) * (z - 5) * (z - 6)) =
        1 / ((z - 1) * (z - 3) * (z - 4) * (z - 6))) := by
  constructor
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro z h1 h2 h3 h4 h5 h6 h7
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hz2 : z - 2 ≠ 0 := sub_ne_zero.mpr h2
    have hz3 : z - 3 ≠ 0 := sub_ne_zero.mpr h3
    have hz4 : z - 4 ≠ 0 := sub_ne_zero.mpr h4
    have hz5 : z - 5 ≠ 0 := sub_ne_zero.mpr h5
    have hz6 : z - 6 ≠ 0 := sub_ne_zero.mpr h6
    have hz7 : z - 7 ≠ 0 := sub_ne_zero.mpr h7
    field_simp
    ring
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro z h1 h2 h3 h4 h5 h6
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hz2 : z - 2 ≠ 0 := sub_ne_zero.mpr h2
    have hz3 : z - 3 ≠ 0 := sub_ne_zero.mpr h3
    have hz4 : z - 4 ≠ 0 := sub_ne_zero.mpr h4
    have hz5 : z - 5 ≠ 0 := sub_ne_zero.mpr h5
    have hz6 : z - 6 ≠ 0 := sub_ne_zero.mpr h6
    field_simp
    ring

/-! ### Theorem 1(3) Minimality: `K_4` Obstruction (`5` in `d = 6, 7` and `3` in `d ≥ 8`) -/

private lemma cubic_rootMultiplicity (x y z r : ℝ) :
    Polynomial.rootMultiplicity r
      ((Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C y) *
        (Polynomial.X - Polynomial.C z)) =
    (if r = x then 1 else 0) + (if r = y then 1 else 0) + (if r = z then 1 else 0) := by
  have hx : Polynomial.X - Polynomial.C x ≠ 0 := Polynomial.X_sub_C_ne_zero x
  have hy : Polynomial.X - Polynomial.C y ≠ 0 := Polynomial.X_sub_C_ne_zero y
  have hz : Polynomial.X - Polynomial.C z ≠ 0 := Polynomial.X_sub_C_ne_zero z
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hx hy) hz),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hx hy),
      Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_X_sub_C]

private lemma multiset_triple_eq_of_two_shared {a1 b1 c1 a2 b2 c2 S : ℝ}
    (hs1 : a1 + b1 + c1 = S) (hs2 : a2 + b2 + c2 = S)
    {x y : ℝ} (hxy : x ≠ y)
    (hx1 : x = a1 ∨ x = b1 ∨ x = c1) (hy1 : y = a1 ∨ y = b1 ∨ y = c1)
    (hx2 : x = a2 ∨ x = b2 ∨ x = c2) (hy2 : y = a2 ∨ y = b2 ∨ y = c2) :
    ({a1, b1, c1} : Multiset ℝ) = {a2, b2, c2} := by
  have hnorm : ∀ u v w : ℝ, u + v + w = S →
      (x = u ∨ x = v ∨ x = w) → (y = u ∨ y = v ∨ y = w) →
      ({u, v, w} : Multiset ℝ) = {x, y, S - x - y} := by
    intro u v w hs hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · have : w = S - x - y := by linarith
      rw [this]
    · have : v = S - x - y := by linarith
      rw [this]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; ring
    · have : w = S - x - y := by linarith
      rw [this]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; ring
    · exact (hxy rfl).elim
    · have : u = S - x - y := by linarith
      rw [this]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; ring
    · have : v = S - x - y := by linarith
      rw [this]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; ring
    · have : u = S - x - y := by linarith
      rw [this]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; ring
    · exact (hxy rfl).elim
  rw [hnorm a1 b1 c1 hs1 hx1 hy1, hnorm a2 b2 c2 hs2 hx2 hy2]

private lemma multiset_triple_eq_of_double_root {a1 b1 c1 a2 b2 c2 S r : ℝ}
    (hs1 : a1 + b1 + c1 = S) (hs2 : a2 + b2 + c2 = S)
    (hm1 : 2 ≤ (if r = a1 then 1 else 0) + (if r = b1 then 1 else 0) + (if r = c1 then 1 else 0))
    (hm2 : 2 ≤ (if r = a2 then 1 else 0) + (if r = b2 then 1 else 0) + (if r = c2 then 1 else 0)) :
    ({a1, b1, c1} : Multiset ℝ) = {a2, b2, c2} := by
  have hnorm : ∀ u v w : ℝ, u + v + w = S →
      2 ≤ (if r = u then 1 else 0) + (if r = v then 1 else 0) + (if r = w then 1 else 0) →
      ({u, v, w} : Multiset ℝ) = {r, r, S - 2 * r} := by
    intro u v w hs hm
    by_cases hu : r = u <;> by_cases hv : r = v <;> by_cases hw : r = w
    · subst hu hv hw
      have : r = S - 2 * r := by linarith
      rw [← this]
    · subst hu hv
      have : w = S - 2 * r := by linarith
      rw [this]
    · subst hu hw
      have : v = S - 2 * r := by linarith
      rw [this]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; ring
    · rw [ite_eq_left hu, ite_eq_right hv, ite_eq_right hw] at hm; omega
    · subst hv hw
      have : u = S - 2 * r := by linarith
      rw [this]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; ring
    · rw [ite_eq_right hu, ite_eq_left hv, ite_eq_right hw] at hm; omega
    · rw [ite_eq_right hu, ite_eq_right hv, ite_eq_left hw] at hm; omega
    · rw [ite_eq_right hu, ite_eq_right hv, ite_eq_right hw] at hm; omega
  rw [hnorm a1 b1 c1 hs1 hm1, hnorm a2 b2 c2 hs2 hm2]

theorem thm_1_minimality_k4_obstruction_proved :
    (∀ {k : ℕ} (a b : Fin k → ℝ) (w₁ w₂ : ℝ), w₁ ≠ 0 → w₂ ≠ 0 →
      (∃ Z : ℝ, ∀ z : ℝ, Z < z → w₁ / rootProd a z + w₂ / rootProd b z = 0) →
      w₁ + w₂ = 0 ∧ ∀ z : ℝ, rootProd a z = rootProd b z) ∧
    (∀ (e01 e02 e03 e12 e13 e23 S : ℝ),
      e01 + e02 + e03 = S → e01 + e12 + e13 = S →
      e02 + e12 + e23 = S → e03 + e13 + e23 = S →
      e01 = e23 ∧ e02 = e13 ∧ e03 = e12) ∧
    (∀ {m : ℕ} (S : ℝ) (a b c w : Fin m → ℝ),
      0 < m →
      (∀ i, w i ≠ 0) →
      (∀ i, a i + b i + c i = S) →
      (∀ i j : Fin m, i ≠ j →
        ({a i, b i, c i} : Multiset ℝ) ≠ {a j, b j, c j}) →
      (∃ Z : ℝ, ∀ z : ℝ, Z < z →
        (∑ i : Fin m, w i / ((z - a i) * (z - b i) * (z - c i))) = 0) →
      5 ≤ m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k a b w₁ w₂ hw₁ hw₂ hZ
    let Pa : Polynomial ℝ := ∏ j : Fin k, (Polynomial.X - Polynomial.C (a j))
    let Pb : Polynomial ℝ := ∏ j : Fin k, (Polynomial.X - Polynomial.C (b j))
    have hPa_mon : Pa.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (a j)
    have hPb_mon : Pb.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (b j)
    have hPa_deg : Pa.natDegree = k := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (a j))]
      simp
    have hPb_deg : Pb.natDegree = k := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (b j))]
      simp
    let P2 : Fin 2 → Polynomial ℝ := ![Pa, Pb]
    let w2 : Fin 2 → ℝ := ![w₁, w₂]
    have hPne : ∀ i : Fin 2, P2 i ≠ 0 := fun i => by
      fin_cases i
      · exact hPa_mon.ne_zero
      · exact hPb_mon.ne_zero
    have hZ' : ∃ Z : ℝ, ∀ z : ℝ, Z < z → (∑ i : Fin 2, w2 i / (P2 i).eval z) = 0 := by
      rcases hZ with ⟨Z, hZ⟩
      refine ⟨Z, fun z hz => ?_⟩
      simpa [Fin.sum_univ_two, P2, w2, Pa, Pb, rootProd, Polynomial.eval_prod] using hZ z hz
    have hH := cleared_poly_eq_zero P2 w2 hPne hZ'
    have hrel : Polynomial.C w₁ * Pb + Polynomial.C w₂ * Pa = 0 := by
      have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [Fin.sum_univ_two, he0, he1] at hH
      simpa [P2, w2] using hH
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff k) hrel
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hcoeff
    have hca : Pa.coeff k = 1 := by rw [← hPa_deg]; exact hPa_mon.leadingCoeff
    have hcb : Pb.coeff k = 1 := by rw [← hPb_deg]; exact hPb_mon.leadingCoeff
    rw [hca, hcb, mul_one, mul_one] at hcoeff
    have hdiff : Polynomial.C w₁ * (Pb - Pa) = 0 := by
      have hw2eq : w₂ = -w₁ := by linarith
      rw [hw2eq, map_neg] at hrel
      linear_combination hrel
    have hPeq : Pa = Pb := by
      rcases mul_eq_zero.mp hdiff with hc | hp
      · exact (hw₁ (Polynomial.C_eq_zero.mp hc)).elim
      · exact (sub_eq_zero.mp hp).symm
    refine ⟨hcoeff, fun z => ?_⟩
    have := congrArg (Polynomial.eval z) hPeq
    simpa [Pa, Pb, rootProd, Polynomial.eval_prod] using this
  · intro e01 e02 e03 e12 e13 e23 S h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro m S a b c w hm hw hsum hdist hZ
    let P : Fin m → Polynomial ℝ := fun i =>
      (Polynomial.X - Polynomial.C (a i)) * (Polynomial.X - Polynomial.C (b i)) *
        (Polynomial.X - Polynomial.C (c i))
    have hPne : ∀ i, P i ≠ 0 := fun i =>
      mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
        (Polynomial.X_sub_C_ne_zero _)
    have hZ' : ∃ Z : ℝ, ∀ z : ℝ, Z < z → (∑ i : Fin m, w i / (P i).eval z) = 0 := by
      rcases hZ with ⟨Z, hZ⟩
      exact ⟨Z, fun z hz => by simpa [P] using hZ z hz⟩
    have hH := cleared_poly_eq_zero P w hPne hZ'
    -- Step A: No triple has a repeated root (all 3 roots of each triple are distinct)
    have hnodup : ∀ i : Fin m, a i ≠ b i ∧ b i ≠ c i ∧ a i ≠ c i := by
      intro i
      suffices hmult : ∀ r : ℝ, Polynomial.rootMultiplicity r (P i) ≤ 1 by
        refine ⟨fun hab => ?_, fun hbc => ?_, fun hac => ?_⟩
        · have h := hmult (a i)
          rw [cubic_rootMultiplicity, ite_eq_left rfl, ite_eq_left hab] at h; omega
        · have h := hmult (b i)
          rw [cubic_rootMultiplicity, ite_eq_left rfl, ite_eq_left hbc] at h; omega
        · have h := hmult (a i)
          rw [cubic_rootMultiplicity, ite_eq_left rfl, ite_eq_left hac] at h; omega
      intro r
      by_contra hgt
      have hge2 : 2 ≤ Polynomial.rootMultiplicity r (P i) := by omega
      have hother_le1 : ∀ j : Fin m, j ≠ i → Polynomial.rootMultiplicity r (P j) ≤ 1 := by
        intro j hji
        by_contra hgt2
        have hge2' : 2 ≤ Polynomial.rootMultiplicity r (P j) := by omega
        rw [cubic_rootMultiplicity] at hge2 hge2'
        exact hdist i j hji.symm (multiset_triple_eq_of_double_root (hsum i) (hsum j) hge2 hge2')
      let K : ℕ := (∑ k ∈ Finset.univ.erase i, Polynomial.rootMultiplicity r (P k)) + 1
      let G : Fin m → Polynomial ℝ := fun j => Polynomial.C (w j) * ∏ k ∈ Finset.univ.erase j, P k
      have hGne : ∀ j, G j ≠ 0 := fun j =>
        mul_ne_zero (Polynomial.C_ne_zero.mpr (hw j))
          (Finset.prod_ne_zero_iff.mpr fun k _ => hPne k)
      have hmult_prod : ∀ s : Finset (Fin m),
          Polynomial.rootMultiplicity r (∏ k ∈ s, P k) =
          ∑ k ∈ s, Polynomial.rootMultiplicity r (P k) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons x s hx ih =>
          rw [Finset.prod_cons, Finset.sum_cons,
            Polynomial.rootMultiplicity_mul
              (mul_ne_zero (hPne x) (Finset.prod_ne_zero_iff.mpr fun k _ => hPne k)),
            ih]
      have hdvd_other : ∀ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C r) ^ K ∣ G j := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [← Polynomial.le_rootMultiplicity_iff (hGne j)]
        have hGj : Polynomial.rootMultiplicity r (G j) =
            ∑ k ∈ Finset.univ.erase j, Polynomial.rootMultiplicity r (P k) := by
          dsimp only [G]
          rw [Polynomial.rootMultiplicity_mul (hGne j),
              Polynomial.rootMultiplicity_C, zero_add, hmult_prod]
        rw [hGj]
        have hsum_all : (∑ k ∈ Finset.univ.erase j, Polynomial.rootMultiplicity r (P k)) +
            Polynomial.rootMultiplicity r (P j) =
            (∑ k ∈ Finset.univ.erase i, Polynomial.rootMultiplicity r (P k)) +
            Polynomial.rootMultiplicity r (P i) := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_univ j),
              Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        have := hother_le1 j hji
        omega
      have hGi_eq : G i = - ∑ j ∈ Finset.univ.erase i, G j := by
        have hsplit : G i + ∑ j ∈ Finset.univ.erase i, G j = 0 := by
          rw [Finset.add_sum_erase Finset.univ G (Finset.mem_univ i)]
          exact hH
        exact eq_neg_of_add_eq_zero_left hsplit
      have hdvd_Gi : (Polynomial.X - Polynomial.C r) ^ K ∣ G i := by
        rw [hGi_eq]
        exact dvd_neg.mpr (Finset.dvd_sum hdvd_other)
      have hle_Gi : K ≤ Polynomial.rootMultiplicity r (G i) :=
        (Polynomial.le_rootMultiplicity_iff (hGne i)).mpr hdvd_Gi
      have hGi_m : Polynomial.rootMultiplicity r (G i) =
          ∑ k ∈ Finset.univ.erase i, Polynomial.rootMultiplicity r (P k) := by
        dsimp only [G]
        rw [Polynomial.rootMultiplicity_mul (hGne i),
            Polynomial.rootMultiplicity_C, zero_add, hmult_prod]
      omega
    -- Step B: Every root of triple i appears in some other triple j ≠ i
    have hmem_other : ∀ (i : Fin m) (r : ℝ),
        (r = a i ∨ r = b i ∨ r = c i) →
        ∃ j : Fin m, j ≠ i ∧ (r = a j ∨ r = b j ∨ r = c j) := by
      intro i r hr
      by_contra hno
      push Not at hno
      have hev : (∑ j : Fin m, Polynomial.C (w j) * ∏ k ∈ Finset.univ.erase j, P k).eval r = 0 := by
        rw [hH, Polynomial.eval_zero]
      rw [Polynomial.eval_finsetSum] at hev
      have hPi0 : (P i).eval r = 0 := by
        simp only [P, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rcases hr with rfl | rfl | rfl <;> simp
      rw [Finset.sum_eq_single i] at hev
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev
        have hprodne : (∏ k ∈ Finset.univ.erase i, (P k).eval r) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
          have hki := (Finset.mem_erase.mp hk).1
          obtain ⟨h1, h2, h3⟩ := hno k hki
          simp only [P, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2))
            (sub_ne_zero.mpr h3)
        exact hw i ((mul_eq_zero.mp hev).resolve_right hprodne)
      · intro j _ hji
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have h0 : (∏ k ∈ Finset.univ.erase j, (P k).eval r) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) hPi0
        rw [h0, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    -- Step C: Any two distinct triples share at most 1 root
    have hshare_uniq : ∀ (i j : Fin m) (x y : ℝ), i ≠ j →
        (x = a i ∨ x = b i ∨ x = c i) → (y = a i ∨ y = b i ∨ y = c i) →
        (x = a j ∨ x = b j ∨ x = c j) → (y = a j ∨ y = b j ∨ y = c j) →
        x = y := by
      intro i j x y hij hxi hyi hxj hyj
      by_contra hxy
      exact hdist i j hij (multiset_triple_eq_of_two_shared (hsum i) (hsum j) hxy hxi hyi hxj hyj)
    -- Step D: m ≥ 4
    let i0 : Fin m := ⟨0, hm⟩
    obtain ⟨j1, hj1ne, hj1r⟩ := hmem_other i0 (a i0) (Or.inl rfl)
    obtain ⟨j2, hj2ne, hj2r⟩ := hmem_other i0 (b i0) (Or.inr (Or.inl rfl))
    obtain ⟨j3, hj3ne, hj3r⟩ := hmem_other i0 (c i0) (Or.inr (Or.inr rfl))
    obtain ⟨hab0, hbc0, hac0⟩ := hnodup i0
    have hj12 : j1 ≠ j2 := fun h => by
      subst h
      exact hab0 (hshare_uniq i0 j1 (a i0) (b i0) hj1ne.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) hj1r hj2r)
    have hj13 : j1 ≠ j3 := fun h => by
      subst h
      exact hac0 (hshare_uniq i0 j1 (a i0) (c i0) hj1ne.symm
        (Or.inl rfl) (Or.inr (Or.inr rfl)) hj1r hj3r)
    have hj23 : j2 ≠ j3 := fun h => by
      subst h
      exact hbc0 (hshare_uniq i0 j2 (b i0) (c i0) hj2ne.symm
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hj2r hj3r)
    have hcard4 : 4 ≤ m := by
      have hsub : ({i0, j1, j2, j3} : Finset (Fin m)).card ≤ Fintype.card (Fin m) :=
        Finset.card_le_univ _
      rw [Fintype.card_fin] at hsub
      have hc : ({i0, j1, j2, j3} : Finset (Fin m)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hj23]
        · simp [hj12, hj13]
        · simp [hj1ne.symm, hj2ne.symm, hj3ne.symm]
      omega
    -- Step E: Rule out m = 4 via K_4 edge-labeling obstruction!
    by_contra hlt5
    have hm4 : m = 4 := by omega
    -- Every triple k ∈ {i0, j1, j2, j3} has 3 distinct roots, each shared with a unique other triple
    -- Specifically, every element of Fin m is one of i0, j1, j2, j3!
    have huniv4 : ∀ k : Fin m, k = i0 ∨ k = j1 ∨ k = j2 ∨ k = j3 := by
      have hcard_eq : ({i0, j1, j2, j3} : Finset (Fin m)).card = Fintype.card (Fin m) := by
        rw [Fintype.card_fin,
            Finset.card_insert_of_notMem (by simp [hj1ne.symm, hj2ne.symm, hj3ne.symm]),
            Finset.card_insert_of_notMem (by simp [hj12, hj13]),
            Finset.card_insert_of_notMem (by simp [hj23]),
            Finset.card_singleton]
        omega
      have heq_univ := Finset.eq_univ_of_card _ hcard_eq
      intro k
      have hk : k ∈ ({i0, j1, j2, j3} : Finset (Fin m)) := by rw [heq_univ]; exact Finset.mem_univ k
      simpa using hk
    -- For any two distinct triples u, v, they MUST share a root!
    have hpair_share : ∀ u v : Fin m, u ≠ v →
        ∃ r : ℝ, (r = a u ∨ r = b u ∨ r = c u) ∧ (r = a v ∨ r = b v ∨ r = c v) := by
      intro u v huv
      obtain ⟨k1, hk1ne, hk1r⟩ := hmem_other u (a u) (Or.inl rfl)
      obtain ⟨k2, hk2ne, hk2r⟩ := hmem_other u (b u) (Or.inr (Or.inl rfl))
      obtain ⟨k3, hk3ne, hk3r⟩ := hmem_other u (c u) (Or.inr (Or.inr rfl))
      obtain ⟨habu, hbcu, hacu⟩ := hnodup u
      have hk12 : k1 ≠ k2 := fun h => by
        subst h
        exact habu (hshare_uniq u k1 (a u) (b u) hk1ne.symm
          (Or.inl rfl) (Or.inr (Or.inl rfl)) hk1r hk2r)
      have hk13 : k1 ≠ k3 := fun h => by
        subst h
        exact hacu (hshare_uniq u k1 (a u) (c u) hk1ne.symm
          (Or.inl rfl) (Or.inr (Or.inr rfl)) hk1r hk3r)
      have hk23 : k2 ≠ k3 := fun h => by
        subst h
        exact hbcu (hshare_uniq u k2 (b u) (c u) hk2ne.symm
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hk2r hk3r)
      have hcard_u : ({u, k1, k2, k3} : Finset (Fin m)).card = Fintype.card (Fin m) := by
        rw [Fintype.card_fin,
            Finset.card_insert_of_notMem (by simp [hk1ne.symm, hk2ne.symm, hk3ne.symm]),
            Finset.card_insert_of_notMem (by simp [hk12, hk13]),
            Finset.card_insert_of_notMem (by simp [hk23]),
            Finset.card_singleton]
        omega
      have hv_mem : v ∈ ({u, k1, k2, k3} : Finset (Fin m)) := by
        rw [Finset.eq_univ_of_card _ hcard_u]; exact Finset.mem_univ v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
      rcases hv_mem with rfl | rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact ⟨a u, Or.inl rfl, hk1r⟩
      · exact ⟨b u, Or.inr (Or.inl rfl), hk2r⟩
      · exact ⟨c u, Or.inr (Or.inr rfl), hk3r⟩
    -- Obtain the 6 edge labels of K_4 on vertices {i0, j1, j2, j3}
    let e01 := a i0
    let e02 := b i0
    let e03 := c i0
    obtain ⟨e12, he12_1, he12_2⟩ := hpair_share j1 j2 hj12
    obtain ⟨e13, he13_1, he13_3⟩ := hpair_share j1 j3 hj13
    obtain ⟨e23, he23_2, he23_3⟩ := hpair_share j2 j3 hj23
    -- Helper: if 3 distinct roots x, y, z all belong to triple u, then x + y + z = S
    have htriple_sum : ∀ (u : Fin m) (x y z : ℝ), x ≠ y → y ≠ z → x ≠ z →
        (x = a u ∨ x = b u ∨ x = c u) →
        (y = a u ∨ y = b u ∨ y = c u) →
        (z = a u ∨ z = b u ∨ z = c u) → x + y + z = S := by
      intro u x y z hxy hyz hxz hx hy hz
      have hsu := hsum u
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;>
        (first | exact (hxy rfl).elim | exact (hyz rfl).elim | exact (hxz rfl).elim | linarith)
    have he01_ne_e12 : e01 ≠ e12 := fun h => by
      rw [← h] at he12_2
      exact hab0 (hshare_uniq i0 j2 e01 e02 hj2ne.symm (Or.inl rfl) (Or.inr (Or.inl rfl)) he12_2 hj2r)
    have he01_ne_e13 : e01 ≠ e13 := fun h => by
      rw [← h] at he13_3
      exact hac0 (hshare_uniq i0 j3 e01 e03 hj3ne.symm (Or.inl rfl) (Or.inr (Or.inr rfl)) he13_3 hj3r)
    have he12_ne_e13 : e12 ≠ e13 := fun h => by
      rw [← h] at he13_3
      have heq := hshare_uniq j2 j3 e12 e23 hj23 he12_2 he23_2 he13_3 he23_3
      -- Now e12 = e13 = e23 is in j1, j2, j3 -> wait: check e12 ≠ e13 directly!
      -- Actually, if e12 = e13, we don't even know e12 ≠ e23 yet; wait: if e12 = e13 then e12 is in j1, j2, j3
      -- Let's show NO root can be in 3 triples? NO! We only need e01, e12, e13 distinct OR if e12 = e13 then
      -- triple j1 would need a 3rd root shared with some other triple ≠ j1, which is impossible since j1 already shares
      -- e01 with i0, e12 with j2, and e12 with j3 (only 2 distinct roots shared with the 3 other triples!)
      have h3rd : ∃ r : ℝ, (r = a j1 ∨ r = b j1 ∨ r = c j1) ∧ r ≠ e01 ∧ r ≠ e12 := by
        obtain ⟨h1, h2, h3⟩ := hnodup j1
        by_cases ha1 : a j1 ≠ e01 ∧ a j1 ≠ e12
        · exact ⟨a j1, Or.inl rfl, ha1.1, ha1.2⟩
        · by_cases hb1 : b j1 ≠ e01 ∧ b j1 ≠ e12
          · exact ⟨b j1, Or.inr (Or.inl rfl), hb1.1, hb1.2⟩
          · refine ⟨c j1, Or.inr (Or.inr rfl), ?_, ?_⟩ <;>
              (push Not at ha1 hb1; rcases em (a j1 = e01) with h1' | h1' <;>
                rcases em (b j1 = e01) with h2' | h2' <;> intro hc' <;>
                (first | exact h1 (by linarith) | exact h2 (by linarith) | exact h3 (by linarith) |
                  exact h1 (by rw [ha1 h1', hb1 h2']) | exact h2 (by rw [hb1 h2', hc']) |
                  exact h3 (by rw [ha1 h1', hc'])))
      rcases h3rd with ⟨r, hr1, hre01, hre12⟩
      obtain ⟨k, hkne, hrk⟩ := hmem_other j1 r hr1
      rcases huniv4 k with rfl | rfl | rfl | rfl
      · exact hre01 (hshare_uniq j1 i0 r e01 hj1ne hr1 hj1r hrk (Or.inl rfl))
      · exact (hkne rfl).elim
      · exact hre12 (hshare_uniq j1 k r e12 hj12 hr1 he12_1 hrk he12_2)
      · exact hre12 (hshare_uniq j1 k r e12 hj13 hr1 he12_1 hrk he13_3)
    -- Similarly for j2 and j3:
    have hdistinct_adj : ∀ (u v1 v2 v3 : Fin m) (r1 r2 r3 : ℝ),
        u ≠ v1 → u ≠ v2 → u ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
        (r1 = a u ∨ r1 = b u ∨ r1 = c u) → (r1 = a v1 ∨ r1 = b v1 ∨ r1 = c v1) →
        (r2 = a u ∨ r2 = b u ∨ r2 = c u) → (r2 = a v2 ∨ r2 = b v2 ∨ r2 = c v2) →
        (r3 = a u ∨ r3 = b u ∨ r3 = c u) → (r3 = a v3 ∨ r3 = b v3 ∨ r3 = c v3) →
        r1 ≠ r2 ∧ r2 ≠ r3 ∧ r1 ≠ r3 := by
      intro u v1 v2 v3 r1 r2 r3 huv1 huv2 huv3 hv12 hv13 hv23 hu1 hv1 hu2 hv2 hu3 hv3
      have hpair_ne : ∀ (x y : ℝ) (hx : x = a u ∨ x = b u ∨ x = c u)
          (hy : y = a u ∨ y = b u ∨ y = c u),
          (∀ k : Fin m, k ≠ u → (x = a k ∨ x = b k ∨ x = c k) ∨ (y = a k ∨ y = b k ∨ y = c k) → True) →
          ∀ (p q : Fin m), p ≠ u → q ≠ u → p ≠ q →
          (x = a p ∨ x = b p ∨ x = c p) → (y = a q ∨ y = b q ∨ y = c q) →
          (∃ w : Fin m, w ≠ u ∧ w ≠ p ∧ w ≠ q ∧
            ∃ z : ℝ, (z = a u ∨ z = b u ∨ z = c u) ∧ (z = a w ∨ z = b w ∨ z = c w)) →
          x ≠ y := by
        intro x y _ _ _ p q hpu hqu hpq hxp hyq ⟨w, hwu, hwp, hwq, z, hzu, hzw⟩ hxy
        subst hxy
        -- Now u has 3 distinct roots, so there is a root t of u distinct from x and z
        obtain ⟨habu, hbcu, hacu⟩ := hnodup u
        have ht : ∃ t : ℝ, (t = a u ∨ t = b u ∨ t = c u) ∧ t ≠ x ∧ t ≠ z := by
          by_cases ha' : a u ≠ x ∧ a u ≠ z
          · exact ⟨a u, Or.inl rfl, ha'.1, ha'.2⟩
          · by_cases hb' : b u ≠ x ∧ b u ≠ z
            · exact ⟨b u, Or.inr (Or.inl rfl), hb'.1, hb'.2⟩
            · refine ⟨c u, Or.inr (Or.inr rfl), ?_, ?_⟩ <;>
                (push Not at ha' hb'; rcases em (a u = x) with h1' | h1' <;>
                  rcases em (b u = x) with h2' | h2' <;> intro hc' <;>
                  (first | exact habu (by linarith) | exact hbcu (by linarith) | exact hacu (by linarith) |
                    exact habu (by rw [ha' h1', hb' h2']) | exact hbcu (by rw [hb' h2', hc']) |
                    exact hacu (by rw [ha' h1', hc'])))
        rcases ht with ⟨t, htu, htx, htz⟩
        obtain ⟨k, hku, htk⟩ := hmem_other u t htu
        -- k ∈ {p, q, w} since {u, p, q, w} = univ
        have hku_cases : k = p ∨ k = q ∨ k = w := by
          have hc : ({u, p, q, w} : Finset (Fin m)).card = Fintype.card (Fin m) := by
            rw [Fintype.card_fin,
                Finset.card_insert_of_notMem (by simp [hpu.symm, hqu.symm, hwu.symm]),
                Finset.card_insert_of_notMem (by simp [hpq, hwp.symm]),
                Finset.card_insert_of_notMem (by simp [hwq.symm]),
                Finset.card_singleton]
            omega
          have hk : k ∈ ({u, p, q, w} : Finset (Fin m)) := by
            rw [Finset.eq_univ_of_card _ hc]; exact Finset.mem_univ k
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl | rfl
          · exact (hku rfl).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hku_cases with rfl | rfl | rfl
        · exact htx (hshare_uniq u k t x hku.symm htu ‹_› htk hxp)
        · exact htx (hshare_uniq u k t x hku.symm htu ‹_› htk hyq)
        · exact htz (hshare_uniq u k t z hku.symm htu hzu htk hzw)
      refine ⟨hpair_ne r1 r2 hu1 hu2 (fun _ _ _ => trivial) v1 v2 huv1.symm huv2.symm hv12 hv1 hv2
                ⟨v3, huv3.symm, hv13.symm, hv23.symm, r3, hu3, hv3⟩,
              hpair_ne r2 r3 hu2 hu3 (fun _ _ _ => trivial) v2 v3 huv2.symm huv3.symm hv23 hv2 hv3
                ⟨v1, huv1.symm, hv12, hv13, r1, hu1, hv1⟩,
              hpair_ne r1 r3 hu1 hu3 (fun _ _ _ => trivial) v1 v3 huv1.symm huv3.symm hv13 hv1 hv3
                ⟨v2, huv2.symm, hv12.symm, hv23, r2, hu2, hv2⟩⟩
    obtain ⟨hd2_1, hd2_2, hd2_3⟩ := hdistinct_adj j2 i0 j1 j3 e02 e12 e23
      hj2ne hj12.symm hj23 hj1ne.symm hj3ne.symm hj13
      hj2r (Or.inr (Or.inl rfl)) he12_2 he12_1 he23_2 he23_3
    obtain ⟨hd3_1, hd3_2, hd3_3⟩ := hdistinct_adj j3 i0 j1 j2 e03 e13 e23
      hj3ne hj13.symm hj23.symm hj1ne.symm hj2ne.symm hj12
      hj3r (Or.inr (Or.inr rfl)) he13_3 he13_1 he23_3 he23_2
    have hS0 : e01 + e02 + e03 = S := hsum i0
    have hS1 : e01 + e12 + e13 = S :=
      htriple_sum j1 e01 e12 e13 he01_ne_e12 he12_ne_e13 he01_ne_e13 hj1r he12_1 he13_1
    have hS2 : e02 + e12 + e23 = S :=
      htriple_sum j2 e02 e12 e23 hd2_1 hd2_2 hd2_3 hj2r he12_2 he23_2
    have hS3 : e03 + e13 + e23 = S :=
      htriple_sum j3 e03 e13 e23 hd3_1 hd3_2 hd3_3 hj3r he13_3 he23_3
    -- K_4 obstruction forces e01 = e23!
    have heq_opp : e01 = e23 := by linarith
    -- Therefore e01 (= e23) belongs to both i0 and j2, so e01 = e02 by uniqueness of shared root!
    rw [← heq_opp] at he23_2
    exact hab0 (hshare_uniq i0 j2 e01 e02 hj2ne.symm (Or.inl rfl) (Or.inr (Or.inl rfl)) he23_2 hj2r)

/-! ### Theorem 1(4): All-`d` Continuous Isotropic Twins Algebra -/

theorem thm_1_continuous_isotropic_twins_algebra_proved :
    (∀ {d : ℕ} (lam : Fin d → ℝ) (ε x : ℝ), 0 < d →
      specDisc (fun i => (1 : ℝ) / (d : ℝ) + ε * x * lam i) =
        (ε * x) ^ (2 * pairCount d) * specDisc lam) ∧
    (∀ {d : ℕ} (A R : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (t s ε xC : ℝ),
      0 < d → Matrix.trace A = 0 → Rᵀ * R = 1 → (∑ i : Fin d, (u i) ^ 2) = 1 →
      let B : Matrix (Fin d) (Fin d) ℝ := t • 1 + s • rankOneMat u
      let D : Matrix (Fin d) (Fin d) ℝ := ((1 : ℝ) / (d : ℝ)) • 1 + (ε * xC) • (R * A * Rᵀ)
      Matrix.trace D = 1 ∧
      frobInner B D = t + s / (d : ℝ) + ε * s * xC * (dotProduct (Rᵀ.mulVec u) (A.mulVec (Rᵀ.mulVec u)))) := by
  constructor
  · intro d lam ε x _hd
    unfold specDisc specVandermonde
    have hstep : (∏ i : Fin d, ∏ j : Fin d,
        if i < j then |(1 / (d : ℝ) + ε * x * lam i) - (1 / (d : ℝ) + ε * x * lam j)| else 1) =
        |ε * x| ^ pairCount d *
          (∏ i : Fin d, ∏ j : Fin d, if i < j then |lam i - lam j| else 1) := by
      have hfactor : ∀ i j : Fin d,
          (if i < j then |(1 / (d : ℝ) + ε * x * lam i) - (1 / (d : ℝ) + ε * x * lam j)| else 1) =
          (if i < j then |ε * x| else 1) * (if i < j then |lam i - lam j| else 1) := by
        intro i j
        by_cases h : i < j
        · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ← abs_mul]
          congr 1; ring
        · simp [h]
      simp_rw [hfactor, Finset.prod_mul_distrib]
      congr 1
      have hcount : (∏ i : Fin d, ∏ j : Fin d, if i < j then |ε * x| else (1 : ℝ)) =
          |ε * x| ^ ((Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)).card) := by
        rw [← Finset.prod_product', Finset.univ_product_univ, Finset.prod_ite,
            Finset.prod_const_one, mul_one, Finset.prod_const]
      rw [hcount]
      congr 1
      have hcard_lt : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)).card = pairCount d := by
        unfold pairCount
        have hlt_gt : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)).card =
            (Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1)).card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
          · intro p1 _ p2 _ h; ext <;> simp_all
          · intro p hp; exact ⟨(p.2, p.1), by simpa using hp, rfl⟩
        have htot : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)).card +
            (Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1)).card +
            (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)).card = d * d := by
          have hdisj1 : Disjoint (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2))
              (Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1)) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1 h2
          have hdisj2 : Disjoint ((Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)) ∪
              (Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1)))
              (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            rcases h1 with h | h <;> exact (ne_of_lt h) (by first | exact h2 | exact h2.symm)
          rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
          have hunion : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)) ∪
              (Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1)) ∪
              (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)) = Finset.univ := by
            ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rcases lt_trichotomy p.1 p.2 with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        have hdiag : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)).card = d := by
          have : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)) =
              Finset.univ.image (fun i : Fin d => (i, i)) := by
            ext ⟨i, j⟩; simp [eq_comm]
          rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
              Finset.card_univ, Fintype.card_fin]
        rw [← hlt_gt, hdiag] at htot
        have hmul : d * (d - 1) = d * d - d := by
          cases d with
          | zero => simp
          | succ n =>
            simp only [Nat.add_sub_cancel]
            have hadd : (n + 1) * n + (n + 1) = (n + 1) * (n + 1) := by ring
            omega
        omega
      exact hcard_lt
    rw [hstep, mul_pow, ← pow_mul, mul_comm (pairCount d) 2, pow_mul, sq_abs, ← pow_mul]
  · intro d A R u t s ε xC hd htrA hR hu
    dsimp only
    have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
    have htr1 : Matrix.trace (1 : Matrix (Fin d) (Fin d) ℝ) = (d : ℝ) := by
      simp [Matrix.trace]
    have htrRAR : Matrix.trace (R * A * Rᵀ) = 0 := by
      rw [Matrix.trace_mul_cycle, hR, Matrix.one_mul, htrA]
    have htrD : Matrix.trace (((1 : ℝ) / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (ε * xC) • (R * A * Rᵀ)) = 1 := by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr1, htrRAR]
      simp only [smul_eq_mul, mul_zero, add_zero]
      field_simp
    refine ⟨htrD, ?_⟩
    unfold frobInner
    have htr_ru : Matrix.trace (rankOneMat u) = 1 := by
      simpa [Matrix.trace, rankOneMat, sq] using hu
    have htr_ru_mul : ∀ M : Matrix (Fin d) (Fin d) ℝ,
        Matrix.trace (rankOneMat u * M) = dotProduct u (M.mulVec u) := by
      intro M
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneMat, Matrix.of_apply,
        dotProduct, Matrix.mulVec]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have htr_ru_RAR : Matrix.trace (rankOneMat u * (R * A * Rᵀ)) =
        dotProduct (Rᵀ.mulVec u) (A.mulVec (Rᵀ.mulVec u)) := by
      rw [htr_ru_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
      congr 1
      ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        htr1, htrRAR, htr_ru, htr_ru_RAR]
    simp only [smul_eq_mul]
    field_simp
    ring

/-! ### Theorem 2(2)–(3): All-`d` Axial Blindness, `d ≥ 4` Quartic Invariant, & 3D Hierarchy -/

theorem thm_2_rank_formulas_and_quartic_invariant_proved :
    (∀ d : ℕ, 3 ≤ d →
      Nat.choose (d * (d + 1) / 2 + 1) 2 - nAxiDim d 2 = d * (d + 1) * (d - 3) * (d + 2) / 12) ∧
    (∀ {d : ℕ} (n : Fin d → ℝ), 2 ≤ d → (∑ i : Fin d, (n i) ^ 2) = 1 →
      let X0 : Matrix (Fin d) (Fin d) ℝ := rankOneMat n - ((1 : ℝ) / (d : ℝ)) • 1
      Matrix.trace (X0 * X0) = ((d : ℝ) - 1) / (d : ℝ) ∧
      Matrix.trace (X0 * X0 * X0 * X0) =
        (((d : ℝ) ^ 2 - 3 * (d : ℝ) + 3) / ((d : ℝ) * ((d : ℝ) - 1))) *
          (Matrix.trace (X0 * X0)) ^ 2) ∧
    (nAxiDim 3 1 = 6 ∧ nAxiDim 3 2 = 21 ∧ nAxiDim 3 3 = 49 ∧
      (3 * 1 + 2 * 5 + 2 * 9 + 1 * 13 : ℕ) = 44 ∧
      Nat.choose 8 5 - Nat.choose 5 5 = 55 ∧
      Nat.choose 11 5 - Nat.choose 8 5 = 406 ∧
      Nat.choose 11 5 - 7 = 455) ∧
    (∀ (s : ℝ) (n : Fin 3 → ℝ), (∑ i : Fin 3, (n i) ^ 2) = 1 →
      let Q := axialQ3 s n
      Matrix.trace Q = 1 ∧
      invU3 Q = (2 / 3 : ℝ) * s ^ 2 ∧
      invV3 Q = (2 / 9 : ℝ) * s ^ 3 ∧
      discUV3 Q = 0 ∧
      threeShapeH Q =
        (s * (2 * s + 1) * (s - 1)) • (rankOneMat n - ((1 : ℝ) / 3) • 1) ∧
      ((s = 0 ∨ s = 1 ∨ s = -1 / 2) → threeShapeH Q = 0) ∧
      (s = 1 / 2 → threeShapeH Q ≠ 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    -- Prove via ℚ arithmetic to avoid Nat subtraction pitfalls!
    have hq : ((Nat.choose (d * (d + 1) / 2 + 1) 2 - nAxiDim d 2 : ℕ) : ℚ) =
        ((d * (d + 1) * (d - 3) * (d + 2) / 12 : ℕ) : ℚ) := by
      have h2dvd : 2 ∣ d * (d + 1) := by
        rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      have h12dvd : 12 ∣ d * (d + 1) * (d - 3) * (d + 2) := by
        obtain ⟨t, rfl⟩ : ∃ t, d = t + 3 := ⟨d - 3, by omega⟩
        simp only [Nat.add_sub_cancel]
        have h4 : 4 ∣ (t + 3) * (t + 4) * t * (t + 5) := by
          rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨(2 * k + 3) * (k + 2) * k * (2 * k + 5), by ring⟩
          · exact ⟨(k + 2) * (2 * k + 5) * (2 * k + 1) * (k + 3), by ring⟩
        have h3 : 3 ∣ (t + 3) * (t + 4) * t * (t + 5) := by
          have := Nat.mod_lt t (by decide : 0 < 3)
          rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h0 | h1 | h2
          · obtain ⟨k, rfl⟩ : ∃ k, t = 3 * k := ⟨t / 3, by omega⟩
            exact ⟨(3 * k + 3) * (3 * k + 4) * k * (3 * k + 5), by ring⟩
          · obtain ⟨k, rfl⟩ : ∃ k, t = 3 * k + 1 := ⟨t / 3, by omega⟩
            exact ⟨(3 * k + 4) * (3 * k + 5) * (3 * k + 1) * (k + 2), by ring⟩
          · obtain ⟨k, rfl⟩ : ∃ k, t = 3 * k + 2 := ⟨t / 3, by omega⟩
            exact ⟨(3 * k + 5) * (k + 2) * (3 * k + 2) * (3 * k + 7), by ring⟩
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 3) h4 h3
      have hch4 : (Nat.choose (d + 3) 4 : ℚ) = (d : ℚ) * ((d : ℚ) + 1) * ((d : ℚ) + 2) * ((d : ℚ) + 3) / 24 := by
        have h4 := Nat.descFactorial_eq_factorial_mul_choose (d + 3) 4
        have hdesc : (d + 3).descFactorial 4 = (d + 3) * (d + 2) * (d + 1) * d := by
          simp [Nat.descFactorial_succ]; ring
        rw [hdesc] at h4
        have h4q : (24 : ℚ) * (Nat.choose (d + 3) 4 : ℚ) = ((d + 3 : ℕ) : ℚ) * ((d + 2 : ℕ) : ℚ) *
            ((d + 1 : ℕ) : ℚ) * (d : ℚ) := by
          exact_mod_cast (show 24 * Nat.choose (d + 3) 4 = (d + 3) * (d + 2) * (d + 1) * d by
            simpa [Nat.factorial] using h4.symm)
        push_cast at h4q
        linarith
      have hch2 : ∀ n : ℕ, 1 ≤ n → (Nat.choose (n + 1) 2 : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
        intro n _
        have h2 := Nat.descFactorial_eq_factorial_mul_choose (n + 1) 2
        have hdesc : (n + 1).descFactorial 2 = (n + 1) * n := by simp [Nat.descFactorial_succ]; ring
        rw [hdesc] at h2
        have h2q : (2 : ℚ) * (Nat.choose (n + 1) 2 : ℚ) = ((n + 1 : ℕ) : ℚ) * (n : ℚ) := by
          exact_mod_cast (show 2 * Nat.choose (n + 1) 2 = (n + 1) * n by
            simpa [Nat.factorial] using h2.symm)
        push_cast at h2q; linarith
      have hnAxi : (nAxiDim d 2 : ℚ) =
          (d : ℚ) * ((d : ℚ) + 1) / 2 +
            (d : ℚ) * ((d : ℚ) + 1) * ((d : ℚ) + 2) * ((d : ℚ) + 3) / 24 := by
        unfold nAxiDim
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.mul_zero, Nat.add_zero, Nat.choose_zero_right, Nat.mul_one]
        have h1 : d + 2 - 1 = d + 1 := by omega
        have h2 : d + 2 * 2 - 1 = d + 3 := by omega
        rw [h1, h2]
        have hsub : 1 + Nat.choose (d + 1) 2 + Nat.choose (d + 3) 4 - 1 =
            Nat.choose (d + 1) 2 + Nat.choose (d + 3) 4 := by omega
        rw [hsub, Nat.cast_add, hch2 d (by omega), hch4]
      have hM : ((d * (d + 1) / 2 : ℕ) : ℚ) = (d : ℚ) * ((d : ℚ) + 1) / 2 := by
        rw [Nat.cast_div h2dvd (by norm_num)]; push_cast; rfl
      have hLHS_ge : nAxiDim d 2 ≤ Nat.choose (d * (d + 1) / 2 + 1) 2 := by
        have hqle : (nAxiDim d 2 : ℚ) ≤ (Nat.choose (d * (d + 1) / 2 + 1) 2 : ℚ) := by
          rw [hnAxi, hch2 (d * (d + 1) / 2) (by
            have : 6 ≤ d * (d + 1) := by nlinarith
            omega), hM]
          have hdq : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
          have hpos : 0 ≤ (d : ℚ) * ((d : ℚ) + 1) * ((d : ℚ) - 3) * ((d : ℚ) + 2) / 12 := by
            have h1 : (0 : ℚ) ≤ (d : ℚ) - 3 := by linarith
            positivity
          have hdiff : ((d : ℚ) * ((d : ℚ) + 1) / 2 * ((d : ℚ) * ((d : ℚ) + 1) / 2 + 1) / 2) -
              ((d : ℚ) * ((d : ℚ) + 1) / 2 +
                (d : ℚ) * ((d : ℚ) + 1) * ((d : ℚ) + 2) * ((d : ℚ) + 3) / 24) =
              (d : ℚ) * ((d : ℚ) + 1) * ((d : ℚ) - 3) * ((d : ℚ) + 2) / 12 := by ring
          linarith
        exact_mod_cast hqle
      rw [Nat.cast_sub hLHS_ge, hch2 (d * (d + 1) / 2) (by
            have : 6 ≤ d * (d + 1) := by nlinarith
            omega), hM, hnAxi, Nat.cast_div h12dvd (by norm_num)]
      have hdm3 : ((d - 3 : ℕ) : ℚ) = (d : ℚ) - 3 := Nat.cast_sub hd
      push_cast
      rw [hdm3]
      ring
    exact_mod_cast hq
  · intro d n hd hn
    dsimp only
    have hdne : (d : ℝ) ≠ 0 := by positivity
    have hdm1 : (d : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hR2' : rankOneMat n * rankOneMat n = rankOneMat n := by
      ext i j
      simp only [Matrix.mul_apply, rankOneMat, Matrix.of_apply]
      calc
        ∑ k : Fin d, (n i * n k) * (n k * n j)
            = n i * n j * ∑ k : Fin d, (n k) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = n i * n j := by rw [hn, mul_one]
    have htrR : Matrix.trace (rankOneMat n) = 1 := by
      simpa [Matrix.trace, rankOneMat, sq] using hn
    have htr1 : Matrix.trace (1 : Matrix (Fin d) (Fin d) ℝ) = (d : ℝ) := by
      simp [Matrix.trace]
    let R := rankOneMat n
    let X0 : Matrix (Fin d) (Fin d) ℝ := R - ((1 : ℝ) / (d : ℝ)) • 1
    have hX02 : X0 * X0 = (1 - 2 / (d : ℝ)) • R + ((1 : ℝ) / (d : ℝ) ^ 2) • 1 := by
      ext i j
      simp only [X0, R, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hR2', Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    have htrX02 : Matrix.trace (X0 * X0) = ((d : ℝ) - 1) / (d : ℝ) := by
      rw [hX02, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrR, htr1]
      simp only [smul_eq_mul]
      field_simp
      ring
    have hX04 : X0 * X0 * X0 * X0 =
        ((1 - 2 / (d : ℝ)) ^ 2 + 2 * (1 - 2 / (d : ℝ)) / (d : ℝ) ^ 2) • R +
        ((1 : ℝ) / (d : ℝ) ^ 4) • 1 := by
      have hassoc : X0 * X0 * X0 * X0 = (X0 * X0) * (X0 * X0) := by rw [Matrix.mul_assoc]
      rw [hassoc, hX02]
      have hRR : R * R = R := hR2'
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          hRR, Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
      ring
    have htrX04 : Matrix.trace (X0 * X0 * X0 * X0) =
        (((d : ℝ) ^ 2 - 3 * (d : ℝ) + 3) / ((d : ℝ) * ((d : ℝ) - 1))) *
          (Matrix.trace (X0 * X0)) ^ 2 := by
      rw [hX04, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrR, htr1, htrX02]
      simp only [smul_eq_mul]
      field_simp
      ring
    exact ⟨htrX02, htrX04⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro s n hn
    dsimp only
    let R := rankOneMat n
    let A : Matrix (Fin 3) (Fin 3) ℝ := R - ((1 : ℝ) / 3) • 1
    have hR2 : R * R = R := by
      ext i j
      simp only [R, Matrix.mul_apply, rankOneMat, Matrix.of_apply]
      calc
        ∑ k : Fin 3, (n i * n k) * (n k * n j)
            = n i * n j * ∑ k : Fin 3, (n k) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = n i * n j := by rw [hn, mul_one]
    have htrR : Matrix.trace R = 1 := by simpa [Matrix.trace, R, rankOneMat, sq] using hn
    have htr1 : Matrix.trace (1 : Matrix (Fin 3) (Fin 3) ℝ) = 3 := by
      simp [Matrix.trace]
    have htrA : Matrix.trace A = 0 := by
      simp only [A, Matrix.trace_sub, Matrix.trace_smul, htrR, htr1, smul_eq_mul]; ring
    have htrQ : Matrix.trace (axialQ3 s n) = 1 := by
      unfold axialQ3
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr1, htrA]
      simp only [smul_eq_mul]; ring
    have hQ0 : tracelessPart (axialQ3 s n) = s • A := by
      unfold tracelessPart
      rw [htrQ]
      unfold axialQ3
      ext i j; simp [A, R]
    have hA2 : A * A = ((1 : ℝ) / 3) • A + ((2 : ℝ) / 9) • 1 := by
      ext i j
      simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hR2, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    have hA3 : A * A * A = ((1 : ℝ) / 3) • A + ((2 : ℝ) / 27) • 1 := by
      rw [hA2]
      ext i j
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hA2,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hU : invU3 (axialQ3 s n) = (2 / 3 : ℝ) * s ^ 2 := by
      unfold invU3
      rw [hQ0, Matrix.smul_mul, Matrix.mul_smul, hA2, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrA, htr1]
      simp only [smul_eq_mul]; ring
    have hV : invV3 (axialQ3 s n) = (2 / 9 : ℝ) * s ^ 3 := by
      unfold invV3
      rw [hQ0]
      have hQ3 : (s • A) * (s • A) * (s • A) = (s ^ 3) • (A * A * A) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1; ring
      rw [hQ3, hA3, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
          htrA, htr1]
      simp only [smul_eq_mul]; ring
    have hdisc : discUV3 (axialQ3 s n) = 0 := by
      unfold discUV3; rw [hU, hV]; ring
    have hQ02_tl : tracelessPart (s • A * (s • A)) = (s ^ 2 / 3) • A := by
      unfold tracelessPart
      rw [Matrix.smul_mul, Matrix.mul_smul, hA2, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrA, htr1]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hH : threeShapeH (axialQ3 s n) = (s * (2 * s + 1) * (s - 1)) • A := by
      unfold threeShapeH
      rw [hU, htrQ, hQ0, hQ02_tl]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hAne : A ≠ 0 := by
      intro h0
      have htrA2 : Matrix.trace (A * A) = 2 / 3 := by
        rw [hA2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrA, htr1]
        simp only [smul_eq_mul]; ring
      rw [h0, Matrix.zero_mul, Matrix.trace_zero] at htrA2
      norm_num at htrA2
    refine ⟨htrQ, hU, hV, hdisc, hH, ?_, ?_⟩
    · rintro (rfl | rfl | rfl) <;> rw [hH] <;> norm_num
    · intro hs; subst hs; rw [hH]
      intro h0
      have hcoeff : ((1 / 2 : ℝ) * (2 * (1 / 2) + 1) * (1 / 2 - 1)) ≠ 0 := by norm_num
      exact hAne ((smul_eq_zero.mp h0).resolve_left hcoeff)

end BTensorMRI
