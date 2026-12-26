/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Tactic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import QatlibQuantumErrorCorrection.Papers.NLTSAnshu23.MainResults.Lemma8.SourceLemma8
public import QatlibQuantumErrorCorrection.Papers.NLTSAnshu23.Complete.QuantumStatesAndFact3

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# ClusteringAndLemma2 — Hamming-Ball Volume, Clusters, Lemma 2, and Property 1

Anshu–Breuckmann–Nirkhe, *NLTS Hamiltonians from good quantum codes*,
fixed arXiv:2206.13228v4 (STOC 2023; v4 dated 2024-12-05).

This module proves from first principles:
1. Exact Hamming-ball volume bound `|B(0, r)| ≤ 2^{2 √p · n}` for all `r ≤ p n`
   and `0 ≤ p ≤ 1/2`.
2. Equivalence-relation clustering of `G_{ε₁}^z` and `G_{ε₁}^x` under Property 1
   (§2, p. 4): pairwise disjoint clusters `B_i^z` with inter-cluster Hamming
   distance `≥ c₂ n` and cluster cardinality `|B_i^z| ≤ 2^{r_x} · 2^{2 √(2 c₁ ε₁) · n}`
   (correcting the typo in the older `SourceLemma2` where `n` sat inside the
   square root and `k` replaced `k - 1`).
3. **Complete Lemma 2 (c002, p. 4)** for ALL pure and mixed quantum states `ρ`:
   under `2 c₁ ε₁ ≤ ((k - 1) / (4 n))²` (`k ≥ 1`), either `∀ i, D_z(B_i^z) < 99/100`
   or `∀ j, D_x(B_j^x) < 99/100`.
4. **Greedy 2-way cluster bipartition (p. 5, Footnote 1)**: produces disjoint
   unions `S₁, S₂` of clusters separated by Hamming distance `≥ c₂ n`, each
   carrying mass `≥ 1/400`.
5. **Complete Property 1 from expansion on minimal representatives (c005, §3 p. 6)**
   covering ALL `y ∈ G_δ^z` and `y ∈ G_δ^x` for ALL `0 ≤ δ < δ₀` (including `δ = 0`,
   which also yields linear quantum distance `d ≥ c₂ n` as noted in Footnote 3).
-/

noncomputable section

open scoped BigOperators Classical
open Matrix Qatlib.Papers.NLTSAnshu23.MainResults.Model
open Qatlib.Papers.NLTSAnshu23.MainResults.Lemma8

namespace Qatlib.Papers.NLTSAnshu23.Complete

/-! ## Hamming weight arithmetic over `𝔽₂^n` -/

theorem bitString_add_self {n : ℕ} (x : BitString n) : x + x = 0 := by
  ext i
  exact (by decide : ∀ b : ZMod 2, b + b = 0) (x i)

theorem bitString_add_cancel_right {n : ℕ} (x y : BitString n) : x + y + y = x := by
  rw [add_assoc, bitString_add_self, add_zero]

theorem hammingWeight_zero (n : ℕ) : hammingWeight (0 : BitString n) = 0 := by
  simp [hammingWeight]

theorem hammingWeight_add_le {n : ℕ} (x y : BitString n) :
    hammingWeight (x + y) ≤ hammingWeight x + hammingWeight y := by
  unfold hammingWeight
  calc (Finset.univ.filter fun i => (x + y) i ≠ 0).card
      ≤ ((Finset.univ.filter fun i => x i ≠ 0) ∪ (Finset.univ.filter fun i => y i ≠ 0)).card := by
        refine Finset.card_le_card fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
          Finset.mem_union] at hi ⊢
        by_contra h
        push Not at h
        rw [h.1, h.2, add_zero] at hi
        exact hi rfl
    _ ≤ (Finset.univ.filter fun i => x i ≠ 0).card + (Finset.univ.filter fun i => y i ≠ 0).card :=
        Finset.card_union_le _ _

theorem syndromeWeight_add_le {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (x y : BitString n) :
    syndromeWeight H (x + y) ≤ syndromeWeight H x + syndromeWeight H y := by
  unfold syndromeWeight
  rw [Matrix.mulVec_add]
  exact hammingWeight_add_le _ _

/-! ## Hamming ball cardinality and binary entropy square-root bound -/

/-- The Hamming ball `{ x ∈ 𝔽₂^n : |x| ≤ r }`. -/
def hammingBall (n r : ℕ) : Finset (BitString n) :=
  Finset.univ.filter fun x => hammingWeight x ≤ r

theorem hammingBall_card_eq_sum_choose (n r : ℕ) :
    (hammingBall n r).card = ∑ j ∈ Finset.range (r + 1), Nat.choose n j := by
  have hpart : (hammingBall n r).card =
      ∑ j ∈ Finset.range (r + 1), (Finset.univ.filter fun x : BitString n => hammingWeight x = j).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · intro h; exact ⟨hammingWeight x, Nat.lt_succ_of_le h, rfl⟩
      · rintro ⟨j, hj, hEq⟩; omega
    · intro i _ j _ hij
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hi hj
      have h1 := (Finset.mem_filter.mp hi).2
      have h2 := (Finset.mem_filter.mp hj).2
      exact hij (h1.symm.trans h2)
  rw [hpart]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- Bijection between weight-`j` bit strings and `j`-element subsets of `Fin n`:
  have hbij : (Finset.univ.filter fun x : BitString n => hammingWeight x = j).card =
      (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter fun i => x i ≠ 0) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingWeight] at hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx⟩
    · intro x₁ _ x₂ _ hEq
      ext i
      have hi : x₁ i ≠ 0 ↔ x₂ i ≠ 0 := by
        have := Finset.ext_iff.mp hEq i
        simpa using this
      have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := fun b => by fin_cases b <;> simp
      rcases h01 (x₁ i) with h1 | h1 <;> rcases h01 (x₂ i) with h2 | h2 <;> simp_all
    · intro S hS
      obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hS
      let x : BitString n := fun i => if i ∈ S then 1 else 0
      have hsupp : (Finset.univ.filter fun i => x i ≠ 0) = S := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
        split_ifs with h <;> simp [h]
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hammingWeight, hsupp, hScard]⟩, hsupp⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Elementary binary-entropy upper bound: for all `0 < p ≤ 1/2`,
`-p ln p - (1 - p) ln(1 - p) ≤ 2 √p ln 2`. -/
theorem binary_entropy_le_two_sqrt {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) :
    -p * Real.log p - (1 - p) * Real.log (1 - p) ≤ 2 * Real.sqrt p * Real.log 2 := by
  have h1mp : 0 < 1 - p := by linarith
  -- Part 1: `-(1 - p) * log (1 - p) ≤ p` via `log ((1 - p)⁻¹) ≤ (1 - p)⁻¹ - 1`:
  have hpart1 : -(1 - p) * Real.log (1 - p) ≤ p := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mp)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt h1mp)
    have hcancel : (1 - p) * ((1 - p)⁻¹ - 1) = p := by
      field_simp [ne_of_gt h1mp]; ring
    linarith
  -- Part 2: `p - p * log p = 2 √p · (√p (1/2 - log √p)) ≤ 2 √p · e^{-1/2}`:
  let x : ℝ := Real.sqrt p
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hp0
  have hx_sq : x * x = p := Real.mul_self_sqrt (le_of_lt hp0)
  have hlogp : Real.log p = 2 * Real.log x := by
    rw [← hx_sq, Real.log_mul (ne_of_gt hx_pos) (ne_of_gt hx_pos)]; ring
  have hpart2 : x * (1 / 2 - Real.log x) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have hpos : 0 < Real.exp (-(1 / 2 : ℝ)) / x := div_pos (Real.exp_pos _) hx_pos
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hx_pos), Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hx_pos)
    have hcancel : x * (Real.exp (-(1 / 2 : ℝ)) / x - 1) = Real.exp (-(1 / 2 : ℝ)) - x := by
      field_simp [ne_of_gt hx_pos]
    linarith
  -- Part 3: `e^{-1/2} ≤ 2/3 < log 2`:
  have hexp_le : Real.exp (-(1 / 2 : ℝ)) ≤ Real.log 2 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      rw [Real.exp_neg]
      have hpos32 : (0 : ℝ) < 3 / 2 := by norm_num
      have := inv_anti₀ hpos32 h1
      linarith
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    linarith
  have hcomb : -p * Real.log p + p = 2 * x * (x * (1 / 2 - Real.log x)) := by
    rw [hlogp, ← hx_sq]; ring
  have hmul2 : 2 * x * (x * (1 / 2 - Real.log x)) ≤ 2 * x * Real.log 2 :=
    mul_le_mul_of_nonneg_left (le_trans hpart2 hexp_le) (by positivity)
  linarith

/-- **Exact Hamming-ball volume bound (p. 4)**:
For ALL `n, r : ℕ` and ALL `0 ≤ p ≤ 1/2` with `(r : ℝ) ≤ p * n`,
`|(hammingBall n r)| ≤ 2^{2 √p · n}`. -/
theorem hammingBall_card_le_two_pow_sqrt {n r : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp12 : p ≤ 1 / 2) (hr : (r : ℝ) ≤ p * (n : ℝ)) :
    ((hammingBall n r).card : ℝ) ≤ (2 : ℝ) ^ (2 * Real.sqrt p * (n : ℝ)) := by
  by_cases hp_eq : p = 0
  · subst hp_eq
    have hr0 : r = 0 := by
      have : (r : ℝ) ≤ 0 := by simpa using hr
      exact_mod_cast le_antisymm this (Nat.cast_nonneg r)
    subst hr0
    rw [hammingBall_card_eq_sum_choose]
    simp
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_eq)
    have h1mp : 0 < 1 - p := by linarith
    have hratio_pos : 0 < p / (1 - p) := div_pos hp_pos h1mp
    have hratio_le1 : p / (1 - p) ≤ 1 := (div_le_one h1mp).mpr (by linarith)
    have hr_le_n : r ≤ n := by
      have h1 : (r : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast h1
    -- Chernoff bound: `(∑_{j ≤ r} C(n, j)) * p^r * (1 - p)^(n - r) ≤ (p + (1 - p))^n = 1`:
    have hchernoff : ((hammingBall n r).card : ℝ) * (p ^ r * (1 - p) ^ (n - r)) ≤ 1 := by
      rw [hammingBall_card_eq_sum_choose, Nat.cast_sum, Finset.sum_mul]
      calc ∑ j ∈ Finset.range (r + 1), (Nat.choose n j : ℝ) * (p ^ r * (1 - p) ^ (n - r))
          ≤ ∑ j ∈ Finset.range (r + 1), (Nat.choose n j : ℝ) * (p ^ j * (1 - p) ^ (n - j)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hpow_le : (p / (1 - p)) ^ (r - j) ≤ 1 := pow_le_one₀ (le_of_lt hratio_pos) hratio_le1
            have hrew : p ^ r * (1 - p) ^ (n - r) =
                (p / (1 - p)) ^ (r - j) * (p ^ j * (1 - p) ^ (n - j)) := by
              have hpr : p ^ r = p ^ (r - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hjr]
              have h1m : (1 - p) ^ (n - j) = (1 - p) ^ (r - j) * (1 - p) ^ (n - r) := by
                rw [← pow_add]; congr 1; omega
              rw [div_pow, hpr, h1m]
              field_simp [ne_of_gt (pow_pos h1mp (r - j))]
            rw [hrew]
            exact mul_le_of_le_one_left (by positivity) hpow_le
        _ ≤ ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * (p ^ j * (1 - p) ^ (n - j)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ hr_le_n))
              (fun j _ _ => by positivity)
        _ = (p + (1 - p)) ^ n := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = 1 := by simp
    -- Lower-bound `p^r * (1 - p)^(n - r) ≥ exp(-n * H_e(p))`:
    have hexp_lb : Real.exp (-(n : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p))) ≤
        p ^ r * (1 - p) ^ (n - r) := by
      have hfactor : Real.exp (-(n : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p))) =
          (p / (1 - p)) ^ (p * (n : ℝ)) * (1 - p) ^ (n : ℝ) := by
        rw [Real.rpow_def_of_pos hratio_pos, Real.rpow_def_of_pos h1mp, ← Real.exp_add,
          Real.log_div (ne_of_gt hp_pos) (ne_of_gt h1mp)]
        congr 1; ring
      have hpow_eq : p ^ r * (1 - p) ^ (n - r) =
          (p / (1 - p)) ^ (r : ℝ) * (1 - p) ^ (n : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_natCast, div_pow]
        have h1m : (1 - p) ^ n = (1 - p) ^ r * (1 - p) ^ (n - r) := by
          rw [← pow_add, Nat.add_sub_of_le hr_le_n]
        rw [h1m]
        field_simp [ne_of_gt (pow_pos h1mp r)]
      rw [hfactor, hpow_eq]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt h1mp) _)
      exact Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 hr
    have hcard_exp : ((hammingBall n r).card : ℝ) ≤
        Real.exp ((n : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p))) := by
      have h1 : ((hammingBall n r).card : ℝ) *
          Real.exp (-(n : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p))) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left hexp_lb (Nat.cast_nonneg _)) hchernoff
      have h2 := mul_le_mul_of_nonneg_right h1
        (le_of_lt (Real.exp_pos ((n : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p)))))
      rw [mul_assoc, ← Real.exp_add, one_mul] at h2
      have hzero : -(n : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p)) +
          (n : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p)) = 0 := by ring
      rw [hzero, Real.exp_zero, mul_one] at h2
      exact h2
    calc ((hammingBall n r).card : ℝ)
        ≤ Real.exp ((n : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p))) := hcard_exp
      _ ≤ Real.exp ((n : ℝ) * (2 * Real.sqrt p * Real.log 2)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (binary_entropy_le_two_sqrt hp_pos hp12) (Nat.cast_nonneg n))
      _ = (2 : ℝ) ^ (2 * Real.sqrt p * (n : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring

/-! ## Property-1 Equivalence Classes (Clusters) on `G_{ε₁}^z` and `G_{ε₁}^x` -/

/-- The `Z`-side clustering relation `x ∼ y` iff `|x + y|_{C_x^⊥} ≤ 2 c₁ ε₁ n` (§2, p. 4). -/
def closeRelZ {n k : ℕ} (code : CssCode n k) (c₁ ε₁ : ℝ) (x y : BitString n) : Prop :=
  IsCloseTo code.Cxperp (x + y) (2 * c₁ * ε₁ * (n : ℝ))

/-- The `X`-side clustering relation `x ∼ y` iff `|x + y|_{C_z^⊥} ≤ 2 c₁ ε₁ n` (§2, p. 4). -/
def closeRelX {n k : ℕ} (code : CssCode n k) (c₁ ε₁ : ℝ) (x y : BitString n) : Prop :=
  IsCloseTo code.Czperp (x + y) (2 * c₁ * ε₁ * (n : ℝ))

/-- Generic Property-1 cluster partition on one side (`Z` or `X`). -/
def clustersSide {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (C : BinaryCode n)
    (c₁ ε₁ : ℝ) : Finset (Finset (BitString n)) :=
  let G : Finset (BitString n) :=
    Finset.univ.filter fun y => (syndromeWeight H y : ℝ) ≤ ε₁ * (m : ℝ)
  G.image fun x => G.filter fun y => IsCloseTo C (x + y) (2 * c₁ * ε₁ * (n : ℝ))

/-- The finite collection of `Z`-clusters `{ B_i^z }` partitioning `G_{ε₁}^z`. -/
def clustersZ {n k : ℕ} (code : CssCode n k) (c₁ ε₁ : ℝ) : Finset (Finset (BitString n)) :=
  clustersSide code.Hz code.Cxperp c₁ ε₁

/-- The finite collection of `X`-clusters `{ B_j^x }` partitioning `G_{ε₁}^x`. -/
def clustersX {n k : ℕ} (code : CssCode n k) (c₁ ε₁ : ℝ) : Finset (Finset (BitString n)) :=
  clustersSide code.Hx code.Czperp c₁ ε₁

/-- Helper proving equivalence-class partitioning, inter-cluster Hamming distance `≥ c₂ n`,
and cluster cardinality bound on one side (`Z` or `X`). -/
private theorem clusters_properties_side {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (C : BinaryCode n)
    {δ₀ c₁ c₂ ε₁ : ℝ}
    (hprop : ∀ δ : ℝ, 0 ≤ δ → δ < δ₀ →
      ∀ y : BitString n, (hammingWeight (H *ᵥ y) : ℝ) ≤ δ * (m : ℝ) →
        IsCloseTo C y (c₁ * δ * (n : ℝ)) ∨ IsFarFrom C y (c₂ * (n : ℝ)))
    (hc₁ : 0 ≤ c₁) (hε₁ : 0 ≤ ε₁) (h2ε₁ : 2 * ε₁ < δ₀)
    (hgap : 4 * c₁ * ε₁ < c₂) :
    -- (1) Union is `G`
    ((clustersSide H C c₁ ε₁).biUnion id =
      Finset.univ.filter fun y => (syndromeWeight H y : ℝ) ≤ ε₁ * (m : ℝ)) ∧
    -- (2) Distinct clusters are disjoint and separated by Hamming distance `≥ c₂ n`
    (∀ B₁ ∈ clustersSide H C c₁ ε₁, ∀ B₂ ∈ clustersSide H C c₁ ε₁, B₁ ≠ B₂ →
      Disjoint B₁ B₂ ∧ ∀ x ∈ B₁, ∀ y ∈ B₂, c₂ * (n : ℝ) ≤ (hammingWeight (x + y) : ℝ)) ∧
    -- (3) Cluster cardinality bound (assuming `2 c₁ ε₁ ≤ 1/2`):
    (2 * c₁ * ε₁ ≤ 1 / 2 →
      ∀ B ∈ clustersSide H C c₁ ε₁, (B.card : ℝ) ≤
        (2 : ℝ) ^ (Module.finrank (ZMod 2) C) * (2 : ℝ) ^ (2 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ))) := by
  let G : Finset (BitString n) :=
    Finset.univ.filter fun y => (syndromeWeight H y : ℝ) ≤ ε₁ * (m : ℝ)
  let R : BitString n → BitString n → Prop := fun x y => IsCloseTo C (x + y) (2 * c₁ * ε₁ * (n : ℝ))
  have h𝒞 : clustersSide H C c₁ ε₁ = G.image fun x => G.filter fun y => R x y := rfl
  rw [h𝒞]
  have hR_refl : ∀ x, R x x := fun x =>
    ⟨0, C.zero_mem, by simp only [bitString_add_self, add_zero, hammingWeight_zero, Nat.cast_zero]; positivity⟩
  have hR_symm : ∀ x y, R x y → R y x := fun x y h => by
    simpa [R, add_comm] using h
  have hR_trans : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, R x y → R y z → R x z := by
    intro x hx y _ z hz ⟨s₁, hs₁, h1⟩ ⟨s₂, hs₂, h2⟩
    have hx_sy : (hammingWeight (H *ᵥ x) : ℝ) ≤ ε₁ * (m : ℝ) := (Finset.mem_filter.mp hx).2
    have hz_sy : (hammingWeight (H *ᵥ z) : ℝ) ≤ ε₁ * (m : ℝ) := (Finset.mem_filter.mp hz).2
    have hxz_sy : (hammingWeight (H *ᵥ (x + z)) : ℝ) ≤ (2 * ε₁) * (m : ℝ) := by
      have hle : (syndromeWeight H (x + z) : ℝ) ≤ (syndromeWeight H x : ℝ) + (syndromeWeight H z : ℝ) := by
        exact_mod_cast syndromeWeight_add_le H x z
      dsimp [syndromeWeight] at hle
      linarith
    have htri : (hammingWeight (x + z + (s₁ + s₂)) : ℝ) ≤ 4 * c₁ * ε₁ * (n : ℝ) := by
      have hrew : x + z + (s₁ + s₂) = (x + y + s₁) + (y + z + s₂) := by
        ext i
        exact (by decide : ∀ a b c d e : ZMod 2, a + c + (d + e) = a + b + d + (b + c + e))
          (x i) (y i) (z i) (s₁ i) (s₂ i)
      rw [hrew]
      have hle : (hammingWeight ((x + y + s₁) + (y + z + s₂)) : ℝ) ≤
          (hammingWeight (x + y + s₁) : ℝ) + (hammingWeight (y + z + s₂) : ℝ) := by
        exact_mod_cast hammingWeight_add_le _ _
      linarith
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨0, C.zero_mem, by simp [hammingWeight]⟩
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rcases hprop (2 * ε₁) (by linarith) h2ε₁ (x + z) hxz_sy with hclose | hfar
      · simpa [R, mul_assoc, mul_left_comm, mul_comm] using hclose
      · exfalso
        have hfar_s := hfar (s₁ + s₂) (C.add_mem hs₁ hs₂)
        have hlt : 4 * c₁ * ε₁ * (n : ℝ) < c₂ * (n : ℝ) := mul_lt_mul_of_pos_right hgap hn_pos
        linarith
  have hclass_eq : ∀ x ∈ G, ∀ y ∈ G, R x y →
      G.filter (fun z => R x z) = G.filter (fun z => R y z) := by
    intro x hx y hy hxy
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, hR_trans y hy x hx z hz (hR_symm x y hxy) hxz⟩,
           fun ⟨hz, hyz⟩ => ⟨hz, hR_trans x hx y hy z hz hxy hyz⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · ext y
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, _, rfl⟩, hy⟩; exact (Finset.mem_filter.mp hy).1
    · intro hy; exact ⟨G.filter (fun z => R y z), ⟨y, hy, rfl⟩, Finset.mem_filter.mpr ⟨hy, hR_refl y⟩⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hB₂
    have hnotR : ∀ x ∈ G.filter (fun z => R x₁ z), ∀ y ∈ G.filter (fun z => R x₂ z), ¬ R x y := by
      intro x hx y hy hxy
      obtain ⟨hxG, h1x⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyG, h2y⟩ := Finset.mem_filter.mp hy
      have h12 : R x₁ x₂ :=
        hR_trans x₁ hx₁ x hxG x₂ hx₂ h1x (hR_trans x hxG y hyG x₂ hx₂ hxy (hR_symm x₂ y h2y))
      exact hne (hclass_eq x₁ hx₁ x₂ hx₂ h12)
    refine ⟨Finset.disjoint_left.mpr fun x hx1 hx2 => hnotR x hx1 x hx2 (hR_refl x), ?_⟩
    intro x hx y hy
    have hno := hnotR x hx y hy
    have hxG := (Finset.mem_filter.mp hx).1
    have hyG := (Finset.mem_filter.mp hy).1
    have hxy_sy : (hammingWeight (H *ᵥ (x + y)) : ℝ) ≤ (2 * ε₁) * (m : ℝ) := by
      have hle : (syndromeWeight H (x + y) : ℝ) ≤ (syndromeWeight H x : ℝ) + (syndromeWeight H y : ℝ) := by
        exact_mod_cast syndromeWeight_add_le H x y
      have hx_s : (hammingWeight (H *ᵥ x) : ℝ) ≤ ε₁ * (m : ℝ) := (Finset.mem_filter.mp hxG).2
      have hy_s : (hammingWeight (H *ᵥ y) : ℝ) ≤ ε₁ * (m : ℝ) := (Finset.mem_filter.mp hyG).2
      dsimp [syndromeWeight] at hle
      linarith
    rcases hprop (2 * ε₁) (by linarith) h2ε₁ (x + y) hxy_sy with hclose | hfar
    · exfalso
      apply hno
      simpa [R, mul_assoc, mul_left_comm, mul_comm] using hclose
    · have := hfar 0 C.zero_mem
      simpa using this
  · intro hp12 B hB
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hB
    let r : ℕ := Nat.floor (2 * c₁ * ε₁ * (n : ℝ))
    let Cfin : Finset (BitString n) := Finset.univ.filter fun s => s ∈ C
    -- Every `y ∈ B` equals `x₀ + s + e` with `s ∈ C` and `e ∈ hammingBall n r`:
    have hsub : (G.filter fun y => R x₀ y) ⊆
        (Cfin ×ˢ hammingBall n r).image fun p => x₀ + p.1 + p.2 := by
      intro y hy
      obtain ⟨_, ⟨s, hsC, hwt⟩⟩ := Finset.mem_filter.mp hy
      let e : BitString n := x₀ + y + s
      have he_ball : e ∈ hammingBall n r := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact Nat.le_floor hwt
      refine Finset.mem_image.mpr ⟨(s, e), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsC⟩, he_ball⟩, ?_⟩
      ext i
      exact (by decide : ∀ a b c : ZMod 2, a + c + (a + b + c) = b) (x₀ i) (y i) (s i)
    have hcard_le : (G.filter fun y => R x₀ y).card ≤ Cfin.card * (hammingBall n r).card := by
      calc (G.filter fun y => R x₀ y).card
          ≤ ((Cfin ×ˢ hammingBall n r).image fun p => x₀ + p.1 + p.2).card := Finset.card_le_card hsub
        _ ≤ (Cfin ×ˢ hammingBall n r).card := Finset.card_image_le
        _ = Cfin.card * (hammingBall n r).card := Finset.card_product _ _
    have hCfin_card : Cfin.card = 2 ^ Module.finrank (ZMod 2) C := by
      have h1 : Cfin.card = Fintype.card C := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun a => ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
            invFun := fun a => ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := C), ZMod.card]
    have hr_le : (r : ℝ) ≤ (2 * c₁ * ε₁) * (n : ℝ) := Nat.floor_le (by positivity)
    have hball := hammingBall_card_le_two_pow_sqrt (by positivity) hp12 hr_le
    have hcast : ((G.filter fun y => R x₀ y).card : ℝ) ≤ (Cfin.card : ℝ) * ((hammingBall n r).card : ℝ) := by
      exact_mod_cast hcard_le
    rw [hCfin_card] at hcast
    push_cast at hcast
    exact le_trans hcast (mul_le_mul_of_nonneg_left hball (by positivity))

/-- `Z`-cluster partition, inter-cluster Hamming distance `≥ c₂ n`, and cardinality bound. -/
theorem clustersZ_properties {n k : ℕ} (code : CssCode n k)
    {δ₀ c₁ c₂ ε₁ : ℝ} (hprop : code.HasProperty1 δ₀ c₁ c₂)
    (hc₁ : 0 ≤ c₁) (hε₁ : 0 ≤ ε₁) (h2ε₁ : 2 * ε₁ < δ₀) (hgap : 4 * c₁ * ε₁ < c₂) :
    ((clustersZ code c₁ ε₁).biUnion id = approxCodewordsZ code ε₁) ∧
    (∀ B₁ ∈ clustersZ code c₁ ε₁, ∀ B₂ ∈ clustersZ code c₁ ε₁, B₁ ≠ B₂ →
      Disjoint B₁ B₂ ∧ ∀ x ∈ B₁, ∀ y ∈ B₂, c₂ * (n : ℝ) ≤ (hammingWeight (x + y) : ℝ)) ∧
    (2 * c₁ * ε₁ ≤ 1 / 2 →
      ∀ B ∈ clustersZ code c₁ ε₁, (B.card : ℝ) ≤
        (2 : ℝ) ^ (Module.finrank (ZMod 2) code.Cxperp) *
          (2 : ℝ) ^ (2 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ))) :=
  clusters_properties_side code.Hz code.Cxperp
    (fun δ h0 hlt => (hprop δ h0 hlt).1) hc₁ hε₁ h2ε₁ hgap

/-- `X`-cluster partition, inter-cluster Hamming distance `≥ c₂ n`, and cardinality bound. -/
theorem clustersX_properties {n k : ℕ} (code : CssCode n k)
    {δ₀ c₁ c₂ ε₁ : ℝ} (hprop : code.HasProperty1 δ₀ c₁ c₂)
    (hc₁ : 0 ≤ c₁) (hε₁ : 0 ≤ ε₁) (h2ε₁ : 2 * ε₁ < δ₀) (hgap : 4 * c₁ * ε₁ < c₂) :
    ((clustersX code c₁ ε₁).biUnion id = approxCodewordsX code ε₁) ∧
    (∀ B₁ ∈ clustersX code c₁ ε₁, ∀ B₂ ∈ clustersX code c₁ ε₁, B₁ ≠ B₂ →
      Disjoint B₁ B₂ ∧ ∀ x ∈ B₁, ∀ y ∈ B₂, c₂ * (n : ℝ) ≤ (hammingWeight (x + y) : ℝ)) ∧
    (2 * c₁ * ε₁ ≤ 1 / 2 →
      ∀ B ∈ clustersX code c₁ ε₁, (B.card : ℝ) ≤
        (2 : ℝ) ^ (Module.finrank (ZMod 2) code.Czperp) *
          (2 : ℝ) ^ (2 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ))) :=
  clusters_properties_side code.Hx code.Czperp
    (fun δ h0 hlt => (hprop δ h0 hlt).2) hc₁ hε₁ h2ε₁ hgap

/-! ## Complete Lemma 2 (c002, p. 4) -/

/-- **Lemma 2 (arXiv:2206.13228v4, p. 4, c002)** for ALL pure and mixed quantum
states `ρ : DensityMatrix n` and the actual Property-1 clusters `B_i^z`, `B_j^x`:
For `k ≥ 1`, `r_x + r_z + k = n`, and `2 c₁ ε₁ ≤ ((k - 1) / (4 n))²`,
either `∀ B ∈ clustersZ, D_z(B) < 99/100` or `∀ B' ∈ clustersX, D_x(B') < 99/100`! -/
theorem lemma2_complete {n k : ℕ} (code : CssCode n k) (ρ : DensityMatrix n)
    {δ₀ c₁ c₂ ε₁ : ℝ}
    (hk : 1 ≤ k)
    (hdim : Module.finrank (ZMod 2) code.Cxperp + Module.finrank (ZMod 2) code.Czperp + k = n)
    (hprop : code.HasProperty1 δ₀ c₁ c₂)
    (hc₁ : 0 ≤ c₁) (hε₁ : 0 ≤ ε₁) (h2ε₁ : 2 * ε₁ < δ₀) (hgap : 4 * c₁ * ε₁ < c₂)
    (hbound : 2 * c₁ * ε₁ ≤ (((k : ℝ) - 1) / (4 * (n : ℝ))) ^ 2) :
    (∀ B ∈ clustersZ code c₁ ε₁, (distZ ρ).mass B < 99 / 100) ∨
    (∀ B' ∈ clustersX code c₁ ε₁, (distX ρ).mass B' < 99 / 100) := by
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hk_le_n : k ≤ n := by omega
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsqrt_le : 4 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ) ≤ (k : ℝ) - 1 := by
    have h1 : Real.sqrt (2 * c₁ * ε₁) ≤ ((k : ℝ) - 1) / (4 * (n : ℝ)) := by
      have hle := Real.sqrt_le_sqrt hbound
      rwa [Real.sqrt_sq (div_nonneg hk1_nn (by positivity))] at hle
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
    have hcancel : ((k : ℝ) - 1) / (4 * (n : ℝ)) * (4 * (n : ℝ)) = (k : ℝ) - 1 := by
      field_simp [ne_of_gt hn_pos]
    linarith
  have hp12 : 2 * c₁ * ε₁ ≤ 1 / 2 := by
    have hkn : ((k : ℝ) - 1) / (4 * (n : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
      linarith
    have hsq : (((k : ℝ) - 1) / (4 * (n : ℝ))) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hk1_nn (by positivity)) hkn 2
    linarith
  by_contra hboth
  push Not at hboth
  obtain ⟨⟨B, hB, hBz⟩, ⟨B', hB', hBx⟩⟩ := hboth
  have hcardZ := (clustersZ_properties code hprop hc₁ hε₁ h2ε₁ hgap).2.2 hp12 B hB
  have hcardX := (clustersX_properties code hprop hc₁ hε₁ h2ε₁ hgap).2.2 hp12 B' hB'
  have hf3 := fact3_density ρ B B'
  -- Bound `2 * √(1 - D_z(B)) ≤ 1/5`:
  have hsqrt_mass : 2 * Real.sqrt (1 - (distZ ρ).mass B) ≤ 1 / 5 := by
    have h1 : 1 - (distZ ρ).mass B ≤ (1 / 10 : ℝ) ^ 2 := by linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)] at h2
    linarith
  -- Bound `|B| * |B'| / 2^n ≤ 2^{-k + 4 √(2 c₁ ε₁) n} ≤ 2^{-1} = 1/2`:
  have hprod : (B.card : ℝ) * (B'.card : ℝ) / (2 : ℝ) ^ n ≤ 1 / 2 := by
    set rx := Module.finrank (ZMod 2) code.Cxperp
    set rz := Module.finrank (ZMod 2) code.Czperp
    have hmul : (B.card : ℝ) * (B'.card : ℝ) ≤
        ((2 : ℝ) ^ rx * (2 : ℝ) ^ (2 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ))) *
        ((2 : ℝ) ^ rz * (2 : ℝ) ^ (2 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ))) :=
      mul_le_mul hcardZ hcardX (Nat.cast_nonneg _) (by positivity)
    have hcombine :
        ((2 : ℝ) ^ rx * (2 : ℝ) ^ (2 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ))) *
        ((2 : ℝ) ^ rz * (2 : ℝ) ^ (2 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ))) / (2 : ℝ) ^ n =
        (2 : ℝ) ^ (-(k : ℝ) + 4 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ)) := by
      have h2pos : (0 : ℝ) < 2 := by norm_num
      rw [← Real.rpow_natCast 2 rx, ← Real.rpow_natCast 2 rz, ← Real.rpow_natCast 2 n]
      calc ((2 : ℝ) ^ (rx : ℝ) * (2 : ℝ) ^ (2 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ))) *
            ((2 : ℝ) ^ (rz : ℝ) * (2 : ℝ) ^ (2 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ))) /
              (2 : ℝ) ^ (n : ℝ)
          = (2 : ℝ) ^ ((rx : ℝ) + (rz : ℝ) + 4 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ)) /
              (2 : ℝ) ^ (n : ℝ) := by
            rw [mul_mul_mul_comm, ← Real.rpow_add h2pos, ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
            congr 2; ring
        _ = (2 : ℝ) ^ ((rx : ℝ) + (rz : ℝ) + 4 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ) - (n : ℝ)) :=
            (Real.rpow_sub h2pos _ _).symm
        _ = (2 : ℝ) ^ (-(k : ℝ) + 4 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ)) := by
            have hdimR : (rx : ℝ) + (rz : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast hdim
            congr 1; linarith
    have hexp_le : (2 : ℝ) ^ (-(k : ℝ) + 4 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    have hhalf : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
    calc (B.card : ℝ) * (B'.card : ℝ) / (2 : ℝ) ^ n
        ≤ ((2 : ℝ) ^ rx * (2 : ℝ) ^ (2 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ))) *
          ((2 : ℝ) ^ rz * (2 : ℝ) ^ (2 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ))) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hmul (by positivity)
      _ = (2 : ℝ) ^ (-(k : ℝ) + 4 * Real.sqrt (2 * c₁ * ε₁) * (n : ℝ)) := hcombine
      _ ≤ 1 / 2 := hhalf ▸ hexp_le
  -- `99/100 ≤ D_x(B') ≤ 1/5 + 1/2 = 7/10`, contradiction!
  linarith

/-! ## Greedy 2-Way Partition of Clusters (p. 5, Footnote 1) -/

/-- **Greedy cluster bipartition (p. 5, Footnote 1)**:
Given pairwise disjoint sets `𝒞` whose union has mass `≥ 199/200` under a
probability distribution `D`, with every `B ∈ 𝒞` having mass `< 99/100`, there
exist disjoint subcollections `M, M' ⊆ 𝒞` such that `S₁ = ⋃_{B ∈ M} B` and
`S₂ = ⋃_{B ∈ M'} B` each carry mass `≥ 1/400`! -/
theorem greedy_cluster_bipartition {n : ℕ} (D : Distribution n) (_hD : D.IsProbability)
    (𝒞 : Finset (Finset (BitString n)))
    (hdisj : (𝒞 : Set (Finset (BitString n))).PairwiseDisjoint id)
    (htot : (199 : ℝ) / 200 ≤ D.mass (𝒞.biUnion id))
    (hsmall : ∀ B ∈ 𝒞, D.mass B < 99 / 100) :
    ∃ M M' : Finset (Finset (BitString n)),
      M ⊆ 𝒞 ∧ M' ⊆ 𝒞 ∧ Disjoint M M' ∧
      (1 : ℝ) / 400 ≤ D.mass (M.biUnion id) ∧
      (1 : ℝ) / 400 ≤ D.mass (M'.biUnion id) := by
  -- Induction on finite subsets to find a subset `M ⊆ 𝒞` with `1/400 ≤ D.mass (M.biUnion id) ≤ 397/400`:
  have hsum_biUnion : ∀ A : Finset (Finset (BitString n)), A ⊆ 𝒞 →
      D.mass (A.biUnion id) = ∑ B ∈ A, D.mass B := fun A hA => by
    simp only [Distribution.mass]
    exact Finset.sum_biUnion (hdisj.subset hA)
  have hex_M : ∀ A : Finset (Finset (BitString n)), A ⊆ 𝒞 →
      (1 : ℝ) / 400 ≤ ∑ B ∈ A, D.mass B →
      ∃ M ⊆ A, (1 : ℝ) / 400 ≤ (∑ B ∈ M, D.mass B) ∧ (∑ B ∈ M, D.mass B) < 397 / 400 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _ hge; simp at hge; linarith
    | @insert B₀ A' hnot ih =>
      intro hsub hge
      have hA'_sub : A' ⊆ 𝒞 := Finset.Subset.trans (Finset.subset_insert B₀ A') hsub
      by_cases hA' : (1 : ℝ) / 400 ≤ ∑ B ∈ A', D.mass B
      · obtain ⟨M, hMA', hlo, hhi⟩ := ih hA'_sub hA'
        exact ⟨M, Finset.Subset.trans hMA' (Finset.subset_insert B₀ A'), hlo, hhi⟩
      · refine ⟨insert B₀ A', Finset.Subset.refl _, hge, ?_⟩
        rw [Finset.sum_insert hnot]
        have hB₀ : D.mass B₀ < 99 / 100 := hsmall B₀ (hsub (Finset.mem_insert_self B₀ A'))
        have hA'lt : ∑ B ∈ A', D.mass B < 1 / 400 := lt_of_not_ge hA'
        linarith
  have htot_sum : (199 : ℝ) / 200 ≤ ∑ B ∈ 𝒞, D.mass B := by
    rwa [← hsum_biUnion 𝒞 (Finset.Subset.refl _)]
  obtain ⟨M, hM_sub, hM_lo, hM_hi⟩ := hex_M 𝒞 (Finset.Subset.refl _) (by linarith)
  let M' := 𝒞 \ M
  have hM'_sub : M' ⊆ 𝒞 := Finset.sdiff_subset
  have hMM'_disj : Disjoint M M' := disjoint_sdiff_self_right
  have hsplit : (∑ B ∈ M, D.mass B) + (∑ B ∈ M', D.mass B) = ∑ B ∈ 𝒞, D.mass B := by
    rw [← Finset.sum_union hMM'_disj, Finset.union_sdiff_of_subset hM_sub]
  refine ⟨M, M', hM_sub, hM'_sub, hMM'_disj, ?_, ?_⟩
  · rwa [hsum_biUnion M hM_sub]
  · rw [hsum_biUnion M' hM'_sub]
    linarith

/-! ## Complete `c005`: Property 1 on ALL of `G_δ^z, G_δ^x` from Expansion on Minimal Representatives -/

/-- Set of minimal representatives `V_δ^z = { y ∈ G_δ^z | ∀ s ∈ C_x^⊥, |y| ≤ |y + s| }` (§3, p. 6). -/
def minimalApproxZ {n k : ℕ} (code : CssCode n k) (δ : ℝ) : Set (BitString n) :=
  { y | (syndromeWeight code.Hz y : ℝ) ≤ δ * (code.mz : ℝ) ∧
        ∀ s ∈ code.Cxperp, hammingWeight y ≤ hammingWeight (y + s) }

/-- Set of minimal representatives `V_δ^x = { y ∈ G_δ^x | ∀ s ∈ C_z^⊥, |y| ≤ |y + s| }` (§3, p. 6). -/
def minimalApproxX {n k : ℕ} (code : CssCode n k) (δ : ℝ) : Set (BitString n) :=
  { y | (syndromeWeight code.Hx y : ℝ) ≤ δ * (code.mx : ℝ) ∧
        ∀ s ∈ code.Czperp, hammingWeight y ≤ hammingWeight (y + s) }

/-- Helper for one side of §3 (p. 6): expansion of `H` on minimal representatives
`V_δ` implies the full Property-1 dichotomy for ALL `y ∈ G_δ` (including `δ = 0`!). -/
theorem expansion_on_minimal_implies_property1_side {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (C : BinaryCode n)
    {δ γ α β c₁ : ℝ}
    (hδ : 0 ≤ δ) (hβ : 0 < β) (hm_le : (m : ℝ) ≤ γ * (n : ℝ)) (hc₁ : γ / β ≤ c₁)
    (hC_ker : ∀ s ∈ C, H *ᵥ s = 0)
    (hexp : IsExpanding H
      { y | (syndromeWeight H y : ℝ) ≤ δ * (m : ℝ) ∧
            ∀ s ∈ C, hammingWeight y ≤ hammingWeight (y + s) } α β) :
    ∀ y : BitString n, (hammingWeight (H *ᵥ y) : ℝ) ≤ δ * (m : ℝ) →
      IsCloseTo C y (c₁ * δ * (n : ℝ)) ∨ IsFarFrom C y (α * (n : ℝ)) := by
  intro y hy
  -- Pick a minimum-weight representative `y_min = y + s₀` in the coset `y + C`:
  classical
  let coset : Finset (BitString n) := (Finset.univ.filter fun s => s ∈ C).image fun s => y + s
  have hcoset_ne : coset.Nonempty :=
    ⟨y + 0, Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.zero_mem⟩, rfl⟩⟩
  obtain ⟨yMin, hyMin_mem, hyMin_le⟩ := Finset.exists_min_image coset hammingWeight hcoset_ne
  obtain ⟨s₀, hs₀_mem, rfl⟩ := Finset.mem_image.mp hyMin_mem
  have hs₀ : s₀ ∈ C := (Finset.mem_filter.mp hs₀_mem).2
  have hsy_eq : H *ᵥ (y + s₀) = H *ᵥ y := by
    rw [Matrix.mulVec_add, hC_ker s₀ hs₀, add_zero]
  have hyMin_V : y + s₀ ∈ { z | (syndromeWeight H z : ℝ) ≤ δ * (m : ℝ) ∧
      ∀ s ∈ C, hammingWeight z ≤ hammingWeight (z + s) } := by
    refine ⟨by simpa [syndromeWeight, hsy_eq] using hy, fun s hs => ?_⟩
    have hmem : y + (s₀ + s) ∈ coset :=
      Finset.mem_image.mpr ⟨s₀ + s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.add_mem hs₀ hs⟩, rfl⟩
    simpa [add_assoc] using hyMin_le (y + (s₀ + s)) hmem
  -- Apply Lemma 8 (`δ > 0`) or direct expansion (`δ = 0`):
  by_cases hδ0 : δ = 0
  · subst hδ0
    by_cases hfar : α * (n : ℝ) ≤ (hammingWeight (y + s₀) : ℝ)
    · right
      intro s hs
      have hmem : y + s ∈ coset :=
        Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
      have hle : (hammingWeight (y + s₀) : ℝ) ≤ (hammingWeight (y + s) : ℝ) := by
        exact_mod_cast hyMin_le (y + s) hmem
      exact le_trans hfar hle
    · left
      have hexp_y := hexp (y + s₀) hyMin_V (le_of_lt (lt_of_not_ge hfar))
      have h0 : (hammingWeight (H *ᵥ (y + s₀)) : ℝ) ≤ 0 := by simpa [hsy_eq] using hy
      have hwt0 : (hammingWeight (y + s₀) : ℝ) ≤ 0 := by nlinarith
      exact ⟨s₀, hs₀, by simpa using hwt0⟩
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    have hγ_pos : 0 < γ ∨ m = 0 := by
      by_cases hm0 : m = 0
      · exact Or.inr hm0
      · left
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        by_contra hle; push Not at hle
        have : γ * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg n)
        linarith
    have hc₁_pos : 0 < c₁ ∨ m = 0 := by
      rcases hγ_pos with hγ | hm0
      · exact Or.inl (lt_of_lt_of_le (div_pos hγ hβ) hc₁)
      · exact Or.inr hm0
    rcases hc₁_pos with hc₁p | hm0
    · -- Use Lemma 8 (`expansion_implies_clustering`) directly with `(δ', μ', ν') = (c₁ β δ, c₁ δ, α)`:
      have hratio : (c₁ * β * δ) / (c₁ * δ) = β := by field_simp [ne_of_gt hc₁p, ne_of_gt hδ_pos]
      have hclust := expansion_implies_clustering H _
        (by positivity : 0 < c₁ * β * δ) (mul_pos hc₁p hδ_pos) (by rwa [hratio])
      have hsy_bound : (hammingWeight (H *ᵥ (y + s₀)) : ℝ) ≤ (c₁ * β * δ) * (n : ℝ) := by
        have hγ_le : γ ≤ c₁ * β := (div_le_iff₀ hβ).mp hc₁
        calc (hammingWeight (H *ᵥ (y + s₀)) : ℝ)
            = (hammingWeight (H *ᵥ y) : ℝ) := by rw [hsy_eq]
          _ ≤ δ * (m : ℝ) := hy
          _ ≤ δ * (γ * (n : ℝ)) := mul_le_mul_of_nonneg_left hm_le hδ
          _ ≤ δ * ((c₁ * β) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ_le (Nat.cast_nonneg n)) hδ
          _ = (c₁ * β * δ) * (n : ℝ) := by ring
      rcases hclust (y + s₀) hyMin_V hsy_bound with hnear | hfar
      · exact Or.inl ⟨s₀, hs₀, hnear⟩
      · right
        intro s hs
        have hmem : y + s ∈ coset :=
          Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
        have hle : (hammingWeight (y + s₀) : ℝ) ≤ (hammingWeight (y + s) : ℝ) := by
          exact_mod_cast hyMin_le (y + s) hmem
        exact le_trans hfar hle
    · -- Trivial `m = 0` case: syndrome weight is `0`!
      subst hm0
      by_cases hfar : α * (n : ℝ) ≤ (hammingWeight (y + s₀) : ℝ)
      · right
        intro s hs
        have hmem : y + s ∈ coset :=
          Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
        have hle : (hammingWeight (y + s₀) : ℝ) ≤ (hammingWeight (y + s) : ℝ) := by
          exact_mod_cast hyMin_le (y + s) hmem
        exact le_trans hfar hle
      · left
        have hexp_y := hexp (y + s₀) hyMin_V (le_of_lt (lt_of_not_ge hfar))
        have h0 : (hammingWeight (H *ᵥ (y + s₀)) : ℝ) = 0 := by simp [hammingWeight]
        have hwt0 : (hammingWeight (y + s₀) : ℝ) = 0 := by
          have hnn : (0 : ℝ) ≤ (hammingWeight (y + s₀) : ℝ) := Nat.cast_nonneg _
          nlinarith
        by_cases hn0 : n = 0
        · subst hn0
          exact ⟨s₀, hs₀, by simp⟩
        · have hγnn : 0 ≤ γ := by
            have : 0 ≤ γ * (n : ℝ) := by simpa using hm_le
            nlinarith [(Nat.cast_pos (α := ℝ)).mpr (Nat.pos_of_ne_zero hn0)]
          have hc₁_nn : 0 ≤ c₁ := le_trans (div_nonneg hγnn (le_of_lt hβ)) hc₁
          exact ⟨s₀, hs₀, by rw [hwt0]; positivity⟩

/-- **Complete §3 Property 1 derivation (arXiv:2206.13228v4, p. 6, c005)**:
If `H_z` is `(α, β)`-expanding on `V_δ^z` and `H_x` is `(α, β)`-expanding on `V_δ^x`
for all `0 ≤ δ < δ₀` (with `m_z, m_x ≤ γ n`, `C_x^⊥ ⊆ ker H_z`, `C_z^⊥ ⊆ ker H_x`),
then `code` satisfies **Property 1** with parameters `(δ₀, c₁, α)` for ANY `c₁ ≥ γ / β`
(and in particular for `c₁ = max 1 (γ / β) ≥ 1`)! -/
theorem property1_of_expansion_complete {n k : ℕ} (code : CssCode n k)
    {δ₀ γ α β c₁ : ℝ}
    (hβ : 0 < β) (_hγ : 0 ≤ γ)
    (hmz_le : (code.mz : ℝ) ≤ γ * (n : ℝ))
    (hmx_le : (code.mx : ℝ) ≤ γ * (n : ℝ))
    (hc₁ : γ / β ≤ c₁)
    (hCxperp_ker : ∀ s ∈ code.Cxperp, code.Hz *ᵥ s = 0)
    (hCzperp_ker : ∀ s ∈ code.Czperp, code.Hx *ᵥ s = 0)
    (hexpZ : ∀ δ : ℝ, 0 ≤ δ → δ < δ₀ → IsExpanding code.Hz (minimalApproxZ code δ) α β)
    (hexpX : ∀ δ : ℝ, 0 ≤ δ → δ < δ₀ → IsExpanding code.Hx (minimalApproxX code δ) α β) :
    code.HasProperty1 δ₀ c₁ α := by
  intro δ hδ hδlt
  have h1 := expansion_on_minimal_implies_property1_side code.Hz code.Cxperp
    hδ hβ hmz_le hc₁ hCxperp_ker (hexpZ δ hδ hδlt)
  have h2 := expansion_on_minimal_implies_property1_side code.Hx code.Czperp
    hδ hβ hmx_le hc₁ hCzperp_ker (hexpX δ hδ hδlt)
  exact ⟨h1, h2⟩

/-- **Footnote 3 (p. 5)**: Property 1 at `δ = 0` immediately implies linear quantum
distance `d ≥ c₂ n` (every logical `Z`-operator `y ∈ ker H_z \ C_x^⊥` and every
logical `X`-operator `y ∈ ker H_x \ C_z^⊥` has weight `≥ c₂ n`)! -/
theorem linear_distance_of_property1 {n k : ℕ} (code : CssCode n k)
    {δ₀ c₁ c₂ : ℝ} (hδ₀ : 0 < δ₀) (hprop : code.HasProperty1 δ₀ c₁ c₂) :
    (∀ y : BitString n, code.Hz *ᵥ y = 0 → y ∉ code.Cxperp → c₂ * (n : ℝ) ≤ (hammingWeight y : ℝ)) ∧
    (∀ y : BitString n, code.Hx *ᵥ y = 0 → y ∉ code.Czperp → c₂ * (n : ℝ) ≤ (hammingWeight y : ℝ)) := by
  obtain ⟨hZ0, hX0⟩ := hprop 0 le_rfl hδ₀
  constructor
  · intro y hker hnot
    rcases hZ0 y (by simp [hker, hammingWeight]) with ⟨s, hs, hle⟩ | hfar
    · exfalso
      have h0 : hammingWeight (y + s) = 0 := by
        have : (hammingWeight (y + s) : ℝ) ≤ 0 := by simpa using hle
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      have heq : y = s := by
        ext i
        by_contra hne
        have hmem : i ∈ Finset.univ.filter fun j => (y + s) j ≠ 0 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
          have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := fun b => by fin_cases b <;> simp
          rcases h01 (y i) with h1 | h1 <;> rcases h01 (s i) with h2 | h2 <;> simp_all
        have hpos : 0 < hammingWeight (y + s) := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      exact hnot (heq ▸ hs)
    · simpa using hfar 0 code.Cxperp.zero_mem
  · intro y hker hnot
    rcases hX0 y (by simp [hker, hammingWeight]) with ⟨s, hs, hle⟩ | hfar
    · exfalso
      have h0 : hammingWeight (y + s) = 0 := by
        have : (hammingWeight (y + s) : ℝ) ≤ 0 := by simpa using hle
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      have heq : y = s := by
        ext i
        by_contra hne
        have hmem : i ∈ Finset.univ.filter fun j => (y + s) j ≠ 0 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
          have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := fun b => by fin_cases b <;> simp
          rcases h01 (y i) with h1 | h1 <;> rcases h01 (s i) with h2 | h2 <;> simp_all
        have hpos : 0 < hammingWeight (y + s) := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      exact hnot (heq ▸ hs)
    · simpa using hfar 0 code.Czperp.zero_mem

end Qatlib.Papers.NLTSAnshu23.Complete
