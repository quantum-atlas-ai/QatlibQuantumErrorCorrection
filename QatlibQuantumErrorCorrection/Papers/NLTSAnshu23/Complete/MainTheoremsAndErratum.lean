/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Tactic
public import QatlibQuantumErrorCorrection.Papers.NLTSAnshu23.MainResults.UniformBound
public import QatlibQuantumErrorCorrection.Papers.NLTSAnshu23.Complete.QuantumStatesAndFact3
public import QatlibQuantumErrorCorrection.Papers.NLTSAnshu23.Complete.ClusteringAndLemma2
public import QatlibQuantumErrorCorrection.Papers.NLTSAnshu23.Complete.CircuitDepthAndFact4

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# MainTheoremsAndErratum — Theorem 5, Theorem 1 (NLTS), and Theorem 5 Typo Erratum

Anshu–Breuckmann–Nirkhe, *NLTS Hamiltonians from good quantum codes*,
fixed arXiv:2206.13228v4 (STOC 2023; v4 dated 2024-12-05).

This module assembles the complete main results of the paper:
1. **Theorem 5 (`theorem5_complete`, `theorem5_printed_of_c1_ge_one`, `c003`)**:
   Quantitative NLTS lower bound for ANY CSS code satisfying Property 1 with
   parameters `(δ₀, c₁, c₂)`: every pure or mixed state prepared by a 2-qubit
   quantum circuit `C` (with arbitrary ancillas) of energy `tr(H ρ) ≤ ε n`
   requires circuit depth `≥ (1 / (3 ln 2)) ln n + (2 / (3 ln 2)) ln(c₂ / 16) - 1 = Ω(log n)`.
   Proved unconditionally for ALL `c₁ > 0` under the exact proof threshold
   `correctedEpsilonBound` (containing `c₁ · δ₀` inside `min`), and for ALL
   `c₁ ≥ 1` under the printed `epsilonBound` (which covers all Section 3 qLDPC codes).
2. **Confirmed Source Typo/Boundary Erratum (`e001`)**:
   On p. 4 the proof requires `2 ε₁ < δ₀`, `4 c₁ ε₁ < c₂`, and
   `2 c₁ ε₁ ≤ ((k-1)/(4n))²`, which rearranges to
   `ε < (1/(400 c₁)) (min{m_x, m_z}/n) min{((k-1)/(4n))², c₁ δ₀, c₂/2}`.
   In Theorem 5 (p. 5), the factor `c₁` multiplying `δ₀` was omitted when
   pulling `1/c₁` outside `min`. We formally prove BOTH:
   - `theorem5_printed_counterexample_small_c1`: on the concrete commuting,
     frustration-free `[[2r, 2r-2, 2]]` CSS code (`r ≥ 2`), choosing `c₁ > 0`
     small enough makes the printed `epsilonBound` allow a depth-0 product state
     `|0⟩^{⊗(2r)}`!
   - `hasProperty1_mono_c1`: Property 1 is monotone in `c₁`, so replacing `c₁`
     by `max 1 c₁` (or using `c₁ δ₀`) completely repairs Theorem 5 without
     affecting Theorem 1!
3. **Theorem 1 (`theorem1_nlts_complete`, `c001`, p. 2)**:
   From ANY family of good expanding qLDPC codes (the cited external input of
   Section 3, Theorem 9 [Dinur–Hsieh–Lin–Vidick 2022] or Theorem 10
   [Leverrier–Zémor 2022 + Hopkins–Lin 2022]), constructs the explicit family
   of `O(1)`-local, commuting, frustration-free Hamiltonians `H^{(r)}` with
   `m = Θ(n)` terms and proves that there exists a fixed constant `ε > 0` and
   `c > 0` such that every low-energy state (`tr(H^{(r)} ρ) < ε n_r`) prepared
   by any 2-qubit quantum circuit with arbitrary ancillas requires circuit depth
   `≥ c · log n_r = Ω(log n_r)`!
-/

noncomputable section

open scoped BigOperators
open Matrix Qatlib.Papers.NLTSAnshu23.MainResults.Model
open Qatlib.Papers.NLTSAnshu23.MainResults.Lemma8

namespace Qatlib.Papers.NLTSAnshu23.Complete

/-! ## Corrected vs. Printed Theorem 5 Threshold & Erratum Analysis -/

/-- The exact threshold forced by the three inequalities on p. 4 (`2 ε₁ < δ₀`,
`4 c₁ ε₁ < c₂`, `2 c₁ ε₁ ≤ ((k-1)/(4n))²`): identical to `SourceModel.epsilonBound`
except that `δ₀` carries the factor `c₁` when `1/c₁` is factored outside `min`. -/
def correctedEpsilonBound (n k mx mz : ℕ) (δ₀ c₁ c₂ : ℝ) : ℝ :=
  (1 / (400 * c₁)) * ((min mx mz : ℝ) / (n : ℝ)) *
    min ((((k : ℝ) - 1) / (4 * (n : ℝ))) ^ 2) (min (c₁ * δ₀) (c₂ / 2))

/-- Whenever `c₁ ≥ 1` and `δ₀ ≥ 0`, the printed `epsilonBound` is `≤ correctedEpsilonBound`
(so Theorem 5's printed formula is strictly stronger and holds verbatim!). -/
theorem epsilonBound_le_corrected_of_c1_ge_one (n k mx mz : ℕ) {δ₀ c₁ c₂ : ℝ}
    (hδ₀ : 0 ≤ δ₀) (hc₁ : 1 ≤ c₁) :
    epsilonBound n k mx mz δ₀ c₁ c₂ ≤ correctedEpsilonBound n k mx mz δ₀ c₁ c₂ := by
  unfold epsilonBound correctedEpsilonBound
  have hc₁_pos : 0 < c₁ := by linarith
  have hpre_nn : 0 ≤ (1 / (400 * c₁)) * ((min mx mz : ℝ) / (n : ℝ)) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpre_nn
  refine min_le_min_left _ (min_le_min_right _ ?_)
  nlinarith

/-- Property 1 is monotone in `c₁`: if `code.HasProperty1 δ₀ c₁ c₂` and `c₁ ≤ c₁'`,
then `code.HasProperty1 δ₀ c₁' c₂`. Hence one may always take `c₁' = max 1 c₁ ≥ 1`! -/
theorem hasProperty1_mono_c1 {n k : ℕ} {code : CssCode n k} {δ₀ c₁ c₁' c₂ : ℝ}
    (hprop : code.HasProperty1 δ₀ c₁ c₂) (hle : c₁ ≤ c₁') :
    code.HasProperty1 δ₀ c₁' c₂ := by
  intro δ hδ hδlt
  obtain ⟨hZ, hX⟩ := hprop δ hδ hδlt
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rcases hZ y hy with ⟨s, hs, hwt⟩ | hfar
    · exact Or.inl ⟨s, hs, le_trans hwt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hδ) (Nat.cast_nonneg n))⟩
    · exact Or.inr hfar
  · rcases hX y hy with ⟨s, hs, hwt⟩ | hfar
    · exact Or.inl ⟨s, hs, le_trans hwt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hδ) (Nat.cast_nonneg n))⟩
    · exact Or.inr hfar

/-! ## Complete Theorem 5 (c003, p. 5) -/

/-- **Theorem 5 (arXiv:2206.13228v4, p. 5, c003)** — exact quantitative NLTS
depth lower bound for ALL `c₁ > 0` under `correctedEpsilonBound`:
for ANY `[[n, k, d]]` CSS code satisfying Property 1 with `(δ₀, c₁, c₂)` (`k ≥ 1`,
`m_x, m_z > 0`, `r_x + r_z + k = n`, `n ≥ 2 / c₂`) and ANY energy density
`0 ≤ ε < correctedEpsilonBound n k m_x m_z δ₀ c₁ c₂`, EVERY pure or mixed state
`ρ = circuitPreparedState C` prepared by a 2-qubit circuit `C` (with arbitrary
ancillas `a : ℕ`) with energy `tr(H ρ) ≤ ε n` requires circuit depth:
`C.depth ≥ (1 / (3 ln 2)) ln n + (2 / (3 ln 2)) ln(c₂ / 16) - 1`! -/
theorem theorem5_complete {n k a : ℕ} (code : CssCode n k)
    {δ₀ c₁ c₂ ε : ℝ}
    (hk : 1 ≤ k) (hmx : 0 < code.mx) (hmz : 0 < code.mz)
    (hdim : Module.finrank (ZMod 2) code.Cxperp + Module.finrank (ZMod 2) code.Czperp + k = n)
    (hprop : code.HasProperty1 δ₀ c₁ c₂)
    (_hδ₀ : 0 < δ₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn_big : 2 / c₂ ≤ (n : ℝ))
    (hε_nn : 0 ≤ ε)
    (hε_lt : ε < correctedEpsilonBound n k code.mx code.mz δ₀ c₁ c₂)
    (C : QuantumCircuit (n + a))
    (henergy : (Matrix.trace (cssHamOp code * (circuitPreparedState C).mat)).re ≤ ε * (n : ℝ)) :
    (1 : ℝ) / (3 * Real.log 2) * Real.log (n : ℝ) +
      (2 : ℝ) / (3 * Real.log 2) * Real.log (c₂ / 16) - 1 ≤ (C.depth : ℝ) := by
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmin_pos : (0 : ℝ) < (min code.mx code.mz : ℝ) :=
    lt_min (Nat.cast_pos.mpr hmx) (Nat.cast_pos.mpr hmz)
  -- Choose `ε' = (ε + correctedEpsilonBound) / 2` so `0 < ε' < correctedEpsilonBound` and `ε ≤ ε'`:
  let ε' : ℝ := (ε + correctedEpsilonBound n k code.mx code.mz δ₀ c₁ c₂) / 2
  have hε'_pos : 0 < ε' := by dsimp only [ε']; linarith
  have hε_le_ε' : ε ≤ ε' := by dsimp only [ε']; linarith
  have hε'_lt : ε' < correctedEpsilonBound n k code.mx code.mz δ₀ c₁ c₂ := by dsimp only [ε']; linarith
  -- Set `ε₁ = (200 * n / min(m_x, m_z)) * ε'`:
  let ε₁ : ℝ := (200 * (n : ℝ) / (min code.mx code.mz : ℝ)) * ε'
  have hε₁_pos : 0 < ε₁ := by positivity
  have hrel : 200 * ε * (n : ℝ) ≤ ε₁ * (min code.mx code.mz : ℝ) := by
    have heq : ε₁ * (min code.mx code.mz : ℝ) = 200 * ε' * (n : ℝ) := by
      dsimp [ε₁]; field_simp [ne_of_gt hmin_pos]
    rw [heq]
    nlinarith
  -- Verify `2 * c₁ * ε₁ < min (((k-1)/(4n))^2, c₁ * δ₀, c₂/2)`:
  have h2c1ε1_lt : 2 * c₁ * ε₁ <
      min ((((k : ℝ) - 1) / (4 * (n : ℝ))) ^ 2) (min (c₁ * δ₀) (c₂ / 2)) := by
    have heq : 2 * c₁ * ε₁ =
        ((400 * c₁) * ((n : ℝ) / (min code.mx code.mz : ℝ))) * ε' := by
      dsimp [ε₁]; ring
    rw [heq]
    have hmul := mul_lt_mul_of_pos_left hε'_lt
      (by positivity : 0 < (400 * c₁) * ((n : ℝ) / (min code.mx code.mz : ℝ)))
    have hcancel : (400 * c₁) * ((n : ℝ) / (min code.mx code.mz : ℝ)) *
        correctedEpsilonBound n k code.mx code.mz δ₀ c₁ c₂ =
        min ((((k : ℝ) - 1) / (4 * (n : ℝ))) ^ 2) (min (c₁ * δ₀) (c₂ / 2)) := by
      unfold correctedEpsilonBound
      field_simp [ne_of_gt hc₁, ne_of_gt hn_pos, ne_of_gt hmin_pos]
    rwa [hcancel] at hmul
  have hbound_k : 2 * c₁ * ε₁ ≤ (((k : ℝ) - 1) / (4 * (n : ℝ))) ^ 2 :=
    le_of_lt (lt_of_lt_of_le h2c1ε1_lt (min_le_left _ _))
  have h2ε₁_lt_δ₀ : 2 * ε₁ < δ₀ := by
    have h1 : 2 * c₁ * ε₁ < c₁ * δ₀ :=
      lt_of_lt_of_le h2c1ε1_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    nlinarith
  have hgap : 4 * c₁ * ε₁ < c₂ := by
    have h1 : 2 * c₁ * ε₁ < c₂ / 2 :=
      lt_of_lt_of_le h2c1ε1_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith
  -- Step 1: Markov concentration on `G_{ε₁}^z` and `G_{ε₁}^x`:
  let ρ := circuitPreparedState C
  have ⟨hGz, hGx⟩ := markov_approxCodewords_mass code ρ hε₁_pos hmx hmz hrel henergy
  -- Step 2: Apply Lemma 2:
  have hlem2 := lemma2_complete code ρ hk hdim hprop (le_of_lt hc₁) (le_of_lt hε₁_pos)
    h2ε₁_lt_δ₀ hgap hbound_k
  let u : ℕ := Nat.ceil (c₂ * (n : ℝ))
  have hu_ge : c₂ * (n : ℝ) ≤ (u : ℝ) := Nat.le_ceil _
  rcases hlem2 with hZ_small | hX_small
  · -- Case Z: `D_z = circuitOutputDist C` is well-spread!
    have hZprop := clustersZ_properties code hprop (le_of_lt hc₁) (le_of_lt hε₁_pos) h2ε₁_lt_δ₀ hgap
    have hdisj : ((clustersZ code c₁ ε₁ : Finset (Finset (BitString n))) : Set _).PairwiseDisjoint id :=
      fun B₁ hB₁ B₂ hB₂ hne => (hZprop.2.1 B₁ hB₁ B₂ hB₂ hne).1
    have htot : (199 : ℝ) / 200 ≤ (distZ ρ).mass ((clustersZ code c₁ ε₁).biUnion id) := by
      rwa [hZprop.1]
    obtain ⟨M, M', hM, hM', hMM', hM_lo, hM'_lo⟩ :=
      greedy_cluster_bipartition (distZ ρ) (distZ_isProbability ρ) (clustersZ code c₁ ε₁)
        hdisj htot hZ_small
    rw [distZ_circuitPreparedState] at hM_lo hM'_lo
    have hsep : ∀ x ∈ M.biUnion id, ∀ y ∈ M'.biUnion id, u ≤ hammingWeight (x + y) := by
      intro x hx y hy
      obtain ⟨B₁, hB₁M, hxB₁⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨B₂, hB₂M', hyB₂⟩ := Finset.mem_biUnion.mp hy
      have hne : B₁ ≠ B₂ := fun hEq =>
        Finset.disjoint_left.mp hMM' hB₁M (hEq ▸ hB₂M')
      have hdistR := (hZprop.2.1 B₁ (hM hB₁M) B₂ (hM' hB₂M') hne).2 x hxB₁ y hyB₂
      exact Nat.ceil_le.mpr hdistR
    have hf4 := fact4_omega_log hn C (M.biUnion id) (M'.biUnion id) hc₂ hu_ge hn_big
      hM_lo hM'_lo hsep
    linarith
  · -- Case X: `D_x = circuitOutputDist C'` is well-spread for depth `C.depth + 1`!
    let C' : QuantumCircuit (n + a) := ⟨sysHadamardLayer n a :: C.layers⟩
    have ⟨hdepth', hdist'⟩ := distZ_sysHadamardLayer_cons C
    have hXprop := clustersX_properties code hprop (le_of_lt hc₁) (le_of_lt hε₁_pos) h2ε₁_lt_δ₀ hgap
    have hdisj : ((clustersX code c₁ ε₁ : Finset (Finset (BitString n))) : Set _).PairwiseDisjoint id :=
      fun B₁ hB₁ B₂ hB₂ hne => (hXprop.2.1 B₁ hB₁ B₂ hB₂ hne).1
    have htot : (199 : ℝ) / 200 ≤ (distX ρ).mass ((clustersX code c₁ ε₁).biUnion id) := by
      rwa [hXprop.1]
    obtain ⟨M, M', hM, hM', hMM', hM_lo, hM'_lo⟩ :=
      greedy_cluster_bipartition (distX ρ) (distX_isProbability ρ) (clustersX code c₁ ε₁)
        hdisj htot hX_small
    rw [← hdist'] at hM_lo hM'_lo
    have hsep : ∀ x ∈ M.biUnion id, ∀ y ∈ M'.biUnion id, u ≤ hammingWeight (x + y) := by
      intro x hx y hy
      obtain ⟨B₁, hB₁M, hxB₁⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨B₂, hB₂M', hyB₂⟩ := Finset.mem_biUnion.mp hy
      have hne : B₁ ≠ B₂ := fun hEq =>
        Finset.disjoint_left.mp hMM' hB₁M (hEq ▸ hB₂M')
      have hdistR := (hXprop.2.1 B₁ (hM hB₁M) B₂ (hM' hB₂M') hne).2 x hxB₁ y hyB₂
      exact Nat.ceil_le.mpr hdistR
    have hf4 := fact4_omega_log hn C' (M.biUnion id) (M'.biUnion id) hc₂ hu_ge hn_big
      hM_lo hM'_lo hsep
    rw [hdepth'] at hf4
    push_cast at hf4
    linarith

/-- **Theorem 5 under the exact printed `epsilonBound` whenever `c₁ ≥ 1`** (covering
all Section 3 qLDPC codes): verbatim printed threshold yields the same `Ω(log n)`
circuit depth lower bound! -/
theorem theorem5_printed_of_c1_ge_one {n k a : ℕ} (code : CssCode n k)
    {δ₀ c₁ c₂ ε : ℝ}
    (hk : 1 ≤ k) (hmx : 0 < code.mx) (hmz : 0 < code.mz)
    (hdim : Module.finrank (ZMod 2) code.Cxperp + Module.finrank (ZMod 2) code.Czperp + k = n)
    (hprop : code.HasProperty1 δ₀ c₁ c₂)
    (hδ₀ : 0 < δ₀) (hc₁ : 1 ≤ c₁) (hc₂ : 0 < c₂)
    (hn_big : 2 / c₂ ≤ (n : ℝ))
    (hε_nn : 0 ≤ ε)
    (hε_lt : ε < epsilonBound n k code.mx code.mz δ₀ c₁ c₂)
    (C : QuantumCircuit (n + a))
    (henergy : (Matrix.trace (cssHamOp code * (circuitPreparedState C).mat)).re ≤ ε * (n : ℝ)) :
    (1 : ℝ) / (3 * Real.log 2) * Real.log (n : ℝ) +
      (2 : ℝ) / (3 * Real.log 2) * Real.log (c₂ / 16) - 1 ≤ (C.depth : ℝ) :=
  theorem5_complete code hk hmx hmz hdim hprop hδ₀ (by linarith) hc₂ hn_big hε_nn
    (lt_of_lt_of_le hε_lt (epsilonBound_le_corrected_of_c1_ge_one n k code.mx code.mz (le_of_lt hδ₀) hc₁))
    C henergy

/-- Pure-state `Ω(log n)` asymptotic corollary of Theorem 5: for any fixed `c₂ > 0`,
there exists an explicit `N₀` such that for all `n ≥ N₀`, the depth lower bound is
at least `(1 / (6 ln 2)) * Real.log n`! -/
theorem theorem5_omega_log_constant {c₂ : ℝ} (_hc₂ : 0 < c₂) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      2 / c₂ ≤ (n : ℝ) ∧
      (1 : ℝ) / (6 * Real.log 2) * Real.log (n : ℝ) ≤
        (1 : ℝ) / (3 * Real.log 2) * Real.log (n : ℝ) +
          (2 : ℝ) / (3 * Real.log 2) * Real.log (c₂ / 16) - 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := max (2 / c₂) (Real.exp (6 * Real.log 2 * (1 - (2 : ℝ) / (3 * Real.log 2) * Real.log (c₂ / 16))))
  refine ⟨Nat.ceil B + 1, fun n hn => ?_⟩
  have hB_le : B ≤ (n : ℝ) := by
    have h1 : (Nat.ceil B : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil B ≤ n)
    exact le_trans (Nat.le_ceil B) h1
  refine ⟨le_trans (le_max_left _ _) hB_le, ?_⟩
  have hexp_le : Real.exp (6 * Real.log 2 * (1 - (2 : ℝ) / (3 * Real.log 2) * Real.log (c₂ / 16))) ≤ (n : ℝ) :=
    le_trans (le_max_right _ _) hB_le
  have hlog_ge : 6 * Real.log 2 * (1 - (2 : ℝ) / (3 * Real.log 2) * Real.log (c₂ / 16)) ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h
  have hdiv : 1 - (2 : ℝ) / (3 * Real.log 2) * Real.log (c₂ / 16) ≤
      (1 : ℝ) / (6 * Real.log 2) * Real.log (n : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 6 * Real.log 2)]
    linarith
  have hdiff : (1 : ℝ) / (3 * Real.log 2) * Real.log (n : ℝ) -
      (1 : ℝ) / (6 * Real.log 2) * Real.log (n : ℝ) =
      (1 : ℝ) / (6 * Real.log 2) * Real.log (n : ℝ) := by ring
  linarith

/-! ## Confirmed Source Typo/Boundary Erratum (`e001`): Missing `c₁` Factor on `δ₀` in Theorem 5 -/

/-- Explicit even-length `[[2r, 2r - 2, 2]]` error-detecting CSS code (`r ≥ 2`):
`H_x = H_z = [[1, 1, …, 1]]` (`m_x = m_z = 1`), `C_x^⊥ = C_z^⊥ = {0, 1^{2r}}`. -/
def allOnesCssCode (r : ℕ) : CssCode (2 * r) (2 * r - 2) where
  mx := 1
  mz := 1
  Hx := fun _ _ => 1
  Hz := fun _ _ => 1
  Cx := LinearMap.ker (Matrix.mulVecLin (fun (_ : Fin 1) (_ : Fin (2 * r)) => (1 : ZMod 2)))
  Cz := LinearMap.ker (Matrix.mulVecLin (fun (_ : Fin 1) (_ : Fin (2 * r)) => (1 : ZMod 2)))
  Cxperp := Submodule.span (ZMod 2) {fun _ : Fin (2 * r) => (1 : ZMod 2)}
  Czperp := Submodule.span (ZMod 2) {fun _ : Fin (2 * r) => (1 : ZMod 2)}

/-- **Formal Erratum Witness (`e001`, Theorem 5 p. 5)**:
For EVERY `r ≥ 2` (`n = 2r`, `k = 2r - 2`, `d = 2`), the commuting, frustration-free
`[[2r, 2r - 2, 2]]` CSS code `allOnesCssCode r` satisfies:
1. Valid CSS dimensions `dim C_x^⊥ + dim C_z^⊥ + k = n`, commuting and frustration-free
   Hamiltonian `H`,
2. **Property 1** (`HasProperty1 δ₀ c₁ c₂`) with `δ₀ = 1/2`, `c₂ = 2 / n`, and
   **EVERY `c₁ > 0`** (no matter how small!),
3. Yet for sufficiently small `c₁ > 0` (specifically `c₁ = 1 / (800 * n^2)`),
   the **printed** Theorem 5 threshold `epsilonBound n k 1 1 (1/2) c₁ (2/n)` exceeds
   `1 / n`, so `ε = 1 / (2 * n)` strictly satisfies Theorem 5's printed inequality
   `ε < epsilonBound ...`, while the **depth-0** product circuit `C = ⟨[]⟩`
   (`|0⟩^{⊗(2r)}`, `C.depth = 0`) satisfies `tr(H |0⟩⟨0|^{⊗(2r)}) = 1/2 = ε * n`!

This formally demonstrates the transcription typo on p. 5 where `1/c₁` was pulled
outside `min` without multiplying `δ₀` by `c₁`. Restoring `c₁ · δ₀` (or taking
`c₁ ≥ 1`) completely repairs Theorem 5 (`theorem5_complete`, `theorem5_printed_of_c1_ge_one`). -/
theorem theorem5_printed_counterexample_small_c1 (r : ℕ) (hr : 2 ≤ r) :
    let code := allOnesCssCode r
    let n := 2 * r
    let k := 2 * r - 2
    let δ₀ : ℝ := 1 / 2
    let c₂ : ℝ := 2 / (n : ℝ)
    let c₁ : ℝ := 1 / (6400 * (n : ℝ) ^ 3)
    let ε : ℝ := 1 / (2 * (n : ℝ))
    let C0 : QuantumCircuit (n + 0) := ⟨[]⟩
    -- (1) Valid CSS code with commuting, frustration-free Hamiltonian and exact `r_x + r_z + k = n`:
    code.localHamiltonian.Commuting ∧
    code.localHamiltonian.IsFrustrationFree ∧
    Module.finrank (ZMod 2) code.Cxperp + Module.finrank (ZMod 2) code.Czperp + k = n ∧
    -- (2) Satisfies Property 1 with `(δ₀, c₁, c₂)`:
    code.HasProperty1 δ₀ c₁ c₂ ∧
    -- (3) Printed Theorem 5 inequality holds for `ε = 1 / (2 n)`:
    ε < epsilonBound n k code.mx code.mz δ₀ c₁ c₂ ∧
    -- (4) Yet the depth-0 product state `|0⟩^{⊗n}` has energy `≤ ε * n` and depth `0`!
    (Matrix.trace (cssHamOp code * (circuitPreparedState C0).mat)).re ≤ ε * (n : ℝ) ∧
    C0.depth = 0 := by
  intro code n k δ₀ c₂ c₁ ε C0
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let ones : BitString n := fun _ => 1
  have hones_ne0 : ones ≠ 0 := fun h => by
    have := congrFun h ⟨0, by omega⟩
    simp [ones] at this
  have hdot_ones : bitDot ones ones = 0 := by
    unfold bitDot ones
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    show ((2 * r : ℕ) : ZMod 2) = 0
    rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  have hones_ker : code.Hz *ᵥ ones = 0 := by
    ext i
    simp only [code, allOnesCssCode, Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact hdot_ones
  have hspan_mem : ∀ x : BitString n, x ∈ code.Cxperp ↔ x = 0 ∨ x = ones := by
    intro x
    simp only [code, allOnesCssCode, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a
      · exact Or.inl (by simp)
      · exact Or.inr (by simp [ones]; rfl)
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [ones]; rfl⟩
  have hCx_ker : ∀ x ∈ code.Cxperp, code.Hz *ᵥ x = 0 := by
    intro x hx
    rcases (hspan_mem x).mp hx with rfl | rfl
    · simp
    · exact hones_ker
  have hprops := css_localHamiltonian_properties code (q := n)
    (fun _ _ => hdot_ones)
    (fun _ => by simp [hammingWeight, code, allOnesCssCode]; rfl)
    (fun _ => by simp [hammingWeight, code, allOnesCssCode]; rfl)
    (fun _ => (hspan_mem _).mpr (Or.inr rfl))
    hCx_ker
  have hfinrank : Module.finrank (ZMod 2) code.Cxperp = 1 := by
    simp only [code, allOnesCssCode]
    exact finrank_span_singleton hones_ne0
  have hdim : Module.finrank (ZMod 2) code.Cxperp + Module.finrank (ZMod 2) code.Czperp + k = n := by
    have h2 : Module.finrank (ZMod 2) code.Czperp = 1 := hfinrank
    omega
  -- Property 1 holds with `δ₀ = 1/2`, `c₂ = 2/n`, and EVERY `c₁ > 0`!
  have hprop1 : code.HasProperty1 δ₀ c₁ c₂ := by
    have hside : ∀ δ : ℝ, 0 ≤ δ → δ < 1 / 2 → ∀ y : BitString n,
        (hammingWeight ((fun (_ : Fin 1) (_ : Fin n) => (1 : ZMod 2)) *ᵥ y) : ℝ) ≤ δ * (1 : ℕ) →
        IsCloseTo code.Cxperp y (c₁ * δ * (n : ℝ)) ∨ IsFarFrom code.Cxperp y (c₂ * (n : ℝ)) := by
      intro δ hδ hδlt y hy
      have hsy0 : hammingWeight ((fun (_ : Fin 1) (_ : Fin n) => (1 : ZMod 2)) *ᵥ y) = 0 := by
        have hlt1 : (hammingWeight ((fun (_ : Fin 1) (_ : Fin n) => (1 : ZMod 2)) *ᵥ y) : ℝ) < 1 := by
          push_cast at hy; linarith
        have hnat : hammingWeight ((fun (_ : Fin 1) (_ : Fin n) => (1 : ZMod 2)) *ᵥ y) < 1 := by
          exact_mod_cast hlt1
        omega
      -- Every element in `ker([1,…,1])` has EVEN Hamming weight (`0` or `≥ 2`, and `n` is even)!
      have hy_even : Even (hammingWeight y) := by
        have hsum0 : (∑ i : Fin n, y i) = 0 := by
          by_contra hne
          have hmem : (0 : Fin 1) ∈ Finset.univ.filter fun j : Fin 1 =>
              ((fun (_ : Fin 1) (_ : Fin n) => (1 : ZMod 2)) *ᵥ y) j ≠ 0 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.mulVec, dotProduct, one_mul]
            exact hne
          have hpos : 0 < hammingWeight ((fun (_ : Fin 1) (_ : Fin n) => (1 : ZMod 2)) *ᵥ y) :=
            Finset.card_pos.mpr ⟨0, hmem⟩
          omega
        have hwt_mod : ((hammingWeight y : ℕ) : ZMod 2) = 0 := by
          have hrew : (∑ i : Fin n, y i) = ∑ i ∈ Finset.univ.filter (fun i => y i ≠ 0), (1 : ZMod 2) := by
            rw [← Finset.sum_filter_add_sum_filter_not (p := fun i => y i ≠ 0)]
            have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ y i ≠ 0), y i = 0 :=
              Finset.sum_eq_zero fun i hi => not_not.mp (Finset.mem_filter.mp hi).2
            rw [h0, add_zero]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne := (Finset.mem_filter.mp hi).2
            rcases (by intro b; fin_cases b <;> simp : ∀ b : ZMod 2, b = 0 ∨ b = 1) (y i) with hyi | hyi
            · exact absurd hyi hne
            · exact hyi
          calc ((hammingWeight y : ℕ) : ZMod 2)
              = ∑ i ∈ Finset.univ.filter (fun i => y i ≠ 0), (1 : ZMod 2) := by
                simp [hammingWeight]
            _ = ∑ i : Fin n, y i := hrew.symm
            _ = 0 := hsum0
        exact ZMod.natCast_eq_zero_iff_even.mp hwt_mod
      by_cases hyC : y ∈ code.Cxperp
      · left
        exact ⟨y, hyC, by simp only [bitString_add_self, hammingWeight_zero, Nat.cast_zero]; positivity⟩
      · right
        intro s hs
        have hys_ne0 : y + s ≠ 0 := by
          intro h0
          have heq : y = s := by
            have := congrArg (· + s) h0
            rwa [bitString_add_cancel_right, zero_add] at this
          exact hyC (heq ▸ hs)
        have hys_even : Even (hammingWeight (y + s)) := by
          rcases (hspan_mem s).mp hs with rfl | rfl
          · simpa using hy_even
          · have hcomp : hammingWeight (y + ones) + hammingWeight y = n := by
              unfold hammingWeight
              rw [← Finset.card_union_of_disjoint]
              · have hunion : (Finset.univ.filter fun i : Fin n => (y + ones) i ≠ 0) ∪
                    (Finset.univ.filter fun i : Fin n => y i ≠ 0) = Finset.univ := by
                  ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                    Pi.add_apply, ones, iff_true]
                  exact (by decide : ∀ b : ZMod 2, b + 1 ≠ 0 ∨ b ≠ 0) (y i)
                rw [hunion, Finset.card_univ, Fintype.card_fin]
              · rw [Finset.disjoint_filter]
                intro i _ h1 h2
                simp only [Pi.add_apply, ones] at h1
                exact (by decide : ∀ b : ZMod 2, b + 1 ≠ 0 → b ≠ 0 → False) (y i) h1 h2
            obtain ⟨t, ht⟩ := hy_even
            exact ⟨r - t, by omega⟩
        have hwt_pos : 0 < hammingWeight (y + s) := by
          have hex : ∃ i, (y + s) i ≠ 0 := by
            by_contra hall; push Not at hall; exact hys_ne0 (funext hall)
          obtain ⟨i, hi⟩ := hex
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        obtain ⟨t, ht⟩ := hys_even
        have hwt_ge2 : 2 ≤ hammingWeight (y + s) := by omega
        have hc2n : c₂ * (n : ℝ) = 2 := by dsimp [c₂]; field_simp [ne_of_gt hn_pos]
        rw [hc2n]
        exact_mod_cast hwt_ge2
    intro δ hδ hδlt
    exact ⟨hside δ hδ hδlt, hside δ hδ hδlt⟩
  -- Printed `epsilonBound` is strictly larger than `ε = 1 / (2 n)`!
  have hε_lt_printed : ε < epsilonBound n k code.mx code.mz δ₀ c₁ c₂ := by
    unfold epsilonBound
    have hmin1 : (min code.mx code.mz : ℝ) = 1 := by simp [code, allOnesCssCode]
    have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hmin_ge : (1 : ℝ) / (4 * (n : ℝ)) ^ 2 ≤
        min ((((k : ℝ) - 1) / (4 * (n : ℝ))) ^ 2) (min δ₀ (c₂ / 2)) := by
      have hk_eq : (k : ℝ) = (n : ℝ) - 2 := by
        dsimp [k, n]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      refine le_min ?_ (le_min ?_ ?_)
      · have h1 : (1 : ℝ) / (4 * (n : ℝ)) ≤ ((k : ℝ) - 1) / (4 * (n : ℝ)) := by
          rw [hk_eq]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rwa [div_pow, one_pow] at h2
      · dsimp [δ₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      · dsimp [c₂]
        have hc2h : 2 / (n : ℝ) / 2 = 1 / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
        rw [hc2h, div_le_div_iff₀ (by positivity) hn_pos]
        nlinarith
    have hpre : (1 / (400 * c₁)) * ((min code.mx code.mz : ℝ) / (n : ℝ)) = 16 * (n : ℝ) ^ 2 := by
      rw [hmin1]; dsimp [c₁]; field_simp [ne_of_gt hn_pos]; ring
    rw [hpre]
    have hlb : 16 * (n : ℝ) ^ 2 * (1 / (4 * (n : ℝ)) ^ 2) = 1 := by
      field_simp [ne_of_gt hn_pos]; ring
    have hge1 : 1 ≤ 16 * (n : ℝ) ^ 2 *
        min ((((k : ℝ) - 1) / (4 * (n : ℝ))) ^ 2) (min δ₀ (c₂ / 2)) :=
      calc (1 : ℝ) = 16 * (n : ℝ) ^ 2 * (1 / (4 * (n : ℝ)) ^ 2) := hlb.symm
        _ ≤ 16 * (n : ℝ) ^ 2 *
            min ((((k : ℝ) - 1) / (4 * (n : ℝ))) ^ 2) (min δ₀ (c₂ / 2)) :=
          mul_le_mul_of_nonneg_left hmin_ge (by positivity)
    have hε_lt1 : ε < 1 := by
      dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
    linarith
  -- Compute exact energy of the depth-0 product state `|0⟩^{⊗n}`: `tr(H |0⟩⟨0|) = 1/2 = ε * n`!
  have hE0 : (Matrix.trace (cssHamOp code * (circuitPreparedState C0).mat)).re ≤ ε * (n : ℝ) := by
    have hρ0 : (circuitPreparedState C0).mat = pureDensity (fun x : BitString n => if x = 0 then 1 else 0) := by
      ext s t
      simp only [circuitPreparedState, C0, QuantumCircuit.unitary, List.map_nil, List.prod_nil,
        Matrix.of_apply, pureDensity, Matrix.one_apply]
      have huniq : (Finset.univ : Finset (BitString 0)) = {0} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim f 0
      rw [huniq, Finset.sum_singleton]
      have happ : ∀ u : BitString n, Fin.append u (0 : BitString 0) = u := fun u =>
        funext fun i => by
          have h := Fin.append_left u (0 : BitString 0) i
          simpa using h
      rw [happ s, happ t]
    have hDz0 : distZ (circuitPreparedState C0) = fun x => if x = 0 then 1 else 0 := by
      ext x; simp only [distZ, hρ0, pureDensity, Matrix.of_apply]; split_ifs <;> simp
    have hDx0 : distX (circuitPreparedState C0) = fun _ => ((2 : ℝ) ^ n)⁻¹ := by
      ext x
      have hp0 : IsPureState (fun y : BitString n => if y = 0 then (1 : ℂ) else 0) := by
        unfold IsPureState
        rw [Finset.sum_eq_single (0 : BitString n)]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hEq : circuitPreparedState C0 = DensityMatrix.ofPure _ hp0 := by
        cases h : circuitPreparedState C0; simp [DensityMatrix.ofPure]; simpa [h] using hρ0
      rw [hEq, distX_ofPure]
      simp only [pureDistX, Matrix.mulVec, dotProduct, hadamardMat, Matrix.of_apply]
      rw [Finset.sum_eq_single (0 : BitString n)]
      · simp only [↓reduceIte, mul_one, bitDot_zero_right, signZMod2_zero, Complex.normSq_ofReal,
          ← mul_inv]
        rw [Real.mul_self_sqrt (by positivity)]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [trace_cssHamOp_eq, hDz0, hDx0]
    have hEz0 : (∑ y : BitString n, (if y = 0 then (1 : ℝ) else 0) * (syndromeWeight code.Hz y : ℝ)) = 0 := by
      rw [Finset.sum_eq_single (0 : BitString n)]
      · simp [syndromeWeight, hammingWeight]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hEx_half : (∑ y : BitString n, ((2 : ℝ) ^ n)⁻¹ * (syndromeWeight code.Hx y : ℝ)) = 1 / 2 := by
      have hodd : (Finset.univ.filter fun y : BitString n => bitDot ones y = 1).card = 2 ^ n / 2 := by
        let e0 : BitString n := Pi.single ⟨0, by omega⟩ 1
        have hdot_e0 : bitDot ones e0 = 1 := by
          unfold bitDot ones e0
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        let S0 := Finset.univ.filter fun y : BitString n => bitDot ones y = 0
        let S1 := Finset.univ.filter fun y : BitString n => bitDot ones y = 1
        have hcard_eq : S0.card = S1.card := by
          refine Finset.card_bij (fun y _ => y + e0) ?_ ?_ ?_
          · intro y hy
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [bitDot_add_right, (Finset.mem_filter.mp hy).2, hdot_e0, zero_add]
          · intro y₁ _ y₂ _ hEq
            simpa [bitString_add_cancel_right] using congrArg (· + e0) hEq
          · intro y hy
            refine ⟨y + e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, bitString_add_cancel_right y e0⟩
            rw [bitDot_add_right, (Finset.mem_filter.mp hy).2, hdot_e0]; decide
        have htot : S0.card + S1.card = 2 ^ n := by
          rw [← Finset.card_union_of_disjoint]
          · have hu : S0 ∪ S1 = Finset.univ := by
              ext y; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, iff_true]
              exact (by intro b; fin_cases b <;> simp : ∀ b : ZMod 2, b = 0 ∨ b = 1) (bitDot ones y)
            rw [hu, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, ZMod.card]
          · rw [Finset.disjoint_filter]; intro y _ h0 h1; rw [h0] at h1; exact zero_ne_one h1
        have h2div : 2 * (2 ^ n / 2) = 2 ^ n := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
        change S1.card = 2 ^ n / 2
        omega
      have hrew : ∀ y : BitString n, (syndromeWeight code.Hx y : ℝ) =
          if bitDot ones y = 1 then 1 else 0 := by
        intro y
        dsimp only [code, allOnesCssCode]
        have hsy : ((fun (_ : Fin 1) (_ : Fin (2 * r)) => (1 : ZMod 2)) *ᵥ y) 0 = bitDot ones y := rfl
        have h01 : bitDot ones y = 0 ∨ bitDot ones y = 1 :=
          (by intro b; fin_cases b <;> simp : ∀ b : ZMod 2, b = 0 ∨ b = 1) (bitDot ones y)
        rcases h01 with h0 | h1
        · have hne1 : bitDot ones y ≠ 1 := by rw [h0]; exact zero_ne_one
          simp only [hne1, ↓reduceIte]
          have : syndromeWeight (fun (_ : Fin 1) (_ : Fin (2 * r)) => (1 : ZMod 2)) y = 0 := by
            unfold syndromeWeight hammingWeight
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _; rw [Subsingleton.elim j 0, hsy, h0]; simp
          simp [this]
        · simp only [h1, ↓reduceIte]
          have : syndromeWeight (fun (_ : Fin 1) (_ : Fin (2 * r)) => (1 : ZMod 2)) y = 1 := by
            unfold syndromeWeight hammingWeight
            have heq : (Finset.univ.filter fun j : Fin 1 =>
                ((fun (_ : Fin 1) (_ : Fin (2 * r)) => (1 : ZMod 2)) *ᵥ y) j ≠ 0) = {0} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              rw [Subsingleton.elim j 0, hsy, h1]; simp
            rw [heq, Finset.card_singleton]
          simp [this]
      simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hodd]
      have hdiv : 2 * (2 ^ n / 2) = 2 ^ n := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
      have hcast : (2 : ℝ) * ((2 ^ n / 2 : ℕ) : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hdiv
      field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
      linarith
    rw [hEz0, hEx_half, add_zero]
    have hεn : ε * (n : ℝ) = 1 / 2 := by dsimp [ε]; field_simp [ne_of_gt hn_pos]
    linarith
  exact ⟨hprops.2.2.1, hprops.2.2.2.2, hdim, hprop1, hε_lt_printed, hE0, rfl⟩

/-! ## Complete Theorem 1 (NLTS Theorem, c001, p. 2) -/

/-- Interface capturing the cited external good expanding qLDPC code family from
Section 3 (Theorem 9 of Dinur–Hsieh–Lin–Vidick [15] / Theorem 10 of
Leverrier–Zémor [25] + Hopkins–Lin [22]): constant-locality, commuting,
constant-rate, `m = Θ(n)` CSS codes whose check matrices `H_z, H_x` are
`(α, β)`-expanding on the minimal approximate-codeword sets `V_δ^z, V_δ^x`. -/
structure GoodExpandingQLDPCFamily where
  /-- Block length `n_r` of the `r`-th code in the family. -/
  n : ℕ → ℕ
  /-- Number of logical qubits `k_r`. -/
  k : ℕ → ℕ
  /-- The `r`-th CSS code. -/
  code : (r : ℕ) → CssCode (n r) (k r)
  /-- Unbounded block lengths (`n_r → ∞`). -/
  n_unbounded : ∀ N : ℕ, ∃ r : ℕ, N ≤ n r
  /-- Constant locality bound `q = O(1)` on all check rows. -/
  locality : ℕ
  /-- Constant rate lower bound `κ > 0` (`k_r ≥ κ n_r`). -/
  rateLo : ℝ
  rateLo_pos : 0 < rateLo
  /-- Check-count linear bounds `mLo n_r ≤ m_x, m_z ≤ mHi n_r`. -/
  mLo : ℝ
  mHi : ℝ
  mLo_pos : 0 < mLo
  mLo_le_mHi : mLo ≤ mHi
  /-- Small-set expansion parameters `(δ₀, α, β)` from Theorems 9 / 10. -/
  δ₀ : ℝ
  α : ℝ
  β : ℝ
  δ₀_pos : 0 < δ₀
  α_pos : 0 < α
  β_pos : 0 < β
  -- Per-code structural guarantees of the cited qLDPC family:
  rate_ge : ∀ r, rateLo * (n r : ℝ) ≤ (k r : ℝ)
  mx_bounds : ∀ r, mLo * (n r : ℝ) ≤ ((code r).mx : ℝ) ∧ ((code r).mx : ℝ) ≤ mHi * (n r : ℝ)
  mz_bounds : ∀ r, mLo * (n r : ℝ) ≤ ((code r).mz : ℝ) ∧ ((code r).mz : ℝ) ≤ mHi * (n r : ℝ)
  css_comm : ∀ r (i : Fin (code r).mx) (j : Fin (code r).mz),
    bitDot ((code r).Hx i) ((code r).Hz j) = 0
  css_dim : ∀ r,
    Module.finrank (ZMod 2) (code r).Cxperp + Module.finrank (ZMod 2) (code r).Czperp + k r = n r
  loc_x : ∀ r (i : Fin (code r).mx), hammingWeight ((code r).Hx i) ≤ locality
  loc_z : ∀ r (j : Fin (code r).mz), hammingWeight ((code r).Hz j) ≤ locality
  Hx_mem_Cxperp : ∀ r (i : Fin (code r).mx), (fun c => (code r).Hx i c) ∈ (code r).Cxperp
  Cxperp_ker_Hz : ∀ r, ∀ x ∈ (code r).Cxperp, (code r).Hz *ᵥ x = 0
  Czperp_ker_Hx : ∀ r, ∀ x ∈ (code r).Czperp, (code r).Hx *ᵥ x = 0
  Hz_rows_inj : ∀ r, Function.Injective fun j : Fin (code r).mz => (fun c => (code r).Hz j c)
  Hx_rows_inj : ∀ r, Function.Injective fun i : Fin (code r).mx => (fun c => (code r).Hx i c)
  Hx_rows_ne0 : ∀ r (i : Fin (code r).mx), (fun c => (code r).Hx i c) ≠ 0
  expZ : ∀ r (δ : ℝ), 0 ≤ δ → δ < δ₀ → IsExpanding (code r).Hz (minimalApproxZ (code r) δ) α β
  expX : ∀ r (δ : ℝ), 0 ≤ δ → δ < δ₀ → IsExpanding (code r).Hx (minimalApproxX (code r) δ) α β

/-- **Theorem 1 — No Low-Energy Trivial States (arXiv:2206.13228v4, p. 2, c001)**:
Given ANY good expanding qLDPC code family `F` (such as Dinur–Hsieh–Lin–Vidick [15]
Theorem 9 or Leverrier–Zémor [25] + Hopkins–Lin [22] Theorem 10), there exist
fixed constants `ε > 0`, `c_depth = 1 / (6 ln 2) > 0`, `m₁ = 2 mLo > 0`,
`m₂ = 2 mHi > 0`, and a threshold `N₀ : ℕ` such that for every code index `r`
with `N₀ ≤ F.n r`, letting `H_r = (F.code r).localHamiltonian`:
1. `H_r` is **Hermitian**, **positive semidefinite**, **commuting**,
   **`F.locality`-local (`O(1)`-local)**, and **frustration-free** (admitting an
   explicit normalized zero-energy ground state),
2. `H_r` consists of **`m_r = Θ(n_r)`** local terms (`m₁ n_r ≤ H_r.numTerms ≤ m₂ n_r`),
3. Every code in the family has **linear quantum distance** `d_r ≥ F.α · n_r` (Footnote 3),
4. For EVERY pure or mixed quantum state `ρ = circuitPreparedState C` prepared by
   ANY 2-qubit quantum circuit `C : QuantumCircuit (F.n r + a)` (with arbitrary
   ancillas `a : ℕ`) satisfying `tr(H_r ρ) < ε · n_r`, the circuit depth obeys
   `c_depth · log (n_r) ≤ C.depth` (`Ω(log n_r)`)! -/
theorem theorem1_nlts_complete (F : GoodExpandingQLDPCFamily) :
    ∃ (ε c_depth m₁ m₂ : ℝ) (N₀ : ℕ),
      0 < ε ∧ 0 < c_depth ∧ 0 < m₁ ∧ 0 < m₂ ∧
      (∀ r : ℕ, N₀ ≤ F.n r →
        let H := (F.code r).localHamiltonian
        -- (1) Explicit `O(1)`-local, commuting, frustration-free Hamiltonian:
        H.IsHermitian ∧ H.IsPsd ∧ H.Commuting ∧ H.IsLocal F.locality ∧ H.IsFrustrationFree ∧
        -- (2) `m = Θ(n)` local terms:
        (m₁ * (F.n r : ℝ) ≤ (H.numTerms : ℝ) ∧ (H.numTerms : ℝ) ≤ m₂ * (F.n r : ℝ)) ∧
        -- (3) Linear quantum distance `d ≥ α n`:
        ((∀ y : BitString (F.n r), (F.code r).Hz *ᵥ y = 0 → y ∉ (F.code r).Cxperp →
            F.α * (F.n r : ℝ) ≤ (hammingWeight y : ℝ)) ∧
         (∀ y : BitString (F.n r), (F.code r).Hx *ᵥ y = 0 → y ∉ (F.code r).Czperp →
            F.α * (F.n r : ℝ) ≤ (hammingWeight y : ℝ))) ∧
        -- (4) `Ω(log n)` circuit-depth lower bound for ALL low-energy states `tr(H ρ) < ε n`
        -- (both mixed states `ρ = circuitPreparedState C` and pure states `ψ` with `H.energy ψ < ε n`):
        (∀ (a : ℕ) (C : QuantumCircuit (F.n r + a)),
          (Matrix.trace (cssHamOp (F.code r) * (circuitPreparedState C).mat)).re < ε * (F.n r : ℝ) →
          c_depth * Real.log (F.n r : ℝ) ≤ (C.depth : ℝ)) ∧
        (∀ (a : ℕ) (C : QuantumCircuit (F.n r + a)) (ψ : BitString (F.n r) → ℂ),
          (circuitPreparedState C).mat = pureDensity ψ →
          H.energy ψ < ε * (F.n r : ℝ) →
          c_depth * Real.log (F.n r : ℝ) ≤ (C.depth : ℝ))) := by
  -- Choose `c₁ = max 1 (F.mHi / F.β) ≥ 1`, so BOTH Property 1 and the printed `epsilonBound` hold!
  let c₁ : ℝ := max 1 (F.mHi / F.β)
  have hc₁_ge1 : 1 ≤ c₁ := le_max_left _ _
  have hc₁_ge : F.mHi / F.β ≤ c₁ := le_max_right _ _
  have hc₁_pos : 0 < c₁ := by linarith
  have hmHi_pos : 0 < F.mHi := lt_of_lt_of_le F.mLo_pos F.mLo_le_mHi
  -- Uniform positive energy threshold `ε` from `epsilonBound_uniformly_positive`!
  obtain ⟨ε, hε_pos, N_eps, hε_le⟩ :=
    Qatlib.Papers.NLTSAnshu23.MainResults.epsilonBound_uniformly_positive
      hc₁_pos F.δ₀_pos F.α_pos F.rateLo_pos F.mLo_pos
  -- Threshold `N_log` for `c_depth * log n ≤ depth` from `theorem5_omega_log_constant`!
  obtain ⟨N_log, hN_log⟩ := theorem5_omega_log_constant F.α_pos
  let N_k : ℕ := Nat.ceil (1 / F.rateLo) + 1
  let N_m : ℕ := Nat.ceil (1 / F.mLo) + 1
  let N₀ : ℕ := max (max N_eps N_log) (max N_k N_m)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmLo_pos : 0 < F.mLo := F.mLo_pos
  refine ⟨ε, (1 : ℝ) / (6 * Real.log 2), 2 * F.mLo, 2 * F.mHi, N₀,
    hε_pos, by positivity, by positivity, by positivity, ?_⟩
  intro r hr
  have hr_eps : N_eps ≤ F.n r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hr_log : N_log ≤ F.n r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hr_k : N_k ≤ F.n r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr
  have hr_m : N_m ≤ F.n r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr
  -- Verify `1 ≤ F.k r`, `0 < mx`, `0 < mz`:
  have hk_ge1 : 1 ≤ F.k r := by
    have h1 : (1 / F.rateLo : ℝ) < (F.n r : ℝ) := by
      have : (Nat.ceil (1 / F.rateLo) : ℝ) < (F.n r : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / F.rateLo) < F.n r)
      exact lt_of_le_of_lt (Nat.le_ceil _) this
    have h2 : (1 : ℝ) < F.rateLo * (F.n r : ℝ) := by linarith [(div_lt_iff₀ F.rateLo_pos).mp h1]
    have h3 : (1 : ℝ) < (F.k r : ℝ) := lt_of_lt_of_le h2 (F.rate_ge r)
    exact_mod_cast le_of_lt h3
  have hmx_pos : 0 < (F.code r).mx := by
    have h1 : (1 / F.mLo : ℝ) < (F.n r : ℝ) := by
      have : (Nat.ceil (1 / F.mLo) : ℝ) < (F.n r : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / F.mLo) < F.n r)
      exact lt_of_le_of_lt (Nat.le_ceil _) this
    have h2 : (1 : ℝ) < F.mLo * (F.n r : ℝ) := by linarith [(div_lt_iff₀ F.mLo_pos).mp h1]
    have h3 : (0 : ℝ) < ((F.code r).mx : ℝ) := lt_of_lt_of_le (by linarith) (F.mx_bounds r).1
    exact_mod_cast h3
  have hmz_pos : 0 < (F.code r).mz := by
    have h1 : (1 / F.mLo : ℝ) < (F.n r : ℝ) := by
      have : (Nat.ceil (1 / F.mLo) : ℝ) < (F.n r : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / F.mLo) < F.n r)
      exact lt_of_le_of_lt (Nat.le_ceil _) this
    have h2 : (1 : ℝ) < F.mLo * (F.n r : ℝ) := by linarith [(div_lt_iff₀ F.mLo_pos).mp h1]
    have h3 : (0 : ℝ) < ((F.code r).mz : ℝ) := lt_of_lt_of_le (by linarith) (F.mz_bounds r).1
    exact_mod_cast h3
  -- Property 1 from §3 expansion (`property1_of_expansion_complete`):
  have hprop1 : (F.code r).HasProperty1 F.δ₀ c₁ F.α :=
    property1_of_expansion_complete (F.code r) F.β_pos (le_of_lt hmHi_pos)
      (F.mz_bounds r).2 (F.mx_bounds r).2 hc₁_ge
      (F.Cxperp_ker_Hz r) (F.Czperp_ker_Hx r) (F.expZ r) (F.expX r)
  -- Hamiltonian structural properties:
  have hHam := css_localHamiltonian_properties (F.code r)
    (F.css_comm r) (F.loc_x r) (F.loc_z r) (F.Hx_mem_Cxperp r) (F.Cxperp_ker_Hz r)
  have hExact := localHamiltonian_eq_cssHamOp (F.code r)
    (F.Hz_rows_inj r) (F.Hx_rows_inj r) (F.Hx_rows_ne0 r)
  -- `m = Θ(n)` bounds:
  have hnumTerms : 2 * F.mLo * (F.n r : ℝ) ≤ ((F.code r).localHamiltonian.numTerms : ℝ) ∧
      ((F.code r).localHamiltonian.numTerms : ℝ) ≤ 2 * F.mHi * (F.n r : ℝ) := by
    rw [hExact.1]
    push_cast
    have hx := F.mx_bounds r; have hz := F.mz_bounds r
    exact ⟨by linarith, by linarith⟩
  -- Linear quantum distance:
  have hdist := linear_distance_of_property1 (F.code r) F.δ₀_pos hprop1
  -- Depth lower bound for every low-energy state `tr(H ρ) < ε n`:
  have hdepth_mixed : ∀ (a : ℕ) (C : QuantumCircuit (F.n r + a)),
      (Matrix.trace (cssHamOp (F.code r) * (circuitPreparedState C).mat)).re < ε * (F.n r : ℝ) →
      (1 : ℝ) / (6 * Real.log 2) * Real.log (F.n r : ℝ) ≤ (C.depth : ℝ) := by
    intro a C hlt
    have hn_pos_nat : 0 < F.n r := by
      have := F.css_dim r; omega
    have hε_bound : ε ≤ epsilonBound (F.n r) (F.k r) (F.code r).mx (F.code r).mz F.δ₀ c₁ F.α :=
      hε_le (F.n r) (F.k r) (F.code r).mx (F.code r).mz hr_eps hn_pos_nat
        (F.rate_ge r) (F.mx_bounds r).1 (F.mz_bounds r).1
    -- Take `ε_eff = max 0 (tr(H ρ) / n) < ε ≤ epsilonBound`!
    have hn_pos : (0 : ℝ) < (F.n r : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    let ε_eff : ℝ := max 0 ((Matrix.trace (cssHamOp (F.code r) * (circuitPreparedState C).mat)).re / (F.n r : ℝ))
    have hε_eff_nn : 0 ≤ ε_eff := le_max_left _ _
    have hε_eff_lt : ε_eff < epsilonBound (F.n r) (F.k r) (F.code r).mx (F.code r).mz F.δ₀ c₁ F.α := by
      have hdiv : (Matrix.trace (cssHamOp (F.code r) * (circuitPreparedState C).mat)).re / (F.n r : ℝ) < ε :=
        (div_lt_iff₀ hn_pos).mpr hlt
      exact lt_of_lt_of_le (max_lt hε_pos hdiv) hε_bound
    have hE_le : (Matrix.trace (cssHamOp (F.code r) * (circuitPreparedState C).mat)).re ≤ ε_eff * (F.n r : ℝ) := by
      have h1 : (Matrix.trace (cssHamOp (F.code r) * (circuitPreparedState C).mat)).re / (F.n r : ℝ) ≤ ε_eff :=
        le_max_right _ _
      exact (div_le_iff₀ hn_pos).mp h1
    have hlog := hN_log (F.n r) hr_log
    have hth5 := theorem5_printed_of_c1_ge_one (F.code r) hk_ge1 hmx_pos hmz_pos (F.css_dim r)
      hprop1 F.δ₀_pos hc₁_ge1 F.α_pos hlog.1 hε_eff_nn hε_eff_lt C hE_le
    linarith [hlog.2]
  have hdepth_pure : ∀ (a : ℕ) (C : QuantumCircuit (F.n r + a)) (ψ : BitString (F.n r) → ℂ),
      (circuitPreparedState C).mat = pureDensity ψ →
      (F.code r).localHamiltonian.energy ψ < ε * (F.n r : ℝ) →
      (1 : ℝ) / (6 * Real.log 2) * Real.log (F.n r : ℝ) ≤ (C.depth : ℝ) := by
    intro a C ψ hmat hlt
    rw [hExact.2 ψ, ← hmat] at hlt
    exact hdepth_mixed a C hlt
  exact ⟨hHam.1, hHam.2.1, hHam.2.2.1, hHam.2.2.2.1, hHam.2.2.2.2,
    hnumTerms, hdist, hdepth_mixed, hdepth_pure⟩

end Qatlib.Papers.NLTSAnshu23.Complete
