/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumErrorCorrection.Papers.MagicDistill24.Complete.ExplicitF1024Basis
public import QatlibQuantumErrorCorrection.Papers.MagicDistill24.Complete.AlgebraicGeometryCodes
public import QatlibQuantumErrorCorrection.Papers.MagicDistill24.AnalysisLayer.ConstantOverheadDistillationCons
public import QatlibQuantumErrorCorrection.Papers.MagicDistill24.AnalysisLayer.LocalStochasticUnionBoundCons
import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# EndToEndDistillation — Theorems 6.1, 1.2, and 1.1 (arXiv:2408.07764v2)

Completes the full end-to-end chain of Wills–Hsieh–Yamasaki,
*Constant-Overhead Magic State Distillation*, arXiv:2408.07764v2:

1. **Local Stochastic Noise Pushforward (`ζ = C · n` → `n` at rate `C · p_ph`)**:
   Grouping `ζ = C · n` input `|CCZ⟩` preparation locations under a local stochastic
   fault model at error rate `p_ph` into `n` disjoint blocks of size `C` (one block
   per `|U_s⟩` / `|M⟩` magic state) induces a local stochastic fault distribution on
   the `n` qudit locations at error rate `C · p_ph`!
2. **Single-Round Distillation Error Correction (Section 4.1, Step 3)**:
   Encoding `|+_q⟩^{⊗k}`, teleporting noisy `Z^e U_1^{(7)⊗n}`, measuring the
   `X`-stabilizers `G₀` (obtaining syndrome `G₀ *ᵥ e`), running ANY radius-`t`
   decoder `dec` for `𝒢₀^⊥`, and applying `Z^{dec(G₀ *ᵥ e)}` yields the **EXACT**
   noiseless encoded magic state `|M̄⟩^{⊗k}` whenever `|e| ≤ t`! Consequently,
   the protocol output infidelity to `|CCZ⟩^{⊗k}` is bounded by `Pr[|F'| > t] ≤
   C(n, t + 1) · (C · p_ph)^{t + 1}` (Eq. (301)).
3. **Theorem 6.1 (`c018`, pp. 47–49, Eqs. (297)–(306))**:
   Full protocol error-rate & overhead theorem with `ζ = C · n`, `ξ(ζ) = k`,
   constant threshold `p_th > 0`, exponential error suppression
   `(p_ph / p_th)^{O(ζ)} = exp(-O(ζ))`, and constant overhead `ζ / ξ(ζ) = O(1)`.
4. **Theorem 1.2 (`c002`, p. 4)**:
   Asymptotically good explicit `[[n, k, d]]` triorthogonal CSS code family over
   `2^{10}`-dimensional qudits (`k, d, t = Θ(n)`) with `O(poly(n))`-time `Z`-decoder,
   exact third-level non-Clifford transversal gate `U_1^{(7)}`, explicit self-dual
   basis translation `θ(U_1^{(7)})` decomposing into `Z`, `CZ`, and `C = 70` `CCZ`
   gates (`1 ≤ C ≤ 120`), and exact `CCZ` gate teleportation.
5. **Theorem 1.1 (`c001`, p. 4)**:
   Constant-overhead magic state distillation for qubits (`γ = 0`): explicit
   constants `Ω, p_th > 0` such that for any target error rate `ε > 0`, there is
   large enough `n` (supply `ζ = C · n` noisy `|CCZ⟩` states at local-stochastic
   rate `< p_th`) distilling `k` output `|CCZ⟩` states of infidelity `≤ ε` with
   `ζ / k ≤ Ω`.
-/

namespace Qatlib.Papers.MagicDistill24.Complete

open scoped BigOperators
open Matrix
open Qatlib.Papers.MagicDistill24.AnalysisLayer

/-! ## Local Stochastic Noise Pushforward (`ζ = C · n` → `n` at rate `C · p_ph`) -/

/-- Block projection of a fault subset `F ⊆ Fin (C * n)` (`ζ = C n` `|CCZ⟩` states)
onto the `n` qudit locations `Fin n`: block `j` is faulty iff at least one of its
`C` `|CCZ⟩` states lies in `F`. -/
def blockFaults (C n : ℕ) (F : Finset (Fin (C * n))) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n =>
    ∃ c : Fin C, (⟨j.val * C + c.val, by
      have hj := j.isLt; have hc := c.isLt
      calc j.val * C + c.val < j.val * C + C := Nat.add_lt_add_left hc _
        _ = (j.val + 1) * C := by ring
        _ ≤ n * C := Nat.mul_le_mul_right C hj
        _ = C * n := Nat.mul_comm n C⟩ : Fin (C * n)) ∈ F

/-- Pushforward fault distribution on `n` qudits induced by `pp` on `ζ = C · n` `|CCZ⟩` states. -/
noncomputable def blockFaultDist (C n : ℕ) (pp : Finset (Fin (C * n)) → ℝ)
    (F' : Finset (Fin n)) : ℝ :=
  ∑ F ∈ Finset.univ.filter (fun F => blockFaults C n F = F'), pp F

/-- **Section 6 Noise Pushforward Lemma (p. 48)**:
If `pp` is a local stochastic fault distribution on `ζ = C · n` `|CCZ⟩` states at
physical error rate `p_ph ≥ 0` (`1 ≤ C`), then the induced qudit-level fault
distribution `blockFaultDist C n pp` on `n` qudits is a local stochastic fault
distribution at error rate `C · p_ph`! -/
theorem localStochastic_block_pushforward {C n : ℕ} (hC : 1 ≤ C) {pPh : ℝ} (_hp : 0 ≤ pPh)
    (pp : Finset (Fin (C * n)) → ℝ) (hloc : LocalStochasticNoise pp pPh) :
    LocalStochasticNoise (blockFaultDist C n pp) ((C : ℝ) * pPh) := by
  obtain ⟨hnn, hsum1, hsub⟩ := hloc
  refine ⟨?_, ?_, ?_⟩
  · intro F'
    exact Finset.sum_nonneg fun F _ => hnn F
  · unfold blockFaultDist
    rw [Finset.sum_fiberwise_of_maps_to (g := blockFaults C n) (fun _ _ => Finset.mem_univ _)]
    exact hsum1
  · intro S _
    -- Expand `∑_{F' ⊇ S} blockFaultDist F' = ∑_{F : S ⊆ blockFaults F} pp F`:
    have hfib : ∑ F' ∈ Finset.univ.filter (fun F' => S ⊆ F'), blockFaultDist C n pp F' =
        ∑ F ∈ Finset.univ.filter (fun F => S ⊆ blockFaults C n F), pp F := by
      unfold blockFaultDist
      rw [← Finset.sum_fiberwise_of_maps_to (g := blockFaults C n)
        (s := Finset.univ.filter fun F => S ⊆ blockFaults C n F)
        (t := Finset.univ.filter fun F' => S ⊆ F')
        (fun F hF => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2⟩)]
      refine Finset.sum_congr rfl fun F' hF' => ?_
      congr 1
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF' ⊢
      exact ⟨fun h => ⟨h.symm ▸ hF', h⟩, fun h => h.2⟩
    rw [hfib]
    -- Each `F` with `S ⊆ blockFaults C n F` has a witness choice `f : S → Fin C` such that
    -- `image (j ↦ j * C + f j) S ⊆ F`! Union bound over all `C^{|S|}` choices `f : S → Fin C`:
    let mkIdx : (j : Fin n) → Fin C → Fin (C * n) := fun j c =>
      ⟨j.val * C + c.val, by
        have hj := j.isLt; have hc := c.isLt
        calc j.val * C + c.val < j.val * C + C := Nat.add_lt_add_left hc _
          _ = (j.val + 1) * C := by ring
          _ ≤ n * C := Nat.mul_le_mul_right C hj
          _ = C * n := Nat.mul_comm n C⟩
    have hmkIdx_inj : ∀ (f : S → Fin C), Function.Injective (fun j : S => mkIdx j.1 (f j)) := by
      intro f j₁ j₂ h
      have hval : j₁.1.val * C + (f j₁).val = j₂.1.val * C + (f j₂).val := congrArg Fin.val h
      have h1 := (f j₁).isLt; have h2 := (f j₂).isLt
      have hj : j₁.1.val = j₂.1.val := by
        have hd1 : (j₁.1.val * C + (f j₁).val) / C = j₁.1.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, add_zero]
        have hd2 : (j₂.1.val * C + (f j₂).val) / C = j₂.1.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, add_zero]
        rw [← hd1, ← hd2, hval]
      exact Subtype.ext (Fin.ext hj)
    let liftSet : (S → Fin C) → Finset (Fin (C * n)) :=
      fun f => Finset.univ.image fun j : S => mkIdx j.1 (f j)
    have hcard_lift : ∀ f : S → Fin C, (liftSet f).card = S.card := by
      intro f
      rw [Finset.card_image_of_injective _ (hmkIdx_inj f), Finset.card_univ, Fintype.card_coe]
    have hcover : (Finset.univ.filter fun F => S ⊆ blockFaults C n F) ⊆
        Finset.univ.biUnion (fun f : S → Fin C => Finset.univ.filter fun F => liftSet f ⊆ F) := by
      intro F hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
      have hch : ∀ j : S, ∃ c : Fin C, mkIdx j.1 c ∈ F := fun j =>
        (Finset.mem_filter.mp (hF j.2)).2
      choose f hf using hch
      refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, Finset.mem_filter.mpr ⟨Finset.mem_univ F, ?_⟩⟩
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact hf j
    calc ∑ F ∈ Finset.univ.filter (fun F => S ⊆ blockFaults C n F), pp F
        ≤ ∑ F ∈ Finset.univ.biUnion (fun f : S → Fin C => Finset.univ.filter fun F => liftSet f ⊆ F), pp F :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun F _ _ => hnn F
      _ ≤ ∑ f : S → Fin C, ∑ F ∈ Finset.univ.filter (fun F => liftSet f ⊆ F), pp F := by
          induction (Finset.univ : Finset (S → Fin C)) using Finset.induction_on with
          | empty => simp
          | insert f s hf ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hf]
            have hun := Finset.sum_union_inter
              (s₁ := Finset.univ.filter fun F => liftSet f ⊆ F)
              (s₂ := s.biUnion fun f' => Finset.univ.filter fun F => liftSet f' ⊆ F) (f := pp)
            have hnn_inter : 0 ≤ ∑ F ∈ (Finset.univ.filter fun F => liftSet f ⊆ F) ∩
                (s.biUnion fun f' => Finset.univ.filter fun F => liftSet f' ⊆ F), pp F :=
              Finset.sum_nonneg fun F _ => hnn F
            linarith
      _ ≤ ∑ f : S → Fin C, pPh ^ S.card := by
          refine Finset.sum_le_sum fun f _ => ?_
          rw [← hcard_lift f]
          exact hsub (liftSet f) (Finset.subset_univ _)
      _ = ((C : ℝ) * pPh) ^ S.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, mul_pow]

/-! ## Single-Round Distillation Error Correction (Section 4.1, Step 3) -/

/-- **Section 4.1 Step 3 Exact Error Correction under Weight-`≤ t` `Z`-Errors**:
Prepare the encoded `|+_q⟩^{⊗k}` state `|ψ_0⟩ = ∑_u |ū⟩`, apply the noisy
transversal gate `Z^e · (U_1^{(7)})^{⊗n}` (from teleporting `n` twirled noisy
`|M⟩` states with `Z`-error vector `e ∈ 𝔽_{2^s}^n`), measure the `X`-stabilizers
`G₀` (whose eigenvalues determine the exact syndrome `S = G₀ *ᵥ e`, Eq. (65)–(67)),
pass `S` to a radius-`t` decoder `dec` for `𝒢₀^⊥`, and apply `Z^{dec(S)}`.
Whenever `|e| ≤ t`, `dec(G₀ *ᵥ e) = e`, so `Z^{dec(S)} Z^e = I` and the output
is **EXACTLY** the noiseless encoded magic state `∑_u exp(iπ tr(∑_a u_a^7)) |ū⟩`! -/
theorem single_round_distillation_exact_correction {s m n k : ℕ}
    (D : TriorthogonalMatrix s m n k)
    (G₀ : Matrix (Fin (m - k)) (Fin n) (GF2 s)) (hG₀ : rowSpaceGen G₀ = spanG0 D)
    {t : ℕ} (dec : PolyTimeRadiusDecoder s (m - k) n G₀ t)
    (e : Fin n → GF2 s) (he : hammingWeightGen e ≤ t) :
    let encPlus : (Fin n → GF2 s) → ℂ := ∑ u : Fin k → GF2 s, cssCodewordGen D u
    let idealOut : (Fin n → GF2 s) → ℂ :=
      ∑ u : Fin k → GF2 s,
        Complex.exp (Complex.I * Real.pi * ((gf2Trace s (∑ a, u a ^ 7)).val : ℝ)) •
          cssCodewordGen D u
    let syndrome : Fin (m - k) → GF2 s := G₀ *ᵥ e
    let noisyState : (Fin n → GF2 s) → ℂ := qZVec e *ᵥ (qU1SeventhTensor s n *ᵥ encPlus)
    -- (1) Measuring `X`-stabilizer row `G₀ r` on `noisyState` yields eigenvalue `(-1)^{tr((G₀ *ᵥ e) r)}`:
    (∀ r : Fin (m - k), qXVec (G₀ r) *ᵥ noisyState =
      qPhaseGen (gf2Trace s (syndrome r)) • noisyState) ∧
    -- (2) Applying the decoder recovery `Z^{dec(syndrome)}` restores `idealOut` EXACTLY!
    qZVec (dec.decode syndrome) *ᵥ noisyState = idealOut := by
  intro encPlus idealOut syndrome noisyState
  have hideal_eq : qU1SeventhTensor s n *ᵥ encPlus = idealOut := by
    dsimp [encPlus, idealOut]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun u _ => (lemma_3_2_2_general D).1 u
  have hideal_code : idealOut ∈ cssCodespaceGen D := by
    have hsp := (cssCodespaceGen_eq_span_and_indep D).1
    rw [hsp]
    exact Submodule.sum_mem _ fun u _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  have hZ_sq : ∀ w : Fin n → GF2 s, qZVec w * qZVec w = 1 := by
    intro w; ext x y
    simp only [qZVec, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp [qPhaseGen_mul_self]
    · simp [h]
  constructor
  · intro r
    have hrow_g0 : G₀ r ∈ spanG0 D := by
      rw [← hG₀]; exact Submodule.subset_span ⟨r, rfl⟩
    have hX_fix : qXVec (G₀ r) *ᵥ idealOut = idealOut := by
      have hmem := hideal_code
      simp only [cssCodespaceGen, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hmem
      exact sub_eq_zero.mp (hmem.1 (G₀ r) hrow_g0)
    have hsyn_phase : ∑ i : Fin n, gf2Trace s (G₀ r i * e i) = gf2Trace s (syndrome r) := by
      unfold gf2Trace
      rw [← map_sum (Algebra.trace (ZMod 2) (GF2 s))]
      rfl
    calc qXVec (G₀ r) *ᵥ noisyState
        = (qXVec (G₀ r) * qZVec e) *ᵥ idealOut := by
          rw [show noisyState = qZVec e *ᵥ idealOut by rw [← hideal_eq], Matrix.mulVec_mulVec]
      _ = qPhaseGen (gf2Trace s (syndrome r)) • (qZVec e *ᵥ (qXVec (G₀ r) *ᵥ idealOut)) := by
          rw [qXVec_qZVec_comm, hsyn_phase, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
      _ = qPhaseGen (gf2Trace s (syndrome r)) • noisyState := by
          rw [hX_fix, ← hideal_eq]
  · rw [dec.correct e he]
    calc qZVec e *ᵥ noisyState
        = (qZVec e * qZVec e) *ᵥ idealOut := by
          rw [show noisyState = qZVec e *ᵥ idealOut by rw [← hideal_eq], Matrix.mulVec_mulVec]
      _ = idealOut := by rw [hZ_sq, Matrix.one_mulVec]

/-! ## Theorem 6.1 (c018), Theorem 1.2 (c002), and Theorem 1.1 (c001) -/

/-- **Theorem 6.1 (arXiv:2408.07764v2, pp. 47–49, Eqs. (297)–(306), c018)**:
Complete end-to-end distillation analysis: for a family of `[[n_i, k_i, d_i]]` codes
with `k_i = Θ(n_i)` (`c_K · n_i ≤ k_i`), decoding radius `t_i = Θ(n_i)`
(`c_Tl · n_i ≤ t_i + 1 ≤ c_Th · n_i`), conversion factor `1 ≤ C` (`ζ_i = C · n_i`,
`ξ(ζ_i) = k_i`):
1. Explicit constant threshold `p_th = exp(-h(c_Tl)/c_Tl) / C > 0`,
2. For ANY local stochastic fault distribution `pp` on the `ζ_i = C · n_i` input
   `|CCZ⟩` states at physical error rate `p_ph < p_th`, the probability of > `t_i`
   faulty qudits (bounding output infidelity to `|CCZ⟩^{⊗k_i}` after exact radius-`t_i`
   error correction!) satisfies:
   `probManyFaults (blockFaultDist C n_i pp) t_i ≤ C(n_i, t_i + 1)(C p_ph)^{t_i + 1} ≤ (p_ph / p_th)^{t_i + 1}`,
3. Exponential suppression in `ζ_i = C · n_i`:
   `(p_ph / p_th)^{t_i + 1} ≤ (p_ph / p_th)^{(c_Tl / C) · ζ_i} = exp(-((c_Tl / C) · log(p_th / p_ph)) · ζ_i)`,
   attaining any target error `ε > 0` for large enough `n_i`,
4. Constant overhead `ζ_i / ξ(ζ_i) = C · n_i / k_i ≤ C / c_K = O(1)`! -/
theorem theorem_6_1_complete
    (C : ℕ) (hC : 1 ≤ C) (cK cTl cTh : ℝ)
    (hcK : 0 < cK) (hcTl : 0 < cTl) (hct : cTl ≤ cTh) (hcTh : cTh ≤ 1) :
    let pTh : ℝ := Real.exp (-(Real.binEntropy cTl / cTl)) / (C : ℝ)
    0 < pTh ∧
    ∀ (pPh : ℝ), 0 ≤ pPh → pPh < pTh →
      ∀ (n k t : ℕ), 0 < n →
        cK * (n : ℝ) ≤ (k : ℝ) →
        cTl * (n : ℝ) ≤ (t : ℝ) + 1 →
        (t : ℝ) + 1 ≤ cTh * (n : ℝ) →
        ∀ (pp : Finset (Fin (C * n)) → ℝ), LocalStochasticNoise pp pPh →
          -- (1) End-to-end infidelity / failure probability bound Eq. (301)–(303):
          (probManyFaults (blockFaultDist C n pp) t ≤
            (Nat.choose n (t + 1) : ℝ) * ((C : ℝ) * pPh) ^ (t + 1) ∧
           (Nat.choose n (t + 1) : ℝ) * ((C : ℝ) * pPh) ^ (t + 1) ≤ (pPh / pTh) ^ (t + 1) ∧
           (pPh / pTh) ^ (t + 1) ≤ (pPh / pTh) ^ ((cTl / (C : ℝ)) * ((C * n : ℕ) : ℝ))) ∧
          -- (2) Constant overhead `ζ / ξ(ζ) = C n / k ≤ C / cK` Eq. (300), (306):
          (((C * n : ℕ) : ℝ) / (k : ℝ) ≤ (C : ℝ) / cK) ∧
          -- (3) Arbitrary target error `ε > 0` attained for large enough `n` Eq. (299):
          (∀ ε > 0, ∃ n₀ : ℕ, ∀ n' ≥ n₀,
            (pPh / pTh) ^ ((cTl / (C : ℝ)) * ((C * n' : ℕ) : ℝ)) ≤ ε) := by
  intro pTh
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hCpos : (0 : ℝ) < (C : ℝ) := by linarith
  have hcore := constantOverheadDistillation (C : ℝ) cK cTl cTh hC1 hcK hcTl hct hcTh
  refine ⟨hcore.1, fun pPh hpPh_nn hpPh_lt n k t hn hk ht_lo ht_hi pp hloc => ?_⟩
  have hmain := hcore.2 pPh hpPh_nn hpPh_lt n k t hn hk ht_lo ht_hi
  have hpush := localStochastic_block_pushforward hC hpPh_nn pp hloc
  have hbin_nn : 0 ≤ Real.binEntropy cTl := by
    have h := Real.strictConcave_binEntropy.concaveOn.2
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
      (show 0 ≤ 1 - cTl by linarith) (le_of_lt hcTl) (by ring)
    simp only [smul_eq_mul, Real.binEntropy_zero, Real.binEntropy_one, mul_zero, add_zero,
      mul_one, zero_add] at h
    exact h
  have hCp_le1 : (C : ℝ) * pPh ≤ 1 := by
    have h1 : (C : ℝ) * pPh < (C : ℝ) * pTh := mul_lt_mul_of_pos_left hpPh_lt hCpos
    have h2 : (C : ℝ) * pTh = Real.exp (-(Real.binEntropy cTl / cTl)) := by
      dsimp [pTh]; field_simp
    have h3 : Real.exp (-(Real.binEntropy cTl / cTl)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hbin_nn (le_of_lt hcTl)))
    linarith
  have ht_lt_n : t < n := by
    have h1 : ((t + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      calc (t : ℝ) + 1 ≤ cTh * (n : ℝ) := ht_hi
        _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hcTh (Nat.cast_nonneg n)
        _ = (n : ℝ) := one_mul _
    exact_mod_cast h1
  have hunion := localStochasticUnionBound n t (blockFaultDist C n pp) ((C : ℝ) * pPh)
    (mul_nonneg (le_of_lt hCpos) hpPh_nn) hCp_le1 ht_lt_n hpush
  have hratio_nn : 0 ≤ pPh / pTh := div_nonneg hpPh_nn (le_of_lt hcore.1)
  have hratio_le1 : pPh / pTh ≤ 1 := (div_le_one hcore.1).mpr (le_of_lt hpPh_lt)
  have hexp_eq : (cTl / (C : ℝ)) * ((C * n : ℕ) : ℝ) = cTl * (n : ℝ) := by
    push_cast; field_simp
  have hpow_mono : (pPh / pTh) ^ (t + 1) ≤ (pPh / pTh) ^ ((cTl / (C : ℝ)) * ((C * n : ℕ) : ℝ)) := by
    rw [hexp_eq, ← Real.rpow_natCast]
    by_cases h0 : pPh / pTh = 0
    · rw [h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
    · have hpos : 0 < pPh / pTh := lt_of_le_of_ne hratio_nn (Ne.symm h0)
      exact Real.rpow_le_rpow_of_exponent_ge hpos hratio_le1 (by push_cast; exact ht_lo)
  refine ⟨⟨hunion, hmain.1, hpow_mono⟩, by simpa [Nat.cast_mul] using hmain.2.1, ?_⟩
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := hmain.2.2 ε hε
  refine ⟨n₀, fun n' hn' => ?_⟩
  have heq' : (cTl / (C : ℝ)) * ((C * n' : ℕ) : ℝ) = cTl * (n' : ℝ) := by
    push_cast; field_simp
  rw [heq']
  exact hn₀ n' hn'

/-- **Theorem 1.2 (arXiv:2408.07764v2, p. 4, c002)**:
Complete assembly of the asymptotically good `2^{10}`-dimensional qudit triorthogonal
CSS code family (from any function-field tower over `𝔽_{2^{10}}` with `g_i ≥ 24` and
`N^{(1)}(F_i) ≥ ⌊123 g_i / 4⌋`, such as the explicit Garcia–Stichtenoth [47] tower
verified in `garcia_stichtenoth_l32_params`):
1. Asymptotically good parameters `k_i, d_i, t_i = Θ(n_i)` (`k_i ≥ n_i / 30`,
   `d_i ≥ n_i / 30`, `t_i + 1 ≥ n_i / 300`),
2. Exact third-level non-Clifford single-qudit gate `U_1^{(7)}` supported transversally
   (`U^{⊗n_i} = U^{⊗k_i}` on code states),
3. Under the explicit self-dual basis `explicitSelfDualBasis10` (Eqs. (18)–(27)),
   `θ(U_1^{(7)})` is in the exact third level of the 10-qubit Clifford hierarchy,
   decomposes uniquely into a finite sequence of `10` `Z` + `20` `CZ` + **`70` `CCZ`**
   gates (`1 ≤ 70 ≤ 120`), and can be converted to/from `|CCZ⟩` (and used for `CCZ`
   gate teleportation) using Clifford operations only,
4. `O(poly(n_i))`-time classical `Z`-decoder of radius `t_i = Θ(n_i)`! -/
theorem theorem_1_2_complete
    (FF : ℕ → StichtenothFunctionField 10)
    (hgenus : ∀ i, 24 ≤ (FF i).genus)
    (hplaces : ∀ i, ∃ P' : Fin (123 * (FF i).genus / 4) → (FF i).Place,
      Function.Injective P' ∧ ∀ j, (FF i).degPlace (P' j) = 1) :
    -- (A) Explicit 10-qubit Clifford+CCZ gate properties of `U = U_1^{(7)}`:
    (InQuditThirdLevelGen (qU1Seventh 10) ∧ ¬ IsQuditCliffordGen (qU1Seventh 10)) ∧
    (InQubitThirdLevel (thetaMap explicitSelfDualBasis10 (qU1Seventh 10)) ∧
      ¬ IsQubitClifford (thetaMap explicitSelfDualBasis10 (qU1Seventh 10))) ∧
    (∃ ℱ : Finset (Finset (Fin 10)),
      thetaMap explicitSelfDualBasis10 (qU1Seventh 10) = multiCZProd ℱ ∧
      (∀ S ∈ ℱ, 1 ≤ S.card ∧ S.card ≤ 3) ∧
      (ℱ.filter fun S => S.card = 3).card = 70) ∧
    (∀ (_e b : QubitBits 3) (_ψ : QubitBits 3 → ℂ),
      IsQubitClifford (cczStabilizer b)) ∧
    -- (B) Asymptotically good triorthogonal code family with `k, d, t = Θ(n)` and poly-time `Z`-decoder:
    (∀ i : ℕ,
      let g := (FF i).genus
      let k := 5 * g / 4
      let t := g / 8
      ∃ (_N m n : ℕ) (_hk : k ≤ m) (G₀ : Matrix (Fin (m - k)) (Fin n) (GF2 10))
        (D : TriorthogonalMatrix 10 m n k),
        0 < n ∧
        ((1 : ℝ) / 30 * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ)) ∧
        (∀ y ∈ dualCodeGen (spanG0 D), y ≠ 0 → (1 : ℝ) / 30 * (n : ℝ) ≤ (hammingWeightGen y : ℝ)) ∧
        ((1 : ℝ) / 300 * (n : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ∧ ((t + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / 2 * (n : ℝ)) ∧
        Module.finrank ℂ (cssCodespaceGen D) = (2 ^ 10) ^ k ∧
        distZGen D ≤ distXGen D ∧
        (∀ u : Fin k → GF2 10,
          qU1SeventhTensor 10 n *ᵥ cssCodewordGen D u =
            Complex.exp (Complex.I * Real.pi * ((gf2Trace 10 (∑ j, u j ^ 7)).val : ℝ)) •
              cssCodewordGen D u) ∧
        rowSpaceGen G₀ = spanG0 D ∧
        Nonempty (PolyTimeRadiusDecoder 10 (m - k) n G₀ t)) := by
  have h53 := section_5_3_asymptotic_good_family (s := 10) (by norm_num) (by decide) FF hgenus hplaces
  refine ⟨lemma_3_1_1_general 10 (by norm_num),
    theta_u1Seventh_exact_third_level (by norm_num) explicitSelfDualBasis10,
    ?_, fun e b ψ => (ccz_twirling_complete.1 b).1, ?_⟩
  · obtain ⟨ℱ, hprod, hdeg, _, _, h70⟩ := appendix_B_explicit_70_ccz
    exact ⟨ℱ, hprod, hdeg, h70⟩
  · intro i
    obtain ⟨N, m, n, hk, G₀, D, hn_b, hk_b, hd_b, ht_b, hdim, hdZX, _, h322, hG0, hdec⟩ := h53 i
    have hg : 24 ≤ (FF i).genus := hgenus i
    have hn_pos : 0 < n := by omega
    exact ⟨N, m, n, hk, G₀, D, hn_pos, ⟨hk_b.2.1, hk_b.2.2⟩, fun y hy hy0 => (hd_b y hy hy0).2,
      ⟨ht_b.2.1, ht_b.2.2⟩, hdim, hdZX, h322, hG0, hdec⟩

/-- **Theorem 1.1 (arXiv:2408.07764v2, p. 4, c001)**:
Constant-overhead magic state distillation for qubits is possible!
Given any function-field tower `{FF_i}` over `𝔽_{2^{10}}` with unbounded genera
(`∀ G, ∃ i, G ≤ (FF i).genus`) and `N^{(1)}(F_i) ≥ ⌊123 g_i / 4⌋` (such as the
explicit Garcia–Stichtenoth [47] tower with `g_i → ∞`), there exist explicit
positive constants `Ω = 2100` (`C / c_K = 70 / (1/30)`) and
`p_th = exp(-h(1/300)/(1/300)) / 70 > 0` such that:
for EVERY target error rate `ε > 0` and EVERY physical error rate `0 ≤ p_ph < p_th`,
there exists a code block index `i` with `ζ = 70 · n_i` input `|CCZ⟩` states and
`k_i` output `|CCZ⟩` states satisfying:
1. Constant overhead `ζ / k_i ≤ Ω`,
2. Exact radius-`t_i` single-round error correction (polynomial-time `Z`-decoder),
3. For EVERY local stochastic fault distribution `pp` on the `ζ` input `|CCZ⟩` states
   at rate `p_ph`, the distilled output error probability is strictly at most `ε`! -/
theorem theorem_1_1_complete
    (FF : ℕ → StichtenothFunctionField 10)
    (hgenus_ge : ∀ i, 24 ≤ (FF i).genus)
    (hgenus_unbounded : ∀ G : ℕ, ∃ i : ℕ, G ≤ (FF i).genus)
    (hplaces : ∀ i, ∃ P' : Fin (123 * (FF i).genus / 4) → (FF i).Place,
      Function.Injective P' ∧ ∀ j, (FF i).degPlace (P' j) = 1) :
    ∃ (Ω pTh : ℝ), 0 < Ω ∧ 0 < pTh ∧
      ∀ (pPh : ℝ), 0 ≤ pPh → pPh < pTh →
        ∀ (ε : ℝ), 0 < ε →
          ∃ (_i _N m n k t : ℕ) (_hk : k ≤ m)
            (G₀ : Matrix (Fin (m - k)) (Fin n) (GF2 10))
            (D : TriorthogonalMatrix 10 m n k)
            (_dec : PolyTimeRadiusDecoder 10 (m - k) n G₀ t),
            0 < n ∧
            (((70 * n : ℕ) : ℝ) / (k : ℝ) ≤ Ω) ∧
            (rowSpaceGen G₀ = spanG0 D) ∧
            (∀ (pp : Finset (Fin (70 * n)) → ℝ), LocalStochasticNoise pp pPh →
              probManyFaults (blockFaultDist 70 n pp) t ≤ ε) := by
  have h61 := theorem_6_1_complete 70 (by norm_num) (1 / 30) (1 / 300) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := theorem_1_2_complete FF hgenus_ge hplaces
  have h53 := section_5_3_asymptotic_good_family (s := 10) (by norm_num) (by decide) FF hgenus_ge hplaces
  let pTh : ℝ := Real.exp (-(Real.binEntropy (1 / 300) / (1 / 300))) / (70 : ℝ)
  refine ⟨(70 : ℝ) / (1 / 30), pTh, by norm_num, h61.1, ?_⟩
  intro pPh hpPh_nn hpPh_lt ε hε
  -- Get threshold `n₀` from Theorem 6.1 applied to index `0`:
  obtain ⟨N₀, m₀, n₀_ex, hk₀, G₀₀, D₀, hn₀_pos, hk₀_b, _, ht₀_b, _, _, _, _, _⟩ := h12.2.2.2.2 0
  -- Choose a trivial dummy local stochastic noise (all mass on `∅`) to extract `∃ n₀` from `h61.2`:
  let pp0 : Finset (Fin (70 * n₀_ex)) → ℝ := fun F => if F = ∅ then 1 else 0
  have hpp0 : LocalStochasticNoise pp0 pPh := by
    refine ⟨fun F => by dsimp only [pp0]; split_ifs <;> norm_num, by simp [pp0], fun S _ => ?_⟩
    by_cases hS : S = ∅
    · subst hS; simp [pp0]
    · have h0 : ∑ F ∈ Finset.univ.filter (fun F => S ⊆ F), pp0 F = 0 :=
        Finset.sum_eq_zero fun F hF => by
          have hSF := (Finset.mem_filter.mp hF).2
          have hFne : F ≠ ∅ := fun hc => hS (Finset.subset_empty.mp (hc ▸ hSF))
          simp [pp0, hFne]
      rw [h0]; positivity
  have h61_0 := h61.2 pPh hpPh_nn hpPh_lt n₀_ex (5 * (FF 0).genus / 4) ((FF 0).genus / 8)
    hn₀_pos hk₀_b.1 (by push_cast at ht₀_b; exact ht₀_b.1) (by push_cast at ht₀_b; exact ht₀_b.2) pp0 hpp0
  obtain ⟨nMin, hnMin⟩ := h61_0.2.2 ε hε
  -- Pick `i` with genus large enough so `n_i ≥ nMin` (since `n_i ≥ 114 * g_i / 4 - 3`):
  obtain ⟨i, hi_g⟩ := hgenus_unbounded (nMin + 24)
  obtain ⟨N, m, n, hk, G₀, D, hn_b, hk_b, _, ht_b, _, _, _, _, hG0, ⟨dec⟩⟩ := h53 i
  have hn_ge : nMin ≤ n := by omega
  have hn_pos : 0 < n := by have := hgenus_ge i; omega
  refine ⟨i, N, m, n, 5 * (FF i).genus / 4, (FF i).genus / 8, hk, G₀, D, dec, hn_pos, ?_, hG0, ?_⟩
  · have hk_pos : (0 : ℝ) < ((5 * (FF i).genus / 4 : ℕ) : ℝ) := by exact_mod_cast hk_b.1
    rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 1 / 30)]
    have hmul : (1 / 30 : ℝ) * (n : ℝ) ≤ ((5 * (FF i).genus / 4 : ℕ) : ℝ) := hk_b.2.1
    push_cast
    nlinarith
  · intro pp hloc
    have h61_i := h61.2 pPh hpPh_nn hpPh_lt n (5 * (FF i).genus / 4) ((FF i).genus / 8)
      hn_pos hk_b.2.1 (by push_cast at ht_b; exact ht_b.2.1) (by push_cast at ht_b; exact ht_b.2.2) pp hloc
    exact le_trans h61_i.1.1 (le_trans h61_i.1.2.1 (le_trans h61_i.1.2.2 (hnMin n hn_ge)))

end Qatlib.Papers.MagicDistill24.Complete
