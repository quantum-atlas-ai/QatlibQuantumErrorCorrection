/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumErrorCorrection.Papers.MagicDistill24.Complete.TriorthogonalGeneral
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# AlgebraicGeometryCodes — Section 5.1, 5.2, 5.3 & Theorem 5.1 (arXiv:2408.07764v2)

Formalizes the complete algebraic-geometry triorthogonal code construction of
Wills–Hsieh–Yamasaki, *Constant-Overhead Magic State Distillation*, arXiv:2408.07764v2
(Section 5, pp. 36–47):

* **Stichtenoth [44] Function Field Interface** (`StichtenothFunctionField s`):
  Cleanly packages ONLY the cited textbook foundations of Section 2.3 (places,
  rational places, discrete valuations `ν_P`, divisors with degree, Riemann–Roch
  spaces `ℒ(D)` with `l(D)`, canonical divisor `W` of degree `2g - 2`, Riemann's
  theorem, Duality Theorem 2.3, adeles `A_F` and `A_F(D)`, Weil differentials
  `Ω_F(D)` vanishing on principal adeles, local components `ω_P(x) = ω(ι_P(x))`
  with Prop. 2.3.5 & Prop. 5.1.1, AG code evaluation `C_L(D, A)` with Theorem 2.4,
  and Stichtenoth's Algorithm 8.5.4 efficient dual AG decoder under Eqs. (109)–(111)).
* **Claim 5.1.1 (`c013`, p. 38, Eqs. (221)–(226))**: From `(ω₀) ≥ 7A + E - D'' + ∑_{P ∈ P₀} P`
  and `deg((ω₀)) = 2g - 2`, proves `|P₀| = M ≤ g` and `n' - 2 ≥ N ≥ n' - 2 - g`.
* **Claim 5.1.2 (`c014`, p. 39, Eqs. (235)–(236))**: With the **true** local adele
  embedding `ι_P(X)` (value `X` at `P` and `0` elsewhere, Definition 2.3.18), proves
  `ι_P(X) ∈ A_F(7A + E - D)` for every place `P ∉ 𝒫`, and deduces Eq. (241)
  `∑_{i=1}^N x₁(P_i)⋯x₇(P_i) ω_{0 P_i}(1) = 0`.
* **Claim 5.1.3 (`c015`, p. 40, Eq. (242))**: For ALL `s ≥ 1` with `3 ∤ s`, proves
  `ω_{0 P_i}(1) ≠ 0` on `𝒫 = 𝒫'' \ 𝒫₀` and constructs `w_i ∈ 𝔽_{2^s} \ {0}` with
  `w_i^7 = ω_{0 P_i}(1)`.
* **Section 5.2 Puncturing & Lemma 5.2.1 (`c017`, pp. 41–44, Eqs. (247)–(272))**:
  Proves `d((C̃)^⊥) = d(C^⊥) ≥ a - (2g - 2) > k`, puts a generator matrix of `C̃`
  into standard form `G̃ = [[I_k, G₁], [0, G₀]]`, punctures to a `TriorthogonalMatrix`,
  proves `G₀` generates `m̃_w(C_short)` via the evaluation isomorphism
  `L(A - P₁ - … - P_k) ≃ {x ∈ C | x₁ = … = x_k = 0}` of dimension `m - k`,
  proves `d_Z ≥ d_cl(G₀^⊥) ≥ a - k - (2g - 2)`, and proves existence of the
  divisor `A₁` satisfying Stichtenoth's Algorithm 8.5.4 decoding conditions (270)–(271)
  for every `0 < t ≤ ([a - k - (2g - 2)] - g - 1) / 2`.
* **Theorem 5.1 (`c012`, pp. 36–37 & Section 5.3 pp. 45–47, Eqs. (196)–(206), (274)–(296))**:
  Proves both the general construction for ANY function-field family (`s ≥ 10, 3 ∤ s`)
  and the Section 5.3 asymptotic instantiation (`n' = ⌊123g/4⌋`, `a = ⌊9g/2⌋`,
  `k = ⌊5g/4⌋`, `t = ⌊g/8⌋`) achieving `k_i = Θ(n_i)`, `d_i = Θ(n_i)`, `t_i = Θ(n_i)`,
  plus exact verification of the Garcia–Stichtenoth tower formulas Eqs. (287)–(296)!
-/

namespace Qatlib.Papers.MagicDistill24.Complete

open scoped BigOperators
open Matrix

/-! ## Stichtenoth [44] Algebraic Function Field Interface (Section 2.3) -/

/-- A divisor `D = ∑_P n_P P` on a set of places `Place` (Definition 2.3.8). -/
abbrev Divisor (Place : Type*) := Place →₀ ℤ

/-- Positivity of a divisor: `D ≥ 0` iff `D P ≥ 0` for every place `P` (Definition 2.3.9). -/
def Divisor.IsPos {Place : Type*} (D : Divisor Place) : Prop :=
  ∀ P, 0 ≤ D P

/-- Partial order `D₁ ≥ D₂` on divisors: `∀ P, D₂ P ≤ D₁ P`. -/
def Divisor.Ge {Place : Type*} (D₁ D₂ : Divisor Place) : Prop :=
  ∀ P, D₂ P ≤ D₁ P

/-- An adele `α ∈ A_F` assigning a field element `α_P ∈ F` to each place `P` (Definition 2.3.14). -/
abbrev Adele (Place F : Type*) := Place → F

/-- **True local adele embedding `ι_P(x)` (Definition 2.3.18, Eq. (97))**:
takes value `x` at place `P` and `0` at every place `Q ≠ P`! -/
def adeleIota {Place F : Type*} [Zero F] [DecidableEq Place] (P : Place) (x : F) :
    Adele Place F :=
  fun Q => if Q = P then x else 0

/-- Principal adele `princ(x)` taking value `x` at every place (Definition 2.3.15). -/
def principalAdele {Place F : Type*} (x : F) : Adele Place F :=
  fun _ => x

/-- Membership in the adele space `A_F(D)` (Definition 2.3.14):
for every place `Q`, `α_Q = 0` or `ν_Q(α_Q) + D(Q) ≥ 0`. -/
def InAdeleSpace {Place F : Type*} [Zero F] (val : Place → F → ℤ) (D : Divisor Place)
    (α : Adele Place F) : Prop :=
  ∀ Q : Place, α Q ≠ 0 → 0 ≤ val Q (α Q) + D Q

/-- Specification of a classical radius-`t` decoder for a linear code `C ≤ 𝔽_{2^s}^n`
(Section 2.3.3 & Section 4.1): deterministic map from syndrome `H e` back to `e`
whenever `|e| ≤ t`, with runtime polynomial in `n` (Stichtenoth Algorithm 8.5.4). -/
structure PolyTimeRadiusDecoder (s m' n : ℕ) (H : Matrix (Fin m') (Fin n) (GF2 s)) (t : ℕ) where
  decode : (Fin m' → GF2 s) → (Fin n → GF2 s)
  correct : ∀ e : Fin n → GF2 s, hammingWeightGen e ≤ t → decode (H *ᵥ e) = e
  polyDegree : ℕ
  runtimeBound : ℕ → ℕ
  polyBound : ∀ x, runtimeBound x ≤ (x + 1) ^ polyDegree

/-- Bundled algebraic function field of one variable `F / 𝔽_{2^s}` satisfying the cited
textbook theorems of Stichtenoth [44] listed in Section 2.3 (Theorems 2.1–2.4,
Propositions 2.3.5 & 5.1.1, and Decoding Algorithm 8.5.4). -/
structure StichtenothFunctionField (s : ℕ) where
  F : Type
  [instField : Field F]
  [instAlg : Algebra (GF2 s) F]
  Place : Type
  [instDecPlace : DecidableEq Place]
  degPlace : Place → ℕ
  degPlace_pos : ∀ P, 1 ≤ degPlace P
  genus : ℕ
  /-- Discrete valuation `ν_P : F → ℤ` (for nonzero elements; `ν_P(0)` unused). -/
  val : Place → F → ℤ
  val_one : ∀ P, val P 1 = 0
  val_mul : ∀ P {x y : F}, x ≠ 0 → y ≠ 0 → val P (x * y) = val P x + val P y
  /-- Residue evaluation `x(P) ∈ 𝔽_{2^s}` at rational places (`degPlace P = 1`). -/
  eval : Place → F → GF2 s
  eval_one : ∀ P, degPlace P = 1 → eval P 1 = 1
  eval_add : ∀ P, degPlace P = 1 → ∀ x y : F,
    (x = 0 ∨ 0 ≤ val P x) → (y = 0 ∨ 0 ≤ val P y) → eval P (x + y) = eval P x + eval P y
  eval_smul : ∀ P, degPlace P = 1 → ∀ (c : GF2 s) (x : F),
    (x = 0 ∨ 0 ≤ val P x) → eval P (c • x) = c * eval P x
  eval_mul : ∀ P, degPlace P = 1 → ∀ x y : F,
    (x = 0 ∨ 0 ≤ val P x) → (y = 0 ∨ 0 ≤ val P y) → eval P (x * y) = eval P x * eval P y
  /-- `x(P) = 0 ↔ ν_P(x) ≥ 1` for regular `x ≠ 0` at a rational place `P`. -/
  eval_eq_zero_iff : ∀ P, degPlace P = 1 → ∀ x : F,
    x ≠ 0 → 0 ≤ val P x → (eval P x = 0 ↔ 1 ≤ val P x)
  /-- Riemann–Roch space `ℒ(D) = {x ∈ F | x = 0 ∨ ∀ P, ν_P(x) + D(P) ≥ 0}` (Definition 2.3.12). -/
  rrSpace : Divisor Place → Submodule (GF2 s) F
  mem_rrSpace_iff : ∀ D (x : F), x ∈ rrSpace D ↔ (x = 0 ∨ ∀ P, 0 ≤ val P x + D P)
  /-- Riemann's theorem & Riemann–Roch for `deg(D) ≥ 2g - 1` (Theorem 2.2, Eq. (94)). -/
  riemann_ge : ∀ D : Divisor Place,
    (D.sum fun P n => n * (degPlace P : ℤ)) + 1 - (genus : ℤ) ≤
      (Module.finrank (GF2 s) (rrSpace D) : ℤ)
  riemann_roch_eq : ∀ D : Divisor Place,
    2 * (genus : ℤ) - 1 ≤ (D.sum fun P n => n * (degPlace P : ℤ)) →
    (Module.finrank (GF2 s) (rrSpace D) : ℤ) =
      (D.sum fun P n => n * (degPlace P : ℤ)) + 1 - (genus : ℤ)
  /-- Weil differentials `Ω_F` with divisor `(ω)` of degree `2g - 2` (Definitions 2.3.16–2.3.17). -/
  WeilDiff : Type
  diffApply : WeilDiff → Adele Place F → GF2 s
  diffDiv : WeilDiff → Divisor Place
  /-- Canonical divisor degree `deg((ω)) = 2g - 2` (Eq. (96)). -/
  diffDiv_deg : ∀ ω : WeilDiff,
    (diffDiv ω).sum (fun P n => n * (degPlace P : ℤ)) = 2 * (genus : ℤ) - 2
  /-- Vanishing on `A_F(D)` whenever `(ω) ≥ D` (Remark 2.3.1 & Definition 2.3.16). -/
  diff_vanish_adele : ∀ (ω : WeilDiff) (D : Divisor Place) (α : Adele Place F),
    Divisor.Ge (diffDiv ω) D → InAdeleSpace val D α → diffApply ω α = 0
  /-- Vanishing on principal adeles (Definition 2.3.16, Eq. (232)). -/
  diff_vanish_principal : ∀ (ω : WeilDiff) (x : F), diffApply ω (principalAdele x) = 0
  /-- Local-component expansion `ω(princ(x)) = ∑_{P ∈ S} ω(ι_P(x))` whenever `ω(ι_Q(x)) = 0`
  for all `Q ∉ S` (Proposition 2.3.5, Eqs. (99), (234)–(237)). -/
  diff_local_sum : ∀ (ω : WeilDiff) (x : F) (S : Finset Place),
    (∀ Q, Q ∉ S → diffApply ω (adeleIota Q x) = 0) →
    diffApply ω (principalAdele x) = ∑ P ∈ S, diffApply ω (adeleIota P x)
  /-- Duality Theorem 2.3 ([44, Theorem 1.5.14]): if `deg(-B) ≤ 2g - 2` with
  `(2g - 2) + deg(B) + 1 - g ≥ 1` (i.e. `deg(B) ≥ 2 - g`), there exists a nonzero Weil
  differential `ω₀` with `(ω₀) ≥ -B` (Eqs. (216)–(217)). -/
  duality_exists_diff : ∀ B : Divisor Place,
    2 - (genus : ℤ) ≤ (B.sum fun P n => n * (degPlace P : ℤ)) →
    ∃ ω₀ : WeilDiff, Divisor.Ge (diffDiv ω₀) (-B)
  /-- Local criterion from [44, proof of Theorem 2.2.7] (p. 38): at a rational place `P`
  with `ν_P((ω)) ≥ -1`, `ν_P((ω)) ≥ 0 ↔ ω_P(1) = 0`. -/
  local_zero_iff : ∀ (ω : WeilDiff) (P : Place), degPlace P = 1 →
    -1 ≤ diffDiv ω P → (0 ≤ diffDiv ω P ↔ diffApply ω (adeleIota P 1) = 0)
  /-- Proposition 5.1.1 ([44, proof of Theorem 2.2.8], Eq. (239)): at a rational place `P`
  with `ν_P((ω)) ≥ -1`, if `ν_P(x) ≥ 0` (or `x = 0`), then `ω_P(x) = x(P) * ω_P(1)`. -/
  prop_5_1_1 : ∀ (ω : WeilDiff) (P : Place), degPlace P = 1 →
    -1 ≤ diffDiv ω P → ∀ x : F, (x = 0 ∨ 0 ≤ val P x) →
    diffApply ω (adeleIota P x) = eval P x * diffApply ω (adeleIota P 1)
  /-- Theorem 2.4 ([44, Cor 2.2.3, Thm 2.2.7, Thm 2.2.8], Eqs. (100)–(103)):
  for pairwise distinct rational places `P_1, …, P_m` disjoint from `supp(A)` with
  `deg(A) < m`, the evaluation map `ev : ℒ(A) → 𝔽_{2^s}^m` is injective, and if
  `2g - 1 ≤ deg(A) < m` then `d(C_L(D, A)^⊥) ≥ deg(A) - (2g - 2)`. -/
  ag_eval_injective : ∀ {N : ℕ} (P : Fin N → Place) (_hP_inj : Function.Injective P)
    (_hP_rat : ∀ i, degPlace (P i) = 1) (A : Divisor Place)
    (_hdisj : ∀ i, A (P i) = 0)
    (_hlt : (A.sum fun Q n => n * (degPlace Q : ℤ)) < (N : ℤ)),
    ∀ x ∈ rrSpace A, (∀ i, eval (P i) x = 0) → x = 0
  ag_dual_distance : ∀ {N : ℕ} (P : Fin N → Place) (_hP_inj : Function.Injective P)
    (_hP_rat : ∀ i, degPlace (P i) = 1) (A : Divisor Place)
    (_hdisj : ∀ i, A (P i) = 0)
    (_hlo : 2 * (genus : ℤ) - 1 ≤ (A.sum fun Q n => n * (degPlace Q : ℤ)))
    (_hhi : (A.sum fun Q n => n * (degPlace Q : ℤ)) < (N : ℤ)),
    ∀ y ∈ dualCodeGen (Submodule.span (GF2 s)
      {v : Fin N → GF2 s | ∃ x ∈ rrSpace A, v = fun i => eval (P i) x}),
      y ≠ 0 → (A.sum fun Q n => n * (degPlace Q : ℤ)) - (2 * (genus : ℤ) - 2) ≤
        (hammingWeightGen y : ℤ)
  /-- Stichtenoth [44, Decoding Algorithm 8.5.4] (Section 2.3.3, Eqs. (109)–(111)):
  any dual AG code `C_L(D, A)^⊥` (or its nowhere-zero coordinate scaling `m̃_w(C_L)^⊥`)
  admits an `O(poly(n))`-time decoder of radius `t` whenever there exists a divisor `A₁`
  disjoint from `supp(D)` with `deg(A₁) < deg(A) - (2g - 2) - t` and `l(A₁) > t`. -/
  ag_poly_decoder : ∀ {m' n : ℕ} (P : Fin n → Place) (_hP_inj : Function.Injective P)
    (_hP_rat : ∀ i, degPlace (P i) = 1) (A A₁ : Divisor Place)
    (_hdisjA : ∀ i, A (P i) = 0) (_hdisjA1 : ∀ i, A₁ (P i) = 0)
    (t : ℕ) (_ht : 0 < t)
    (_h110 : (A₁.sum fun Q c => c * (degPlace Q : ℤ)) <
      (A.sum fun Q c => c * (degPlace Q : ℤ)) - (2 * (genus : ℤ) - 2) - (t : ℤ))
    (_h111 : (t : ℤ) < (Module.finrank (GF2 s) (rrSpace A₁) : ℤ))
    (w : Fin n → GF2 s) (_hw : ∀ i, w i ≠ 0)
    (G₀ : Matrix (Fin m') (Fin n) (GF2 s))
    (_hG₀ : rowSpaceGen G₀ = Submodule.map (scaleMapGen w)
      (Submodule.span (GF2 s) {v : Fin n → GF2 s | ∃ x ∈ rrSpace A, v = fun i => eval (P i) x})),
    Nonempty (PolyTimeRadiusDecoder s m' n G₀ t)

attribute [instance] StichtenothFunctionField.instField StichtenothFunctionField.instAlg
  StichtenothFunctionField.instDecPlace

/-- Degree of a divisor `deg(D) = ∑_P D(P) * deg(P)` (Definition 2.3.10). -/
def StichtenothFunctionField.divDeg {s : ℕ} (FF : StichtenothFunctionField s)
    (D : Divisor FF.Place) : ℤ :=
  D.sum fun P n => n * (FF.degPlace P : ℤ)

/-- `divDeg` is additive and respects scalar multiplication and negation. -/
theorem StichtenothFunctionField.divDeg_add {s : ℕ} (FF : StichtenothFunctionField s)
    (D₁ D₂ : Divisor FF.Place) :
    FF.divDeg (D₁ + D₂) = FF.divDeg D₁ + FF.divDeg D₂ := by
  unfold divDeg
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem StichtenothFunctionField.divDeg_neg {s : ℕ} (FF : StichtenothFunctionField s)
    (D : Divisor FF.Place) :
    FF.divDeg (-D) = -FF.divDeg D := by
  have h := FF.divDeg_add D (-D)
  rw [add_neg_cancel] at h
  have h0 : FF.divDeg 0 = 0 := by simp [divDeg]
  omega

theorem StichtenothFunctionField.divDeg_sub {s : ℕ} (FF : StichtenothFunctionField s)
    (D₁ D₂ : Divisor FF.Place) :
    FF.divDeg (D₁ - D₂) = FF.divDeg D₁ - FF.divDeg D₂ := by
  rw [sub_eq_add_neg, FF.divDeg_add, FF.divDeg_neg, sub_eq_add_neg]

theorem StichtenothFunctionField.divDeg_single {s : ℕ} (FF : StichtenothFunctionField s)
    (P : FF.Place) (n : ℤ) :
    FF.divDeg (Finsupp.single P n) = n * (FF.degPlace P : ℤ) := by
  unfold divDeg
  exact Finsupp.sum_single_index (by simp)

theorem StichtenothFunctionField.divDeg_mono {s : ℕ} (FF : StichtenothFunctionField s)
    {D₁ D₂ : Divisor FF.Place} (h : Divisor.Ge D₁ D₂) :
    FF.divDeg D₂ ≤ FF.divDeg D₁ := by
  classical
  unfold divDeg
  let S := D₁.support ∪ D₂.support
  have h1 : D₁.sum (fun P n => n * (FF.degPlace P : ℤ)) = ∑ P ∈ S, D₁ P * (FF.degPlace P : ℤ) :=
    Finset.sum_subset Finset.subset_union_left fun P _ hP => by
      simp [Finsupp.notMem_support_iff.mp hP]
  have h2 : D₂.sum (fun P n => n * (FF.degPlace P : ℤ)) = ∑ P ∈ S, D₂ P * (FF.degPlace P : ℤ) :=
    Finset.sum_subset Finset.subset_union_right fun P _ hP => by
      simp [Finsupp.notMem_support_iff.mp hP]
  rw [h1, h2]
  refine Finset.sum_le_sum fun P _ => ?_
  have hpos : (0 : ℤ) ≤ (FF.degPlace P : ℤ) := by exact_mod_cast Nat.zero_le _
  exact mul_le_mul_of_nonneg_right (h P) hpos

/-- Sum of distinct rational places `∑_{P ∈ S} P` as a divisor. -/
noncomputable def placeSumDiv {Place : Type*} [DecidableEq Place] (S : Finset Place) : Divisor Place :=
  ∑ P ∈ S, Finsupp.single P (1 : ℤ)

theorem placeSumDiv_apply {Place : Type*} [DecidableEq Place] (S : Finset Place) (Q : Place) :
    placeSumDiv S Q = if Q ∈ S then 1 else 0 := by
  unfold placeSumDiv
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases hQ : Q ∈ S
  · simp only [hQ, ↓reduceIte]
    rw [Finset.sum_eq_single Q]
    · simp
    · intro P _ hPQ; simp [hPQ]
    · intro h; exact absurd hQ h
  · simp only [hQ, ↓reduceIte]
    exact Finset.sum_eq_zero fun P hP => by simp [show P ≠ Q from fun h => hQ (h ▸ hP)]

theorem divDeg_placeSumDiv {s : ℕ} (FF : StichtenothFunctionField s) (S : Finset FF.Place)
    (hS : ∀ P ∈ S, FF.degPlace P = 1) :
    FF.divDeg (placeSumDiv S) = (S.card : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [placeSumDiv, StichtenothFunctionField.divDeg]
  | insert P S' hP ih =>
    have hsum : placeSumDiv (insert P S') = Finsupp.single P 1 + placeSumDiv S' := by
      unfold placeSumDiv; rw [Finset.sum_insert hP]
    rw [hsum, FF.divDeg_add, FF.divDeg_single, hS P (Finset.mem_insert_self _ _),
      ih fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ), Finset.card_insert_of_notMem hP]
    push_cast; ring

/-! ## Section 5.1: Claims 5.1.1, 5.1.2, 5.1.3 & Sevenfold Orthogonality -/

/-- **Claim 5.1.1 (arXiv:2408.07764v2, p. 38, Eqs. (221)–(226), c013)**:
Given a Weil differential `ω₀` with `(ω₀) ≥ 7A + E - D''` where `deg(7A + E - D'') = g - 2`,
the set `𝒫₀ = {P ∈ 𝒫'' | ν_P((ω₀)) ≥ 0}` satisfies `(ω₀) ≥ 7A + E - D'' + ∑_{P ∈ 𝒫₀} P`
and therefore `|𝒫₀| ≤ g`, leaving `N = |𝒫'' \ 𝒫₀|` satisfying `n'' ≥ N ≥ n'' - g`. -/
theorem claim_5_1_1_complete {s : ℕ} (FF : StichtenothFunctionField s)
    (P'' : Finset FF.Place) (hP''_rat : ∀ P ∈ P'', FF.degPlace P = 1)
    (A E : Divisor FF.Place)
    (hdisjA : ∀ P ∈ P'', A P = 0) (hdisjE : ∀ P ∈ P'', E P = 0)
    (hdeg_sum : FF.divDeg ((7 : ℤ) • A + E - placeSumDiv P'') = (FF.genus : ℤ) - 2)
    (ω₀ : FF.WeilDiff) (hω₀ : Divisor.Ge (FF.diffDiv ω₀) ((7 : ℤ) • A + E - placeSumDiv P'')) :
    let P₀ := P''.filter fun P => 0 ≤ FF.diffDiv ω₀ P
    Divisor.Ge (FF.diffDiv ω₀) ((7 : ℤ) • A + E - placeSumDiv (P'' \ P₀)) ∧
    P₀.card ≤ FF.genus ∧
    (P'' \ P₀).card ≤ P''.card ∧
    (P''.card : ℤ) - (FF.genus : ℤ) ≤ ((P'' \ P₀).card : ℤ) := by
  intro P₀
  -- Show `placeSumDiv (P'' \ P₀) = placeSumDiv P'' - placeSumDiv P₀`:
  have hdiv_sdiff : placeSumDiv (P'' \ P₀) = placeSumDiv P'' - placeSumDiv P₀ := by
    ext Q
    simp only [Finsupp.sub_apply, placeSumDiv_apply, Finset.mem_sdiff]
    by_cases hQ : Q ∈ P''
    · by_cases hQ0 : Q ∈ P₀ <;> simp [hQ, hQ0]
    · have hQ0 : Q ∉ P₀ := fun h => hQ (Finset.mem_filter.mp h).1
      simp [hQ, hQ0]
  -- Eq. (224): `(ω₀) ≥ 7A + E - D'' + ∑_{P ∈ P₀} P = 7A + E - D`:
  have hge224 : Divisor.Ge (FF.diffDiv ω₀) ((7 : ℤ) • A + E - placeSumDiv (P'' \ P₀)) := by
    intro Q
    rw [hdiv_sdiff]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      placeSumDiv_apply]
    by_cases hQ0 : Q ∈ P₀
    · have hQ : Q ∈ P'' := (Finset.mem_filter.mp hQ0).1
      have hnonneg : 0 ≤ FF.diffDiv ω₀ Q := (Finset.mem_filter.mp hQ0).2
      simp only [hQ, hQ0, ↓reduceIte, hdisjA Q hQ, hdisjE Q hQ]
      omega
    · have hQ_ge := hω₀ Q
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        placeSumDiv_apply] at hQ_ge
      simp only [hQ0, ↓reduceIte]
      omega
  -- Eq. (225)–(226): take degrees using `deg((ω₀)) = 2g - 2`:
  have hdeg_le := FF.divDeg_mono hge224
  have hdeg_rhs : FF.divDeg ((7 : ℤ) • A + E - placeSumDiv (P'' \ P₀)) =
      (FF.genus : ℤ) - 2 + (P₀.card : ℤ) := by
    have hrewrite : (7 : ℤ) • A + E - placeSumDiv (P'' \ P₀) =
        ((7 : ℤ) • A + E - placeSumDiv P'') + placeSumDiv P₀ := by
      rw [hdiv_sdiff]; abel
    rw [hrewrite, FF.divDeg_add, hdeg_sum,
      divDeg_placeSumDiv FF P₀ (fun P hP => hP''_rat P (Finset.mem_filter.mp hP).1)]
  have hω_deg : FF.divDeg (FF.diffDiv ω₀) = 2 * (FF.genus : ℤ) - 2 := FF.diffDiv_deg ω₀
  rw [hω_deg, hdeg_rhs] at hdeg_le
  have hM_le_g : P₀.card ≤ FF.genus := by omega
  have hsub : P₀ ⊆ P'' := Finset.filter_subset _ _
  have hcard_sdiff : (P'' \ P₀).card = P''.card - P₀.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have hP0_le_P'' : P₀.card ≤ P''.card := Finset.card_le_card hsub
  refine ⟨hge224, hM_le_g, by omega, by omega⟩

/-- **Claim 5.1.2 (arXiv:2408.07764v2, p. 39, Eqs. (235)–(236), c014)** with the **TRUE**
local adele embedding `ι_P(X)` (value `X` at `P` and `0` elsewhere):
for `x₁, …, x₇ ∈ ℒ(A)`, `X = x₁⋯x₇`, `E ≥ 0`, and any place `P ∉ 𝒫`,
`ι_P(X) ∈ A_F(7A + E - D)` (where `D = ∑_{Q ∈ 𝒫} Q`). -/
theorem claim_5_1_2_complete {s : ℕ} (FF : StichtenothFunctionField s)
    (Pset : Finset FF.Place) (A E : Divisor FF.Place) (hE : E.IsPos)
    (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : FF.F)
    (h1 : x₁ ∈ FF.rrSpace A) (h2 : x₂ ∈ FF.rrSpace A) (h3 : x₃ ∈ FF.rrSpace A)
    (h4 : x₄ ∈ FF.rrSpace A) (h5 : x₅ ∈ FF.rrSpace A) (h6 : x₆ ∈ FF.rrSpace A)
    (h7 : x₇ ∈ FF.rrSpace A)
    (P : FF.Place) (hP : P ∉ Pset) :
    InAdeleSpace FF.val ((7 : ℤ) • A + E - placeSumDiv Pset)
      (adeleIota P (x₁ * x₂ * x₃ * x₄ * x₅ * x₆ * x₇)) := by
  intro Q hQ
  by_cases hQP : Q = P
  · subst hQP
    simp only [adeleIota, ↓reduceIte] at hQ ⊢
    -- Since `X ≠ 0`, each `x_i ≠ 0`, so `ν_Q(x_i) + A(Q) ≥ 0` for `i = 1..7`.
    have hx1 : x₁ ≠ 0 := fun h => hQ (by simp [h])
    have hx2 : x₂ ≠ 0 := fun h => hQ (by simp [h])
    have hx3 : x₃ ≠ 0 := fun h => hQ (by simp [h])
    have hx4 : x₄ ≠ 0 := fun h => hQ (by simp [h])
    have hx5 : x₅ ≠ 0 := fun h => hQ (by simp [h])
    have hx6 : x₆ ≠ 0 := fun h => hQ (by simp [h])
    have hx7 : x₇ ≠ 0 := fun h => hQ (by simp [h])
    have hv1 : 0 ≤ FF.val Q x₁ + A Q := ((FF.mem_rrSpace_iff A x₁).mp h1).resolve_left hx1 Q
    have hv2 : 0 ≤ FF.val Q x₂ + A Q := ((FF.mem_rrSpace_iff A x₂).mp h2).resolve_left hx2 Q
    have hv3 : 0 ≤ FF.val Q x₃ + A Q := ((FF.mem_rrSpace_iff A x₃).mp h3).resolve_left hx3 Q
    have hv4 : 0 ≤ FF.val Q x₄ + A Q := ((FF.mem_rrSpace_iff A x₄).mp h4).resolve_left hx4 Q
    have hv5 : 0 ≤ FF.val Q x₅ + A Q := ((FF.mem_rrSpace_iff A x₅).mp h5).resolve_left hx5 Q
    have hv6 : 0 ≤ FF.val Q x₆ + A Q := ((FF.mem_rrSpace_iff A x₆).mp h6).resolve_left hx6 Q
    have hv7 : 0 ≤ FF.val Q x₇ + A Q := ((FF.mem_rrSpace_iff A x₇).mp h7).resolve_left hx7 Q
    have hvalX : FF.val Q (x₁ * x₂ * x₃ * x₄ * x₅ * x₆ * x₇) =
        FF.val Q x₁ + FF.val Q x₂ + FF.val Q x₃ + FF.val Q x₄ +
        FF.val Q x₅ + FF.val Q x₆ + FF.val Q x₇ := by
      have p12 : x₁ * x₂ ≠ 0 := mul_ne_zero hx1 hx2
      have p123 : x₁ * x₂ * x₃ ≠ 0 := mul_ne_zero p12 hx3
      have p1234 : x₁ * x₂ * x₃ * x₄ ≠ 0 := mul_ne_zero p123 hx4
      have p12345 : x₁ * x₂ * x₃ * x₄ * x₅ ≠ 0 := mul_ne_zero p1234 hx5
      have p123456 : x₁ * x₂ * x₃ * x₄ * x₅ * x₆ ≠ 0 := mul_ne_zero p12345 hx6
      rw [FF.val_mul Q p123456 hx7, FF.val_mul Q p12345 hx6, FF.val_mul Q p1234 hx5,
        FF.val_mul Q p123 hx4, FF.val_mul Q p12 hx3, FF.val_mul Q hx1 hx2]
    rw [hvalX]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      placeSumDiv_apply, hP, ↓reduceIte, sub_zero]
    have hEQ : 0 ≤ E Q := hE Q
    omega
  · simp only [adeleIota, hQP, ↓reduceIte] at hQ
    exact absurd rfl hQ

/-- **Claim 5.1.3 (arXiv:2408.07764v2, p. 40, Eq. (242), c015)** for ALL `s ≥ 1` with `3 ∤ s`:
for every place `P_i ∈ 𝒫 = 𝒫'' \ 𝒫₀`, the local differential value `ω_{0 P_i}(1)` is nonzero
and admits a unique nonzero seventh root `w_i ∈ 𝔽_{2^s} \ {0}` with `w_i^7 = ω_{0 P_i}(1)`. -/
theorem claim_5_1_3_complete {s : ℕ} (hs : 0 < s) (h3 : ¬ 3 ∣ s)
    (FF : StichtenothFunctionField s)
    (P'' : Finset FF.Place) (hP''_rat : ∀ P ∈ P'', FF.degPlace P = 1)
    (A E : Divisor FF.Place)
    (hdisjA : ∀ P ∈ P'', A P = 0) (hdisjE : ∀ P ∈ P'', E P = 0)
    (ω₀ : FF.WeilDiff) (hω₀ : Divisor.Ge (FF.diffDiv ω₀) ((7 : ℤ) • A + E - placeSumDiv P'')) :
    let P₀ := P''.filter fun P => 0 ≤ FF.diffDiv ω₀ P
    ∀ P ∈ P'' \ P₀,
      FF.diffApply ω₀ (adeleIota P 1) ≠ 0 ∧
      ∃! w : GF2 s, w ≠ 0 ∧ w ^ 7 = FF.diffApply ω₀ (adeleIota P 1) := by
  intro P₀ P hP
  obtain ⟨hPP'', hnotP0⟩ := Finset.mem_sdiff.mp hP
  have hneg1 : -1 ≤ FF.diffDiv ω₀ P := by
    have hge := hω₀ P
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      placeSumDiv_apply, hPP'', ↓reduceIte, hdisjA P hPP'', hdisjE P hPP''] at hge
    omega
  have hlt0 : ¬ 0 ≤ FF.diffDiv ω₀ P := fun h0 => hnotP0 (Finset.mem_filter.mpr ⟨hPP'', h0⟩)
  have hne0 : FF.diffApply ω₀ (adeleIota P 1) ≠ 0 := by
    intro h0
    exact hlt0 ((FF.local_zero_iff ω₀ P (hP''_rat P hPP'') hneg1).mpr h0)
  exact ⟨hne0, (seventh_power_bijective_of_not_dvd_three hs h3).2 _ hne0⟩

/-- **Equation (241) & (245)–(246)**: From Claim 5.1.2, Prop. 2.3.5, Prop. 5.1.1, and
Claim 5.1.3, the scaled AG code `C̃ = m_w(C_L(D, A))` is sevenfold-orthogonal and
`w^5`-pair-orthogonal (assuming `A ≥ 0`, so `1 ∈ ℒ(A)`). -/
theorem scaled_ag_code_sevenfold_and_pair {s N : ℕ}
    (FF : StichtenothFunctionField s)
    (P : Fin N → FF.Place) (hP_inj : Function.Injective P)
    (hP_rat : ∀ i, FF.degPlace (P i) = 1)
    (A E : Divisor FF.Place) (hA_pos : A.IsPos) (hE_pos : E.IsPos)
    (hdisjA : ∀ i, A (P i) = 0)
    (ω₀ : FF.WeilDiff)
    (hω₀_D : Divisor.Ge (FF.diffDiv ω₀) ((7 : ℤ) • A + E - placeSumDiv (Finset.univ.image P)))
    (hω₀_neg1 : ∀ i, -1 ≤ FF.diffDiv ω₀ (P i))
    (w : Fin N → GF2 s) (hw7 : ∀ i, w i ^ 7 = FF.diffApply ω₀ (adeleIota (P i) 1)) :
    let C : Submodule (GF2 s) (Fin N → GF2 s) :=
      Submodule.span (GF2 s) {v | ∃ x ∈ FF.rrSpace A, v = fun i => FF.eval (P i) x}
    let Ctilde := Submodule.map (scaleMapGen w) C
    (∀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ : Fin N → GF2 s,
      y₁ ∈ Ctilde → y₂ ∈ Ctilde → y₃ ∈ Ctilde → y₄ ∈ Ctilde →
      y₅ ∈ Ctilde → y₆ ∈ Ctilde → y₇ ∈ Ctilde →
        ∑ i : Fin N, y₁ i * y₂ i * y₃ i * y₄ i * y₅ i * y₆ i * y₇ i = 0) ∧
    (∀ y₁ y₂ : Fin N → GF2 s, y₁ ∈ Ctilde → y₂ ∈ Ctilde →
      ∑ i : Fin N, w i ^ 5 * y₁ i * y₂ i = 0) := by
  intro C Ctilde
  let Pset := Finset.univ.image P
  -- First show every element of `C` is literally `fun i => FF.eval (P i) x` for some `x ∈ FF.rrSpace A`!
  have hC_mem : ∀ v ∈ C, ∃ x ∈ FF.rrSpace A, v = fun i => FF.eval (P i) x := by
    -- Build the `𝔽_{2^s}`-linear evaluation map `ℒ(A) → 𝔽_{2^s}^N`:
    have hreg : ∀ x ∈ FF.rrSpace A, ∀ i, x = 0 ∨ 0 ≤ FF.val (P i) x := by
      intro x hx i
      rcases (FF.mem_rrSpace_iff A x).mp hx with rfl | hv
      · exact Or.inl rfl
      · right; have := hv (P i); rw [hdisjA i, add_zero] at this; exact this
    let evLin : FF.rrSpace A →ₗ[GF2 s] (Fin N → GF2 s) :=
      { toFun := fun x i => FF.eval (P i) x.1
        map_add' := fun x y => funext fun i =>
          FF.eval_add (P i) (hP_rat i) x.1 y.1 (hreg x.1 x.2 i) (hreg y.1 y.2 i)
        map_smul' := fun c x => funext fun i =>
          FF.eval_smul (P i) (hP_rat i) c x.1 (hreg x.1 x.2 i) }
    have hC_le : C ≤ LinearMap.range evLin := by
      rw [Submodule.span_le]
      rintro v ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    intro v hv
    obtain ⟨⟨x, hx⟩, rfl⟩ := hC_le hv
    exact ⟨x, hx, rfl⟩
  -- Prove Eq. (241) for arbitrary `x₁, …, x₇ ∈ ℒ(A)`:
  have h241 : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : FF.F,
      x₁ ∈ FF.rrSpace A → x₂ ∈ FF.rrSpace A → x₃ ∈ FF.rrSpace A → x₄ ∈ FF.rrSpace A →
      x₅ ∈ FF.rrSpace A → x₆ ∈ FF.rrSpace A → x₇ ∈ FF.rrSpace A →
      ∑ i : Fin N, FF.eval (P i) x₁ * FF.eval (P i) x₂ * FF.eval (P i) x₃ *
        FF.eval (P i) x₄ * FF.eval (P i) x₅ * FF.eval (P i) x₆ * FF.eval (P i) x₇ *
        FF.diffApply ω₀ (adeleIota (P i) 1) = 0 := by
    intro x₁ x₂ x₃ x₄ x₅ x₆ x₇ h1 h2 h3 h4 h5 h6 h7
    let X := x₁ * x₂ * x₃ * x₄ * x₅ * x₆ * x₇
    have hout : ∀ Q, Q ∉ Pset → FF.diffApply ω₀ (adeleIota Q X) = 0 := fun Q hQ =>
      FF.diff_vanish_adele ω₀ ((7 : ℤ) • A + E - placeSumDiv Pset) _ hω₀_D
        (claim_5_1_2_complete FF Pset A E hE_pos x₁ x₂ x₃ x₄ x₅ x₆ x₇ h1 h2 h3 h4 h5 h6 h7 Q hQ)
    have hsum0 : ∑ Q ∈ Pset, FF.diffApply ω₀ (adeleIota Q X) = 0 := by
      rw [← FF.diff_local_sum ω₀ X Pset hout, FF.diff_vanish_principal]
    rw [Finset.sum_image (fun i _ j _ h => hP_inj h)] at hsum0
    rw [← hsum0]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hreg : ∀ x ∈ FF.rrSpace A, x = 0 ∨ 0 ≤ FF.val (P i) x := by
      intro x hx
      rcases (FF.mem_rrSpace_iff A x).mp hx with rfl | hv
      · exact Or.inl rfl
      · right; have := hv (P i); rw [hdisjA i, add_zero] at this; exact this
    have hmul_reg : ∀ {u v : FF.F}, (u = 0 ∨ 0 ≤ FF.val (P i) u) →
        (v = 0 ∨ 0 ≤ FF.val (P i) v) → (u * v = 0 ∨ 0 ≤ FF.val (P i) (u * v)) := by
      intro u v hu hv
      rcases hu with rfl | hu
      · exact Or.inl (zero_mul v)
      · rcases hv with rfl | hv
        · exact Or.inl (mul_zero u)
        · by_cases hu0 : u = 0
          · exact Or.inl (by simp [hu0])
          · by_cases hv0 : v = 0
            · exact Or.inl (by simp [hv0])
            · right; rw [FF.val_mul (P i) hu0 hv0]; omega
    have r1 := hreg x₁ h1; have r2 := hreg x₂ h2; have r3 := hreg x₃ h3
    have r4 := hreg x₄ h4; have r5 := hreg x₅ h5; have r6 := hreg x₆ h6; have r7 := hreg x₇ h7
    have r12 := hmul_reg r1 r2; have r123 := hmul_reg r12 r3; have r1234 := hmul_reg r123 r4
    have r12345 := hmul_reg r1234 r5; have r123456 := hmul_reg r12345 r6
    have rX := hmul_reg r123456 r7
    rw [FF.prop_5_1_1 ω₀ (P i) (hP_rat i) (hω₀_neg1 i) X rX]
    dsimp [X]
    rw [FF.eval_mul (P i) (hP_rat i) _ _ r123456 r7,
      FF.eval_mul (P i) (hP_rat i) _ _ r12345 r6,
      FF.eval_mul (P i) (hP_rat i) _ _ r1234 r5,
      FF.eval_mul (P i) (hP_rat i) _ _ r123 r4,
      FF.eval_mul (P i) (hP_rat i) _ _ r12 r3,
      FF.eval_mul (P i) (hP_rat i) _ _ r1 r2]
  have h7fold : ∀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ : Fin N → GF2 s,
      y₁ ∈ Ctilde → y₂ ∈ Ctilde → y₃ ∈ Ctilde → y₄ ∈ Ctilde →
      y₅ ∈ Ctilde → y₆ ∈ Ctilde → y₇ ∈ Ctilde →
        ∑ i : Fin N, y₁ i * y₂ i * y₃ i * y₄ i * y₅ i * y₆ i * y₇ i = 0 := by
    intro y₁ y₂ y₃ y₄ y₅ y₆ y₇ hy1 hy2 hy3 hy4 hy5 hy6 hy7
    obtain ⟨v₁, hv1, rfl⟩ := Submodule.mem_map.mp hy1
    obtain ⟨v₂, hv2, rfl⟩ := Submodule.mem_map.mp hy2
    obtain ⟨v₃, hv3, rfl⟩ := Submodule.mem_map.mp hy3
    obtain ⟨v₄, hv4, rfl⟩ := Submodule.mem_map.mp hy4
    obtain ⟨v₅, hv5, rfl⟩ := Submodule.mem_map.mp hy5
    obtain ⟨v₆, hv6, rfl⟩ := Submodule.mem_map.mp hy6
    obtain ⟨v₇, hv7, rfl⟩ := Submodule.mem_map.mp hy7
    obtain ⟨x₁, hx1, rfl⟩ := hC_mem v₁ hv1
    obtain ⟨x₂, hx2, rfl⟩ := hC_mem v₂ hv2
    obtain ⟨x₃, hx3, rfl⟩ := hC_mem v₃ hv3
    obtain ⟨x₄, hx4, rfl⟩ := hC_mem v₄ hv4
    obtain ⟨x₅, hx5, rfl⟩ := hC_mem v₅ hv5
    obtain ⟨x₆, hx6, rfl⟩ := hC_mem v₆ hv6
    obtain ⟨x₇, hx7, rfl⟩ := hC_mem v₇ hv7
    have hrew : ∀ i : Fin N,
        scaleMapGen w (fun j => FF.eval (P j) x₁) i * scaleMapGen w (fun j => FF.eval (P j) x₂) i *
        scaleMapGen w (fun j => FF.eval (P j) x₃) i * scaleMapGen w (fun j => FF.eval (P j) x₄) i *
        scaleMapGen w (fun j => FF.eval (P j) x₅) i * scaleMapGen w (fun j => FF.eval (P j) x₆) i *
        scaleMapGen w (fun j => FF.eval (P j) x₇) i =
        FF.eval (P i) x₁ * FF.eval (P i) x₂ * FF.eval (P i) x₃ * FF.eval (P i) x₄ *
        FF.eval (P i) x₅ * FF.eval (P i) x₆ * FF.eval (P i) x₇ *
        FF.diffApply ω₀ (adeleIota (P i) 1) := by
      intro i
      simp only [scaleMapGen, LinearMap.coe_mk, AddHom.coe_mk, ← hw7 i]
      ring
    rw [Finset.sum_congr rfl fun i _ => hrew i]
    exact h241 x₁ x₂ x₃ x₄ x₅ x₆ x₇ hx1 hx2 hx3 hx4 hx5 hx6 hx7
  refine ⟨h7fold, ?_⟩
  -- Since `A ≥ 0`, `1 ∈ ℒ(A)` and `eval(1) = 1_N`, so `w = m_w(1_N) ∈ Ctilde`!
  have h1_mem : (1 : FF.F) ∈ FF.rrSpace A := by
    rw [FF.mem_rrSpace_iff]
    right; intro Q; rw [FF.val_one Q, zero_add]; exact hA_pos Q
  have hw_mem : w ∈ Ctilde := by
    refine Submodule.mem_map.mpr ⟨fun _ => 1, ?_, by ext i; simp [scaleMapGen]⟩
    refine Submodule.subset_span ⟨1, h1_mem, funext fun i => (FF.eval_one (P i) (hP_rat i)).symm⟩
  intro y₁ y₂ hy1 hy2
  have h0 := h7fold w w w w w y₁ y₂ hw_mem hw_mem hw_mem hw_mem hw_mem hy1 hy2
  rw [← h0]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Section 5.2: Standard-Form Puncturing & Lemma 5.2.1 (c017) -/

/-- **Linear-algebraic core of Section 5.2 standard-form reduction (p. 42)**:
If a subspace `Ctilde ≤ 𝔽_{2^s}^{k + n}` has dual distance `> k` (every nonzero
`y ∈ Ctilde^⊥` has Hamming weight `> k`), then the projection `π₁ : Ctilde → 𝔽_{2^s}^k`
onto the first `k` coordinates is **surjective**, so `Ctilde` admits a standard-form
basis `[[I_k, G₁], [0, G₀]]` with `m' = dim(Ctilde) - k` rows in `G₀`! -/
theorem exists_standard_form_of_dual_dist_gt {s k n : ℕ}
    (Ctilde : Submodule (GF2 s) (Fin k ⊕ Fin n → GF2 s))
    (hdist : ∀ y : Fin k ⊕ Fin n → GF2 s,
      (∀ x ∈ Ctilde, ∑ i, x i * y i = 0) → y ≠ 0 →
      k < (Finset.univ.filter fun i => y i ≠ 0).card) :
    let m := Module.finrank (GF2 s) Ctilde
    k ≤ m ∧
    ∃ (G₁ : Matrix (Fin k) (Fin n) (GF2 s)) (G₀ : Matrix (Fin (m - k)) (Fin n) (GF2 s)),
      rowSpaceGen (stdGenMatrix G₁ G₀) = Ctilde ∧
      LinearIndependent (GF2 s) (fun i : Fin (m - k) => G₀ i) ∧
      rowSpaceGen G₀ =
        {z : Fin n → GF2 s | (Sum.elim (0 : Fin k → GF2 s) z) ∈ Ctilde} := by
  intro m
  -- Projection `proj : Ctilde →ₗ 𝔽_{2^s}^k` onto the first `k` coordinates:
  let proj : Ctilde →ₗ[GF2 s] (Fin k → GF2 s) :=
    { toFun := fun x j => x.1 (Sum.inl j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Prove `proj` is surjective via a nonzero linear functional vanishing on `range proj`:
  have hsurj : Function.Surjective proj := by
    by_contra hnot
    have hne_top : LinearMap.range proj ≠ ⊤ := fun htop => hnot (LinearMap.range_eq_top.mp htop)
    -- Obtain `v ∉ range proj`, extend a nonzero functional on `span {mk v}` to the quotient,
    -- pull back to `φ : (Fin k → GF2 s) →ₗ GF2 s` with `φ v ≠ 0` and `range proj ≤ ker φ`!
    have hex_v : ∃ v : Fin k → GF2 s, v ∉ LinearMap.range proj := by
      by_contra hall; push Not at hall
      exact hne_top (eq_top_iff.mpr fun v _ => hall v)
    obtain ⟨v, hv⟩ := hex_v
    let qv : (Fin k → GF2 s) ⧸ LinearMap.range proj := Submodule.Quotient.mk v
    have hqv : qv ≠ 0 := by
      intro h0
      exact hv ((Submodule.Quotient.mk_eq_zero _).mp h0)
    -- Functional on `span {qv}` mapping `c • qv ↦ c`:
    let spanQv := Submodule.span (GF2 s) (Set.range (fun _ : Unit => qv))
    have hind : LinearIndependent (GF2 s) (fun _ : Unit => qv) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc _
      simp only [Fintype.sum_unique] at hc
      exact (smul_eq_zero.mp hc).resolve_right hqv
    let bQv := Module.Basis.span hind
    let f0 : spanQv →ₗ[GF2 s] GF2 s := bQv.constr (GF2 s) (fun _ => (1 : GF2 s))
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend f0
    let φ : (Fin k → GF2 s) →ₗ[GF2 s] GF2 s := ψ.comp (LinearMap.range proj).mkQ
    have hφ_v : φ v = 1 := by
      have hmem : qv ∈ spanQv := Submodule.subset_span ⟨(), rfl⟩
      have h1 : φ v = f0 ⟨qv, hmem⟩ := LinearMap.congr_fun hψ ⟨qv, hmem⟩
      rw [h1]
      have hbv : bQv () = ⟨qv, hmem⟩ := by simp [bQv]
      rw [← hbv, Module.Basis.constr_basis]
    have hφ_ker : ∀ x ∈ LinearMap.range proj, φ x = 0 := by
      intro x hx
      simp [φ, (Submodule.Quotient.mk_eq_zero _).mpr hx]
    let u : Fin k → GF2 s := fun j => φ (Pi.single j 1)
    have hφ_dot : ∀ x : Fin k → GF2 s, φ x = ∑ j : Fin k, x j * u j := by
      intro x
      have hx : x = ∑ j : Fin k, x j • Pi.single j (1 : GF2 s) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
    have hu0 : u ≠ 0 := by
      intro h0
      have hv0 : φ v = 0 := by rw [hφ_dot, h0]; simp
      rw [hφ_v] at hv0
      exact one_ne_zero hv0
    let y : Fin k ⊕ Fin n → GF2 s := Sum.elim u 0
    have hy0 : y ≠ 0 := by
      intro h0; apply hu0; ext j
      simpa [y] using congrFun h0 (Sum.inl j)
    have hy_orth : ∀ x ∈ Ctilde, ∑ i, x i * y i = 0 := by
      intro x hx
      rw [Fintype.sum_sum_type]
      simp only [y, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        add_zero]
      change ∑ j : Fin k, proj ⟨x, hx⟩ j * u j = 0
      rw [← hφ_dot (proj ⟨x, hx⟩)]
      exact hφ_ker _ ⟨⟨x, hx⟩, rfl⟩
    have hy_wt : (Finset.univ.filter fun i : Fin k ⊕ Fin n => y i ≠ 0).card ≤ k := by
      have hsub : (Finset.univ.filter fun i : Fin k ⊕ Fin n => y i ≠ 0) ⊆
          Finset.univ.image (Sum.inl : Fin k → Fin k ⊕ Fin n) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases i with j | l
        · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        · simp [y] at hi
      calc (Finset.univ.filter fun i => y i ≠ 0).card
          ≤ (Finset.univ.image (Sum.inl : Fin k → Fin k ⊕ Fin n)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
    exact absurd (hdist y hy_orth hy0) (by omega)
  -- Rank-nullity on `proj`: `dim(ker proj) + k = m`, so `k ≤ m` and `dim(ker proj) = m - k`!
  have hrank := LinearMap.finrank_range_add_finrank_ker proj
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at hrank
  have hkm : k ≤ m := by omega
  have hker_dim : Module.finrank (GF2 s) (LinearMap.ker proj) = m - k := by omega
  refine ⟨hkm, ?_⟩
  -- Pick `r_a ∈ Ctilde` with `proj r_a = Pi.single a 1`, and a basis `bK` of `ker proj`:
  choose r hr using fun a : Fin k => hsurj (Pi.single a (1 : GF2 s))
  let bK0 := Module.Basis.ofVectorSpace (GF2 s) (LinearMap.ker proj)
  let _instFin : Fintype (Module.Basis.ofVectorSpaceIndex (GF2 s) (LinearMap.ker proj)) :=
    Fintype.ofFinite _
  have hbK0_card : Fintype.card (Module.Basis.ofVectorSpaceIndex (GF2 s) (LinearMap.ker proj)) = m - k := by
    rw [← Module.finrank_eq_card_basis bK0, hker_dim]
  obtain ⟨bK⟩ : Nonempty (Module.Basis (Fin (m - k)) (GF2 s) (LinearMap.ker proj)) :=
    ⟨bK0.reindex (Fintype.equivFinOfCardEq hbK0_card)⟩
  let G₁ : Matrix (Fin k) (Fin n) (GF2 s) := fun a i => (r a).1 (Sum.inr i)
  let G₀ : Matrix (Fin (m - k)) (Fin n) (GF2 s) := fun a' i => (bK a').1.1 (Sum.inr i)
  have hr_eq : ∀ a : Fin k, stdGenMatrix G₁ G₀ (Sum.inl a) = (r a).1 := by
    intro a; ext x
    rcases x with j | i
    · have hj := congrFun (hr a) j
      simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply] at hj
      simp only [stdGenMatrix, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, hj]
      by_cases h : a = j <;> simp [h, eq_comm]
    · simp [stdGenMatrix, Matrix.fromBlocks_apply₁₂, G₁]
  have hb_eq : ∀ a' : Fin (m - k), stdGenMatrix G₁ G₀ (Sum.inr a') = (bK a').1.1 := by
    intro a'; ext x
    rcases x with j | i
    · have hker := LinearMap.mem_ker.mp (bK a').2
      have hj := congrFun hker j
      simp only [stdGenMatrix, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact hj.symm
    · simp [stdGenMatrix, Matrix.fromBlocks_apply₂₂, G₀]
  have hspan_eq : rowSpaceGen (stdGenMatrix G₁ G₀) = Ctilde := by
    apply le_antisymm
    · rw [rowSpaceGen, Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      dsimp only
      rcases t with a | a'
      · rw [hr_eq a]; exact (r a).2
      · rw [hb_eq a']; exact (bK a').1.2
    · intro x hx
      let x₀ : Ctilde := ⟨x, hx⟩ - ∑ a : Fin k, x (Sum.inl a) • r a
      have hx₀_ker : x₀ ∈ LinearMap.ker proj := by
        rw [LinearMap.mem_ker]
        ext j
        simp only [x₀, map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, hr, Pi.single_apply]
        simp [proj]
      have hx₀_span : (⟨x₀, hx₀_ker⟩ : LinearMap.ker proj) =
          ∑ a' : Fin (m - k), bK.repr ⟨x₀, hx₀_ker⟩ a' • bK a' := (bK.sum_repr _).symm
      have hx_decomp : x = (∑ a : Fin k, x (Sum.inl a) • stdGenMatrix G₁ G₀ (Sum.inl a)) +
          ∑ a' : Fin (m - k), bK.repr ⟨x₀, hx₀_ker⟩ a' • stdGenMatrix G₁ G₀ (Sum.inr a') := by
        have h1 : x₀.1 = ∑ a' : Fin (m - k), bK.repr ⟨x₀, hx₀_ker⟩ a' • stdGenMatrix G₁ G₀ (Sum.inr a') := by
          have hval : x₀.1 = (∑ a' : Fin (m - k), bK.repr ⟨x₀, hx₀_ker⟩ a' • bK a').1.1 :=
            congrArg (fun z : LinearMap.ker proj => z.1.1) hx₀_span
          rw [hval]
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
          exact Finset.sum_congr rfl fun a' _ => by rw [hb_eq a']
        have h2 : x = (∑ a : Fin k, x (Sum.inl a) • (r a).1) + x₀.1 := by
          simp [x₀]
        conv_lhs => rw [h2, h1]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by rw [hr_eq a]
      rw [hx_decomp]
      exact Submodule.add_mem _
        (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩))
        (Submodule.sum_mem _ fun a' _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr a', rfl⟩))
  have hG₀_indep : LinearIndependent (GF2 s) (fun a' : Fin (m - k) => G₀ a') := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hker0 : ∑ a' : Fin (m - k), c a' • bK a' = 0 := by
      apply Subtype.ext; apply Subtype.ext
      ext x
      rcases x with j | i
      · simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
        exact Finset.sum_eq_zero fun a' _ => by
          have hj : (bK a').1.1 (Sum.inl j) = 0 := congrFun (LinearMap.mem_ker.mp (bK a').2) j
          rw [hj, mul_zero]
      · simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
        have hi := congrFun hc i
        simpa only [G₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hi
    intro a'
    have hrep := congrArg (fun u => bK.repr u a') hker0
    simp only [map_sum, map_smul, map_zero, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.zero_apply] at hrep
    simpa using hrep
  have hG₀_space : rowSpaceGen G₀ =
      {z : Fin n → GF2 s | (Sum.elim (0 : Fin k → GF2 s) z) ∈ Ctilde} := by
    ext z
    constructor
    · intro hz
      rw [SetLike.mem_coe, rowSpaceGen, Submodule.mem_span_range_iff_exists_fun] at hz
      obtain ⟨c, hc⟩ := hz
      have hvec : Sum.elim (0 : Fin k → GF2 s) z = ∑ a' : Fin (m - k), c a' • (bK a').1.1 := by
        ext x
        rcases x with j | i
        · simp only [Sum.elim_inl, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          symm
          exact Finset.sum_eq_zero fun a' _ => by
            have hj : (bK a').1.1 (Sum.inl j) = 0 := congrFun (LinearMap.mem_ker.mp (bK a').2) j
            rw [hj, mul_zero]
        · simp only [Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hi := congrFun hc i
          simpa only [G₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi.symm
      rw [Set.mem_ofPred_eq, hvec]
      exact Submodule.sum_mem _ fun a' _ => Submodule.smul_mem _ _ (bK a').1.2
    · intro hz
      have hmem : (⟨Sum.elim 0 z, hz⟩ : Ctilde) ∈ LinearMap.ker proj := by
        rw [LinearMap.mem_ker]; ext j; simp [proj]
      have hrepr := (bK.sum_repr ⟨⟨Sum.elim 0 z, hz⟩, hmem⟩).symm
      rw [SetLike.mem_coe, rowSpaceGen, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun a' => bK.repr ⟨⟨Sum.elim 0 z, hz⟩, hmem⟩ a', ?_⟩
      ext i
      have hi := congrFun (congrArg (fun u : LinearMap.ker proj => u.1.1) hrepr) (Sum.inr i)
      simp only [Sum.elim_inr, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hi
      simpa only [G₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi.symm
  exact ⟨G₁, G₀, hspan_eq, hG₀_indep, hG₀_space⟩

/-- **Lemma 5.2.1 (arXiv:2408.07764v2, pp. 43–44, Eqs. (263)–(266), c017)**:
Let `P : Fin k ⊕ Fin n → Place` be pairwise distinct rational places disjoint from
`supp(A)`, with `C = C_L(∑ P_i, A)`, `C̃ = m_w(C)` (`w_i ≠ 0`), and `G̃ = [[I_k, G₁], [0, G₀]]`
a standard-form generator matrix of `C̃` (where `G₀` has linearly independent rows).
Then `G₀` is a generator matrix of `m̃_w(C_short)` where
`C_short = C_L(P_{k+1} + … + P_N, A - P₁ - … - P_k)`, and `G₀` has exact row rank
`m - k = l(A - P₁ - … - P_k) = deg(A) - k + 1 - g`! -/
theorem lemma_5_2_1_complete {s k m' n : ℕ}
    (FF : StichtenothFunctionField s)
    (P : Fin k ⊕ Fin n → FF.Place) (hP_inj : Function.Injective P)
    (hP_rat : ∀ i, FF.degPlace (P i) = 1)
    (A : Divisor FF.Place) (hdisjA : ∀ i, A (P i) = 0)
    (hdeg_hi : FF.divDeg A < ((k + n : ℕ) : ℤ))
    (hdeg_lo : 2 * (FF.genus : ℤ) - 1 ≤ FF.divDeg A - (k : ℤ))
    (w : Fin k ⊕ Fin n → GF2 s) (hw : ∀ i, w i ≠ 0)
    (_G₁ : Matrix (Fin k) (Fin n) (GF2 s)) (G₀ : Matrix (Fin m') (Fin n) (GF2 s))
    (hG₀_indep : LinearIndependent (GF2 s) (fun i : Fin m' => G₀ i))
    (hG₀_space : (rowSpaceGen G₀ : Set (Fin n → GF2 s)) =
      {z : Fin n → GF2 s | (Sum.elim (0 : Fin k → GF2 s) z) ∈
        Submodule.span (GF2 s) {v : Fin k ⊕ Fin n → GF2 s |
          ∃ x ∈ FF.rrSpace A, v = fun idx => w idx * FF.eval (P idx) x}}) :
    let Pleft : Finset FF.Place := Finset.univ.image (fun a : Fin k => P (Sum.inl a))
    let Ashort : Divisor FF.Place := A - placeSumDiv Pleft
    let Cshort : Submodule (GF2 s) (Fin n → GF2 s) :=
      Submodule.span (GF2 s) {v : Fin n → GF2 s | ∃ x ∈ FF.rrSpace Ashort,
        v = fun i => FF.eval (P (Sum.inr i)) x}
    rowSpaceGen G₀ = Submodule.map (scaleMapGen (fun i => w (Sum.inr i))) Cshort ∧
    (m' : ℤ) = FF.divDeg A - (k : ℤ) + 1 - (FF.genus : ℤ) := by
  intro Pleft Ashort Cshort
  -- Characterization of `ℒ(A - P₁ - … - P_k)`: `x ∈ ℒ(A)` vanishes at `P₁, …, P_k` iff `x ∈ ℒ(Ashort)`!
  have hshort_iff : ∀ x : FF.F,
      x ∈ FF.rrSpace Ashort ↔ (x ∈ FF.rrSpace A ∧ ∀ a : Fin k, FF.eval (P (Sum.inl a)) x = 0) := by
    intro x
    rw [FF.mem_rrSpace_iff, FF.mem_rrSpace_iff]
    constructor
    · rintro (rfl | hv)
      · refine ⟨Or.inl rfl, fun a => ?_⟩
        -- `eval P 0 = 0` from `eval_smul` with `c = 0`:
        have h0 := FF.eval_smul (P (Sum.inl a)) (hP_rat (Sum.inl a)) 0 (0 : FF.F) (Or.inl rfl)
        simpa using h0
      · by_cases hx0 : x = 0
        · subst hx0
          refine ⟨Or.inl rfl, fun a => ?_⟩
          have h0 := FF.eval_smul (P (Sum.inl a)) (hP_rat (Sum.inl a)) 0 (0 : FF.F) (Or.inl rfl)
          simpa using h0
        · refine ⟨Or.inr fun Q => ?_, fun a => ?_⟩
          · have hQ := hv Q
            simp only [Ashort, Finsupp.sub_apply, placeSumDiv_apply] at hQ
            split_ifs at hQ <;> omega
          · have hPa := hv (P (Sum.inl a))
            have hmem : P (Sum.inl a) ∈ Pleft :=
              Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
            simp only [Ashort, Finsupp.sub_apply, placeSumDiv_apply, hmem, ↓reduceIte,
              hdisjA (Sum.inl a), zero_sub] at hPa
            exact (FF.eval_eq_zero_iff (P (Sum.inl a)) (hP_rat (Sum.inl a)) x hx0
              (by omega)).mpr (by omega)
    · rintro ⟨rfl | hv, hev⟩
      · exact Or.inl rfl
      · by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          intro Q
          simp only [Ashort, Finsupp.sub_apply, placeSumDiv_apply]
          by_cases hQ : Q ∈ Pleft
          · simp only [hQ, ↓reduceIte]
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hQ
            have hreg : 0 ≤ FF.val (P (Sum.inl a)) x := by
              have := hv (P (Sum.inl a)); rw [hdisjA (Sum.inl a), add_zero] at this; exact this
            have hge1 : 1 ≤ FF.val (P (Sum.inl a)) x :=
              (FF.eval_eq_zero_iff (P (Sum.inl a)) (hP_rat (Sum.inl a)) x hx0 hreg).mp (hev a)
            rw [hdisjA (Sum.inl a)]; omega
          · simp only [hQ, ↓reduceIte, sub_zero]; exact hv Q
  -- Show `CtildeFull` consists precisely of scaled evaluations `i ↦ w i * eval (P i) x` for `x ∈ ℒ(A)`.
  have hregA : ∀ x ∈ FF.rrSpace A, ∀ idx, x = 0 ∨ 0 ≤ FF.val (P idx) x := by
    intro x hx idx
    rcases (FF.mem_rrSpace_iff A x).mp hx with rfl | hv
    · exact Or.inl rfl
    · right; have := hv (P idx); rw [hdisjA idx, add_zero] at this; exact this
  let evW : FF.rrSpace A →ₗ[GF2 s] (Fin k ⊕ Fin n → GF2 s) :=
    { toFun := fun x idx => w idx * FF.eval (P idx) x.1
      map_add' := fun x y => funext fun idx => by
        simp only [Submodule.coe_add, Pi.add_apply]
        rw [FF.eval_add (P idx) (hP_rat idx) x.1 y.1 (hregA x.1 x.2 idx) (hregA y.1 y.2 idx),
          mul_add]
      map_smul' := fun c x => funext fun idx => by
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [FF.eval_smul (P idx) (hP_rat idx) c x.1 (hregA x.1 x.2 idx)]
        ring }
  have hspan_evW : Submodule.span (GF2 s) {v : Fin k ⊕ Fin n → GF2 s |
      ∃ x ∈ FF.rrSpace A, v = fun idx => w idx * FF.eval (P idx) x} = LinearMap.range evW := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro v ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro v ⟨⟨x, hx⟩, rfl⟩; exact Submodule.subset_span ⟨x, hx, rfl⟩
  -- Similarly `Cshort` is the range of `evShort : ℒ(Ashort) →ₗ (Fin n → GF2 s)`!
  have hregShort : ∀ x ∈ FF.rrSpace Ashort, ∀ i : Fin n, x = 0 ∨ 0 ≤ FF.val (P (Sum.inr i)) x :=
    fun x hx i => hregA x ((hshort_iff x).mp hx).1 (Sum.inr i)
  let evShort : FF.rrSpace Ashort →ₗ[GF2 s] (Fin n → GF2 s) :=
    { toFun := fun x i => FF.eval (P (Sum.inr i)) x.1
      map_add' := fun x y => funext fun i =>
        FF.eval_add (P (Sum.inr i)) (hP_rat (Sum.inr i)) x.1 y.1
          (hregShort x.1 x.2 i) (hregShort y.1 y.2 i)
      map_smul' := fun c x => funext fun i =>
        FF.eval_smul (P (Sum.inr i)) (hP_rat (Sum.inr i)) c x.1 (hregShort x.1 x.2 i) }
  have hCshort_eq : Cshort = LinearMap.range evShort := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro v ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro v ⟨⟨x, hx⟩, rfl⟩; exact Submodule.subset_span ⟨x, hx, rfl⟩
  have hrow_eq : rowSpaceGen G₀ = Submodule.map (scaleMapGen (fun i => w (Sum.inr i))) Cshort := by
    ext z
    have hmemG0 : z ∈ rowSpaceGen G₀ ↔
        Sum.elim (0 : Fin k → GF2 s) z ∈ LinearMap.range evW := by
      have hh := congrArg (fun S : Set (Fin n → GF2 s) => z ∈ S) hG₀_space
      simpa [hspan_evW] using hh
    rw [hmemG0, hCshort_eq]
    constructor
    · rintro ⟨⟨x, hxA⟩, hx_eq⟩
      have hzero_left : ∀ a : Fin k, FF.eval (P (Sum.inl a)) x = 0 := by
        intro a
        have ha := congrFun hx_eq (Sum.inl a)
        simp only [evW, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.zero_apply] at ha
        exact (mul_eq_zero.mp ha).resolve_left (hw (Sum.inl a))
      have hxShort : x ∈ FF.rrSpace Ashort := (hshort_iff x).mpr ⟨hxA, hzero_left⟩
      refine Submodule.mem_map.mpr ⟨evShort ⟨x, hxShort⟩, ⟨⟨x, hxShort⟩, rfl⟩, ?_⟩
      ext i
      have hi := congrFun hx_eq (Sum.inr i)
      simpa [evW, evShort, scaleMapGen] using hi
    · rintro ⟨v, ⟨⟨x, hxShort⟩, rfl⟩, rfl⟩
      have ⟨hxA, hzero_left⟩ := (hshort_iff x).mp hxShort
      refine ⟨⟨x, hxA⟩, ?_⟩
      ext idx
      rcases idx with a | i
      · simp [evW, hzero_left a]
      · simp [evW, evShort, scaleMapGen]
  -- Compute exact rank `m' = finrank (rowSpaceGen G₀) = finrank (ℒ(Ashort)) = deg(A) - k + 1 - g`:
  have hPleft_card : Pleft.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (hP_inj h)), Finset.card_univ,
      Fintype.card_fin]
  have hdeg_short : FF.divDeg Ashort = FF.divDeg A - (k : ℤ) := by
    rw [show Ashort = A - placeSumDiv Pleft from rfl, FF.divDeg_sub,
      divDeg_placeSumDiv FF Pleft (fun Q hQ => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hQ; exact hP_rat (Sum.inl a)),
      hPleft_card]
  have hevShort_inj : Function.Injective evShort := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hxShort⟩ h0
    apply Subtype.ext
    have ⟨hxA, hleft⟩ := (hshort_iff x).mp hxShort
    have hall : ∀ idx : Fin (k + n), FF.eval (P (finSumFinEquiv.symm idx)) x = 0 := by
      intro idx
      rcases h : finSumFinEquiv.symm idx with a | i
      · exact hleft a
      · exact congrFun h0 i
    exact FF.ag_eval_injective (fun idx => P (finSumFinEquiv.symm idx))
      (hP_inj.comp finSumFinEquiv.symm.injective) (fun idx => hP_rat _) A
      (fun idx => hdisjA _) hdeg_hi x hxA hall
  have hscale_inj : Function.Injective (scaleMapGen (fun i : Fin n => w (Sum.inr i))) := by
    rw [injective_iff_map_eq_zero]
    intro v hv; ext i
    have hi := congrFun hv i
    simp only [scaleMapGen, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hw (Sum.inr i))
  have hdim_G0 : Module.finrank (GF2 s) (rowSpaceGen G₀) = m' := by
    rw [rowSpaceGen, finrank_span_eq_card hG₀_indep, Fintype.card_fin]
  -- Cleanly compute `finrank (Submodule.map f S) = finrank S` for injective `f`:
  have hdim_map : Module.finrank (GF2 s) (Submodule.map (scaleMapGen (fun i => w (Sum.inr i))) Cshort) =
      Module.finrank (GF2 s) Cshort := by
    let e := LinearEquiv.ofInjective
      ((scaleMapGen (fun i => w (Sum.inr i))).comp Cshort.subtype)
      (hscale_inj.comp Subtype.val_injective)
    have hrange : LinearMap.range ((scaleMapGen (fun i => w (Sum.inr i))).comp Cshort.subtype) =
        Submodule.map (scaleMapGen (fun i => w (Sum.inr i))) Cshort := by
      ext v; simp [LinearMap.mem_range, Submodule.mem_map]
    rw [← hrange, ← e.finrank_eq]
  have hdim_final : Module.finrank (GF2 s) (rowSpaceGen G₀) =
      Module.finrank (GF2 s) (FF.rrSpace Ashort) := by
    rw [hrow_eq, hdim_map, hCshort_eq, LinearMap.finrank_range_of_inj hevShort_inj]
  have hrr := FF.riemann_roch_eq Ashort (by rw [← StichtenothFunctionField.divDeg, hdeg_short]; exact hdeg_lo)
  rw [← StichtenothFunctionField.divDeg, hdeg_short] at hrr
  refine ⟨hrow_eq, ?_⟩
  rw [← hdim_G0, hdim_final]
  exact hrr

/-! ## Theorem 5.1 (c012): General Construction + Section 5.3 Asymptotic Family -/

/-- **Theorem 5.1, Single-Code Construction (arXiv:2408.07764v2, pp. 36–44, Eqs. (196)–(203), c012)**:
Fix any `s ≥ 10` with `3 ∤ s`. Given ANY algebraic function field `FF` over `𝔽_{2^s}`
of genus `g` with `n'` distinct rational places satisfying `n' - 4 + g ≥ 7(3g + 2)`,
and ANY integers `a, k` satisfying Eqs. (197)–(199):
* `a ≥ 3g + 2`, `n' - 4 + g - 7a ≥ 0`, `a - 3g - 1 ≥ k > 0`,
there exist `N` satisfying `n' - 2 ≥ N ≥ n' - 2 - g` (Eq. (200)), a triorthogonal
matrix `D : TriorthogonalMatrix s m n k` with `n = N - k` (Eq. (201)), whose CSS code:
1. Encodes `k` logical qudits of dimension `2^s` (`finrank = (2^s)^k`),
2. Has distance `d = d_Z ≤ d_X` with `d_Z ≥ d_cl(𝒢₀^⊥) ≥ a - k - (2g - 2)` (Eq. (202)),
3. Supports the exact third-level non-Clifford transversal gate `U_1^{(7)}`,
4. For EVERY `t` satisfying `0 < t ≤ ([a - k - (2g - 2)] - g - 1) / 2` (Eq. (203)),
   admits an `O(poly(n))`-time classical `Z`-decoder of radius `t` for `𝒢₀^⊥`! -/
theorem theorem_5_1_single_code {s : ℕ} (hs : 10 ≤ s) (h3 : ¬ 3 ∣ s)
    (FF : StichtenothFunctionField s)
    (n' : ℕ) (P' : Fin n' → FF.Place) (hP'_inj : Function.Injective P')
    (hP'_rat : ∀ i, FF.degPlace (P' i) = 1)
    (h196 : (n' : ℤ) - 4 + (FF.genus : ℤ) ≥ 7 * (3 * (FF.genus : ℤ) + 2))
    (a k : ℕ)
    (h197 : 3 * FF.genus + 2 ≤ a)
    (h198 : 0 ≤ (n' : ℤ) - 4 + (FF.genus : ℤ) - 7 * (a : ℤ))
    (_h199_lo : 0 < k) (h199_hi : (k : ℤ) ≤ (a : ℤ) - 3 * (FF.genus : ℤ) - 1) :
    ∃ (N m n : ℕ) (_hk : k ≤ m) (_G₁ : Matrix (Fin k) (Fin n) (GF2 s))
      (G₀ : Matrix (Fin (m - k)) (Fin n) (GF2 s))
      (D : TriorthogonalMatrix s m n k),
      (N ≤ n' - 2 ∧ (n' : ℤ) - 2 - (FF.genus : ℤ) ≤ (N : ℤ)) ∧
      n = N - k ∧
      Module.finrank ℂ (cssCodespaceGen D) = (2 ^ s) ^ k ∧
      distZGen D ≤ distXGen D ∧
      (∀ y ∈ dualCodeGen (spanG0 D), y ≠ 0 →
        (a : ℤ) - (k : ℤ) - (2 * (FF.genus : ℤ) - 2) ≤ (hammingWeightGen y : ℤ)) ∧
      (InQuditThirdLevelGen (qU1Seventh s) ∧ ¬ IsQuditCliffordGen (qU1Seventh s)) ∧
      (∀ u : Fin k → GF2 s,
        qU1SeventhTensor s n *ᵥ cssCodewordGen D u =
          Complex.exp (Complex.I * Real.pi * ((gf2Trace s (∑ j, u j ^ 7)).val : ℝ)) •
            cssCodewordGen D u) ∧
      (rowSpaceGen G₀ = spanG0 D) ∧
      (∀ t : ℕ, 0 < t → 2 * (t : ℤ) ≤ ((a : ℤ) - (k : ℤ) - (2 * (FF.genus : ℤ) - 2)) - (FF.genus : ℤ) - 1 →
        Nonempty (PolyTimeRadiusDecoder s (m - k) n G₀ t)) := by
  have hs0 : 0 < s := by omega
  have hs5 : 5 ≤ s := by omega
  have hn'_ge : 18 ≤ n' := by omega
  -- Reserve the last two rational places `Q_A = P'(n'-2)` and `Q_E = P'(n'-1)` for `A` and `E`!
  let n'' := n' - 2
  let Q_A : FF.Place := P' ⟨n' - 2, by omega⟩
  let Q_E : FF.Place := P' ⟨n' - 1, by omega⟩
  let P'' : Finset FF.Place := Finset.univ.image (fun i : Fin n'' => P' ⟨i.val, by omega⟩)
  have hP''_card : P''.card = n'' := by
    rw [Finset.card_image_of_injective _ (fun i j h => Fin.ext (by
      have h' := hP'_inj h; exact congrArg (fun x : Fin n' => x.val) h')), Finset.card_univ, Fintype.card_fin]
  have hP''_rat : ∀ Q ∈ P'', FF.degPlace Q = 1 := by
    intro Q hQ; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ; exact hP'_rat _
  have hQA_not : Q_A ∉ P'' := by
    intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have hval : i.val = n' - 2 := congrArg (fun x : Fin n' => x.val) (hP'_inj hi)
    have := i.isLt; dsimp [n''] at this; omega
  have hQE_not : Q_E ∉ P'' := by
    intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have hval : i.val = n' - 1 := congrArg (fun x : Fin n' => x.val) (hP'_inj hi)
    have := i.isLt; dsimp [n''] at this; omega
  let A : Divisor FF.Place := Finsupp.single Q_A (a : ℤ)
  let eDeg : ℤ := (n' : ℤ) - 4 + (FF.genus : ℤ) - 7 * (a : ℤ)
  let E : Divisor FF.Place := Finsupp.single Q_E eDeg
  have hA_pos : A.IsPos := fun Q => by
    simp only [A, Finsupp.single_apply]; split_ifs <;> omega
  have hE_pos : E.IsPos := fun Q => by
    simp only [E, Finsupp.single_apply]; split_ifs <;> omega
  have hdisjA : ∀ Q ∈ P'', A Q = 0 := fun Q hQ => by
    have hne : Q_A ≠ Q := fun h => hQA_not (h ▸ hQ)
    simp only [A, Finsupp.single_apply, hne, ↓reduceIte]
  have hdisjE : ∀ Q ∈ P'', E Q = 0 := fun Q hQ => by
    have hne : Q_E ≠ Q := fun h => hQE_not (h ▸ hQ)
    simp only [E, Finsupp.single_apply, hne, ↓reduceIte]
  have hdegA : FF.divDeg A = (a : ℤ) := by
    rw [show A = Finsupp.single Q_A (a : ℤ) from rfl, FF.divDeg_single, hP'_rat]; ring
  have hdegE : FF.divDeg E = eDeg := by
    rw [show E = Finsupp.single Q_E eDeg from rfl, FF.divDeg_single, hP'_rat]; ring
  have hdegD'' : FF.divDeg (placeSumDiv P'') = (n'' : ℤ) := by
    rw [divDeg_placeSumDiv FF P'' hP''_rat, hP''_card]
  have hdeg7A : FF.divDeg ((7 : ℤ) • A) = 7 * (a : ℤ) := by
    have hsm : (7 : ℤ) • A = Finsupp.single Q_A (7 * (a : ℤ)) := by
      ext Q; simp [A, Finsupp.single_apply]
    rw [hsm, FF.divDeg_single, hP'_rat]; ring
  have hdeg_sum : FF.divDeg ((7 : ℤ) • A + E - placeSumDiv P'') = (FF.genus : ℤ) - 2 := by
    rw [FF.divDeg_sub, FF.divDeg_add, hdeg7A, hdegE, hdegD'']
    dsimp [eDeg, n'']; omega
  -- Apply Duality Theorem 2.3 to `B = D'' - 7A - E` (which has `deg(B) = 2 - g`):
  let B : Divisor FF.Place := placeSumDiv P'' - ((7 : ℤ) • A + E)
  have hdegB : FF.divDeg B = 2 - (FF.genus : ℤ) := by
    rw [show B = placeSumDiv P'' - ((7 : ℤ) • A + E) from rfl, FF.divDeg_sub, FF.divDeg_add,
      hdegD'', hdeg7A, hdegE]
    dsimp [eDeg, n'']; omega
  obtain ⟨ω₀, hω₀_negB⟩ := FF.duality_exists_diff B (by rw [← StichtenothFunctionField.divDeg, hdegB])
  have hω₀ : Divisor.Ge (FF.diffDiv ω₀) ((7 : ℤ) • A + E - placeSumDiv P'') := by
    intro Q
    have := hω₀_negB Q
    simp only [B, Finsupp.neg_apply, Finsupp.sub_apply, Finsupp.add_apply] at this ⊢
    omega
  -- Apply Claim 5.1.1:
  have h511 := claim_5_1_1_complete FF P'' hP''_rat A E hdisjA hdisjE hdeg_sum ω₀ hω₀
  let P₀ := P''.filter fun Q => 0 ≤ FF.diffDiv ω₀ Q
  let Pset := P'' \ P₀
  set N := Pset.card with hN_def
  have hN_bounds : N ≤ n' - 2 ∧ (n' : ℤ) - 2 - (FF.genus : ℤ) ≤ (N : ℤ) := by
    have ⟨_, _, h1, h2⟩ := h511
    change N ≤ P''.card at h1
    change (P''.card : ℤ) - (FF.genus : ℤ) ≤ (N : ℤ) at h2
    rw [hP''_card] at h1 h2
    exact ⟨h1, by dsimp [n''] at h2; omega⟩
  have hN_gt_a : (a : ℤ) < (N : ℤ) := by omega
  have hN_gt_k : k < N := by omega
  set n := N - k with hn_def
  -- Index `Pset` by `Fin k ⊕ Fin n`:
  have hcard_kn : Fintype.card (Fin k ⊕ Fin n) = N := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  let ePset : Fin k ⊕ Fin n ≃ Pset :=
    (Fintype.equivOfCardEq (by rw [hcard_kn, Fintype.card_coe]))
  let P : Fin k ⊕ Fin n → FF.Place := fun idx => (ePset idx).1
  have hP_inj : Function.Injective P := Subtype.val_injective.comp ePset.injective
  have hP_mem : ∀ idx, P idx ∈ Pset := fun idx => (ePset idx).2
  have hP_rat : ∀ idx, FF.degPlace (P idx) = 1 := fun idx =>
    hP''_rat _ (Finset.mem_sdiff.mp (hP_mem idx)).1
  have hP_disjA : ∀ idx, A (P idx) = 0 := fun idx =>
    hdisjA _ (Finset.mem_sdiff.mp (hP_mem idx)).1
  have hP_img : Finset.univ.image P = Pset := by
    ext Q; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨idx, rfl⟩; exact hP_mem idx
    · intro hQ; exact ⟨ePset.symm ⟨Q, hQ⟩, by simp [P]⟩
  have hω₀_neg1 : ∀ idx, -1 ≤ FF.diffDiv ω₀ (P idx) := by
    intro idx
    have hPP'' := (Finset.mem_sdiff.mp (hP_mem idx)).1
    have hge := hω₀ (P idx)
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      placeSumDiv_apply, hPP'', ↓reduceIte, hdisjA _ hPP'', hdisjE _ hPP''] at hge
    omega
  -- Apply Claim 5.1.3 to pick nonzero 7th roots `w : Fin k ⊕ Fin n → GF2 s`:
  have h513 := claim_5_1_3_complete hs0 h3 FF P'' hP''_rat A E hdisjA hdisjE ω₀ hω₀
  choose w hw_prop using fun idx : Fin k ⊕ Fin n => (h513 (P idx) (hP_mem idx)).2.exists
  have hw0 : ∀ idx, w idx ≠ 0 := fun idx => (hw_prop idx).1
  have hw7 : ∀ idx, w idx ^ 7 = FF.diffApply ω₀ (adeleIota (P idx) 1) := fun idx => (hw_prop idx).2
  -- Build `Ctilde` on `Fin k ⊕ Fin n` via `finSumFinEquiv`:
  let C_kn : Submodule (GF2 s) (Fin (k + n) → GF2 s) :=
    Submodule.span (GF2 s) {v | ∃ x ∈ FF.rrSpace A, v = fun idx => FF.eval (P (finSumFinEquiv.symm idx)) x}
  let w_kn : Fin (k + n) → GF2 s := fun idx => w (finSumFinEquiv.symm idx)
  have hw_kn0 : ∀ idx, w_kn idx ≠ 0 := fun idx => hw0 _
  let Ctilde_kn := Submodule.map (scaleMapGen w_kn) C_kn
  let Ctilde : Submodule (GF2 s) (Fin k ⊕ Fin n → GF2 s) :=
    Submodule.span (GF2 s) {v | ∃ x ∈ FF.rrSpace A, v = fun idx => w idx * FF.eval (P idx) x}
  -- Equivalence between `Ctilde` and `Ctilde_kn` via `finSumFinEquiv`:
  have hCtilde_equiv : ∀ y : Fin k ⊕ Fin n → GF2 s,
      y ∈ Ctilde ↔ (fun idx : Fin (k + n) => y (finSumFinEquiv.symm idx)) ∈ Ctilde_kn := by
    let eLin : (Fin k ⊕ Fin n → GF2 s) ≃ₗ[GF2 s] (Fin (k + n) → GF2 s) :=
      LinearEquiv.funCongrLeft (GF2 s) (GF2 s) finSumFinEquiv.symm
    have hmap : Submodule.map eLin.toLinearMap Ctilde = Ctilde_kn := by
      apply le_antisymm
      · rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact Submodule.mem_map.mpr ⟨fun idx => FF.eval (P (finSumFinEquiv.symm idx)) x,
          Submodule.subset_span ⟨x, hx, rfl⟩, by ext idx; simp [eLin, scaleMapGen, w_kn]⟩
      · rintro _ ⟨v, hv, rfl⟩
        have hle : Submodule.map (scaleMapGen w_kn) C_kn ≤ Submodule.map eLin.toLinearMap Ctilde := by
          rw [Submodule.map_span, Submodule.span_le]
          rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨fun idx => w idx * FF.eval (P idx) x, Submodule.subset_span ⟨x, hx, rfl⟩,
            by ext idx; simp [eLin, scaleMapGen, w_kn]⟩
        exact hle (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
    intro y
    constructor
    · intro hy; rw [← hmap]; exact ⟨y, hy, rfl⟩
    · intro hy; rw [← hmap] at hy; obtain ⟨y', hy', heq⟩ := hy
      have : y' = y := eLin.injective heq
      rwa [← this]
  -- Dual distance of `Ctilde` is `≥ a - (2g - 2) > k` (Claim 5.2.1 + Theorem 2.4)!
  have hdist_gt_k : ∀ y : Fin k ⊕ Fin n → GF2 s,
      (∀ x ∈ Ctilde, ∑ i, x i * y i = 0) → y ≠ 0 →
      k < (Finset.univ.filter fun i => y i ≠ 0).card := by
    intro y hy_orth hy0
    let y_kn : Fin (k + n) → GF2 s := fun idx => y (finSumFinEquiv.symm idx)
    have hy_kn0 : y_kn ≠ 0 := by
      intro h0; apply hy0; ext i
      have := congrFun h0 (finSumFinEquiv i)
      simpa [y_kn] using this
    have hy_kn_dual : y_kn ∈ dualCodeGen Ctilde_kn := by
      rw [mem_dualCodeGen_iff]
      intro x hx
      let x' : Fin k ⊕ Fin n → GF2 s := fun i => x (finSumFinEquiv i)
      have hx' : x' ∈ Ctilde := (hCtilde_equiv x').mpr (by
        have heq : (fun idx => x' (finSumFinEquiv.symm idx)) = x := by ext idx; simp [x']
        rwa [heq])
      have h0 := hy_orth x' hx'
      rw [← Equiv.sum_comp finSumFinEquiv.symm (fun i => x' i * y i)] at h0
      simpa [x', y_kn] using h0
    have h521 := (claim_5_2_1_general C_kn w_kn hw_kn0).1
    rw [h521] at hy_kn_dual
    obtain ⟨z, hz_dual, hz_eq⟩ := Submodule.mem_map.mp hy_kn_dual
    have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz_eq; exact hy_kn0 hz_eq.symm
    have hzd := FF.ag_dual_distance (fun idx => P (finSumFinEquiv.symm idx))
      (hP_inj.comp finSumFinEquiv.symm.injective) (fun idx => hP_rat _) A
      (fun idx => hP_disjA _) (by rw [← StichtenothFunctionField.divDeg, hdegA]; omega)
      (by rw [← StichtenothFunctionField.divDeg, hdegA]; omega) z hz_dual hz0
    rw [← StichtenothFunctionField.divDeg, hdegA] at hzd
    have hwt_eq : (Finset.univ.filter fun i : Fin k ⊕ Fin n => y i ≠ 0).card =
        hammingWeightGen z := by
      have h1 : hammingWeightGen y_kn = hammingWeightGen z := by
        rw [← hz_eq]
        exact (claim_5_2_1_general C_kn w_kn hw_kn0).2.1 z
      rw [← h1]
      unfold hammingWeightGen
      refine Finset.card_bij (fun i _ => finSumFinEquiv i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [y_kn] using hi
      · intro i₁ _ i₂ _ h; exact finSumFinEquiv.injective h
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        exact ⟨finSumFinEquiv.symm idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩, by simp⟩
    omega
  -- Put `Ctilde` into standard form `[[I_k, G₁], [0, G₀]]` and puncture to `TriorthogonalMatrix`!
  set m := Module.finrank (GF2 s) Ctilde
  obtain ⟨hkm, G₁, G₀, hstd_span, hG₀_indep, hG₀_space⟩ :=
    exists_standard_form_of_dual_dist_gt Ctilde hdist_gt_k
  -- Direct 7-fold & `w^5`-pair orthogonality on `Ctilde` via `scaled_ag_code_sevenfold_and_pair` on `Fin (k + n)`:
  have horth_reidx := scaled_ag_code_sevenfold_and_pair FF (fun idx : Fin (k + n) => P (finSumFinEquiv.symm idx))
    (hP_inj.comp finSumFinEquiv.symm.injective) (fun idx => hP_rat _) A E hA_pos hE_pos
    (fun idx => hP_disjA _) ω₀
    (by
      have himg : Finset.univ.image (fun idx : Fin (k + n) => P (finSumFinEquiv.symm idx)) = Pset := by
        rw [← hP_img]; ext Q; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨idx, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨finSumFinEquiv i, by simpa using h⟩⟩
      rw [himg]; exact h511.1)
    (fun idx => hω₀_neg1 _) w_kn (fun idx => hw7 _)
  have h7_std : ∀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ : Fin k ⊕ Fin n → GF2 s,
      y₁ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) → y₂ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
      y₃ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) → y₄ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
      y₅ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) → y₆ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
      y₇ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
        ∑ i, y₁ i * y₂ i * y₃ i * y₄ i * y₅ i * y₆ i * y₇ i = 0 := by
    intro y₁ y₂ y₃ y₄ y₅ y₆ y₇ h1 h2 h3 h4 h5 h6 h7
    rw [hstd_span] at h1 h2 h3 h4 h5 h6 h7
    rw [← Equiv.sum_comp finSumFinEquiv.symm]
    exact horth_reidx.1 _ _ _ _ _ _ _ ((hCtilde_equiv _).mp h1) ((hCtilde_equiv _).mp h2)
      ((hCtilde_equiv _).mp h3) ((hCtilde_equiv _).mp h4) ((hCtilde_equiv _).mp h5)
      ((hCtilde_equiv _).mp h6) ((hCtilde_equiv _).mp h7)
  have h5_std : ∀ y₁ y₂ : Fin k ⊕ Fin n → GF2 s,
      y₁ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) → y₂ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
        ∑ i, (w i) ^ 5 * y₁ i * y₂ i = 0 := by
    intro y₁ y₂ h1 h2
    rw [hstd_span] at h1 h2
    rw [← Equiv.sum_comp finSumFinEquiv.symm]
    exact horth_reidx.2 _ _ ((hCtilde_equiv _).mp h1) ((hCtilde_equiv _).mp h2)
  let Draw : TriorthogonalMatrix s (k + (m - k)) n k :=
    puncture_triorthogonal_general G₁ G₀ w hw0 h7_std h5_std
  -- Cast `k + (m - k) = m` on row index to get `D : TriorthogonalMatrix s m n k`:
  have hmk : k + (m - k) = m := Nat.add_sub_of_le hkm
  let D : TriorthogonalMatrix s m n k :=
    { hk := hkm
      G := fun r c => Draw.G (Fin.cast hmk.symm r) c
      σ := Draw.σ
      τ := Draw.τ
      hσ := Draw.hσ
      hτ := Draw.hτ
      triTriple := fun a b c => by
        simpa [Fin.val_cast] using Draw.triTriple (Fin.cast hmk.symm a) (Fin.cast hmk.symm b) (Fin.cast hmk.symm c)
      triPair := fun a b => by
        simpa [Fin.val_cast] using Draw.triPair (Fin.cast hmk.symm a) (Fin.cast hmk.symm b) }
  -- Show `spanG0 D = rowSpaceGen G₀`:
  have hspanG0_eq : rowSpaceGen G₀ = spanG0 D := by
    have hrow_g0 : ∀ a' : Fin (m - k), g0Row D a' = G₀ a' := by
      intro a'
      ext i
      unfold g0Row
      dsimp only [D, Draw, puncture_triorthogonal_general, puncturedMatrix]
      simp only [Matrix.submatrix_apply]
      have hsymm : finSumFinEquiv.symm (Fin.cast hmk.symm
          ((Fin.cast (by omega) : Fin (k + (m - k)) → Fin m) (Fin.natAdd k a'))) = Sum.inr a' := by
        have hcast : Fin.cast hmk.symm ((Fin.cast (by omega) : Fin (k + (m - k)) → Fin m) (Fin.natAdd k a')) =
            Fin.natAdd k a' := Fin.ext rfl
        rw [hcast]
        exact finSumFinEquiv.symm_apply_eq.mpr (by rw [finSumFinEquiv_apply_right])
      rw [hsymm]
      simp [stdGenMatrix, Matrix.fromBlocks_apply₂₂]
    unfold rowSpaceGen spanG0
    congr 1
    ext v; simp only [Set.mem_range, hrow_g0]; rfl
  -- Apply Lemma 5.2.1 (`c017`): `rowSpaceGen G₀ = m̃_w(C_short)`!
  have h521_lem := lemma_5_2_1_complete FF P hP_inj hP_rat A hP_disjA
    (by rw [hdegA]; omega) (by rw [hdegA]; omega) w hw0 G₁ G₀ hG₀_indep
    (by simpa [Ctilde] using hG₀_space)
  let Pleft : Finset FF.Place := Finset.univ.image (fun a : Fin k => P (Sum.inl a))
  let Ashort : Divisor FF.Place := A - placeSumDiv Pleft
  let Cshort : Submodule (GF2 s) (Fin n → GF2 s) :=
    Submodule.span (GF2 s) {v : Fin n → GF2 s | ∃ x ∈ FF.rrSpace Ashort,
      v = fun i => FF.eval (P (Sum.inr i)) x}
  have hAshort_disj : ∀ i : Fin n, Ashort (P (Sum.inr i)) = 0 := by
    intro i
    have hnot : P (Sum.inr i) ∉ Pleft := by
      intro hmem; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
      exact Sum.inl_ne_inr (hP_inj ha)
    simp [Ashort, hP_disjA (Sum.inr i), placeSumDiv_apply, hnot]
  have hPleft_card : Pleft.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (hP_inj h)), Finset.card_univ,
      Fintype.card_fin]
  have hdeg_Ashort : FF.divDeg Ashort = (a : ℤ) - (k : ℤ) := by
    rw [show Ashort = A - placeSumDiv Pleft from rfl, FF.divDeg_sub, hdegA,
      divDeg_placeSumDiv FF Pleft (fun Q hQ => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hQ; exact hP_rat (Sum.inl a)), hPleft_card]
  -- Distance lower bound `d(𝒢₀^⊥) ≥ a - k - (2g - 2)` (Eq. (268)):
  have hdist_G0 : ∀ y ∈ dualCodeGen (spanG0 D), y ≠ 0 →
      (a : ℤ) - (k : ℤ) - (2 * (FF.genus : ℤ) - 2) ≤ (hammingWeightGen y : ℤ) := by
    intro y hy hy0
    rw [← hspanG0_eq, h521_lem.1] at hy
    have hdual_short := (claim_5_2_1_general Cshort (fun i => w (Sum.inr i)) (fun i => hw0 _)).1
    rw [hdual_short] at hy
    obtain ⟨z, hz_dual, rfl⟩ := Submodule.mem_map.mp hy
    have hz0 : z ≠ 0 := fun h0 => by subst h0; simp at hy0
    have hzd := FF.ag_dual_distance (fun i : Fin n => P (Sum.inr i))
      (hP_inj.comp Sum.inr_injective) (fun i => hP_rat (Sum.inr i)) Ashort hAshort_disj
      (by rw [← StichtenothFunctionField.divDeg, hdeg_Ashort]; omega)
      (by rw [← StichtenothFunctionField.divDeg, hdeg_Ashort]; omega) z hz_dual hz0
    rw [← StichtenothFunctionField.divDeg, hdeg_Ashort] at hzd
    have hwt := (claim_5_2_1_general Cshort (fun i => w (Sum.inr i)) (fun i => hw0 _)).2.1 z
    rw [hwt]
    exact hzd
  -- Decoding radius `t` (Eqs. (269)–(272)): construct `A₁ = (t + g) · Q_A` supported on `Q_A ∉ {P_{k+1}, …, P_N}`!
  have hdec : ∀ t : ℕ, 0 < t →
      2 * (t : ℤ) ≤ ((a : ℤ) - (k : ℤ) - (2 * (FF.genus : ℤ) - 2)) - (FF.genus : ℤ) - 1 →
      Nonempty (PolyTimeRadiusDecoder s (m - k) n G₀ t) := by
    intro t ht h203
    let A₁ : Divisor FF.Place := Finsupp.single Q_A ((t : ℤ) + (FF.genus : ℤ))
    have hdisjA1 : ∀ i : Fin n, A₁ (P (Sum.inr i)) = 0 := by
      intro i
      have hne : P (Sum.inr i) ≠ Q_A := fun h => hQA_not (h ▸ (Finset.mem_sdiff.mp (hP_mem (Sum.inr i))).1)
      simp [A₁, Ne.symm hne]
    have hdegA1 : FF.divDeg A₁ = (t : ℤ) + (FF.genus : ℤ) := by
      rw [show A₁ = Finsupp.single Q_A ((t : ℤ) + (FF.genus : ℤ)) from rfl, FF.divDeg_single,
        hP'_rat]; ring
    have h110 : FF.divDeg A₁ < FF.divDeg Ashort - (2 * (FF.genus : ℤ) - 2) - (t : ℤ) := by
      rw [hdegA1, hdeg_Ashort]; omega
    have h111 : (t : ℤ) < (Module.finrank (GF2 s) (FF.rrSpace A₁) : ℤ) := by
      have hriem := FF.riemann_ge A₁
      rw [← StichtenothFunctionField.divDeg, hdegA1] at hriem
      omega
    exact FF.ag_poly_decoder (fun i : Fin n => P (Sum.inr i))
      (hP_inj.comp Sum.inr_injective) (fun i => hP_rat (Sum.inr i)) Ashort A₁
      hAshort_disj hdisjA1 t ht h110 h111 (fun i => w (Sum.inr i)) (fun i => hw0 _)
      G₀ h521_lem.1
  exact ⟨N, m, n, hkm, G₁, G₀, D, hN_bounds, rfl, css_encodes_k_general hs0 D,
    (claim_3_2_1_general D).1, hdist_G0, lemma_3_1_1_general s hs5,
    (lemma_3_2_2_general D).1, hspanG0_eq, hdec⟩

/-! ## Section 5.3 Concrete Instantiation & Garcia–Stichtenoth Tower Verification -/

/-- **Section 5.3 Parameter Instantiation (arXiv:2408.07764v2, pp. 45–46, Eqs. (274)–(286))**:
Given ANY sequence of algebraic function fields `{FF_i}` over `𝔽_{2^s}` (`s ≥ 10, 3 ∤ s`)
whose genera `g_i` satisfy `g_i ≥ 24` and whose rational place counts exceed `⌊123 g_i / 4⌋`
(which holds for every tower with `N^{(1)}(F_i) ≥ 31 g_i`, e.g. Garcia–Stichtenoth [47]
and Bassa–Beelen–Garcia–Stichtenoth [50]), the explicit choices
`n'_i = ⌊123 g_i / 4⌋`, `a_i = ⌊9 g_i / 2⌋`, `k_i = ⌊5 g_i / 4⌋`, `t_i = ⌊g_i / 8⌋`
satisfy ALL hypotheses of Theorem 5.1 and produce an asymptotically good family of
triorthogonal CSS codes with:
* `k_i = Θ(n_i)` (`(1/30) n_i ≤ k_i ≤ n_i`),
* `d_i = Θ(n_i)` (`(1/30) n_i ≤ d_i`),
* `t_i = Θ(n_i)` (`(1/300) n_i ≤ t_i`, with `O(poly(n_i))`-time `Z`-decoder)! -/
theorem section_5_3_asymptotic_good_family {s : ℕ} (hs : 10 ≤ s) (h3 : ¬ 3 ∣ s)
    (FF : ℕ → StichtenothFunctionField s)
    (hgenus : ∀ i, 24 ≤ (FF i).genus)
    (hplaces : ∀ i, ∃ P' : Fin (123 * (FF i).genus / 4) → (FF i).Place,
      Function.Injective P' ∧ ∀ j, (FF i).degPlace (P' j) = 1) :
    ∀ i : ℕ,
      let g := (FF i).genus
      let k := 5 * g / 4
      let t := g / 8
      ∃ (_N m n : ℕ) (_hk : k ≤ m) (G₀ : Matrix (Fin (m - k)) (Fin n) (GF2 s))
        (D : TriorthogonalMatrix s m n k),
        (114 * g / 4 - 3 ≤ n ∧ n ≤ 118 * g / 4 - 1) ∧
        (1 ≤ k ∧ (1 : ℝ) / 30 * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ)) ∧
        (∀ y ∈ dualCodeGen (spanG0 D), y ≠ 0 →
          (5 * g / 4 + 1 : ℤ) ≤ (hammingWeightGen y : ℤ) ∧
          (1 : ℝ) / 30 * (n : ℝ) ≤ (hammingWeightGen y : ℝ)) ∧
        (1 ≤ t ∧ (1 : ℝ) / 300 * (n : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ∧
          ((t + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / 2 * (n : ℝ)) ∧
        Module.finrank ℂ (cssCodespaceGen D) = (2 ^ s) ^ k ∧
        distZGen D ≤ distXGen D ∧
        (InQuditThirdLevelGen (qU1Seventh s) ∧ ¬ IsQuditCliffordGen (qU1Seventh s)) ∧
        (∀ u : Fin k → GF2 s,
          qU1SeventhTensor s n *ᵥ cssCodewordGen D u =
            Complex.exp (Complex.I * Real.pi * ((gf2Trace s (∑ j, u j ^ 7)).val : ℝ)) •
              cssCodewordGen D u) ∧
        rowSpaceGen G₀ = spanG0 D ∧
        Nonempty (PolyTimeRadiusDecoder s (m - k) n G₀ t) := by
  intro i g k t
  have hg : 24 ≤ g := hgenus i
  obtain ⟨P', hP'_inj, hP'_rat⟩ := hplaces i
  let n' := 123 * g / 4
  let a := 9 * g / 2
  have h196 : (n' : ℤ) - 4 + (g : ℤ) ≥ 7 * (3 * (g : ℤ) + 2) := by
    dsimp [n']; omega
  have h197 : 3 * g + 2 ≤ a := by dsimp [a]; omega
  have h198 : 0 ≤ (n' : ℤ) - 4 + (g : ℤ) - 7 * (a : ℤ) := by dsimp [n', a]; omega
  have h199_lo : 0 < k := by dsimp [k]; omega
  have h199_hi : (k : ℤ) ≤ (a : ℤ) - 3 * (g : ℤ) - 1 := by dsimp [a, k]; omega
  obtain ⟨N, m, n, hk, G₁, G₀, D, hN_b, hn_eq, hdim, hdZX, hdist, h311, h322, hG0, hdec⟩ :=
    theorem_5_1_single_code hs h3 (FF i) n' P' hP'_inj hP'_rat h196 a k h197 h198 h199_lo h199_hi
  have ht_pos : 0 < t := by dsimp [t]; omega
  have ht_203 : 2 * (t : ℤ) ≤ ((a : ℤ) - (k : ℤ) - (2 * (g : ℤ) - 2)) - (g : ℤ) - 1 := by
    dsimp [a, k, t]; omega
  have hn_bounds : 114 * g / 4 - 3 ≤ n ∧ n ≤ 118 * g / 4 - 1 := by
    dsimp [n', k] at hN_b hn_eq ⊢; omega
  have hd_54 : (5 * g / 4 + 1 : ℤ) ≤ (a : ℤ) - (k : ℤ) - (2 * (g : ℤ) - 2) := by
    dsimp [a, k]; omega
  have hn_le_30k : n ≤ 30 * k := by dsimp [k] at hn_bounds ⊢; omega
  have hk_le_n : k ≤ n := by dsimp [k] at hn_bounds ⊢; omega
  have hn_le_300t : n ≤ 300 * (t + 1) := by dsimp [t] at hn_bounds ⊢; omega
  have ht_le_half : 2 * (t + 1) ≤ n := by dsimp [t] at hn_bounds ⊢; omega
  refine ⟨N, m, n, hk, G₀, D, hn_bounds, ?_, ?_, ?_, hdim, hdZX, h311, h322, hG0,
    hdec t ht_pos ht_203⟩
  · refine ⟨by omega, ?_, by exact_mod_cast hk_le_n⟩
    have : (n : ℝ) ≤ 30 * (k : ℝ) := by exact_mod_cast hn_le_30k
    linarith
  · intro y hy hy0
    have hdy := hdist y hy hy0
    have hge54 : (5 * g / 4 + 1 : ℤ) ≤ (hammingWeightGen y : ℤ) := le_trans hd_54 hdy
    refine ⟨hge54, ?_⟩
    have hge_k : k ≤ hammingWeightGen y := by dsimp [k]; omega
    have : (n : ℝ) ≤ 30 * (hammingWeightGen y : ℝ) := by
      exact_mod_cast le_trans hn_le_30k (Nat.mul_le_mul_left 30 hge_k)
    linarith
  · refine ⟨by omega, ?_, ?_⟩
    · have : (n : ℝ) ≤ 300 * ((t + 1 : ℕ) : ℝ) := by exact_mod_cast hn_le_300t
      linarith
    · have : 2 * ((t + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_le_half
      linarith

/-- **Example 5.3.1 (arXiv:2408.07764v2, pp. 46–47, Eqs. (287)–(296))**:
Verification of the Garcia–Stichtenoth [47] tower formulas at `q = 2^{10}` (`l = 32`):
for EVERY `i ≥ 3`, the genus `g_i` satisfies `g_i ≥ 24` AND the rational-place lower
bound `N_i^{(1)} ≥ (32^2 - 1) · 32^{i-1} + 2 · 32` strictly exceeds `31 g_i` (hence
exceeds `⌊123 g_i / 4⌋`), satisfying all Section 5.3 hypotheses for every `i ≥ 3`! -/
theorem garcia_stichtenoth_l32_params (i : ℕ) (hi : 3 ≤ i) :
    let g : ℕ :=
      if i % 2 = 1 then
        33 * 32 ^ (i - 1) - 34 * 32 ^ ((i - 1) / 2) + 1
      else
        33 * 32 ^ (i - 1) - 561 * 32 ^ (i / 2 - 1) + 1
    let N1 : ℕ := 1023 * 32 ^ (i - 1) + 64
    24 ≤ g ∧ 31 * g < N1 ∧ 123 * g / 4 ≤ N1 := by
  intro g N1
  have h32_pow : ∀ m : ℕ, 1 ≤ 32 ^ m := fun m => Nat.one_le_pow m 32 (by norm_num)
  by_cases hodd : i % 2 = 1
  · have hsub_gt : 34 * 32 ^ ((i - 1) / 2) + 24 ≤ 33 * 32 ^ (i - 1) := by
      have hge1 : 1 ≤ (i - 1) / 2 := by omega
      have hpow_rel : 32 ^ (i - 1) = 32 ^ ((i - 1) / 2) * 32 ^ ((i - 1) / 2) := by
        rw [← pow_add]; congr 1; omega
      have h32_ge : 32 ≤ 32 ^ ((i - 1) / 2) := by
        calc 32 = 32 ^ 1 := by norm_num
          _ ≤ 32 ^ ((i - 1) / 2) := Nat.pow_le_pow_right (by norm_num) hge1
      rw [hpow_rel]
      nlinarith
    have hg_def : g = 33 * 32 ^ (i - 1) - 34 * 32 ^ ((i - 1) / 2) + 1 := by simp [g, hodd]
    rw [hg_def]
    refine ⟨by omega, ?_, ?_⟩
    · dsimp [N1]; omega
    · dsimp [N1]; omega
  · have hsub_gt : 561 * 32 ^ (i / 2 - 1) + 24 ≤ 33 * 32 ^ (i - 1) := by
      have hi4 : 4 ≤ i := by omega
      have hpow_rel : 32 ^ (i - 1) = 32 * 32 ^ (i / 2 - 1) * 32 ^ (i / 2 - 1) := by
        rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
      have h32_ge : 32 ≤ 32 ^ (i / 2 - 1) := by
        calc 32 = 32 ^ 1 := by norm_num
          _ ≤ 32 ^ (i / 2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hpow_rel]
      nlinarith
    have hg_def : g = 33 * 32 ^ (i - 1) - 561 * 32 ^ (i / 2 - 1) + 1 := by simp [g, hodd]
    rw [hg_def]
    refine ⟨by omega, ?_, ?_⟩
    · dsimp [N1]; omega
    · dsimp [N1]; omega

end Qatlib.Papers.MagicDistill24.Complete

