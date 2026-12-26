/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumErrorCorrection.Papers.MagicDistill24.Complete.QubitTranslationAndCircuits
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# ExplicitF1024Basis — Explicit self-dual basis of `𝔽_{2^{10}}` (Eqs. (18)–(27)) and Appendix B (`C = 70` CCZ)

Proves unconditionally:
1. `f(X) = X^{10} + X^3 + 1 ∈ 𝔽₂[X]` is irreducible over `𝔽₂`.
2. Consequently `𝔽_{2^{10}}` contains a root `α` with `α^{10} = 1 + α^3`, with
   `tr(α^k) = δ_{k, 7}` for `0 ≤ k < 10`.
3. The ten explicit elements `α_0, …, α_9` of Eqs. (18)–(27) (p. 9 / Appendix B p. 55)
   form a verified `SelfDualBasis 10` of `𝔽_{2^{10}}` over `𝔽₂`.
4. Under this explicit self-dual basis, the unique `Z / CZ / CCZ` decomposition of
   `θ(U_1^{(7)})` uses **exact** counts `10` `Z` gates, `20` `CZ` gates, and
   **`C = 70` `CCZ` gates** (matching Appendix B, p. 55!).
-/

namespace Qatlib.Papers.MagicDistill24.Complete

open scoped BigOperators
open Polynomial Matrix

/-- `f10Poly = X^10 + X^3 + 1` in `(ZMod 2)[X]`. -/
noncomputable def f10Poly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 10 + Polynomial.X ^ 3 + 1

private theorem testBit_false_of_lt {x k : ℕ} (h : x < 2 ^ k) : x.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; decide

private theorem list_getD_of_le {α : Type*} (l : List α) (i : ℕ) (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

/-- `f10Poly` is monic of degree `10`. -/
theorem f10Poly_monic_and_deg : f10Poly.Monic ∧ f10Poly.natDegree = 10 := by
  have hlt : (Polynomial.X ^ 3 + 1 : Polynomial (ZMod 2)).natDegree <
      (Polynomial.X ^ 10 : Polynomial (ZMod 2)).natDegree := by
    have h1 : (Polynomial.X ^ 3 + 1 : Polynomial (ZMod 2)).natDegree ≤ 3 :=
      le_trans (Polynomial.natDegree_add_le _ _) (by simp)
    simp only [Polynomial.natDegree_X_pow]
    omega
  have hdeg : f10Poly.natDegree = 10 := by
    unfold f10Poly
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hmon : f10Poly.Monic := by
    unfold f10Poly
    rw [add_assoc]
    exact (Polynomial.monic_X_pow 10).add_of_left (Polynomial.degree_lt_degree hlt)
  exact ⟨hmon, hdeg⟩

/-! ## Elementary irreducibility of `X^10 + X^3 + 1` over `𝔽₂` -/

/-- Coefficients of `f10Poly` (`1` at `0, 3, 10`, else `0`). -/
private def f10Coeff (k : ℕ) : ZMod 2 :=
  if k = 0 ∨ k = 3 ∨ k = 10 then 1 else 0

private theorem f10Poly_coeff (k : ℕ) : f10Poly.coeff k = f10Coeff k := by
  unfold f10Poly f10Coeff
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  by_cases h0 : k = 0
  · subst h0; decide
  · by_cases h3 : k = 3
    · subst h3; decide
    · by_cases h10 : k = 10
      · subst h10; decide
      · simp [h0, h3, h10]

/-- Top-down exact quotient computation in `𝔽₂[X]` for dividing `f10Poly` by a monic
polynomial of degree `d ∈ {1, …, 5}` with low coefficients `q : Fin 6 → ZMod 2`. -/
private def topDownStep (d : ℕ) (q : Fin 6 → ZMod 2) : ℕ → List (ZMod 2) → List (ZMod 2)
  | 0, acc => acc
  | n + 1, acc =>
    -- Compute `r_n` from `(q * r)_{n + d} = f10Coeff (n + d)`:
    -- `r_n = f10Coeff (n + d) + ∑_{j=0}^{d-1} q_j * r_{n + d - j}` (where `r_{n + k}` is `acc[k - 1]`).
    let s : ZMod 2 := (List.range d).foldl (fun tot j =>
      let qj := if hj : j < 6 then q ⟨j, hj⟩ else 0
      let rk := acc.getD (d - j - 1) 0
      tot + qj * rk) (f10Coeff (n + d))
    topDownStep d q n (s :: acc)

private def topDownQuot (d : ℕ) (q : Fin 6 → ZMod 2) : ℕ → ZMod 2 :=
  let coeffs := topDownStep d q (11 - d) []
  fun k => coeffs.getD k 0

/-- Check whether a candidate monic polynomial `q` of degree `d` (`1 ≤ d ≤ 5`, encoded
by its low bits `lo < 2^d`) divides `f10Poly`. -/
private def testDividesF10 (d : ℕ) (lo : ℕ) : Bool :=
  let q : Fin 6 → ZMod 2 := fun i =>
    if i.val = d then 1 else if i.val < d ∧ lo.testBit i.val then 1 else 0
  let r := topDownQuot d q
  (List.range 11).all fun k =>
    let conv := (List.range (k + 1)).foldl (fun acc j =>
      let qj := if hj : j < 6 then q ⟨j, hj⟩ else 0
      acc + qj * r (k - j)) 0
    decide (conv = f10Coeff k)

private theorem no_small_divisor_check :
    (List.range 5).all (fun d0 =>
      let d := d0 + 1
      (List.range (2 ^ d)).all (fun lo => !testDividesF10 d lo)) = true := by
  decide

/-- **`X^{10} + X^3 + 1` is irreducible over `𝔽₂`**. -/
theorem f10Poly_irreducible : Irreducible f10Poly := by
  have hmon := f10Poly_monic_and_deg.1
  have hdeg := f10Poly_monic_and_deg.2
  have hno_div : ∀ q : Polynomial (ZMod 2),
      q.Monic → 1 ≤ q.natDegree → q.natDegree ≤ 5 → ¬ q ∣ f10Poly := by
    intro q hqmon hq1 hq5 ⟨r, hr⟩
    set d := q.natDegree with hd_def
    have hq0 : q ≠ 0 := hqmon.ne_zero
    have hr0 : r ≠ 0 := fun h0 => by subst h0; simp at hr; exact hmon.ne_zero hr
    have hrdeg : r.natDegree = 10 - d := by
      have hmul := Polynomial.natDegree_mul hq0 hr0
      rw [← hr, hdeg] at hmul; omega
    -- Encode low coefficients `0 .. d - 1` of `q` into `lo < 2^d`.
    let lo : ℕ := ∑ i ∈ Finset.range d, if q.coeff i = 1 then 2 ^ i else 0
    have hgeom : ∀ m : ℕ, (∑ i ∈ Finset.range m, 2 ^ i) + 1 = 2 ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have : 2 ^ m' * 2 = 2 ^ m' + 2 ^ m' := by ring
        omega
    have hlo_lt : lo < 2 ^ d := by
      have hle : lo ≤ ∑ i ∈ Finset.range d, 2 ^ i :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
      have := hgeom d; omega
    have hlo_bit : ∀ i : ℕ, i < d → lo.testBit i = decide (q.coeff i = 1) := by
      have hnat : ∀ (n : ℕ) (f : ℕ → Bool) (k : ℕ), k < n →
          (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0).testBit k = f k := by
        intro n f
        induction n with
        | zero => intro k hk; omega
        | succ n ih =>
          intro k hk
          rw [Finset.sum_range_succ]
          have hlt_sum : (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0) < 2 ^ n := by
            have hle : (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0) ≤
                ∑ i ∈ Finset.range n, 2 ^ i := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
            have := hgeom n; omega
          cases hfn : f n
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            by_cases hkn : k = n
            · subst hkn
              rw [testBit_false_of_lt hlt_sum, hfn]
            · exact ih k (by omega)
          · simp only [↓reduceIte]
            by_cases hkn : k = n
            · subst hkn
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (by positivity),
                Nat.div_eq_of_lt hlt_sum, hfn]
              decide
            · have hkltn : k < n := by omega
              have hdiv_pow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add]; congr 1; omega
              have heven : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
              obtain ⟨t, ht⟩ := heven
              rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_pow,
                Nat.add_mul_div_left _ _ (by positivity), ht, Nat.add_mul_mod_self_left,
                ← Nat.testBit_eq_decide_div_mod_eq]
              exact ih k hkltn
      intro i hi
      simpa [lo] using hnat d (fun j => decide (q.coeff j = 1)) i hi
    let qFun : Fin 6 → ZMod 2 := fun i =>
      if i.val = d then 1 else if i.val < d ∧ lo.testBit i.val then 1 else 0
    have hqFun : ∀ j : ℕ, (if hj : j < 6 then qFun ⟨j, hj⟩ else 0) = q.coeff j := by
      intro j
      by_cases hj6 : j < 6
      · simp only [hj6, ↓reduceDIte, qFun]
        by_cases hjd : j = d
        · subst hjd; simp only [↓reduceIte]; exact hqmon.coeff_natDegree.symm
        · simp only [hjd, ↓reduceIte]
          by_cases hlt : j < d
          · rw [hlo_bit j hlt]
            rcases zmod2_eq_zero_or_one (q.coeff j) with h0 | h1
            · simp [hlt, h0]
            · simp [hlt, h1]
          · simp only [hlt, false_and, ↓reduceIte]
            exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · simp only [hj6, ↓reduceDIte]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    -- Show `topDownStep` computes the EXACT coefficients of `r`!
    have hr_step : ∀ (n : ℕ) (acc : List (ZMod 2)),
        n ≤ 11 - d →
        acc.length = (11 - d) - n →
        (∀ m : ℕ, m < acc.length → acc.getD m 0 = r.coeff (n + m)) →
        ∀ k : ℕ, k < 11 - d → (topDownStep d qFun n acc).getD k 0 = r.coeff k := by
      intro n
      induction n with
      | zero =>
        intro acc _ hlen hacc k hk
        simpa [topDownStep] using hacc k (by omega)
      | succ n' ih =>
        intro acc hn hlen hacc k hk
        unfold topDownStep
        let s : ZMod 2 := (List.range d).foldl (fun tot j =>
          let qj := if hj : j < 6 then qFun ⟨j, hj⟩ else 0
          let rk := acc.getD (d - j - 1) 0
          tot + qj * rk) (f10Coeff (n' + d))
        have hs_eq : s = r.coeff n' := by
          -- From `f10Poly = q * r`, take coefficient `n' + d`:
          have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff (n' + d)) hr
          rw [f10Poly_coeff, Polynomial.coeff_mul] at hcoeff
          -- Expand `foldl` as `f10Coeff (n' + d) + ∑_{j ∈ range d} q.coeff j * r.coeff (n' + d - j)`.
          have hfold : ∀ (L : List ℕ) (init : ZMod 2) (g : ℕ → ZMod 2),
              L.foldl (fun tot j => tot + g j) init = init + (L.map g).sum := by
            intro L
            induction L with
            | nil => intro init g; simp
            | cons a tl ihtl =>
              intro init g
              simp only [List.foldl_cons, List.map_cons, List.sum_cons, ihtl]
              ring
          have hsum_fold : s = f10Coeff (n' + d) +
              ∑ j ∈ Finset.range d, q.coeff j * r.coeff (n' + d - j) := by
            dsimp [s]
            rw [hfold]
            congr 1
            have hrange_sum : ∀ (m : ℕ) (g : ℕ → ZMod 2),
                ((List.range m).map g).sum = ∑ j ∈ Finset.range m, g j := by
              intro m g
              induction m with
              | zero => simp
              | succ m' ihm =>
                rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton, ihm, Finset.sum_range_succ]
            rw [hrange_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjd : j < d := Finset.mem_range.mp hj
            rw [hqFun j]
            congr 1
            by_cases hlt : d - j - 1 < acc.length
            · rw [hacc (d - j - 1) hlt]
              congr 1; omega
            · rw [list_getD_of_le _ _ _ (by omega)]
              exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
          -- Meanwhile `(q * r).coeff (n' + d) = ∑_{j=0}^{n'+d} q.coeff j * r.coeff (n'+d-j) = r.coeff n' + ∑_{j<d} ...`:
          have hmul_eq : (∑ p ∈ Finset.antidiagonal (n' + d), q.coeff p.1 * r.coeff p.2) =
              r.coeff n' + ∑ j ∈ Finset.range d, q.coeff j * r.coeff (n' + d - j) := by
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => q.coeff j * r.coeff k)]
            have hd_mem : d ∈ Finset.range (n' + d + 1) := Finset.mem_range.mpr (by omega)
            rw [← Finset.add_sum_erase _ _ hd_mem]
            have hd_term : q.coeff d * r.coeff (n' + d - d) = r.coeff n' := by
              rw [Nat.add_sub_cancel, hqmon.coeff_natDegree, one_mul]
            rw [hd_term]
            congr 1
            symm
            refine Finset.sum_subset ?_ ?_
            · intro j hj
              exact Finset.mem_erase.mpr ⟨by have := Finset.mem_range.mp hj; omega,
                Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)⟩
            · intro j hj hnot
              have hne : j ≠ d := (Finset.mem_erase.mp hj).1
              have hgt : d < j := by
                have hnotlt : ¬ j < d := fun h => hnot (Finset.mem_range.mpr h)
                omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
          rw [hmul_eq] at hcoeff
          rw [hsum_fold, hcoeff]
          have h2 : (2 : ZMod 2) = 0 := by decide
          linear_combination h2 * (∑ j ∈ Finset.range d, q.coeff j * r.coeff (n' + d - j))
        refine ih (s :: acc) (by omega) (by simp; omega) ?_ k hk
        intro m hm
        cases m with
        | zero => simpa using hs_eq
        | succ m' =>
          simp only [List.length_cons] at hm
          have hget : (s :: acc).getD (m' + 1) 0 = acc.getD m' 0 := by simp [List.getD]
          rw [hget, hacc m' (by omega)]
          congr 1; omega
    have hr_eq : ∀ k : ℕ, topDownQuot d qFun k = r.coeff k := by
      intro k
      by_cases hk : k < 11 - d
      · exact hr_step (11 - d) [] le_rfl (by simp) (by intro m hm; simp at hm) k hk
      · unfold topDownQuot
        have hlen : ∀ (n : ℕ) (acc : List (ZMod 2)),
            (topDownStep d qFun n acc).length = n + acc.length := by
          intro n
          induction n with
          | zero => intro acc; simp [topDownStep]
          | succ n' ih => intro acc; unfold topDownStep; rw [ih]; simp; omega
        rw [list_getD_of_le _ _ _ (by rw [hlen]; simp; omega)]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    -- Therefore `testDividesF10 d lo = true`, contradicting `no_small_divisor_check`!
    have htest_true : testDividesF10 d lo = true := by
      unfold testDividesF10
      rw [List.all_eq_true]
      intro k hk
      have hfold : ∀ (L : List ℕ) (init : ZMod 2) (g : ℕ → ZMod 2),
          L.foldl (fun tot j => tot + g j) init = init + (L.map g).sum := by
        intro L
        induction L with
        | nil => intro init g; simp
        | cons a tl ihtl =>
          intro init g
          simp only [List.foldl_cons, List.map_cons, List.sum_cons, ihtl]
          ring
      have hrange_sum : ∀ (m : ℕ) (g : ℕ → ZMod 2),
          ((List.range m).map g).sum = ∑ j ∈ Finset.range m, g j := by
        intro m g
        induction m with
        | zero => simp
        | succ m' ihm =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, ihm, Finset.sum_range_succ]
      rw [decide_eq_true_iff, hfold, zero_add, hrange_sum]
      have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff k) hr
      rw [f10Poly_coeff, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l => q.coeff j * r.coeff l)] at hcoeff
      rw [hcoeff]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (if hj : j < 6 then qFun ⟨j, hj⟩ else 0) * topDownQuot d qFun (k - j) =
        q.coeff j * r.coeff (k - j)
      rw [hqFun j, hr_eq (k - j)]
    have hcheck := no_small_divisor_check
    rw [List.all_eq_true] at hcheck
    have hd_mem : d - 1 ∈ List.range 5 := List.mem_range.mpr (by omega)
    have hinner := hcheck (d - 1) hd_mem
    rw [List.all_eq_true] at hinner
    have hd1 : d - 1 + 1 = d := by omega
    rw [hd1] at hinner
    have hbad := hinner lo (List.mem_range.mpr hlo_lt)
    rw [htest_true] at hbad
    simp at hbad
  -- Standard monic factorization argument:
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · by_contra hneither
    push Not at hneither
    have ha0 : a ≠ 0 := fun h => by subst h; simp at hab; exact hmon.ne_zero hab
    have hb0 : b ≠ 0 := fun h => by subst h; simp at hab; exact hmon.ne_zero hab
    have hda : 1 ≤ a.natDegree := by
      by_contra hlt
      have h0 : a.natDegree = 0 := by omega
      have haC := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hlc : a.coeff 0 ≠ 0 := fun hc => ha0 (by rw [haC, hc, map_zero])
      have h1 : a.coeff 0 = 1 := (zmod2_eq_zero_or_one _).resolve_left hlc
      exact hneither.1 (by rw [haC, h1, map_one]; exact isUnit_one)
    have hdb : 1 ≤ b.natDegree := by
      by_contra hlt
      have h0 : b.natDegree = 0 := by omega
      have hbC := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hlc : b.coeff 0 ≠ 0 := fun hc => hb0 (by rw [hbC, hc, map_zero])
      have h1 : b.coeff 0 = 1 := (zmod2_eq_zero_or_one _).resolve_left hlc
      exact hneither.2 (by rw [hbC, h1, map_one]; exact isUnit_one)
    have hsum : a.natDegree + b.natDegree = 10 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    have ha_mon : a.Monic := by
      rw [Polynomial.Monic]
      exact (zmod2_eq_zero_or_one _).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr ha0)
    have hb_mon : b.Monic := by
      rw [Polynomial.Monic]
      exact (zmod2_eq_zero_or_one _).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hb0)
    by_cases hle : a.natDegree ≤ 5
    · exact hno_div a ha_mon hda hle ⟨b, hab⟩
    · exact hno_div b hb_mon hdb (by omega) ⟨a, by rw [mul_comm]; exact hab⟩

/-! ## Concrete `𝔽_{2^{10}} = 𝔽₂[α]/(α^{10} + α^3 + 1)` via `AdjoinRoot f10Poly` -/

/-- Explicit model of `𝔽_{2^{10}}` as `AdjoinRoot (X^10 + X^3 + 1)`. -/
abbrev F1024Model := AdjoinRoot f10Poly

instance : Fact (Irreducible f10Poly) := ⟨f10Poly_irreducible⟩

/-- The companion matrix of `X^10 + X^3 + 1` representing multiplication by `α` in the
power basis `{1, α, …, α^9}` over `𝔽₂`. -/
def companionF10 : Matrix (Fin 10) (Fin 10) (ZMod 2) :=
  Matrix.of fun i j =>
    if j.val = 9 then
      if i.val = 0 ∨ i.val = 3 then 1 else 0
    else if i.val = j.val + 1 then 1 else 0

/-- Trace of `companionF10 ^ k` equals `1` iff `k = 7` (for `0 ≤ k < 10`). -/
private theorem companionF10_pow_trace :
    ∀ k : Fin 10, Matrix.trace (companionF10 ^ k.val) = if k.val = 7 then 1 else 0 := by
  decide

/-- The `10`-bit representation of a field element in the power basis `1, α, …, α^9`. -/
def evalBits10 {R : Type*} [Semiring R] (α : R) (m : ℕ) : R :=
  ∑ i : Fin 10, if m.testBit i.val then α ^ i.val else 0

/-- Computable multiplication on `10`-bit masks modulo `X^10 + X^3 + 1` (`1033`). -/
def gf10MulBits (a b : ℕ) : ℕ :=
  let prod := (List.range 10).foldl (fun acc i => if b.testBit i then acc ^^^ (a <<< i) else acc) 0
  (List.range 10).foldl (fun acc j =>
    let k := 19 - j
    if acc.testBit k then acc ^^^ (1033 <<< (k - 10)) else acc) prod

/-- Computable trace on `10`-bit masks (`tr(α^k) = δ_{k, 7}`). -/
def gf10TraceBit (a : ℕ) : ZMod 2 :=
  if a.testBit 7 then 1 else 0

private theorem two_eq_zero_F1024 : (2 : F1024Model) = 0 := by
  have h : algebraMap (ZMod 2) F1024Model (2 : ZMod 2) = 0 := by
    rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  simpa only [map_ofNat] using h

private theorem root_pow10_eq :
    (AdjoinRoot.root f10Poly) ^ 10 = (AdjoinRoot.root f10Poly) ^ 3 + 1 := by
  have h0 : aeval (AdjoinRoot.root f10Poly) (Polynomial.X ^ 10 + Polynomial.X ^ 3 + 1) = 0 :=
    (AdjoinRoot.aeval_eq f10Poly).trans AdjoinRoot.mk_self
  simp only [map_add, map_pow, map_one, aeval_X] at h0
  linear_combination h0 - two_eq_zero_F1024 * ((AdjoinRoot.root f10Poly) ^ 3 + 1)

/-- Computable `ZMod 2`-vector multiplication by `companionF10` agrees with `α * ·` on `F1024Model`. -/
private theorem lmul_root_toMatrix :
    let pb := AdjoinRoot.powerBasis f10Poly_monic_and_deg.1.ne_zero
    let pb10 : Module.Basis (Fin 10) (ZMod 2) F1024Model :=
      pb.basis.reindex (finCongr (by rw [AdjoinRoot.powerBasis_dim, f10Poly_monic_and_deg.2]))
    Algebra.leftMulMatrix pb10 (AdjoinRoot.root f10Poly) = companionF10 := by
  intro pb pb10
  have hroot := root_pow10_eq
  have hpb10 : ∀ i : Fin 10, pb10 i = (AdjoinRoot.root f10Poly) ^ i.val := by
    intro i
    simp only [pb10, pb, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
      PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen, Fin.val_cast]
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hpb10 j]
  have hmul : AdjoinRoot.root f10Poly * (AdjoinRoot.root f10Poly) ^ j.val =
      (AdjoinRoot.root f10Poly) ^ (j.val + 1) := by rw [pow_succ']
  rw [hmul]
  by_cases hj9 : j.val = 9
  · have hj10 : j.val + 1 = 10 := by omega
    rw [hj10, hroot]
    have hlin : (AdjoinRoot.root f10Poly) ^ 3 + 1 = pb10 ⟨3, by omega⟩ + pb10 ⟨0, by omega⟩ := by
      rw [hpb10, hpb10]; simp
    rw [hlin, map_add, Finsupp.add_apply, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    unfold companionF10
    simp only [Matrix.of_apply, hj9, ↓reduceIte]
    fin_cases i <;> simp
  · have hjlt : j.val + 1 < 10 := by omega
    have hlin : (AdjoinRoot.root f10Poly) ^ (j.val + 1) = pb10 ⟨j.val + 1, hjlt⟩ := by
      rw [hpb10]
    rw [hlin, Module.Basis.repr_self, Finsupp.single_apply]
    unfold companionF10
    simp only [Matrix.of_apply, hj9, ↓reduceIte]
    by_cases hij : i.val = j.val + 1
    · have heq : (⟨j.val + 1, hjlt⟩ : Fin 10) = i := Fin.ext hij.symm
      simp only [heq, hij, ↓reduceIte]
    · have hne : (⟨j.val + 1, hjlt⟩ : Fin 10) ≠ i := fun h => hij (congrArg Fin.val h).symm
      simp only [hne, hij, ↓reduceIte]

/-- On `F1024Model`, `Algebra.trace (ZMod 2) F1024Model (α^k) = if k = 7 then 1 else 0`
for every `k < 10`. -/
private theorem trace_root_pow (k : Fin 10) :
    Algebra.trace (ZMod 2) F1024Model ((AdjoinRoot.root f10Poly) ^ k.val) =
      if k.val = 7 then 1 else 0 := by
  let pb := AdjoinRoot.powerBasis f10Poly_monic_and_deg.1.ne_zero
  let pb10 : Module.Basis (Fin 10) (ZMod 2) F1024Model :=
    pb.basis.reindex (finCongr (by rw [AdjoinRoot.powerBasis_dim, f10Poly_monic_and_deg.2]))
  rw [Algebra.trace_eq_matrix_trace pb10, map_pow (Algebra.leftMulMatrix pb10),
    lmul_root_toMatrix, companionF10_pow_trace k]

/-- On `F1024Model`, `trace (evalBits10 α m) = gf10TraceBit m`. -/
private theorem trace_evalBits10 (m : ℕ) :
    Algebra.trace (ZMod 2) F1024Model (evalBits10 (AdjoinRoot.root f10Poly) m) =
      gf10TraceBit m := by
  unfold evalBits10 gf10TraceBit
  rw [map_sum (Algebra.trace (ZMod 2) F1024Model)]
  rw [Finset.sum_eq_single (⟨7, by omega⟩ : Fin 10)]
  · cases h7 : m.testBit 7
    · simp only [Bool.false_eq_true, ↓reduceIte, map_zero]
    · simp only [↓reduceIte, trace_root_pow ⟨7, by omega⟩]
  · intro i _ hi
    cases hb : m.testBit i.val
    · simp only [Bool.false_eq_true, ↓reduceIte, map_zero]
    · have hne : i.val ≠ 7 := fun h => hi (Fin.ext h)
      simp only [↓reduceIte, trace_root_pow i, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `evalBits10` respects `gf10MulBits` on `10`-bit masks (`a, b < 1024`), and the product mask is `< 1024`. -/
private theorem evalBits10_mul_and_lt (a b : ℕ) (ha : a < 1024) (_hb : b < 1024) :
    gf10MulBits a b < 1024 ∧
    evalBits10 (AdjoinRoot.root f10Poly) (gf10MulBits a b) =
      evalBits10 (AdjoinRoot.root f10Poly) a * evalBits10 (AdjoinRoot.root f10Poly) b := by
  let α : F1024Model := AdjoinRoot.root f10Poly
  have h2 : (2 : F1024Model) = 0 := two_eq_zero_F1024
  have hroot : α ^ 10 = α ^ 3 + 1 := root_pow10_eq
  -- General 20-bit evaluation `eval20 m = ∑_{i < 20} (if m.testBit i then α^i else 0)`:
  let eval20 : ℕ → F1024Model := fun m => ∑ i : Fin 20, if m.testBit i.val then α ^ i.val else 0
  have heval20_xor : ∀ x y : ℕ, eval20 (x ^^^ y) = eval20 x + eval20 y := by
    intro x y
    dsimp [eval20]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_xor]
    cases x.testBit i.val <;> cases y.testBit i.val <;> simp
    linear_combination -h2 * α ^ i.val
  have heval20_shift : ∀ (x k : ℕ), x < 1024 → k < 10 →
      eval20 (x <<< k) = evalBits10 α x * α ^ k := by
    intro x k hx hk
    dsimp [eval20, evalBits10]
    rw [Finset.sum_mul]
    have hlt : ∀ i : Fin 20, (x <<< k).testBit i.val =
        (decide (k ≤ i.val) && x.testBit (i.val - k)) := by
      intro i
      rw [Nat.testBit_shiftLeft]
    simp_rw [hlt]
    -- Split `Fin 20` into the image of `i ↦ i + k` (`Fin 10`) and everything else (which vanishes):
    have hsub : (Finset.univ.image fun i : Fin 10 => (⟨i.val + k, by omega⟩ : Fin 20)) ⊆
        (Finset.univ : Finset (Fin 20)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun i₁ _ i₂ _ h => Fin.ext (by
        have h' : i₁.val + k = i₂.val + k := congrArg (fun x : Fin 20 => x.val) h
        omega))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [show k ≤ i.val + k by omega, decide_true, Bool.true_and, Nat.add_sub_cancel]
      by_cases hb : x.testBit i.val
      · simp [hb, pow_add]
      · simp [hb]
    · intro j _ hj
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
      by_cases hkj : k ≤ j.val
      · have hge10 : 10 ≤ j.val - k := by
          by_contra hlt10
          exact hj ⟨j.val - k, by omega⟩ (Fin.ext (show (j.val - k) + k = j.val by omega))
        have hfalse : x.testBit (j.val - k) = false :=
          testBit_false_of_lt (lt_of_lt_of_le hx (by
            calc 1024 = 2 ^ 10 := by norm_num
              _ ≤ 2 ^ (j.val - k) := Nat.pow_le_pow_right (by norm_num) hge10))
        simp [hkj, hfalse]
      · simp [hkj]
  have heval20_red : ∀ (m k : ℕ), k < 10 → eval20 (m ^^^ (1033 <<< k)) = eval20 m := by
    intro m k hk
    rw [heval20_xor]
    -- Show `eval20 (1033 <<< k) = (α^0 + α^3 + α^10) * α ^ k = 0`!
    have hshift1033 : eval20 (1033 <<< k) = (α ^ 0 + α ^ 3 + α ^ 10) * α ^ k := by
      dsimp [eval20]
      have hterm : ∀ i : Fin 20,
          (if (1033 <<< k).testBit i.val then α ^ i.val else 0) =
          (if i.val = k ∨ i.val = k + 3 ∨ i.val = k + 10 then α ^ i.val else 0) := by
        intro i
        rw [Nat.testBit_shiftLeft]
        have h1033 : ∀ n : ℕ, (1033 : ℕ).testBit n = decide (n = 0 ∨ n = 3 ∨ n = 10) := by
          intro n
          by_cases hlt : n < 11
          · interval_cases n <;> decide
          · rw [testBit_false_of_lt (by
              calc 1033 < 2 ^ 11 := by norm_num
                _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega))]
            simp [show ¬ (n = 0 ∨ n = 3 ∨ n = 10) by omega]
        rw [h1033]
        by_cases h0 : i.val = k
        · rw [h0]; simp
        · by_cases h3 : i.val = k + 3
          · rw [h3]; simp [show k ≤ k + 3 by omega, show k + 3 - k = 3 by omega]
          · by_cases h10 : i.val = k + 10
            · rw [h10]; simp [show k ≤ k + 10 by omega, show k + 10 - k = 10 by omega]
            · by_cases hge : k ≤ i.val
              · simp [hge, h0, h3, h10, show ¬ (i.val - k = 0 ∨ i.val - k = 3 ∨ i.val - k = 10) by omega]
              · simp [hge, h0, h3, h10]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      let S : Finset (Fin 20) := {⟨k, by omega⟩, ⟨k + 3, by omega⟩, ⟨k + 10, by omega⟩}
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · have h1 : (⟨k, by omega⟩ : Fin 20) ∉ ({⟨k + 3, by omega⟩, ⟨k + 10, by omega⟩} : Finset (Fin 20)) := by
          simp [Fin.ext_iff]
        have h2' : (⟨k + 3, by omega⟩ : Fin 20) ≠ (⟨k + 10, by omega⟩ : Fin 20) := by
          simp [Fin.ext_iff]
        rw [Finset.sum_insert h1, Finset.sum_pair h2']
        simp only [or_true, true_or, ↓reduceIte, pow_zero, pow_add]
        ring
      · intro i _ hi
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hi
        simp [hi.1, hi.2.1, hi.2.2]
    rw [hshift1033, pow_zero, hroot]
    linear_combination h2 * ((α ^ 3 + 1) * α ^ k)
  -- Step 1: evaluate the product loop (exact equality with `evalBits10 α a * evalBits10 α b`):
  let prod := (List.range 10).foldl (fun acc i => if b.testBit i then acc ^^^ (a <<< i) else acc) 0
  have hprod_eval : ∀ (m : ℕ), m ≤ 10 →
      eval20 ((List.range m).foldl (fun acc i => if b.testBit i then acc ^^^ (a <<< i) else acc) 0) =
        evalBits10 α a * (∑ i ∈ Finset.range m, if b.testBit i then α ^ i else 0) := by
    intro m
    induction m with
    | zero => intro _; simp [eval20]
    | succ m' ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, mul_add]
      cases hb' : b.testBit m'
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, ih (by omega)]
      · simp only [↓reduceIte, heval20_xor, ih (by omega), heval20_shift a m' ha (by omega)]
  have hprod_eq : eval20 prod = evalBits10 α a * evalBits10 α b := by
    rw [hprod_eval 10 le_rfl,
      show evalBits10 α b = ∑ i ∈ Finset.range 10, if b.testBit i then α ^ i else 0 from
        Fin.sum_univ_eq_sum_range (fun i => if b.testBit i then α ^ i else 0) 10]
  -- Also `prod < 2 ^ 20`:
  have hprod_lt : ∀ (m : ℕ), m ≤ 10 →
      ((List.range m).foldl (fun acc i => if b.testBit i then acc ^^^ (a <<< i) else acc) 0) < 2 ^ 20 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m' ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases hb' : b.testBit m'
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (by omega)
      · simp only [↓reduceIte]
        have h1 := ih (by omega)
        have h2' : a <<< m' < 2 ^ 20 := by
          rw [Nat.shiftLeft_eq]
          calc a * 2 ^ m' < 2 ^ 10 * 2 ^ m' := Nat.mul_lt_mul_of_pos_right ha (by positivity)
            _ = 2 ^ (10 + m') := (pow_add 2 10 m').symm
            _ ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact Nat.xor_lt_two_pow h1 h2'
  -- Step 2: reduction loop preserves `eval20` AND clears bits `19, 18, ..., 10` so result `< 1024`!
  have hred : ∀ (m : ℕ), m ≤ 10 →
      let r := (List.range m).foldl (fun acc j =>
        let k := 19 - j
        if acc.testBit k then acc ^^^ (1033 <<< (k - 10)) else acc) prod
      eval20 r = eval20 prod ∧ r < 2 ^ (20 - m) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨rfl, hprod_lt 10 le_rfl⟩
    | succ m' ih =>
      intro hm
      obtain ⟨heval_prev, hlt_prev⟩ := ih (by omega)
      set prev := (List.range m').foldl (fun acc j =>
        let k := 19 - j
        if acc.testBit k then acc ^^^ (1033 <<< (k - 10)) else acc) prod
      have hstep_eq :
          (List.range (m' + 1)).foldl (fun acc j =>
            let k := 19 - j
            if acc.testBit k then acc ^^^ (1033 <<< (k - 10)) else acc) prod =
          (if prev.testBit (19 - m') then prev ^^^ (1033 <<< (19 - m' - 10)) else prev) := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep_eq]
      cases hbit : prev.testBit (19 - m')
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨heval_prev, ?_⟩
        have hdiv_lt : prev / 2 ^ (19 - m') < 2 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          calc prev < 2 ^ (20 - m') := hlt_prev
            _ = 2 * 2 ^ (19 - m') := by rw [← pow_succ']; congr 1; omega
        have hmod0 : (prev / 2 ^ (19 - m')) % 2 = 0 :=
          (Nat.mod_two_eq_zero_or_one _).resolve_right (by
            simpa [Nat.testBit_eq_decide_div_mod_eq] using hbit)
        have htop : prev / 2 ^ (19 - m') = 0 := by
          generalize prev / 2 ^ (19 - m') = q at hdiv_lt hmod0 ⊢; omega
        have hlt_final : prev < 2 ^ (19 - m') := (Nat.div_eq_zero_iff_lt (by positivity)).mp htop
        simpa [show 20 - (m' + 1) = 19 - m' by omega] using hlt_final
      · simp only [↓reduceIte]
        refine ⟨(heval20_red prev (19 - m' - 10) (by omega)).trans heval_prev, ?_⟩
        have h1033_lt : 1033 <<< (19 - m' - 10) < 2 ^ (20 - m') := by
          rw [Nat.shiftLeft_eq]
          calc 1033 * 2 ^ (19 - m' - 10) < 2 ^ 11 * 2 ^ (19 - m' - 10) :=
                Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
            _ = 2 ^ (11 + (19 - m' - 10)) := (pow_add 2 11 _).symm
            _ = 2 ^ (20 - m') := by congr 1; omega
        have hxor_lt : prev ^^^ (1033 <<< (19 - m' - 10)) < 2 ^ (20 - m') :=
          Nat.xor_lt_two_pow hlt_prev h1033_lt
        have hbit_1033 : (1033 <<< (19 - m' - 10)).testBit (19 - m') = true := by
          rw [Nat.testBit_shiftLeft]
          simp [show 19 - m' - 10 ≤ 19 - m' by omega, show 19 - m' - (19 - m' - 10) = 10 by omega]
          decide
        have hbit_zero : (prev ^^^ (1033 <<< (19 - m' - 10))).testBit (19 - m') = false := by
          rw [Nat.testBit_xor, hbit, hbit_1033]; rfl
        have hdiv_lt : (prev ^^^ (1033 <<< (19 - m' - 10))) / 2 ^ (19 - m') < 2 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          calc prev ^^^ (1033 <<< (19 - m' - 10)) < 2 ^ (20 - m') := hxor_lt
            _ = 2 * 2 ^ (19 - m') := by rw [← pow_succ']; congr 1; omega
        have hmod0 : ((prev ^^^ (1033 <<< (19 - m' - 10))) / 2 ^ (19 - m')) % 2 = 0 :=
          (Nat.mod_two_eq_zero_or_one _).resolve_right (by
            simpa [Nat.testBit_eq_decide_div_mod_eq] using hbit_zero)
        have htop : (prev ^^^ (1033 <<< (19 - m' - 10))) / 2 ^ (19 - m') = 0 := by
          generalize (prev ^^^ (1033 <<< (19 - m' - 10))) / 2 ^ (19 - m') = q at hdiv_lt hmod0 ⊢; omega
        have hlt_final : prev ^^^ (1033 <<< (19 - m' - 10)) < 2 ^ (19 - m') :=
          (Nat.div_eq_zero_iff_lt (by positivity)).mp htop
        simpa [show 20 - (m' + 1) = 19 - m' by omega] using hlt_final
  obtain ⟨hred_eval, hred_lt⟩ := hred 10 le_rfl
  -- Since `gf10MulBits a b < 1024`, `evalBits10 α (gf10MulBits a b) = eval20 (gf10MulBits a b)`.
  have heq_10_20 : ∀ m : ℕ, m < 1024 → evalBits10 α m = eval20 m := by
    intro m hm
    dsimp [evalBits10, eval20]
    have hsub : (Finset.univ.image fun i : Fin 10 => (⟨i.val, by omega⟩ : Fin 20)) ⊆
        (Finset.univ : Finset (Fin 20)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun (i : Fin 10) _ => (⟨i.val, by omega⟩ : Fin 20)) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin 20 => x.val) h)
      · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, Finset.mem_univ i, rfl⟩
      · intro _ _; rfl
    · intro j _ hj
      have hge10 : 10 ≤ j.val := by
        by_contra hlt10
        exact hj (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hfalse : m.testBit j.val = false :=
        testBit_false_of_lt (lt_of_lt_of_le hm (by
          calc 1024 = 2 ^ 10 := by norm_num
            _ ≤ 2 ^ j.val := Nat.pow_le_pow_right (by norm_num) hge10))
      simp [hfalse]
  have hlt1024 : gf10MulBits a b < 1024 := by simpa [gf10MulBits] using hred_lt
  refine ⟨hlt1024, ?_⟩
  rw [heq_10_20 _ hlt1024]
  exact hred_eval.trans hprod_eq

private theorem evalBits10_mul (a b : ℕ) (ha : a < 1024) (hb : b < 1024) :
    evalBits10 (AdjoinRoot.root f10Poly) (gf10MulBits a b) =
      evalBits10 (AdjoinRoot.root f10Poly) a * evalBits10 (AdjoinRoot.root f10Poly) b :=
  (evalBits10_mul_and_lt a b ha hb).2

private theorem gf10MulBits_lt (a b : ℕ) (ha : a < 1024) (hb : b < 1024) :
    gf10MulBits a b < 1024 :=
  (evalBits10_mul_and_lt a b ha hb).1

/-- Explicit self-dual basis masks of Eqs. (18)–(27) (p. 9 / p. 55). -/
def explicitBasisBits : Fin 10 → ℕ
  | 0 => 0b0110110101
  | 1 => 0b1111001000
  | 2 => 0b1110100110
  | 3 => 0b1111011111
  | 4 => 0b1010110011
  | 5 => 0b0010001110
  | 6 => 0b0011000100
  | 7 => 0b0010100100
  | 8 => 0b0010001001
  | 9 => 0b0011010001

private theorem explicitBasisBits_lt : ∀ i : Fin 10, explicitBasisBits i < 1024 := by
  decide

private theorem explicitBasisBits_selfDual :
    ∀ i j : Fin 10,
      gf10TraceBit (gf10MulBits (explicitBasisBits i) (explicitBasisBits j)) =
        if i = j then 1 else 0 := by
  decide

/-- Algebra equivalence `F1024Model ≃ₐ[ZMod 2] GF2 10`. -/
noncomputable def f1024ModelEquiv : F1024Model ≃ₐ[ZMod 2] GF2 10 := by
  let pb := AdjoinRoot.powerBasis f10Poly_monic_and_deg.1.ne_zero
  letI : Fintype F1024Model := Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.toEquiv.symm
  have hcard : Fintype.card F1024Model = Fintype.card (GF2 10) := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_pi, Finset.prod_const, ZMod.card,
      Finset.card_univ, Fintype.card_fin, AdjoinRoot.powerBasis_dim, f10Poly_monic_and_deg.2,
      card_GF2 10 (by norm_num)]
  exact FiniteField.algEquivOfCardEq (p := 2) hcard

/-- **Explicit Self-Dual Basis of `𝔽_{2^{10}}` (arXiv:2408.07764v2, p. 9, Eqs. (18)–(27))**:
verified unconditionally via irreducibility of `X^{10} + X^3 + 1` and trace computation! -/
noncomputable def explicitSelfDualBasis10 : SelfDualBasis 10 where
  vec i := f1024ModelEquiv (evalBits10 (AdjoinRoot.root f10Poly) (explicitBasisBits i))
  selfDual i j := by
    rw [← map_mul, ← evalBits10_mul _ _ (explicitBasisBits_lt i) (explicitBasisBits_lt j)]
    have htr : gf2Trace 10 (f1024ModelEquiv
        (evalBits10 (AdjoinRoot.root f10Poly)
          (gf10MulBits (explicitBasisBits i) (explicitBasisBits j)))) =
      Algebra.trace (ZMod 2) F1024Model
        (evalBits10 (AdjoinRoot.root f10Poly)
          (gf10MulBits (explicitBasisBits i) (explicitBasisBits j))) :=
      Algebra.trace_eq_of_algEquiv f1024ModelEquiv _
    rw [htr, trace_evalBits10, explicitBasisBits_selfDual]

/-! ## Appendix B Verification: Exact `10` Z, `20` CZ, and `C = 70` CCZ Gates -/

/-- Computable 7th-power trace for a 10-bit mask in `F1024Model`. -/
def gf10Pow7Bits (a : ℕ) : ℕ :=
  let a2 := gf10MulBits a a
  let a4 := gf10MulBits a2 a2
  gf10MulBits a (gf10MulBits a2 a4)

/-- Computable `Z`, `CZ`, `CCZ` indicators in the explicit basis (Eqs. (18)–(27)). -/
def explicitZCoeff (i : Fin 10) : ZMod 2 :=
  gf10TraceBit (gf10Pow7Bits (explicitBasisBits i))

def explicitCZCoeff (i j : Fin 10) : ZMod 2 :=
  gf10TraceBit (gf10Pow7Bits (explicitBasisBits i ^^^ explicitBasisBits j)) +
    explicitZCoeff i + explicitZCoeff j

def explicitCCZCoeff (i j k : Fin 10) : ZMod 2 :=
  gf10TraceBit (gf10Pow7Bits (explicitBasisBits i ^^^ explicitBasisBits j ^^^ explicitBasisBits k)) +
    gf10TraceBit (gf10Pow7Bits (explicitBasisBits i ^^^ explicitBasisBits j)) +
    gf10TraceBit (gf10Pow7Bits (explicitBasisBits i ^^^ explicitBasisBits k)) +
    gf10TraceBit (gf10Pow7Bits (explicitBasisBits j ^^^ explicitBasisBits k)) +
    explicitZCoeff i + explicitZCoeff j + explicitZCoeff k

private theorem appendixB_z_decide :
    (∑ i : Fin 10, if explicitZCoeff i = 1 then (1 : ℕ) else 0) = 10 := by
  have hall : ∀ i : Fin 10, explicitZCoeff i = 1 := by
    intro i; fin_cases i <;> decide +kernel
  simp [hall]

private theorem appendixB_cz_decide :
    (∑ i : Fin 10, ∑ j : Fin 10, if i < j ∧ explicitCZCoeff i j = 1 then (1 : ℕ) else 0) = 20 := by
  have hcz : ∀ i j : Fin 10, (if i < j ∧ explicitCZCoeff i j = 1 then (1 : ℕ) else 0) =
      if i < j ∧ (gf10TraceBit (gf10Pow7Bits (explicitBasisBits i ^^^ explicitBasisBits j)) = 1) then 1 else 0 := by
    intro i j
    have hi : explicitZCoeff i = 1 := by fin_cases i <;> decide +kernel
    have hj : explicitZCoeff j = 1 := by fin_cases j <;> decide +kernel
    unfold explicitCZCoeff
    rw [hi, hj]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [add_assoc, h2, add_zero]
  simp_rw [hcz]
  have hrow : ∀ i : Fin 10, (∑ j : Fin 10, if i < j ∧
      gf10TraceBit (gf10Pow7Bits (explicitBasisBits i ^^^ explicitBasisBits j)) = 1 then (1 : ℕ) else 0) =
      (![4, 3, 3, 3, 2, 2, 1, 1, 1, 0] : Fin 10 → ℕ) i := by
    intro i; fin_cases i <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> decide +kernel
  simp_rw [hrow]; decide

private theorem appendixB_ccz_row (i : Fin 10) :
    (∑ j : Fin 10, ∑ k : Fin 10,
      if i < j ∧ j < k ∧ explicitCCZCoeff i j k = 1 then (1 : ℕ) else 0) =
      (![21, 15, 11, 8, 7, 5, 2, 1, 0, 0] : Fin 10 → ℕ) i := by
  fin_cases i <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> decide +kernel

private theorem appendixB_counts_decide :
    (∑ i : Fin 10, if explicitZCoeff i = 1 then (1 : ℕ) else 0) = 10 ∧
    (∑ i : Fin 10, ∑ j : Fin 10, if i < j ∧ explicitCZCoeff i j = 1 then (1 : ℕ) else 0) = 20 ∧
    (∑ i : Fin 10, ∑ j : Fin 10, ∑ k : Fin 10,
      if i < j ∧ j < k ∧ explicitCCZCoeff i j k = 1 then (1 : ℕ) else 0) = 70 := by
  refine ⟨appendixB_z_decide, appendixB_cz_decide, ?_⟩
  simp_rw [appendixB_ccz_row]
  decide

/-- Inclusion-exclusion identity in `ZMod 2` for nonempty subsets `S` of a 3-element set `{i, j, k}`. -/
private theorem incl_excl_triple {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    {i j k : α} (hne_ij : i ≠ j) (hne_ik : i ≠ k) (hne_jk : j ≠ k) :
    (if S ⊆ ({i, j, k} : Finset α) then (1 : ZMod 2) else 0) +
    (if S ⊆ ({i, j} : Finset α) then 1 else 0) +
    (if S ⊆ ({i, k} : Finset α) then 1 else 0) +
    (if S ⊆ ({j, k} : Finset α) then 1 else 0) +
    (if S ⊆ ({i} : Finset α) then 1 else 0) +
    (if S ⊆ ({j} : Finset α) then 1 else 0) +
    (if S ⊆ ({k} : Finset α) then 1 else 0) =
    if S = {i, j, k} then 1 else 0 := by
  by_cases hsub : S ⊆ ({i, j, k} : Finset α)
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hk : k ∈ S
    · have hSeq : S = {i, j, k} := Finset.Subset.antisymm hsub (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
      subst hSeq
      have n1 : ¬ ({i, j, k} : Finset α) ⊆ {i, j} := fun hc => by
        have := hc (by simp : k ∈ _); simp [hne_ik.symm, hne_jk.symm] at this
      have n2 : ¬ ({i, j, k} : Finset α) ⊆ {i, k} := fun hc => by
        have := hc (by simp : j ∈ _); simp [hne_ij.symm, hne_jk] at this
      have n3 : ¬ ({i, j, k} : Finset α) ⊆ {j, k} := fun hc => by
        have := hc (by simp : i ∈ _); simp [hne_ij, hne_ik] at this
      have n4 : ¬ ({i, j, k} : Finset α) ⊆ {i} := fun hc => n1 (hc.trans (by intro x hx; simp_all))
      have n5 : ¬ ({i, j, k} : Finset α) ⊆ {j} := fun hc => n1 (hc.trans (by intro x hx; simp_all))
      have n6 : ¬ ({i, j, k} : Finset α) ⊆ {k} := fun hc => n2 (hc.trans (by intro x hx; simp_all))
      simp [n1, n2, n3, n4, n5, n6]
    · have hSeq : S = {i, j} := Finset.Subset.antisymm (fun x hx => by
        have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hx hk) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      subst hSeq
      have n0 : ({i, j} : Finset α) ≠ {i, j, k} := fun hc => hk (hc.symm ▸ by simp)
      have n2 : ¬ ({i, j} : Finset α) ⊆ {i, k} := fun hc => by
        have := hc (by simp : j ∈ _); simp [hne_ij.symm, hne_jk] at this
      have n3 : ¬ ({i, j} : Finset α) ⊆ {j, k} := fun hc => by
        have := hc (by simp : i ∈ _); simp [hne_ij, hne_ik] at this
      have n4 : ¬ ({i, j} : Finset α) ⊆ {i} := fun hc => n2 (hc.trans (by intro x hx; simp_all))
      have n5 : ¬ ({i, j} : Finset α) ⊆ {j} := fun hc => n3 (hc.trans (by intro x hx; simp_all))
      have n6 : ¬ ({i, j} : Finset α) ⊆ {k} := fun hc => n2 (hc.trans (by intro x hx; simp_all))
      simp [hsub, n0, n2, n3, n4, n5, n6, show (1 : ZMod 2) + 1 = 0 by decide]
    · have hSeq : S = {i, k} := Finset.Subset.antisymm (fun x hx => by
        have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hx hj
        · exact Or.inr rfl) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      subst hSeq
      have n0 : ({i, k} : Finset α) ≠ {i, j, k} := fun hc => hj (hc.symm ▸ by simp)
      have n1 : ¬ ({i, k} : Finset α) ⊆ {i, j} := fun hc => by
        have := hc (by simp : k ∈ _); simp [hne_ik.symm, hne_jk.symm] at this
      have n3 : ¬ ({i, k} : Finset α) ⊆ {j, k} := fun hc => by
        have := hc (by simp : i ∈ _); simp [hne_ij, hne_ik] at this
      have n4 : ¬ ({i, k} : Finset α) ⊆ {i} := fun hc => n1 (hc.trans (by intro x hx; simp_all))
      have n5 : ¬ ({i, k} : Finset α) ⊆ {j} := fun hc => n1 (hc.trans (by intro x hx; simp_all))
      have n6 : ¬ ({i, k} : Finset α) ⊆ {k} := fun hc => n3 (hc.trans (by intro x hx; simp_all))
      simp [hsub, n0, n1, n3, n4, n5, n6, show (1 : ZMod 2) + 1 = 0 by decide]
    · have hSeq : S = {i} := Finset.Subset.antisymm (fun x hx => by
        have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · rfl
        · exact absurd hx hj
        · exact absurd hx hk) (Finset.singleton_subset_iff.mpr hi)
      subst hSeq
      have n0 : ({i} : Finset α) ≠ {i, j, k} := fun hc => hj (hc.symm ▸ by simp)
      simp [hsub, n0, hne_ij, hne_ik, show (1 : ZMod 2) + 1 + 1 + 1 = 0 by decide]
    · have hSeq : S = {j, k} := Finset.Subset.antisymm (fun x hx => by
        have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact absurd hx hi
        · exact Or.inl rfl
        · exact Or.inr rfl) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      subst hSeq
      have n0 : ({j, k} : Finset α) ≠ {i, j, k} := fun hc => hi (hc.symm ▸ by simp)
      have n1 : ¬ ({j, k} : Finset α) ⊆ {i, j} := fun hc => by
        have := hc (by simp : k ∈ _); simp [hne_ik.symm, hne_jk.symm] at this
      have n2 : ¬ ({j, k} : Finset α) ⊆ {i, k} := fun hc => by
        have := hc (by simp : j ∈ _); simp [hne_ij.symm, hne_jk] at this
      have n4 : ¬ ({j, k} : Finset α) ⊆ {i} := fun hc => n1 (hc.trans (by intro x hx; simp_all))
      have n5 : ¬ ({j, k} : Finset α) ⊆ {j} := fun hc => n1 (hc.trans (by intro x hx; simp_all))
      have n6 : ¬ ({j, k} : Finset α) ⊆ {k} := fun hc => n2 (hc.trans (by intro x hx; simp_all))
      simp [hsub, n0, n1, n2, n4, n5, n6, show (1 : ZMod 2) + 1 = 0 by decide]
    · have hSeq : S = {j} := Finset.Subset.antisymm (fun x hx => by
        have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact absurd hx hi
        · rfl
        · exact absurd hx hk) (Finset.singleton_subset_iff.mpr hj)
      subst hSeq
      have n0 : ({j} : Finset α) ≠ {i, j, k} := fun hc => hi (hc.symm ▸ by simp)
      simp [hsub, n0, hne_ij.symm, hne_jk, show (1 : ZMod 2) + 1 + 1 + 1 = 0 by decide]
    · have hSeq : S = {k} := Finset.Subset.antisymm (fun x hx => by
        have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact absurd hx hi
        · exact absurd hx hj
        · rfl) (Finset.singleton_subset_iff.mpr hk)
      subst hSeq
      have n0 : ({k} : Finset α) ≠ {i, j, k} := fun hc => hi (hc.symm ▸ by simp)
      simp [hsub, n0, hne_ik.symm, hne_jk.symm, show (1 : ZMod 2) + 1 + 1 + 1 = 0 by decide]
    · exfalso; obtain ⟨x, hx⟩ := hS; have := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> contradiction
  · have n0 : S ≠ {i, j, k} := fun hc => hsub (by rw [hc])
    have n1 : ¬ S ⊆ {i, j} := fun hc => hsub (hc.trans (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp))
    have n2 : ¬ S ⊆ {i, k} := fun hc => hsub (hc.trans (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp))
    have n3 : ¬ S ⊆ {j, k} := fun hc => hsub (hc.trans (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp))
    have n4 : ¬ S ⊆ {i} := fun hc => hsub (hc.trans (by intro x hx; simp_all))
    have n5 : ¬ S ⊆ {j} := fun hc => hsub (hc.trans (by intro x hx; simp_all))
    have n6 : ¬ S ⊆ {k} := fun hc => hsub (hc.trans (by intro x hx; simp_all))
    simp [hsub, n0, n1, n2, n3, n4, n5, n6]

/-- **Appendix B (arXiv:2408.07764v2, p. 55) Exact Gate Count Theorem**:
With the explicit self-dual basis `explicitSelfDualBasis10` (Eqs. (18)–(27)),
the unique `Z / CZ / CCZ` decomposition of `θ(U_1^{(7)})` has:
* `10` `Z` gates, `20` `CZ` gates, and **`C = 70` `CCZ` gates** (satisfying `1 ≤ 70 ≤ 120`),
* and `θ(U_1^{(7)})` is a non-Clifford third-level 10-qubit gate! -/
theorem appendix_B_explicit_70_ccz :
    ∃ ℱ : Finset (Finset (Fin 10)),
      thetaMap explicitSelfDualBasis10 (qU1Seventh 10) = multiCZProd ℱ ∧
      (∀ S ∈ ℱ, 1 ≤ S.card ∧ S.card ≤ 3) ∧
      (ℱ.filter fun S => S.card = 1).card = 10 ∧
      (ℱ.filter fun S => S.card = 2).card = 20 ∧
      (ℱ.filter fun S => S.card = 3).card = 70 := by
  obtain ⟨ℱ, ⟨hprod, hdeg, _, _⟩, _⟩ := ccz_count_le_120 explicitSelfDualBasis10
  have hpt : ∀ b : QubitBits 10,
      gf2Trace 10 ((explicitSelfDualBasis10.fromBits b) ^ 7) = ∑ S ∈ ℱ, ∏ i ∈ S, b i := by
    intro b
    have hh := congrArg (fun M : Matrix (QubitBits 10) (QubitBits 10) ℂ => M b b) hprod
    simp only [thetaMap, qU1Seventh, qDiagGate, multiCZProd, multiCZFamilyProd, id_eq,
      Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte, one_mul, expIpi_eq_qPhaseGen] at hh
    exact qPhaseGen_inj hh
  have heval_xor : ∀ a b : ℕ,
      evalBits10 (AdjoinRoot.root f10Poly) (a ^^^ b) =
        evalBits10 (AdjoinRoot.root f10Poly) a + evalBits10 (AdjoinRoot.root f10Poly) b := by
    intro a b
    unfold evalBits10
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_xor]
    cases a.testBit i.val <;> cases b.testBit i.val <;> simp
    linear_combination -two_eq_zero_F1024 * (AdjoinRoot.root f10Poly) ^ i.val
  have hpow7_bits : ∀ m : ℕ, m < 1024 →
      gf2Trace 10 ((f1024ModelEquiv (evalBits10 (AdjoinRoot.root f10Poly) m)) ^ 7) =
        gf10TraceBit (gf10Pow7Bits m) := by
    intro m hm
    unfold gf10Pow7Bits gf2Trace
    have hm2 : gf10MulBits m m < 1024 := gf10MulBits_lt m m hm hm
    have hm4 : gf10MulBits (gf10MulBits m m) (gf10MulBits m m) < 1024 := gf10MulBits_lt _ _ hm2 hm2
    have hm6 : gf10MulBits (gf10MulBits m m) (gf10MulBits (gf10MulBits m m) (gf10MulBits m m)) < 1024 :=
      gf10MulBits_lt _ _ hm2 hm4
    have h7 : (evalBits10 (AdjoinRoot.root f10Poly) m) ^ 7 =
        evalBits10 (AdjoinRoot.root f10Poly)
          (gf10MulBits m (gf10MulBits (gf10MulBits m m) (gf10MulBits (gf10MulBits m m) (gf10MulBits m m)))) := by
      rw [evalBits10_mul _ _ hm hm6, evalBits10_mul _ _ hm2 hm4, evalBits10_mul _ _ hm2 hm2,
        evalBits10_mul _ _ hm hm]
      ring
    rw [← map_pow, h7, Algebra.trace_eq_of_algEquiv f1024ModelEquiv, trace_evalBits10]
  have hfrom_subset : ∀ T : Finset (Fin 10),
      explicitSelfDualBasis10.fromBits (subsetBits T) =
        ∑ i ∈ T, explicitSelfDualBasis10.vec i := by
    intro T
    simp only [SelfDualBasis.fromBits, LinearMap.coe_mk, AddHom.coe_mk, subsetBits]
    have hfilt : Finset.univ.filter (fun i : Fin 10 => i ∈ T) = T := by ext i; simp
    have h1 : ∑ i : Fin 10, (if i ∈ T then (1 : ZMod 2) else 0) • explicitSelfDualBasis10.vec i =
        ∑ i : Fin 10, if i ∈ T then explicitSelfDualBasis10.vec i else 0 :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h1, ← Finset.sum_filter, hfilt]
  have hsum_sub : ∀ T : Finset (Fin 10),
      gf2Trace 10 ((∑ i ∈ T, explicitSelfDualBasis10.vec i) ^ 7) =
        ∑ S ∈ ℱ, if S ⊆ T then (1 : ZMod 2) else 0 := by
    intro T
    rw [← hfrom_subset T, hpt (subsetBits T)]
    exact Finset.sum_congr rfl fun S _ => prod_subsetBits S T
  have hmem_empty : (∅ : Finset (Fin 10)) ∉ ℱ := fun h0 => by
    have := (hdeg ∅ h0).1; simp at this
  have hZ_iff : ∀ i : Fin 10, ({i} : Finset (Fin 10)) ∈ ℱ ↔ explicitZCoeff i = 1 := by
    intro i
    have h := hsum_sub {i}
    rw [Finset.sum_singleton] at h
    have hL : gf2Trace 10 (explicitSelfDualBasis10.vec i ^ 7) = explicitZCoeff i :=
      hpow7_bits (explicitBasisBits i) (explicitBasisBits_lt i)
    rw [hL] at h
    have hR : (∑ S ∈ ℱ, if S ⊆ ({i} : Finset (Fin 10)) then (1 : ZMod 2) else 0) =
        if ({i} : Finset (Fin 10)) ∈ ℱ then 1 else 0 := by
      have hiff : ∀ S ∈ ℱ, (S ⊆ ({i} : Finset (Fin 10))) ↔ S = {i} := by
        intro S hS
        rw [Finset.subset_singleton_iff]
        exact ⟨fun h' => h'.resolve_left (fun he => hmem_empty (he ▸ hS)), fun h' => Or.inr h'⟩
      rw [Finset.sum_congr rfl fun S hS => by rw [if_congr (hiff S hS) rfl rfl]]
      by_cases hi : ({i} : Finset (Fin 10)) ∈ ℱ <;> simp [hi]
    rw [hR] at h
    by_cases hi : ({i} : Finset (Fin 10)) ∈ ℱ <;> simp [hi] at h ⊢
    · exact h
    · rw [h]; decide
  have hCZ_iff : ∀ i j : Fin 10, i < j →
      (({i, j} : Finset (Fin 10)) ∈ ℱ ↔ explicitCZCoeff i j = 1) := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have h := hsum_sub {i, j}
    rw [Finset.sum_pair hne] at h
    have hxor_lt : explicitBasisBits i ^^^ explicitBasisBits j < 1024 :=
      Nat.xor_lt_two_pow (n := 10) (explicitBasisBits_lt i) (explicitBasisBits_lt j)
    have hL : gf2Trace 10 ((explicitSelfDualBasis10.vec i + explicitSelfDualBasis10.vec j) ^ 7) =
        gf10TraceBit (gf10Pow7Bits (explicitBasisBits i ^^^ explicitBasisBits j)) := by
      change gf2Trace 10 ((f1024ModelEquiv (evalBits10 (AdjoinRoot.root f10Poly) (explicitBasisBits i)) +
        f1024ModelEquiv (evalBits10 (AdjoinRoot.root f10Poly) (explicitBasisBits j))) ^ 7) = _
      rw [← map_add, ← heval_xor]
      exact hpow7_bits _ hxor_lt
    rw [hL] at h
    have hR : (∑ S ∈ ℱ, if S ⊆ ({i, j} : Finset (Fin 10)) then (1 : ZMod 2) else 0) =
        (if ({i, j} : Finset (Fin 10)) ∈ ℱ then (1 : ZMod 2) else 0) +
        (if ({i} : Finset (Fin 10)) ∈ ℱ then 1 else 0) +
        (if ({j} : Finset (Fin 10)) ∈ ℱ then 1 else 0) := by
      have hsub : ∀ S ∈ ℱ, S ⊆ ({i, j} : Finset (Fin 10)) ↔ S = {i, j} ∨ S = {i} ∨ S = {j} := by
        intro S hS
        constructor
        · intro hsub
          have h1 := (hdeg S hS).1
          by_cases hi : i ∈ S
          · by_cases hj : j ∈ S
            · left; apply Finset.Subset.antisymm hsub
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · right; left; apply Finset.Subset.antisymm
              · intro x hx
                have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl
                · rfl
                · exact absurd hx hj
              · exact Finset.singleton_subset_iff.mpr hi
          · by_cases hj : j ∈ S
            · right; right; apply Finset.Subset.antisymm
              · intro x hx
                have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl
                · exact absurd hx hi
                · rfl
              · exact Finset.singleton_subset_iff.mpr hj
            · exfalso
              obtain ⟨x, hx⟩ := Finset.card_pos.mp h1
              have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl
              · exact hi hx
              · exact hj hx
        · rintro (rfl | rfl | rfl) <;> intro x hx <;> simp_all
      have hne1 : ({i, j} : Finset (Fin 10)) ≠ {i} := fun hc => hne.symm (by
        have : j ∈ ({i} : Finset (Fin 10)) := hc ▸ by simp
        exact Finset.mem_singleton.mp this)
      have hne2 : ({i, j} : Finset (Fin 10)) ≠ {j} := fun hc => hne (by
        have : i ∈ ({j} : Finset (Fin 10)) := hc ▸ by simp
        exact Finset.mem_singleton.mp this)
      have hne3 : ({i} : Finset (Fin 10)) ≠ {j} := fun hc => hne (Finset.singleton_injective hc)
      have hterm : ∀ S ∈ ℱ, (if S ⊆ ({i, j} : Finset (Fin 10)) then (1 : ZMod 2) else 0) =
          (if S = {i, j} then 1 else 0) + (if S = {i} then 1 else 0) + (if S = {j} then 1 else 0) := by
        intro S hS
        rw [if_congr (hsub S hS) rfl rfl]
        by_cases h1 : S = {i, j}
        · subst h1; simp [hne1, hne2]
        · by_cases h2 : S = {i}
          · subst h2; simp [hne1.symm, hne3]
          · by_cases h3 : S = {j}
            · subst h3; simp [hne2.symm, hne3.symm]
            · simp [h1, h2, h3]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq']
    rw [hR] at h
    have hi_val : (if ({i} : Finset (Fin 10)) ∈ ℱ then (1 : ZMod 2) else 0) = explicitZCoeff i := by
      rcases zmod2_eq_zero_or_one (explicitZCoeff i) with h0 | h1
      · have hnot : ({i} : Finset (Fin 10)) ∉ ℱ := by rw [hZ_iff, h0]; exact zero_ne_one
        simp only [hnot, ↓reduceIte, h0]
      · have hmem : ({i} : Finset (Fin 10)) ∈ ℱ := (hZ_iff i).mpr h1
        simp only [hmem, ↓reduceIte, h1]
    have hj_val : (if ({j} : Finset (Fin 10)) ∈ ℱ then (1 : ZMod 2) else 0) = explicitZCoeff j := by
      rcases zmod2_eq_zero_or_one (explicitZCoeff j) with h0 | h1
      · have hnot : ({j} : Finset (Fin 10)) ∉ ℱ := by rw [hZ_iff, h0]; exact zero_ne_one
        simp only [hnot, ↓reduceIte, h0]
      · have hmem : ({j} : Finset (Fin 10)) ∈ ℱ := (hZ_iff j).mpr h1
        simp only [hmem, ↓reduceIte, h1]
    rw [hi_val, hj_val] at h
    have hcz : explicitCZCoeff i j = if ({i, j} : Finset (Fin 10)) ∈ ℱ then 1 else 0 := by
      unfold explicitCZCoeff
      rw [h]
      have h2 : (2 : ZMod 2) = 0 := by decide
      linear_combination h2 * (explicitZCoeff i + explicitZCoeff j)
    rw [hcz]
    by_cases hmem : ({i, j} : Finset (Fin 10)) ∈ ℱ <;> simp [hmem]
  have hCCZ_iff : ∀ i j k : Fin 10, i < j → j < k →
      (({i, j, k} : Finset (Fin 10)) ∈ ℱ ↔ explicitCCZCoeff i j k = 1) := by
    intro i j k hij hjk
    have hik : i < k := lt_trans hij hjk
    have hne_ij : i ≠ j := ne_of_lt hij
    have hne_ik : i ≠ k := ne_of_lt hik
    have hne_jk : j ≠ k := ne_of_lt hjk
    have h := hsum_sub {i, j, k}
    rw [Finset.sum_insert (by simp [hne_ij, hne_ik]), Finset.sum_pair hne_jk] at h
    have hxor_lt : explicitBasisBits i ^^^ explicitBasisBits j ^^^ explicitBasisBits k < 1024 :=
      Nat.xor_lt_two_pow (n := 10)
        (Nat.xor_lt_two_pow (n := 10) (explicitBasisBits_lt i) (explicitBasisBits_lt j))
        (explicitBasisBits_lt k)
    have hL : gf2Trace 10 ((explicitSelfDualBasis10.vec i + (explicitSelfDualBasis10.vec j +
        explicitSelfDualBasis10.vec k)) ^ 7) =
        gf10TraceBit (gf10Pow7Bits (explicitBasisBits i ^^^ explicitBasisBits j ^^^ explicitBasisBits k)) := by
      change gf2Trace 10 ((f1024ModelEquiv (evalBits10 (AdjoinRoot.root f10Poly) (explicitBasisBits i)) +
        (f1024ModelEquiv (evalBits10 (AdjoinRoot.root f10Poly) (explicitBasisBits j)) +
         f1024ModelEquiv (evalBits10 (AdjoinRoot.root f10Poly) (explicitBasisBits k)))) ^ 7) = _
      rw [← add_assoc, ← map_add, ← map_add, ← heval_xor, ← heval_xor]
      exact hpow7_bits _ hxor_lt
    rw [hL] at h
    -- Also evaluate `hsum_sub` on `{i, j}`, `{i, k}`, `{j, k}`, `{i}`, `{j}`, `{k}` and XOR all 7 equations!
    -- Wait: by inclusion-exclusion in `ZMod 2`:
    -- `∑_{∅ ≠ U ⊆ {i,j,k}} f(1_U) = ∑_{S ∈ ℱ, S ⊆ {i,j,k}} (# nonempty U with S ⊆ U ⊆ {i,j,k})`.
    -- For `S = {i,j,k}`: count is `1` (odd). For `|S| = 2`: count is `2` (even = 0). For `|S| = 1`: count is `4` (even = 0)!
    have hij_eq := hsum_sub {i, j}
    have hik_eq := hsum_sub {i, k}
    have hjk_eq := hsum_sub {j, k}
    have hi_eq := hsum_sub {i}
    have hj_eq := hsum_sub {j}
    have hk_eq := hsum_sub {k}
    have hL_ij : gf2Trace 10 ((∑ x ∈ ({i, j} : Finset (Fin 10)), explicitSelfDualBasis10.vec x) ^ 7) =
        gf10TraceBit (gf10Pow7Bits (explicitBasisBits i ^^^ explicitBasisBits j)) := by
      rw [Finset.sum_pair hne_ij]
      change gf2Trace 10 ((f1024ModelEquiv (evalBits10 (AdjoinRoot.root f10Poly) (explicitBasisBits i)) +
        f1024ModelEquiv (evalBits10 (AdjoinRoot.root f10Poly) (explicitBasisBits j))) ^ 7) = _
      rw [← map_add, ← heval_xor]
      exact hpow7_bits _ (Nat.xor_lt_two_pow (n := 10) (explicitBasisBits_lt i) (explicitBasisBits_lt j))
    have hL_ik : gf2Trace 10 ((∑ x ∈ ({i, k} : Finset (Fin 10)), explicitSelfDualBasis10.vec x) ^ 7) =
        gf10TraceBit (gf10Pow7Bits (explicitBasisBits i ^^^ explicitBasisBits k)) := by
      rw [Finset.sum_pair hne_ik]
      change gf2Trace 10 ((f1024ModelEquiv (evalBits10 (AdjoinRoot.root f10Poly) (explicitBasisBits i)) +
        f1024ModelEquiv (evalBits10 (AdjoinRoot.root f10Poly) (explicitBasisBits k))) ^ 7) = _
      rw [← map_add, ← heval_xor]
      exact hpow7_bits _ (Nat.xor_lt_two_pow (n := 10) (explicitBasisBits_lt i) (explicitBasisBits_lt k))
    have hL_jk : gf2Trace 10 ((∑ x ∈ ({j, k} : Finset (Fin 10)), explicitSelfDualBasis10.vec x) ^ 7) =
        gf10TraceBit (gf10Pow7Bits (explicitBasisBits j ^^^ explicitBasisBits k)) := by
      rw [Finset.sum_pair hne_jk]
      change gf2Trace 10 ((f1024ModelEquiv (evalBits10 (AdjoinRoot.root f10Poly) (explicitBasisBits j)) +
        f1024ModelEquiv (evalBits10 (AdjoinRoot.root f10Poly) (explicitBasisBits k))) ^ 7) = _
      rw [← map_add, ← heval_xor]
      exact hpow7_bits _ (Nat.xor_lt_two_pow (n := 10) (explicitBasisBits_lt j) (explicitBasisBits_lt k))
    have hL_i : gf2Trace 10 ((∑ x ∈ ({i} : Finset (Fin 10)), explicitSelfDualBasis10.vec x) ^ 7) = explicitZCoeff i := by
      rw [Finset.sum_singleton]; exact hpow7_bits _ (explicitBasisBits_lt i)
    have hL_j : gf2Trace 10 ((∑ x ∈ ({j} : Finset (Fin 10)), explicitSelfDualBasis10.vec x) ^ 7) = explicitZCoeff j := by
      rw [Finset.sum_singleton]; exact hpow7_bits _ (explicitBasisBits_lt j)
    have hL_k : gf2Trace 10 ((∑ x ∈ ({k} : Finset (Fin 10)), explicitSelfDualBasis10.vec x) ^ 7) = explicitZCoeff k := by
      rw [Finset.sum_singleton]; exact hpow7_bits _ (explicitBasisBits_lt k)
    rw [hL_ij] at hij_eq; rw [hL_ik] at hik_eq; rw [hL_jk] at hjk_eq
    rw [hL_i] at hi_eq; rw [hL_j] at hj_eq; rw [hL_k] at hk_eq
    have hccz : explicitCCZCoeff i j k = if ({i, j, k} : Finset (Fin 10)) ∈ ℱ then 1 else 0 := by
      unfold explicitCCZCoeff
      rw [h, hij_eq, hik_eq, hjk_eq, hi_eq, hj_eq, hk_eq]
      simp only [← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun S hS =>
        incl_excl_triple S (Finset.card_pos.mp (hdeg S hS).1) hne_ij hne_ik hne_jk,
        Finset.sum_ite_eq']
    rw [hccz]
    by_cases hmem : ({i, j, k} : Finset (Fin 10)) ∈ ℱ <;> simp [hmem]
  -- Match the three filtered sets with the three `decide`-verified sets in `appendixB_counts_decide`!
  refine ⟨ℱ, hprod, hdeg, ?_, ?_, ?_⟩
  · have hbij : (ℱ.filter fun S => S.card = 1).card =
        (Finset.univ.filter fun i : Fin 10 => explicitZCoeff i = 1).card := by
      symm
      refine Finset.card_bij (fun i _ => ({i} : Finset (Fin 10))) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨(hZ_iff i).mpr hi, Finset.card_singleton i⟩
      · intro i₁ _ i₂ _ h; exact Finset.singleton_injective h
      · intro S hS
        obtain ⟨hSℱ, hSc⟩ := Finset.mem_filter.mp hS
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hSc
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hZ_iff i).mp hSℱ⟩, rfl⟩
    rw [hbij, Finset.card_filter, appendixB_counts_decide.1]
  · have hbij : (ℱ.filter fun S => S.card = 2).card =
        (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          p.1 < p.2 ∧ explicitCZCoeff p.1 p.2 = 1).card := by
      symm
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin 10))) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨(hCZ_iff p.1 p.2 hp.1).mpr hp.2, Finset.card_pair (ne_of_lt hp.1)⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin 10)) := heq ▸ by simp
        have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin 10)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · exact absurd (h1a.trans h2a.symm) (ne_of_lt hp₁.1)
        · exact Prod.ext h1a h2b
        · exact absurd (lt_trans hp₁.1 (h2a ▸ h1b ▸ hp₂.1)) (lt_irrefl _)
        · exact absurd (h1b.trans h2b.symm) (ne_of_lt hp₁.1)
      · intro S hS
        obtain ⟨hSℱ, hSc⟩ := Finset.mem_filter.mp hS
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hSc
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (hCZ_iff a b hlt).mp hSℱ⟩, rfl⟩
        · have hcomm : ({b, a} : Finset (Fin 10)) = {a, b} := Finset.pair_comm b a
          exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, (hCZ_iff b a hgt).mp (hcomm.symm ▸ hSℱ)⟩, hcomm⟩
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type, appendixB_counts_decide.2.1]
  · have hbij : (ℱ.filter fun S => S.card = 3).card =
        (Finset.univ.filter fun t : Fin 10 × Fin 10 × Fin 10 =>
          t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ explicitCCZCoeff t.1 t.2.1 t.2.2 = 1).card := by
      symm
      refine Finset.card_bij (fun t _ => ({t.1, t.2.1, t.2.2} : Finset (Fin 10))) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have hne12 : t.1 ≠ t.2.1 := ne_of_lt ht.1
        have hne13 : t.1 ≠ t.2.2 := ne_of_lt (lt_trans ht.1 ht.2.1)
        have hne23 : t.2.1 ≠ t.2.2 := ne_of_lt ht.2.1
        exact ⟨(hCCZ_iff t.1 t.2.1 t.2.2 ht.1 ht.2.1).mpr ht.2.2, by
          rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        -- Two sorted triples with the same 3-element set must be equal (compare min, max, middle)!
        have hmem1 : ∀ x, x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin 10)) ↔
            x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin 10)) := fun x => by rw [heq]
        have h1a := (hmem1 t₁.1).mp (by simp)
        have h1b := (hmem1 t₁.2.1).mp (by simp)
        have h1c := (hmem1 t₁.2.2).mp (by simp)
        have h2a := (hmem1 t₂.1).mpr (by simp)
        have h2b := (hmem1 t₂.2.1).mpr (by simp)
        have h2c := (hmem1 t₂.2.2).mpr (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1a h1b h1c h2a h2b h2c
        have h11 : t₁.1 = t₂.1 := by
          apply le_antisymm
          · rcases h2a with h | h | h
            · exact le_of_eq h.symm
            · exact le_of_lt (h ▸ ht₁.1)
            · exact le_of_lt (h ▸ lt_trans ht₁.1 ht₁.2.1)
          · rcases h1a with h | h | h
            · exact le_of_eq h.symm
            · exact le_of_lt (h ▸ ht₂.1)
            · exact le_of_lt (h ▸ lt_trans ht₂.1 ht₂.2.1)
        have h33 : t₁.2.2 = t₂.2.2 := by
          apply le_antisymm
          · rcases h1c with h | h | h
            · exact le_of_lt (h ▸ lt_trans ht₂.1 ht₂.2.1)
            · exact le_of_lt (h ▸ ht₂.2.1)
            · exact le_of_eq h
          · rcases h2c with h | h | h
            · exact le_of_lt (h ▸ lt_trans ht₁.1 ht₁.2.1)
            · exact le_of_lt (h ▸ ht₁.2.1)
            · exact le_of_eq h
        have h22 : t₁.2.1 = t₂.2.1 := by
          rcases h1b with h | h | h
          · exact absurd (h.trans h11.symm) (ne_of_gt ht₁.1)
          · exact h
          · exact absurd (h.trans h33.symm) (ne_of_lt ht₁.2.1)
        exact Prod.ext h11 (Prod.ext h22 h33)
      · intro S hS
        obtain ⟨hSℱ, hSc⟩ := Finset.mem_filter.mp hS
        obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hSc
        -- Sort `{x, y, z}` into `a < b < c`:
        have hsort : ∃ a b c : Fin 10, a < b ∧ b < c ∧
            ({a, b, c} : Finset (Fin 10)) = {x, y, z} := by
          rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
          rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
          rcases lt_or_gt_of_ne hyz with h3 | h3
          · exact ⟨x, y, z, h1, h3, rfl⟩
          · exact ⟨x, z, y, h2, h3, by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩⟩
          · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
          · exact ⟨z, x, y, h2, h1, by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩⟩
          · exact ⟨y, x, z, h1, h2, by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩⟩
          · exact absurd (lt_trans h3 h1) (not_lt_of_gt h2)
          · exact ⟨y, z, x, h3, h2, by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩⟩
          · exact ⟨z, y, x, h3, h1, by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩⟩
        obtain ⟨a, b, c, hab, hbc, hSeq⟩ := hsort
        exact ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hbc,
          (hCCZ_iff a b c hab hbc).mp (hSeq.symm ▸ hSℱ)⟩, hSeq⟩
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    exact appendixB_counts_decide.2.2

end Qatlib.Papers.MagicDistill24.Complete

