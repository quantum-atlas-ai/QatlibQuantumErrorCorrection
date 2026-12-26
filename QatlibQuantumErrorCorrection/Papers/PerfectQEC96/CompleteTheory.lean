/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumErrorCorrection.Papers.PerfectQEC96.Construction.SourceSyndromes
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete theory of the Laflamme-Miquel-Paz-Zurek five-qubit perfect code

Formalization of all claims (`c001`–`c011`) and the confirmed p. 4 printed typo (`e002`)
of Raymond Laflamme, Cesar Miquel, Juan Pablo Paz, and Wojciech Hubert Zurek,
*Perfect Quantum Error Correction Code*, `arXiv:quant-ph/9602019v1`
(Phys. Rev. Lett. 77, 198 (1996)):

1. **Eqs. (2)–(3) (`c003`)**: Arbitrary single-qubit interaction with an arbitrary complex
   environment space `E` decomposes into `{I, σ_z^k, σ_x^k, -iσ_y^k}` coupled to the exact
   four environment states `|e_±⟩, |e_±^B⟩`, identically across logical superpositions.
2. **Eq. (4) (`c004`)**: Pairwise orthogonality of the `2(3n + 1)` single-qubit error states
   implies `2(3n + 1) ≤ 2^n`; `n = 5` is the unique minimum saturating the bound, while
   Shor (`n = 9`) and Steane (`n = 7`) satisfy it strictly.
3. **Eq. (5) (`c002`)**: Z-error orthogonality implies four-way equality of the `(k, l)`
   quadrant squared-modulus sums for arbitrary `n`, and holds on both Eq. (6) codewords.
4. **Support minimality, positivity impossibility, support & sign uniqueness
   (`c005`, `c006`, `c008`, `c009`)**:
   - Every nonempty 5-qubit support satisfying Eq. (5) has at least 8 states.
   - `A(5, 3) = 4`, so no nonzero nonnegative real encoding exists (minus signs/phases
     are strictly necessary).
   - Gram-matrix idempotence gives `∑_{y ≠ x} (3 - d(x, y))² = 3`, proving that every
     8-state Eq. (5) support is unique up to bit flips and wire permutations.
   - Exhaustive classification of all `2⁸ × 2⁸` sign assignments on `(S₀, S₁)` proves that
     every valid orthogonal code has `(2, 4)` minus signs up to overall logical signs and
     lies in the exact gauge orbit of Eq. (6).
5. **Eq. (6), Figs. 1a–1b, Table 1, and CPTP physical channel recovery (`c001`, `c007`, `c010`)**:
   - Exact normalized `32 × 32` unitary gate circuit `encoderUnitary` (Fig. 1a) whose exact
     reverse circuit `decoderUnitary` equals `encoderUnitaryᴴ` (Fig. 1b).
   - Exact Bell-state presentation of Eq. (6) and arbitrary complex superposition encoding
     `α|0⟩ + β|1⟩ ↦ α|0_L⟩ + β|1_L⟩`.
   - Exact 16-outcome syndrome-measurement + Table 1 conditional unitary CPTP recovery
     channel restoring ANY 1-qubit density matrix `ρ` under ANY single-qubit CPTP noise
     channel on any wire (and preserving `ρ` up to norm² under any coherent weight-≤1 error).
6. **Independent error fidelity and confirmed typo `e002` (`c011`)**:
   - Exact expansion `(1 - p)^5 + 5p(1 - p)^4 = 1 - 10p² + 20p³ - 15p⁴ + 4p⁵ > 1 - p`
     for `0 < p ≤ 1/8`.
   - Quadratic comparison `1 - c p² > 1 - p ↔ p < 1/c` and formal refutation of the printed
     p. 4 inequality `c < p` (which is reversed and impossible for `c = 10` and `p ∈ (0, 1)`).
-/

@[expose] public section

namespace QatlibQuantumErrorCorrection.Papers.PerfectQEC96

open Matrix
open scoped Matrix
open Qatlib.Papers.PerfectQEC96.Construction

set_option autoImplicit false

/-! ## Section 1: General `n`-qubit Pauli errors and environment interaction (Eqs. (2)–(3), `c003`) -/

/-- Flip the `k`-th bit (0-indexed from LSB) of an `n`-qubit basis index `x : Fin (2 ^ n)`. -/
def flipBit {n : ℕ} (k : Fin n) (x : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨x.val ^^^ (2 ^ k.val), by
    have hk : 2 ^ k.val < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) k.isLt
    exact Nat.xor_lt_two_pow x.isLt hk⟩

/-- `flipBit k` is an involution. -/
theorem flipBit_involutive {n : ℕ} (k : Fin n) (x : Fin (2 ^ n)) :
    flipBit k (flipBit k x) = x := by
  ext
  simp [flipBit, Nat.xor_assoc]

/-- Testing bit `k` after `flipBit k` negates the bit. -/
theorem testBit_flipBit_self {n : ℕ} (k : Fin n) (x : Fin (2 ^ n)) :
    (flipBit k x).val.testBit k.val = !(x.val.testBit k.val) := by
  simp [flipBit, Nat.testBit_xor, Nat.testBit_two_pow_self]

/-- Identity error operator `I` on `n`-qubit states. -/
def pauliI {n : ℕ} (ψ : Fin (2 ^ n) → ℂ) : Fin (2 ^ n) → ℂ := ψ

/-- Sign-flip error `S_k = σ_z^k` on qubit `k`. -/
def pauliZ {n : ℕ} (k : Fin n) (ψ : Fin (2 ^ n) → ℂ) : Fin (2 ^ n) → ℂ :=
  fun x => if x.val.testBit k.val then -ψ x else ψ x

/-- Bit-flip error `B_k = σ_x^k` on qubit `k`. -/
def pauliX {n : ℕ} (k : Fin n) (ψ : Fin (2 ^ n) → ℂ) : Fin (2 ^ n) → ℂ :=
  fun x => ψ (flipBit k x)

/-- Combined bit-and-sign-flip error `BS_k = σ_x^k σ_z^k = -i σ_y^k` on qubit `k`. -/
def pauliNegIY {n : ℕ} (k : Fin n) (ψ : Fin (2 ^ n) → ℂ) : Fin (2 ^ n) → ℂ :=
  fun x => if x.val.testBit k.val then ψ (flipBit k x) else -ψ (flipBit k x)

/-- `BS_k = -i σ_y^k` equals `σ_x^k ∘ σ_z^k`. -/
theorem pauliNegIY_eq_pauliX_comp_pauliZ {n : ℕ} (k : Fin n) (ψ : Fin (2 ^ n) → ℂ) :
    pauliNegIY k ψ = pauliX k (pauliZ k ψ) := by
  funext x
  simp only [pauliNegIY, pauliX, pauliZ, testBit_flipBit_self]
  cases h : x.val.testBit k.val <;> simp

/-- General unitary/linear interaction of qubit `k` with an arbitrary complex environment `E`
(Eq. (2)): `|e⟩|0_k⟩ ↦ |e₀⟩|0_k⟩ + |e₀^B⟩|1_k⟩`, `|e⟩|1_k⟩ ↦ |e₁⟩|1_k⟩ + |e₁^B⟩|0_k⟩`.
A joint system-environment state `∑_x |x⟩ ⊗ |e_x⟩` is represented as `Fin (2 ^ n) → E`. -/
def envInteract {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (k : Fin n) (e₀ e₁ e₀B e₁B : E) (ψ : Fin (2 ^ n) → ℂ) : Fin (2 ^ n) → E :=
  fun x =>
    if x.val.testBit k.val then
      ψ x • e₁ + ψ (flipBit k x) • e₀B
    else
      ψ x • e₀ + ψ (flipBit k x) • e₁B

/-- **Eqs. (2)–(3) (`c003`)**: Any general interaction of qubit `k` with an arbitrary complex
environment `E` decomposes identically into the four Pauli actions `{I, σ_z^k, σ_x^k, -iσ_y^k}`
correlated with `|e_±⟩ = (|e₀⟩ ± |e₁⟩)/2` and `|e_±^B⟩ = (|e₀^B⟩ ± |e₁^B⟩)/2`. -/
theorem envInteract_pauli_decomp {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (k : Fin n) (e₀ e₁ e₀B e₁B : E) (ψ : Fin (2 ^ n) → ℂ) :
    let ePlus : E := (1 / 2 : ℂ) • (e₀ + e₁)
    let eMinus : E := (1 / 2 : ℂ) • (e₀ - e₁)
    let eBPlus : E := (1 / 2 : ℂ) • (e₀B + e₁B)
    let eBMinus : E := (1 / 2 : ℂ) • (e₀B - e₁B)
    envInteract k e₀ e₁ e₀B e₁B ψ =
      fun x =>
        pauliI ψ x • ePlus + pauliZ k ψ x • eMinus +
          pauliX k ψ x • eBPlus + pauliNegIY k ψ x • eBMinus := by
  intro ePlus eMinus eBPlus eBMinus
  funext x
  have h1 : ∀ (c : ℂ) (u v : E),
      c • ((1 / 2 : ℂ) • (u + v)) + c • ((1 / 2 : ℂ) • (u - v)) = c • u := by
    intro c u v
    rw [← smul_add, ← smul_add]
    have huv : (u + v) + (u - v) = (2 : ℂ) • u := by
      rw [two_smul]; abel
    rw [huv, smul_smul, smul_smul, show c * (1 / 2 : ℂ) * 2 = c by ring]
  have h2 : ∀ (c : ℂ) (u v : E),
      c • ((1 / 2 : ℂ) • (u + v)) + (-c) • ((1 / 2 : ℂ) • (u - v)) = c • v := by
    intro c u v
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, ← smul_sub]
    have huv : (u + v) - (u - v) = (2 : ℂ) • v := by
      rw [two_smul]; abel
    rw [huv, smul_smul, smul_smul, show c * (1 / 2 : ℂ) * 2 = c by ring]
  simp only [envInteract, pauliI, pauliZ, pauliX, pauliNegIY, ePlus, eMinus, eBPlus, eBMinus]
  cases h : x.val.testBit k.val
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [add_assoc (ψ x • _ + _), h2 (ψ (flipBit k x)) e₀B e₁B, h1 (ψ x) e₀ e₁]
  · simp only [↓reduceIte]
    rw [add_assoc (ψ x • _ + _), h1 (ψ (flipBit k x)) e₀B e₁B, h2 (ψ x) e₀ e₁]

/-- **Eq. (3) logical superposition invariance (`c003`)**: On any logical superposition
`α|0_L⟩ + β|1_L⟩`, the exact same four environment states `|e_±⟩, |e_±^B⟩` couple identically
to `|0_L⟩` and `|1_L⟩`. -/
theorem envInteract_superposition {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (k : Fin n) (e₀ e₁ e₀B e₁B : E) (α β : ℂ) (ψ₀ ψ₁ : Fin (2 ^ n) → ℂ) :
    let ePlus : E := (1 / 2 : ℂ) • (e₀ + e₁)
    let eMinus : E := (1 / 2 : ℂ) • (e₀ - e₁)
    let eBPlus : E := (1 / 2 : ℂ) • (e₀B + e₁B)
    let eBMinus : E := (1 / 2 : ℂ) • (e₀B - e₁B)
    envInteract k e₀ e₁ e₀B e₁B (α • ψ₀ + β • ψ₁) =
      fun x =>
        (α * pauliI ψ₀ x + β * pauliI ψ₁ x) • ePlus +
        (α * pauliZ k ψ₀ x + β * pauliZ k ψ₁ x) • eMinus +
        (α * pauliX k ψ₀ x + β * pauliX k ψ₁ x) • eBPlus +
        (α * pauliNegIY k ψ₀ x + β * pauliNegIY k ψ₁ x) • eBMinus := by
  intro ePlus eMinus eBPlus eBMinus
  rw [envInteract_pauli_decomp]
  funext x
  simp only [pauliI, pauliZ, pauliX, pauliNegIY, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases x.val.testBit k.val <;>
    simp only [Bool.false_eq_true, ↓reduceIte,
      show -(α * ψ₀ x + β * ψ₁ x) = α * -ψ₀ x + β * -ψ₁ x by ring,
      show -(α * ψ₀ (flipBit k x) + β * ψ₁ (flipBit k x)) =
        α * -ψ₀ (flipBit k x) + β * -ψ₁ (flipBit k x) by ring] <;>
    rfl

/-! ## Section 2: Quantum Hamming / Subspace-Counting Bound (Eq. (4), `c004`) -/

/-- Standard complex inner product `⟨u | v⟩ = ∑_x conj(u x) * v x` on `ℂ^{2^n}`. -/
def innerC {n : ℕ} (u v : Fin (2 ^ n) → ℂ) : ℂ :=
  ∑ x : Fin (2 ^ n), star (u x) * v x

/-- `⟨v | v⟩ = 0 ↔ v = 0`. -/
theorem innerC_self_eq_zero_iff {n : ℕ} (v : Fin (2 ^ n) → ℂ) :
    innerC v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hre : (innerC v v).re = 0 := by rw [h]; simp
    have hsum : ∑ x : Fin (2 ^ n), Complex.normSq (v x) = 0 := by
      have hmap : (innerC v v).re = ∑ x : Fin (2 ^ n), (star (v x) * v x).re :=
        map_sum Complex.reAddGroupHom (fun x => star (v x) * v x) Finset.univ
      rw [hmap] at hre
      have heq : (∑ x : Fin (2 ^ n), (star (v x) * v x).re) =
          ∑ x : Fin (2 ^ n), Complex.normSq (v x) :=
        Finset.sum_congr rfl fun x _ => by
          simp [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.normSq_apply]
      linarith
    have hall : ∀ x : Fin (2 ^ n), Complex.normSq (v x) = 0 := by
      intro x
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (v y))).mp
        hsum x (Finset.mem_univ x)
    funext x
    exact Complex.normSq_eq_zero.mp (hall x)
  · intro hv
    simp [innerC, hv]

/-- Any family of `m` pairwise orthogonal nonzero vectors in `ℂ^{2^n}` is linearly
independent over `ℂ`, hence `m ≤ 2^n`. -/
theorem orthogonal_nonzero_card_le_dim {n m : ℕ} (v : Fin m → (Fin (2 ^ n) → ℂ))
    (hne : ∀ i, v i ≠ 0) (horth : ∀ i j, i ≠ j → innerC (v i) (v j) = 0) :
    m ≤ 2 ^ n := by
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 : innerC (v j) (∑ i : Fin m, c i • v i) = 0 := by
      rw [hc]
      simp [innerC]
    have hlin : innerC (v j) (∑ i : Fin m, c i • v i) =
        ∑ i : Fin m, c i * innerC (v j) (v i) := by
      simp only [innerC, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hlin] at h0
    have hsingle : ∑ i : Fin m, c i * innerC (v j) (v i) = c j * innerC (v j) (v j) := by
      rw [Finset.sum_eq_single j]
      · intro i _ hij
        rw [horth j i hij.symm, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsingle] at h0
    have hself : innerC (v j) (v j) ≠ 0 := by
      intro hz
      exact hne j ((innerC_self_eq_zero_iff (v j)).mp hz)
    exact (mul_eq_zero.mp h0).resolve_right hself
  have hcard := finrank_span_eq_card hli
  have hle := Submodule.finrank_le (Submodule.span ℂ (Set.range v))
  rw [hcard, Fintype.card_fin, Module.finrank_pi] at hle
  simpa using hle

/-- Index type for the `3n + 1` single-qubit error actions: identity plus `(S_k, B_k, BS_k)`
on each qubit `k : Fin n`. -/
inductive SingleQubitError (n : ℕ) where
  | id : SingleQubitError n
  | signFlip (k : Fin n) : SingleQubitError n
  | bitFlip (k : Fin n) : SingleQubitError n
  | bitSignFlip (k : Fin n) : SingleQubitError n
  deriving DecidableEq

/-- Action of a single-qubit error on an `n`-qubit state vector. -/
def applySingleError {n : ℕ} : SingleQubitError n → (Fin (2 ^ n) → ℂ) → (Fin (2 ^ n) → ℂ)
  | .id => pauliI
  | .signFlip k => pauliZ k
  | .bitFlip k => pauliX k
  | .bitSignFlip k => pauliNegIY k

/-- Every single-qubit Pauli error preserves `innerC v v` (unitarity). -/
theorem innerC_applySingleError_self {n : ℕ} (e : SingleQubitError n) (ψ : Fin (2 ^ n) → ℂ) :
    innerC (applySingleError e ψ) (applySingleError e ψ) = innerC ψ ψ := by
  cases e with
  | id => rfl
  | signFlip k =>
    simp only [applySingleError, pauliZ, innerC]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases x.val.testBit k.val <;> simp
  | bitFlip k =>
    simp only [applySingleError, pauliX, innerC]
    refine Fintype.sum_equiv (Function.Involutive.toPerm (flipBit k) (flipBit_involutive k))
      _ _ fun x => rfl
  | bitSignFlip k =>
    simp only [applySingleError, pauliNegIY, innerC]
    have hstep : ∀ x : Fin (2 ^ n),
        star (if x.val.testBit k.val then ψ (flipBit k x) else -ψ (flipBit k x)) *
          (if x.val.testBit k.val then ψ (flipBit k x) else -ψ (flipBit k x)) =
        star (ψ (flipBit k x)) * ψ (flipBit k x) := by
      intro x; cases x.val.testBit k.val <;> simp
    simp_rw [hstep]
    exact Fintype.sum_equiv (Function.Involutive.toPerm (flipBit k) (flipBit_involutive k))
      _ _ fun x => rfl

/-- Explicit equivalence `SingleQubitError n ≃ Fin (3 * n + 1)`. -/
def singleQubitErrorEquiv (n : ℕ) : SingleQubitError n ≃ Fin (3 * n + 1) where
  toFun
    | .id => ⟨0, by omega⟩
    | .signFlip k => ⟨1 + k.val, by omega⟩
    | .bitFlip k => ⟨1 + n + k.val, by omega⟩
    | .bitSignFlip k => ⟨1 + 2 * n + k.val, by omega⟩
  invFun i :=
    if h0 : i.val = 0 then .id
    else if h1 : i.val < 1 + n then .signFlip ⟨i.val - 1, by omega⟩
    else if h2 : i.val < 1 + 2 * n then .bitFlip ⟨i.val - (1 + n), by omega⟩
    else .bitSignFlip ⟨i.val - (1 + 2 * n), by omega⟩
  left_inv e := by
    cases e with
    | id => simp
    | signFlip k =>
      have hk := k.isLt
      simp [show 1 + k.val < 1 + n by omega]
    | bitFlip k =>
      have hk := k.isLt
      simp [show ¬ (1 + n + k.val < 1 + n) by omega, show 1 + n + k.val < 1 + 2 * n by omega]
    | bitSignFlip k =>
      have hk := k.isLt
      simp [show ¬ (1 + 2 * n + k.val < 1 + n) by omega,
        show ¬ (1 + 2 * n + k.val < 1 + 2 * n) by omega]
  right_inv i := by
    ext
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val < 1 + n
      · simp [h0, h1]; omega
      · by_cases h2 : i.val < 1 + 2 * n
        · simp [h0, h1, h2]; omega
        · simp [h0, h1, h2]; omega

/-- **Eq. (4) Quantum Hamming / Subspace-Counting Bound (`c004`)**:
If two nonzero logical states `ψ₀, ψ₁ ∈ ℂ^{2^n}` have pairwise orthogonal error descendants
under all `3n + 1` single-qubit errors `{I, S_k, B_k, BS_k}`, then `2(3n + 1) ≤ 2^n`. -/
theorem quantum_hamming_bound {n : ℕ} (ψ₀ ψ₁ : Fin (2 ^ n) → ℂ)
    (h0 : ψ₀ ≠ 0) (h1 : ψ₁ ≠ 0)
    (horth : ∀ (q₁ q₂ : Bool) (e₁ e₂ : SingleQubitError n),
      (q₁, e₁) ≠ (q₂, e₂) →
      innerC (applySingleError e₁ (if q₁ then ψ₁ else ψ₀))
             (applySingleError e₂ (if q₂ then ψ₁ else ψ₀)) = 0) :
    2 * (3 * n + 1) ≤ 2 ^ n := by
  let idxEquiv : Fin (2 * (3 * n + 1)) ≃ Bool × SingleQubitError n :=
    (finProdFinEquiv (m := 2) (n := 3 * n + 1)).symm.trans
      (Equiv.prodCongr (finTwoArrowEquiv Bool |> fun _ =>
        { toFun := fun i => i.val = 1
          invFun := fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun b => by cases b <;> rfl })
        (singleQubitErrorEquiv n).symm)
  let v : Fin (2 * (3 * n + 1)) → (Fin (2 ^ n) → ℂ) := fun i =>
    let p := idxEquiv i
    applySingleError p.2 (if p.1 then ψ₁ else ψ₀)
  refine orthogonal_nonzero_card_le_dim v ?_ ?_
  · intro i hi
    have hzero : innerC (v i) (v i) = 0 := (innerC_self_eq_zero_iff (v i)).mpr hi
    have hpres : innerC (if (idxEquiv i).1 then ψ₁ else ψ₀) (if (idxEquiv i).1 then ψ₁ else ψ₀) = 0 := by
      simpa [v, innerC_applySingleError_self] using hzero
    have hψ := (innerC_self_eq_zero_iff _).mp hpres
    cases hq : (idxEquiv i).1
    · rw [hq] at hψ; exact h0 hψ
    · rw [hq] at hψ; exact h1 hψ
  · intro i j hij
    exact horth _ _ _ _ (fun heq => hij (idxEquiv.injective heq))

/-- **Eq. (4) numerical optimality (`c004`)**: `n = 5` is the unique smallest integer
satisfying `2(3n + 1) ≤ 2^n` and saturates it (`32 = 32`); every `n < 5` fails, every
`n ≥ 6` satisfies it strictly, including Steane (`n = 7`) and Shor (`n = 9`). -/
theorem five_is_least_saturating_hamming :
    2 * (3 * 5 + 1) = 2 ^ 5 ∧
    (∀ n : ℕ, n < 5 → 2 ^ n < 2 * (3 * n + 1)) ∧
    (∀ n : ℕ, 5 ≤ n → 2 * (3 * n + 1) ≤ 2 ^ n) ∧
    (∀ n : ℕ, 6 ≤ n → 2 * (3 * n + 1) < 2 ^ n) ∧
    2 * (3 * 7 + 1) < 2 ^ 7 ∧
    2 * (3 * 9 + 1) < 2 ^ 9 := by
  have hge6 : ∀ n : ℕ, 6 ≤ n → 2 * (3 * n + 1) < 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : 6 ≤ m
      · have ihm := ih hm
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      · have : m = 5 := by omega
        subst this
        norm_num
  refine ⟨by norm_num, ?_, ?_, hge6, by norm_num, by norm_num⟩
  · intro n hn
    interval_cases n <;> norm_num
  · intro n hn
    by_cases h5 : n = 5
    · subst h5; norm_num
    · exact (hge6 n (by omega)).le

/-! ## Section 3: Orthogonality Condition Eq. (5) (`c002`) -/

/-- Squared-modulus sum over the `(bk, bl)` quadrant for bits `(k, l)` of an `n`-qubit state. -/
def quadrantSum {n : ℕ} (ψ : Fin (2 ^ n) → ℂ) (k l : Fin n) (bk bl : Bool) : ℝ :=
  ∑ x : Fin (2 ^ n),
    if x.val.testBit k.val = bk ∧ x.val.testBit l.val = bl then Complex.normSq (ψ x) else 0

/-- **Eq. (5) (`c002`)**: For ANY `n`-qubit state `ψ` and any qubit indices `k, l : Fin n`,
if `ψ` is orthogonal to `S_k ψ`, `S_l ψ`, and `S_k ψ` is orthogonal to `S_l ψ`, then all
four `(k, l)` quadrant squared-modulus sums are equal (each equal to `‖ψ‖² / 4`). -/
theorem eq5_of_z_orthogonality {n : ℕ} (ψ : Fin (2 ^ n) → ℂ) (k l : Fin n)
    (hk : innerC ψ (pauliZ k ψ) = 0)
    (hl : innerC ψ (pauliZ l ψ) = 0)
    (hkl : innerC (pauliZ k ψ) (pauliZ l ψ) = 0) :
    let N : ℝ := ∑ x : Fin (2 ^ n), Complex.normSq (ψ x)
    quadrantSum ψ k l false false = N / 4 ∧
    quadrantSum ψ k l false true = N / 4 ∧
    quadrantSum ψ k l true false = N / 4 ∧
    quadrantSum ψ k l true true = N / 4 := by
  intro N
  let s00 := quadrantSum ψ k l false false
  let s01 := quadrantSum ψ k l false true
  let s10 := quadrantSum ψ k l true false
  let s11 := quadrantSum ψ k l true true
  have htot : s00 + s01 + s10 + s11 = N := by
    simp only [s00, s01, s10, s11, quadrantSum, N, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases x.val.testBit k.val <;> cases x.val.testBit l.val <;> simp
  have hzk : (s00 + s01) - (s10 + s11) = 0 := by
    have hre : (innerC ψ (pauliZ k ψ)).re = 0 := by rw [hk]; simp
    have heq : (innerC ψ (pauliZ k ψ)).re = (s00 + s01) - (s10 + s11) := by
      unfold innerC
      change Complex.reAddGroupHom (∑ x : Fin (2 ^ n), star (ψ x) * pauliZ k ψ x) = _
      rw [map_sum]
      change (∑ x : Fin (2 ^ n), (star (ψ x) * pauliZ k ψ x).re) = _
      simp only [pauliZ, s00, s01, s10, s11, quadrantSum,
        sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases x.val.testBit k.val <;> cases x.val.testBit l.val <;>
        simp [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply]
    linarith
  have hzl : (s00 + s10) - (s01 + s11) = 0 := by
    have hre : (innerC ψ (pauliZ l ψ)).re = 0 := by rw [hl]; simp
    have heq : (innerC ψ (pauliZ l ψ)).re = (s00 + s10) - (s01 + s11) := by
      unfold innerC
      change Complex.reAddGroupHom (∑ x : Fin (2 ^ n), star (ψ x) * pauliZ l ψ x) = _
      rw [map_sum]
      change (∑ x : Fin (2 ^ n), (star (ψ x) * pauliZ l ψ x).re) = _
      simp only [pauliZ, s00, s01, s10, s11, quadrantSum,
        sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases x.val.testBit k.val <;> cases x.val.testBit l.val <;>
        simp [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply]
    linarith
  have hzkl : (s00 + s11) - (s01 + s10) = 0 := by
    have hre : (innerC (pauliZ k ψ) (pauliZ l ψ)).re = 0 := by rw [hkl]; simp
    have heq : (innerC (pauliZ k ψ) (pauliZ l ψ)).re = (s00 + s11) - (s01 + s10) := by
      unfold innerC
      change Complex.reAddGroupHom (∑ x : Fin (2 ^ n), star (pauliZ k ψ x) * pauliZ l ψ x) = _
      rw [map_sum]
      change (∑ x : Fin (2 ^ n), (star (pauliZ k ψ x) * pauliZ l ψ x).re) = _
      simp only [pauliZ, s00, s01, s10, s11, quadrantSum,
        sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases x.val.testBit k.val <;> cases x.val.testBit l.val <;>
        simp [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply]
    linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## Section 4: Support minimality, positivity impossibility, support & sign uniqueness
(`c005`, `c006`, `c008`, `c009`) -/

/-- Bitwise XOR on `Fin 32`. -/
def xor32 (x y : Fin 32) : Fin 32 :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 5) x.isLt y.isLt⟩

theorem xor32_comm (x y : Fin 32) : xor32 x y = xor32 y x := by
  ext; exact Nat.xor_comm x.val y.val

theorem xor32_self (x : Fin 32) : xor32 x x = 0 := by
  ext; exact Nat.xor_self x.val

theorem xor32_involutive (a x : Fin 32) : xor32 a (xor32 a x) = x := by
  ext; simp [xor32, ← Nat.xor_assoc]

theorem wireBit_xor32 (x y : Fin 32) (w : Fin 5) :
    wireBit (xor32 x y) w = (wireBit x w != wireBit y w) := by
  simp [wireBit, xor32, Nat.testBit_xor]

/-- Hamming weight of a 5-bit string `x : Fin 32`. -/
def wt5 (x : Fin 32) : ℕ :=
  (Finset.univ.filter fun w : Fin 5 => wireBit x w).card

/-- Hamming distance between two 5-bit strings `x, y : Fin 32`. -/
def dist5 (x y : Fin 32) : ℕ :=
  wt5 (xor32 x y)

/-- Number of elements of `S ⊆ Fin 32` with `(wireBit x k, wireBit x l) = (bk, bl)`. -/
def quadCard (S : Finset (Fin 32)) (k l : Fin 5) (bk bl : Bool) : ℕ :=
  (S.filter fun x => wireBit x k = bk ∧ wireBit x l = bl).card

/-- Eq. (5) on a support `S ⊆ Fin 32` (the unit-modulus condition `|μ_i| = 1`): for every
distinct pair of wires `k ≠ l`, all four quadrant cardinalities are equal. -/
def SatisfiesEq5Support (S : Finset (Fin 32)) : Prop :=
  ∀ k l : Fin 5, k ≠ l →
    quadCard S k l false false = quadCard S k l false true ∧
    quadCard S k l false true = quadCard S k l true false ∧
    quadCard S k l true false = quadCard S k l true true

/-- Translating a support `S` by bitwise XOR preserves `SatisfiesEq5Support`. -/
theorem satisfiesEq5Support_xor_image {S : Finset (Fin 32)} (hS : SatisfiesEq5Support S)
    (a : Fin 32) :
    SatisfiesEq5Support (S.image (xor32 a)) := by
  have hcard : ∀ (k l : Fin 5) (bk bl : Bool),
      quadCard (S.image (xor32 a)) k l bk bl =
        quadCard S k l (bk != wireBit a k) (bl != wireBit a l) := by
    intro k l bk bl
    unfold quadCard
    rw [Finset.filter_image, Finset.card_image_of_injective _ (fun x y h => by
      have := congrArg (xor32 a) h; simpa [xor32_involutive] using this)]
    congr 1; ext x
    simp only [Finset.mem_filter, wireBit_xor32]
    cases wireBit a k <;> cases wireBit a l <;> cases wireBit x k <;> cases wireBit x l <;>
      cases bk <;> cases bl <;> simp
  intro k l hkl
  have h := hS k l hkl
  rw [hcard, hcard, hcard, hcard]
  cases wireBit a k <;> cases wireBit a l <;> simp_all

private theorem quadCard_sum_eq_card (S : Finset (Fin 32)) (k l : Fin 5) :
    quadCard S k l false false + quadCard S k l false true +
    quadCard S k l true false + quadCard S k l true true = S.card := by
  simp only [quadCard, Finset.card_filter, ← Finset.sum_add_distrib]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases wireBit x k <;> cases wireBit x l <;> simp

/-- Each quadrant cardinality equals `S.card / 4` and `4 ∣ S.card`. -/
theorem quadCard_eq_div_four {S : Finset (Fin 32)} (hS : SatisfiesEq5Support S)
    {k l : Fin 5} (hkl : k ≠ l) (bk bl : Bool) :
    4 * quadCard S k l bk bl = S.card := by
  have htot := quadCard_sum_eq_card S k l
  obtain ⟨h1, h2, h3⟩ := hS k l hkl
  cases bk <;> cases bl <;> omega

/-- Half of `S` has bit `k = true` and half has bit `k = false`. -/
theorem bitCard_eq_half {S : Finset (Fin 32)} (hS : SatisfiesEq5Support S)
    (k : Fin 5) (b : Bool) :
    2 * (S.filter fun x => wireBit x k = b).card = S.card := by
  let l : Fin 5 := if k = 0 then 1 else 0
  have hkl : k ≠ l := by
    fin_cases k <;> simp [l]
  have hsplit : (S.filter fun x => wireBit x k = b).card =
      quadCard S k l b false + quadCard S k l b true := by
    simp only [quadCard, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases wireBit x k <;> cases wireBit x l <;> cases b <;> simp
  have h0 := quadCard_eq_div_four hS hkl b false
  have h1 := quadCard_eq_div_four hS hkl b true
  omega

/-- **Minimum 8 states (`c005`, part 1)**: Any nonempty support `S ⊆ Fin 32` satisfying Eq. (5)
must have at least 8 basis states (`8 ≤ S.card`). -/
theorem eq5_unit_modulus_card_ge_eight {S : Finset (Fin 32)}
    (hne : S.Nonempty) (hS : SatisfiesEq5Support S) :
    8 ≤ S.card := by
  have h4 := quadCard_eq_div_four hS (show (0 : Fin 5) ≠ 1 by decide) false false
  have hpos : 0 < S.card := hne.card_pos
  have hge4 : 4 ≤ S.card := by omega
  by_contra hlt
  have hcard4 : S.card = 4 := by omega
  -- Shift an element x0 ∈ S to 0 via XOR
  obtain ⟨x0, hx0⟩ := hne
  let T : Finset (Fin 32) := S.image (xor32 x0)
  have hT : SatisfiesEq5Support T := satisfiesEq5Support_xor_image hS x0
  have hTcard : T.card = 4 := by
    rw [Finset.card_image_of_injective _ (fun x y h => by
      have := congrArg (xor32 x0) h; simpa [xor32_involutive] using this), hcard4]
  have h0T : (0 : Fin 32) ∈ T := by
    rw [Finset.mem_image]
    exact ⟨x0, hx0, xor32_self x0⟩
  -- For each wire k : Fin 5, wireBit 0 k = false, so among the 3 elements of T.erase 0,
  -- exactly 2 have wireBit x k = true, hence a UNIQUE element f k ∈ T.erase 0 has wireBit (f k) k = false!
  let T' := T.erase 0
  have hT'card : T'.card = 3 := by
    rw [Finset.card_erase_of_mem h0T, hTcard]
  have hex : ∀ k : Fin 5, ∃ y ∈ T', ∀ x ∈ T', wireBit x k = false ↔ x = y := by
    intro k
    have hfalse := bitCard_eq_half hT k false
    rw [hTcard] at hfalse
    have h0f : (0 : Fin 32) ∈ T.filter (fun x => wireBit x k = false) :=
      Finset.mem_filter.mpr ⟨h0T, by simp [wireBit]⟩
    have hrem : ((T.filter fun x => wireBit x k = false).erase 0).card = 1 := by
      rw [Finset.card_erase_of_mem h0f]; omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hrem
    have hy_mem : y ∈ (T.filter fun x => wireBit x k = false).erase 0 := by
      rw [hy]; exact Finset.mem_singleton_self y
    simp only [Finset.mem_erase, Finset.mem_filter] at hy_mem
    refine ⟨y, Finset.mem_erase.mpr ⟨hy_mem.1, hy_mem.2.1⟩, fun x hx => ?_⟩
    constructor
    · intro hxk
      have hxm : x ∈ (T.filter fun x => wireBit x k = false).erase 0 := by
        simp [Finset.mem_erase, Finset.mem_filter, (Finset.mem_erase.mp hx).1,
          (Finset.mem_erase.mp hx).2, hxk]
      rw [hy, Finset.mem_singleton] at hxm
      exact hxm
    · intro hxy; subst hxy; exact hy_mem.2.2
  choose f hf_mem hf_uniq using hex
  -- Pigeonhole: f : Fin 5 → T' cannot be injective since 5 > 3 = T'.card!
  have hnotinj : ¬ Function.Injective (fun k : Fin 5 => (⟨f k, hf_mem k⟩ : {x // x ∈ T'})) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp [Fintype.card_coe, hT'card] at hle
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨k, l, hfeq, hkl⟩ := hnotinj
  have hfkl : f k = f l := congrArg Subtype.val hfeq
  -- Then wireBit x k = wireBit x l for ALL x ∈ T!
  have hsame : ∀ x ∈ T, wireBit x k = wireBit x l := by
    intro x hx
    by_cases hx0' : x = 0
    · subst hx0'; simp [wireBit]
    · have hx' : x ∈ T' := Finset.mem_erase.mpr ⟨hx0', hx⟩
      have hk := hf_uniq k x hx'
      have hl := hf_uniq l x hx'
      rw [hfkl] at hk
      have hiff : wireBit x k = false ↔ wireBit x l = false := hk.trans hl.symm
      cases h1 : wireBit x k <;> cases h2 : wireBit x l
      · rfl
      · rw [h1, h2] at hiff; simp at hiff
      · rw [h1, h2] at hiff; simp at hiff
      · rfl
  -- Hence quadCard T k l false true = 0, contradicting 4 * 0 = 4!
  have hq0 : quadCard T k l false true = 0 := by
    unfold quadCard
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx ⟨h1, h2⟩
    have := hsame x hx
    simp_all
  have hq4 := quadCard_eq_div_four hT hkl false true
  omega

/-- Classical sphere-packing bound `A(5, 3) ≤ 4`: any subset `S ⊆ Fin 32` with pairwise
Hamming distance at least `3` has at most `4` elements. -/
theorem hamming_dist_ge3_card_le_four {S : Finset (Fin 32)}
    (hdist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 ≤ dist5 x y) :
    S.card ≤ 4 := by
  by_cases hne : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    let T := S.image (xor32 x0)
    have hTcard : T.card = S.card :=
      Finset.card_image_of_injective _ (fun x y h => by
        have := congrArg (xor32 x0) h; simpa [xor32_involutive] using this)
    have hTdist : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 3 ≤ dist5 x y := by
      intro x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      have hne' : x' ≠ y' := fun h => hxy (congrArg (xor32 x0) h)
      have hxor : xor32 (xor32 x0 x') (xor32 x0 y') = xor32 x' y' := by
        ext; simp only [xor32, Nat.xor_assoc]
        rw [← Nat.xor_assoc x'.val, Nat.xor_comm x'.val x0.val, ← Nat.xor_assoc x0.val,
          ← Nat.xor_assoc x0.val x0.val, Nat.xor_self, Nat.zero_xor]
      simpa [dist5, hxor] using hdist x' hx' y' hy' hne'
    have h0T : (0 : Fin 32) ∈ T := Finset.mem_image.mpr ⟨x0, hx0, xor32_self x0⟩
    -- Every u ∈ T.erase 0 has weight ≥ 3. Count by weight: wt5 u = 3 vs wt5 u ≥ 4.
    let U := T.erase 0
    have hUwt : ∀ u ∈ U, 3 ≤ wt5 u := by
      intro u hu
      have huT := (Finset.mem_erase.mp hu).2
      have hne0 := (Finset.mem_erase.mp hu).1
      have hd := hTdist u huT 0 h0T hne0
      have : xor32 u 0 = u := by ext; simp [xor32]
      simpa [dist5, this] using hd
    -- Check pairwise compatibility of elements of weight ≥ 3 by finite kernel check:
    -- In Fin 32, there is NO 4-element subset of {u : wt5 u ≥ 3} with pairwise dist5 ≥ 3!
    have hno4 : ∀ a b c d : Fin 32,
        3 ≤ wt5 a → 3 ≤ wt5 b → 3 ≤ wt5 c → 3 ≤ wt5 d →
        3 ≤ dist5 a b → 3 ≤ dist5 a c → 3 ≤ dist5 a d →
        3 ≤ dist5 b c → 3 ≤ dist5 b d → 3 ≤ dist5 c d → False := by
      -- Restrict to the 16 elements of Fin 32 with wt5 ≥ 3
      let heavy : List (Fin 32) := (List.finRange 32).filter (fun x => decide (3 ≤ wt5 x))
      have hcheck :
          heavy.all (fun a =>
          heavy.all (fun b =>
          if dist5 a b < 3 then true else
          heavy.all (fun c =>
          if dist5 a c < 3 || dist5 b c < 3 then true else
          heavy.all (fun d =>
          dist5 a d < 3 || dist5 b d < 3 || dist5 c d < 3)))) = true := by
        decide +kernel
      intro a b c d ha hb hc hd hab hac had hbc hbd hcd
      have hmem : ∀ x : Fin 32, 3 ≤ wt5 x → x ∈ heavy := by
        intro x hx
        simp [heavy, List.mem_filter, List.mem_finRange, hx]
      have h1 := List.all_eq_true.mp hcheck a (hmem a ha)
      have h2 := List.all_eq_true.mp h1 b (hmem b hb)
      simp only [show ¬ (dist5 a b < 3) by omega, ↓reduceIte] at h2
      have h3 := List.all_eq_true.mp h2 c (hmem c hc)
      simp [show ¬ (dist5 a c < 3) by omega, show ¬ (dist5 b c < 3) by omega] at h3
      have h4 := h3 d (hmem d hd)
      omega
    by_contra hgt
    have hUge4 : 4 ≤ U.card := by
      have : U.card = T.card - 1 := by rw [Finset.card_erase_of_mem h0T]
      omega
    obtain ⟨V, hVU, hVcard⟩ := Finset.exists_subset_card_eq hUge4
    rcases Finset.card_eq_succ.mp hVcard with ⟨a, V1, haV1, rfl, hV1card⟩
    rcases Finset.card_eq_succ.mp hV1card with ⟨b, V2, hbV2, rfl, hV2card⟩
    rcases Finset.card_eq_succ.mp hV2card with ⟨c, V3, hcV3, rfl, hV3card⟩
    rcases Finset.card_eq_one.mp hV3card with ⟨d, rfl⟩
    have haU : a ∈ U := hVU (by simp)
    have hbU : b ∈ U := hVU (by simp)
    have hcU : c ∈ U := hVU (by simp)
    have hdU : d ∈ U := hVU (by simp)
    have hab : a ≠ b := fun h => haV1 (by simp [h])
    have hac : a ≠ c := fun h => haV1 (by simp [h])
    have had : a ≠ d := fun h => haV1 (by simp [h])
    have hbc : b ≠ c := fun h => hbV2 (by simp [h])
    have hbd : b ≠ d := fun h => hbV2 (by simp [h])
    have hcd : c ≠ d := fun h => hcV3 (by simp [h])
    exact hno4 a b c d (hUwt a haU) (hUwt b hbU) (hUwt c hcU) (hUwt d hdU)
      (hTdist a (Finset.mem_erase.mp haU).2 b (Finset.mem_erase.mp hbU).2 hab)
      (hTdist a (Finset.mem_erase.mp haU).2 c (Finset.mem_erase.mp hcU).2 hac)
      (hTdist a (Finset.mem_erase.mp haU).2 d (Finset.mem_erase.mp hdU).2 had)
      (hTdist b (Finset.mem_erase.mp hbU).2 c (Finset.mem_erase.mp hcU).2 hbc)
      (hTdist b (Finset.mem_erase.mp hbU).2 d (Finset.mem_erase.mp hdU).2 hbd)
      (hTdist c (Finset.mem_erase.mp hcU).2 d (Finset.mem_erase.mp hdU).2 hcd)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- **Impossibility of positive/nonnegative encodings (`c005`, part 2)**:
No nonzero real state `ψ : Fin 32 → ℝ` with nonnegative amplitudes `ψ x ≥ 0` can satisfy
both the single-qubit bit-flip orthogonality (`B_k`, `B_k B_l`) and sign-flip orthogonality
(`S_k`, `S_k S_l`) conditions on 5 qubits. Thus minus signs or complex phases are essential. -/
theorem no_nonnegative_encoding (ψ : Fin 32 → ℝ) (hnn : ∀ x, 0 ≤ ψ x) (hne : ψ ≠ 0)
    (hB : ∀ k : Fin 5, (∑ x : Fin 32, ψ x * ψ (flipWire x k)) = 0)
    (hBB : ∀ k l : Fin 5, k ≠ l →
      (∑ x : Fin 32, ψ (flipWire x k) * ψ (flipWire x l)) = 0)
    (hZ : ∀ k : Fin 5, (∑ x : Fin 32, if wireBit x k then -(ψ x ^ 2) else ψ x ^ 2) = 0)
    (hZZ : ∀ k l : Fin 5, k ≠ l →
      (∑ x : Fin 32, if wireBit x k != wireBit x l then -(ψ x ^ 2) else ψ x ^ 2) = 0) :
    False := by
  let S : Finset (Fin 32) := Finset.univ.filter fun x => ψ x ≠ 0
  have hSpos : ∀ x ∈ S, 0 < ψ x := fun x hx =>
    lt_of_le_of_ne (hnn x) (Ne.symm (Finset.mem_filter.mp hx).2)
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne; funext x
    have hx : x ∉ S := by rw [hemp]; simp
    simpa [S] using hx
  -- Step 1: B_k and B_k B_l orthogonality forces pairwise Hamming distance ≥ 3 on S.
  have hdist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 ≤ dist5 x y := by
    intro x hx y hy hxy
    have hpx := hSpos x hx
    have hpy := hSpos y hy
    by_contra hlt
    have hd : dist5 x y = 1 ∨ dist5 x y = 2 := by
      have hd0 : dist5 x y ≠ 0 := by
        intro h0
        apply hxy
        have hw0 : xor32 x y = 0 := by
          by_contra hnz
          have hex : ∀ z : Fin 32, z ≠ 0 → ∃ w : Fin 5, wireBit z w = true := by
            decide +kernel
          obtain ⟨w, hw⟩ := hex (xor32 x y) hnz
          have : 0 < wt5 (xor32 x y) := Finset.card_pos.mpr ⟨w, by simp [hw]⟩
          unfold dist5 at h0
          omega
        have hzero : xor32 x 0 = x := by ext; simp [xor32]
        have := congrArg (xor32 x) hw0
        rw [xor32_involutive, hzero] at this
        exact this.symm
      omega
    rcases hd with hd1 | hd2
    · -- dist5 x y = 1: y = flipWire x k for some k : Fin 5
      have hex : ∀ a b : Fin 32, dist5 a b = 1 → ∃ k : Fin 5, b = flipWire a k := by
        decide +kernel
      obtain ⟨k, rfl⟩ := hex x y hd1
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun z _ => mul_nonneg (hnn z) (hnn (flipWire z k)))).mp (hB k) x (Finset.mem_univ x)
      linarith [mul_pos hpx hpy]
    · -- dist5 x y = 2: exists k ≠ l with flipWire z k = x and flipWire z l = y
      have hex : ∀ a b : Fin 32, dist5 a b = 2 →
          ∃ (z : Fin 32) (k l : Fin 5), k ≠ l ∧ flipWire z k = a ∧ flipWire z l = b := by
        decide +kernel
      obtain ⟨z, k, l, hkl, hzx, hzy⟩ := hex x y hd2
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun u _ => mul_nonneg (hnn (flipWire u k)) (hnn (flipWire u l)))).mp
        (hBB k l hkl) z (Finset.mem_univ z)
      rw [hzx, hzy] at hterm
      linarith [mul_pos hpx hpy]
  have hSle4 : S.card ≤ 4 := hamming_dist_ge3_card_le_four hdist
  -- Step 2: Z_k and Z_k Z_l orthogonality forces every (k, l) quadrant of S to be nonempty,
  -- hence S.card = 4 and SatisfiesEq5Support S, contradicting eq5_unit_modulus_card_ge_eight!
  have hNpos : 0 < ∑ x : Fin 32, ψ x ^ 2 := by
    obtain ⟨x0, hx0⟩ := hSne
    exact lt_of_lt_of_le (sq_pos_of_pos (hSpos x0 hx0))
      (Finset.single_le_sum (fun x _ => sq_nonneg (ψ x)) (Finset.mem_univ x0))
  have hquad_pos : ∀ (k l : Fin 5), k ≠ l → ∀ (bk bl : Bool),
      0 < (S.filter fun x => wireBit x k = bk ∧ wireBit x l = bl).card := by
    intro k l hkl bk bl
    let q : Bool → Bool → ℝ := fun a b =>
      ∑ x : Fin 32, if wireBit x k = a ∧ wireBit x l = b then ψ x ^ 2 else 0
    have htot : q false false + q false true + q true false + q true true =
        ∑ x : Fin 32, ψ x ^ 2 := by
      simp only [q, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases wireBit x k <;> cases wireBit x l <;> simp
    have h1 : (q false false + q false true) - (q true false + q true true) = 0 := by
      rw [← hZ k]
      simp only [q, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases wireBit x k <;> cases wireBit x l <;> simp
    have h2 : (q false false + q true false) - (q false true + q true true) = 0 := by
      rw [← hZ l]
      simp only [q, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases wireBit x k <;> cases wireBit x l <;> simp
    have h3 : (q false false + q true true) - (q false true + q true false) = 0 := by
      rw [← hZZ k l hkl]
      simp only [q, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases wireBit x k <;> cases wireBit x l <;> simp
    have hq_gt : 0 < q bk bl := by
      cases bk <;> cases bl <;> linarith
    by_contra hle0
    have hzero : (S.filter fun x => wireBit x k = bk ∧ wireBit x l = bl) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hq0 : q bk bl = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hcond : wireBit x k = bk ∧ wireBit x l = bl
      · have hxnot : x ∉ S := by
          intro hxS
          have : x ∈ S.filter (fun x => wireBit x k = bk ∧ wireBit x l = bl) :=
            Finset.mem_filter.mpr ⟨hxS, hcond⟩
          rw [hzero] at this; exact Finset.notMem_empty x this
        have hψ0 : ψ x = 0 := by simpa [S] using hxnot
        simp [hcond, hψ0]
      · simp [hcond]
    linarith
  have hSeq5 : SatisfiesEq5Support S := by
    intro k l hkl
    have hp00 := hquad_pos k l hkl false false
    have hp01 := hquad_pos k l hkl false true
    have hp10 := hquad_pos k l hkl true false
    have hp11 := hquad_pos k l hkl true true
    have hsum := quadCard_sum_eq_card S k l
    unfold quadCard at hsum ⊢
    omega
  have hge8 := eq5_unit_modulus_card_ge_eight hSne hSeq5
  omega

/-- Laflamme's canonical 8-state support of `|0_L⟩` from Eq. (6). -/
def supportZero : Finset (Fin 32) := {0, 6, 9, 15, 19, 21, 26, 28}

/-- Laflamme's canonical 8-state support of `|1_L⟩` from Eq. (6). -/
def supportOne : Finset (Fin 32) := {3, 5, 10, 12, 16, 22, 25, 31}

/-- Permute the five wire positions of a 5-bit string `x : Fin 32` by `σ : Equiv.Perm (Fin 5)`. -/
def permWires (σ : Equiv.Perm (Fin 5)) (x : Fin 32) : Fin 32 :=
  ⟨∑ w : Fin 5, if wireBit x (σ w) then 2 ^ (4 - w.val) else 0, by
    have hle : (∑ w : Fin 5, if wireBit x (σ w) then 2 ^ (4 - w.val) else 0) ≤
        ∑ w : Fin 5, 2 ^ (4 - w.val) :=
      Finset.sum_le_sum fun w _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
    have h31 : (∑ w : Fin 5, 2 ^ (4 - w.val)) = 31 := by decide
    omega⟩

theorem wireBit_permWires (σ : Equiv.Perm (Fin 5)) (x : Fin 32) (w : Fin 5) :
    wireBit (permWires σ x) w = wireBit x (σ w) := by
  have hbit : ∀ (f : Fin 5 → Bool) (w : Fin 5),
      (∑ j : Fin 5, if f j then 2 ^ (4 - j.val) else 0).testBit (4 - w.val) = f w := by
    decide +kernel
  exact hbit (fun j => wireBit x (σ j)) w

theorem permWires_injective (σ : Equiv.Perm (Fin 5)) : Function.Injective (permWires σ) := by
  intro x y hxy
  have hbits : ∀ w : Fin 5, wireBit x w = wireBit y w := by
    intro w
    have := congrArg (fun z => wireBit z (σ.symm w)) hxy
    simpa [wireBit_permWires] using this
  have hfin : ∀ x y : Fin 32, (∀ w : Fin 5, wireBit x w = wireBit y w) → x = y := by
    decide +kernel
  exact hfin x y hbits

/-- Sign entry `±1` for the `i`-th coordinate of the 6-column Walsh matrix (`i = 0` is constant `1`,
`i = w + 1` is `(-1)^{x_w}`). -/
def walshCoord (i : Fin 6) (x : Fin 32) : ℤ :=
  if h : i.val = 0 then 1
  else if wireBit x ⟨i.val - 1, by omega⟩ then -1 else 1

/-- Inner product of two Walsh rows equals `6 - 2 * dist5 x y`. -/
theorem walshRow_dot (x y : Fin 32) :
    (∑ i : Fin 6, walshCoord i x * walshCoord i y) = 6 - 2 * (dist5 x y : ℤ) := by
  revert x y
  decide +kernel

/-- **Gram-matrix distance identity**: For ANY 8-element `S ⊆ Fin 32` satisfying Eq. (5),
every `x ∈ S` satisfies `∑_{y ∈ S \ {x}} (3 - dist5 x y)² = 3`. -/
theorem eq5_card8_gram_identity {S : Finset (Fin 32)}
    (hcard : S.card = 8) (hS : SatisfiesEq5Support S) {x : Fin 32} (hx : x ∈ S) :
    (∑ y ∈ S.erase x, (3 - (dist5 x y : ℤ)) ^ 2) = 3 := by
  -- Column orthogonality: ∑_{y ∈ S} walshCoord i y * walshCoord j y = if i = j then 8 else 0
  have hcol : ∀ i j : Fin 6,
      (∑ y ∈ S, walshCoord i y * walshCoord j y) = if i = j then 8 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h1 : ∀ y ∈ S, walshCoord i y * walshCoord i y = 1 := by
        intro y _; unfold walshCoord; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard]; simp
    · simp only [hij, ↓reduceIte]
      by_cases hi0 : i.val = 0
      · have hj0 : j.val ≠ 0 := fun h => hij (Fin.ext (by omega))
        let w : Fin 5 := ⟨j.val - 1, by omega⟩
        have hsplit : (∑ y ∈ S, walshCoord i y * walshCoord j y) =
            ((S.filter fun y => wireBit y w = false).card : ℤ) -
            ((S.filter fun y => wireBit y w = true).card : ℤ) := by
          have hrew : ∀ y ∈ S, walshCoord i y * walshCoord j y =
              (if wireBit y w = false then (1 : ℤ) else 0) -
              (if wireBit y w = true then (1 : ℤ) else 0) := by
            intro y _; simp only [walshCoord, hi0, hj0, ↓reduceDIte, one_mul, w]
            cases wireBit y w <;> simp
          rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib]
          simp [Finset.sum_boole]
        rw [hsplit]
        have hf := bitCard_eq_half hS w false
        have ht := bitCard_eq_half hS w true
        omega
      · by_cases hj0 : j.val = 0
        · let w : Fin 5 := ⟨i.val - 1, by omega⟩
          have hsplit : (∑ y ∈ S, walshCoord i y * walshCoord j y) =
              ((S.filter fun y => wireBit y w = false).card : ℤ) -
              ((S.filter fun y => wireBit y w = true).card : ℤ) := by
            have hrew : ∀ y ∈ S, walshCoord i y * walshCoord j y =
                (if wireBit y w = false then (1 : ℤ) else 0) -
                (if wireBit y w = true then (1 : ℤ) else 0) := by
              intro y _; simp only [walshCoord, hi0, hj0, ↓reduceDIte, mul_one, w]
              cases wireBit y w <;> simp
            rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib]
            simp [Finset.sum_boole]
          rw [hsplit]
          have hf := bitCard_eq_half hS w false
          have ht := bitCard_eq_half hS w true
          omega
        · let k : Fin 5 := ⟨i.val - 1, by omega⟩
          let l : Fin 5 := ⟨j.val - 1, by omega⟩
          have hkl : k ≠ l := fun h => hij (Fin.ext (by
            have := congrArg Fin.val h; dsimp [k, l] at this; omega))
          have hrew : ∀ y ∈ S, walshCoord i y * walshCoord j y =
              (if wireBit y k = false ∧ wireBit y l = false then (1 : ℤ) else 0) +
              (if wireBit y k = true ∧ wireBit y l = true then (1 : ℤ) else 0) -
              (if wireBit y k = false ∧ wireBit y l = true then (1 : ℤ) else 0) -
              (if wireBit y k = true ∧ wireBit y l = false then (1 : ℤ) else 0) := by
            intro y _; simp only [walshCoord, hi0, hj0, ↓reduceDIte, k, l]
            cases wireBit y k <;> cases wireBit y l <;> simp
          rw [Finset.sum_congr rfl hrew]
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole]
          obtain ⟨hq1, hq2, hq3⟩ := hS k l hkl
          unfold quadCard at hq1 hq2 hq3
          omega
  -- Now evaluate ∑_{y ∈ S} (6 - 2 * dist5 x y)² = 48 via double sum swap!
  have h48 : (∑ y ∈ S, (6 - 2 * (dist5 x y : ℤ)) ^ 2) = 48 := by
    have hstep1 : (∑ y ∈ S, (6 - 2 * (dist5 x y : ℤ)) ^ 2) =
        ∑ y ∈ S, (∑ i : Fin 6, walshCoord i x * walshCoord i y) *
          (∑ j : Fin 6, walshCoord j x * walshCoord j y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [walshRow_dot, sq]
    rw [hstep1]
    have hstep2 : (∑ y ∈ S, (∑ i : Fin 6, walshCoord i x * walshCoord i y) *
          (∑ j : Fin 6, walshCoord j x * walshCoord j y)) =
        ∑ i : Fin 6, ∑ j : Fin 6,
          (walshCoord i x * walshCoord j x) * (∑ y ∈ S, walshCoord i y * walshCoord j y) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [hstep2]
    have hstep3 : ∀ i : Fin 6,
        (∑ j : Fin 6, (walshCoord i x * walshCoord j x) *
          (∑ y ∈ S, walshCoord i y * walshCoord j y)) = 8 := by
      intro i
      simp_rw [hcol]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have hsq : walshCoord i x * walshCoord i x = 1 := by
          unfold walshCoord; split_ifs <;> norm_num
        rw [hsq, one_mul]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hstep3]
    norm_num
  -- Pull out y = x (where dist5 x x = 0, contributing 6² = 36)
  have hxx : dist5 x x = 0 := by simp [dist5, xor32_self, wt5, wireBit]
  have hsplit := Finset.add_sum_erase S (fun y => (6 - 2 * (dist5 x y : ℤ)) ^ 2) hx
  rw [hxx] at hsplit
  have hmul : (∑ y ∈ S.erase x, (6 - 2 * (dist5 x y : ℤ)) ^ 2) =
      4 * ∑ y ∈ S.erase x, (3 - (dist5 x y : ℤ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  omega

/-- From `∑_{y ∈ S \ {x}} (3 - d(x, y))² = 3` and `∑_{y ∈ S} d(x, y) = 20`, every `x ∈ S`
has exactly two elements at distance `2`, four at distance `3`, and one at distance `4`. -/
theorem eq5_card8_distance_profile {S : Finset (Fin 32)}
    (hcard : S.card = 8) (hS : SatisfiesEq5Support S) {x : Fin 32} (hx : x ∈ S) :
    (∀ y ∈ S.erase x, dist5 x y = 2 ∨ dist5 x y = 3 ∨ dist5 x y = 4) ∧
    ((S.erase x).filter fun y => dist5 x y = 2).card = 2 ∧
    ((S.erase x).filter fun y => dist5 x y = 3).card = 4 ∧
    ((S.erase x).filter fun y => dist5 x y = 4).card = 1 := by
  have hgram := eq5_card8_gram_identity hcard hS hx
  have hrange : ∀ y ∈ S.erase x, dist5 x y = 2 ∨ dist5 x y = 3 ∨ dist5 x y = 4 := by
    intro y hy
    have hle : (3 - (dist5 x y : ℤ)) ^ 2 ≤ 3 := by
      have := Finset.single_le_sum (f := fun z => (3 - (dist5 x z : ℤ)) ^ 2)
        (fun z _ => sq_nonneg _) hy
      omega
    have hd : dist5 x y ≤ 5 := by
      unfold dist5 wt5
      exact (Finset.card_le_univ _).trans (by simp)
    have hne : dist5 x y ≠ 0 := by
      intro h0
      have hxy : y ≠ x := (Finset.mem_erase.mp hy).1
      have : ∀ a b : Fin 32, dist5 a b = 0 → a = b := by decide +kernel
      exact hxy (this x y h0).symm
    interval_cases hdv : dist5 x y <;> simp_all
  -- Sum of distances from x equals 20 (each of 5 bits disagrees on 4 of the 8 elements)
  have hsum20 : (∑ y ∈ S.erase x, dist5 x y) = 20 := by
    have hxx : dist5 x x = 0 := by simp [dist5, xor32_self, wt5, wireBit]
    have htot : (∑ y ∈ S, dist5 x y) = 20 := by
      have hswap : (∑ y ∈ S, dist5 x y) =
          ∑ w : Fin 5, (S.filter fun y => wireBit y w = !wireBit x w).card := by
        simp only [dist5, wt5, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [wireBit_xor32]
        cases wireBit x w <;> cases wireBit y w <;> simp
      rw [hswap]
      have h4 : ∀ w : Fin 5, (S.filter fun y => wireBit y w = !wireBit x w).card = 4 := by
        intro w
        have := bitCard_eq_half hS w (!wireBit x w)
        omega
      simp [h4]
    have hsp := Finset.add_sum_erase S (fun y => dist5 x y) hx
    omega
  let c2 := ((S.erase x).filter fun y => dist5 x y = 2).card
  let c3 := ((S.erase x).filter fun y => dist5 x y = 3).card
  let c4 := ((S.erase x).filter fun y => dist5 x y = 4).card
  have hpart : c2 + c3 + c4 = 7 := by
    have hcard7 : (S.erase x).card = 7 := by rw [Finset.card_erase_of_mem hx, hcard]
    have hu : S.erase x =
        ((S.erase x).filter fun y => dist5 x y = 2) ∪
        ((S.erase x).filter fun y => dist5 x y = 3) ∪
        ((S.erase x).filter fun y => dist5 x y = 4) := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hy; rcases hrange y hy with h | h | h <;> simp [hy, h]
      · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
    have h1 := Finset.card_union_of_disjoint
      (s := (S.erase x).filter fun y => dist5 x y = 2)
      (t := (S.erase x).filter fun y => dist5 x y = 3)
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
    have h2 := Finset.card_union_of_disjoint
      (s := ((S.erase x).filter fun y => dist5 x y = 2) ∪
            ((S.erase x).filter fun y => dist5 x y = 3))
      (t := (S.erase x).filter fun y => dist5 x y = 4)
      (Finset.disjoint_left.mpr fun y hy h4 => by
        simp only [Finset.mem_union, Finset.mem_filter] at hy h4
        rcases hy with hy | hy <;> omega)
    have := congrArg Finset.card hu
    rw [h2, h1] at this
    dsimp [c2, c3, c4]; omega
  have hc24 : (c2 : ℤ) + (c4 : ℤ) = 3 := by
    have hrew : (∑ y ∈ S.erase x, (3 - (dist5 x y : ℤ)) ^ 2) =
        ∑ y ∈ S.erase x,
          ((if dist5 x y = 2 then (1 : ℤ) else 0) + (if dist5 x y = 4 then (1 : ℤ) else 0)) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rcases hrange y hy with h | h | h <;> simp [h]
    rw [hrew, Finset.sum_add_distrib] at hgram
    simp only [Finset.sum_boole] at hgram
    dsimp [c2, c4]; exact hgram
  have hwt_eq : 2 * c2 + 3 * c3 + 4 * c4 = 20 := by
    have hrew : (∑ y ∈ S.erase x, dist5 x y) =
        ∑ y ∈ S.erase x,
          ((if dist5 x y = 2 then 2 else 0) +
           (if dist5 x y = 3 then 3 else 0) +
           (if dist5 x y = 4 then 4 else 0)) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rcases hrange y hy with h | h | h <;> simp [h]
    rw [hrew, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum20
    have hs : ∀ (p : Fin 32 → Prop) [DecidablePred p] (k : ℕ),
        (∑ y ∈ S.erase x, if p y then k else 0) = k * ((S.erase x).filter p).card := by
      intro p _ k
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hs _ 2, hs _ 3, hs _ 4] at hsum20
    dsimp [c2, c3, c4]; exact hsum20
  exact ⟨hrange, by omega, by omega, by omega⟩

/-- **Unique 8-state support (`c006`, `c009`)**: EVERY 8-element support `S ⊆ Fin 32`
satisfying Eq. (5) is obtained from Laflamme's canonical support `supportZero` by a bit
permutation `σ : Equiv.Perm (Fin 5)` and a bit flip `a : Fin 32`. -/
theorem eq5_support_unique {S : Finset (Fin 32)}
    (hcard : S.card = 8) (hS : SatisfiesEq5Support S) :
    ∃ (a : Fin 32) (σ : Equiv.Perm (Fin 5)),
      S = (supportZero.image (permWires σ)).image (xor32 a) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hSne
  let T : Finset (Fin 32) := S.image (xor32 a)
  have hTcard : T.card = 8 := by
    rw [Finset.card_image_of_injective _ (fun x y h => by
      have := congrArg (xor32 a) h; simpa [xor32_involutive] using this), hcard]
  have hT : SatisfiesEq5Support T := satisfiesEq5Support_xor_image hS a
  have h0T : (0 : Fin 32) ∈ T := Finset.mem_image.mpr ⟨a, ha, xor32_self a⟩
  -- Apply distance profile from 0 ∈ T: unique weight-4 element c, two weight-2 elements u, v.
  obtain ⟨h0range, h0c2, h0c3, h0c4⟩ := eq5_card8_distance_profile hTcard hT h0T
  have hd0 : ∀ y : Fin 32, dist5 0 y = wt5 y := by
    intro y; simp [dist5, xor32]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp h0c4
  have hc_mem : c ∈ (T.erase 0).filter (fun y => dist5 0 y = 4) := by
    rw [hc_eq]; exact Finset.mem_singleton_self c
  have hcT : c ∈ T := (Finset.mem_erase.mp (Finset.mem_filter.mp hc_mem).1).2
  have hcwt : wt5 c = 4 := by rw [← hd0]; exact (Finset.mem_filter.mp hc_mem).2
  obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp h0c2
  have hu_mem : u ∈ (T.erase 0).filter (fun y => dist5 0 y = 2) := by
    rw [huv_eq]; simp
  have hv_mem : v ∈ (T.erase 0).filter (fun y => dist5 0 y = 2) := by
    rw [huv_eq]; simp
  have huT : u ∈ T := (Finset.mem_erase.mp (Finset.mem_filter.mp hu_mem).1).2
  have hvT : v ∈ T := (Finset.mem_erase.mp (Finset.mem_filter.mp hv_mem).1).2
  have huwt : wt5 u = 2 := by rw [← hd0]; exact (Finset.mem_filter.mp hu_mem).2
  have hvwt : wt5 v = 2 := by rw [← hd0]; exact (Finset.mem_filter.mp hv_mem).2
  -- From c ∈ T: 0 is ALREADY the unique element at distance 4 from c, so dist5 c u = 2 and dist5 c v = 2!
  obtain ⟨hcrange, hcc2, _, hcc4⟩ := eq5_card8_distance_profile hTcard hT hcT
  have hdist_symm : ∀ x y : Fin 32, dist5 x y = dist5 y x := by
    intro x y; simp [dist5, xor32_comm]
  have hc0 : dist5 c 0 = 4 := by rw [hdist_symm, hd0]; exact hcwt
  have hc_ne0 : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hc_mem).1).1
  have hu_nec : u ≠ c := fun h => by rw [h] at huwt; omega
  have hv_nec : v ≠ c := fun h => by rw [h] at hvwt; omega
  have hu_ne0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hu_mem).1).1
  have hv_ne0 : v ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hv_mem).1).1
  have huniq_c4 : ∀ y ∈ T.erase c, dist5 c y = 4 → y = 0 := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcc4
    have h0in : (0 : Fin 32) ∈ (T.erase c).filter (fun y => dist5 c y = 4) := by
      simp [Finset.mem_filter, Finset.mem_erase, h0T, hc0, hc_ne0.symm]
    rw [hz, Finset.mem_singleton] at h0in
    intro y hy hd4
    have hyin : y ∈ (T.erase c).filter (fun y => dist5 c y = 4) :=
      Finset.mem_filter.mpr ⟨hy, hd4⟩
    rw [hz, Finset.mem_singleton] at hyin
    exact hyin.trans h0in.symm
  have hdist_even : ∀ x y : Fin 32, wt5 x = 4 → wt5 y = 2 → dist5 x y = 2 ∨ dist5 x y = 4 := by
    decide +kernel
  have hcu2 : dist5 c u = 2 := by
    rcases hdist_even c u hcwt huwt with h2 | h4
    · exact h2
    · exact absurd (huniq_c4 u (Finset.mem_erase.mpr ⟨hu_nec, huT⟩) h4) hu_ne0
  have hcv2 : dist5 c v = 2 := by
    rcases hdist_even c v hcwt hvwt with h2 | h4
    · exact h2
    · exact absurd (huniq_c4 v (Finset.mem_erase.mpr ⟨hv_nec, hvT⟩) h4) hv_ne0
  -- From u ∈ T: 0 and c are ALREADY the two elements at distance 2 from u, so dist5 u v = 4!
  obtain ⟨hurange, huc2, _, _⟩ := eq5_card8_distance_profile hTcard hT huT
  have hdist_22 : ∀ x y : Fin 32, wt5 x = 2 → wt5 y = 2 → x ≠ y → dist5 x y = 2 ∨ dist5 x y = 4 := by
    decide +kernel
  have huv4 : dist5 u v = 4 := by
    rcases hdist_22 u v huwt hvwt huv with h2 | h4
    · -- {0, c, v} would be 3 distinct elements at distance 2 from u, contradicting huc2 = 2!
      have hsub : ({0, c, v} : Finset (Fin 32)) ⊆ (T.erase u).filter (fun y => dist5 u y = 2) := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu_ne0.symm, h0T⟩,
            by rw [hdist_symm, hd0]; exact huwt⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu_nec.symm, hcT⟩,
            by rw [hdist_symm]; exact hcu2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv.symm, hvT⟩, h2⟩
      have hcard3 : ({0, c, v} : Finset (Fin 32)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hv_nec.symm]
        · simp [hc_ne0.symm, hv_ne0.symm]
      have hle := Finset.card_le_card hsub
      omega
    · exact h4
  -- Construct the explicit permutation σ : Equiv.Perm (Fin 5) sending {6, 9, 15} to {u, v, c}!
  let buildPermFn (u' v' c' : Fin 32) : Fin 5 → Fin 5 :=
    let k0 := ((List.finRange 5).filter fun w => !wireBit c' w).headD 0
    let us := (List.finRange 5).filter fun w => wireBit u' w
    let vs := (List.finRange 5).filter fun w => wireBit v' w
    let k1 := us.getD 0 0
    let k2 := us.getD 1 0
    let k3 := vs.getD 0 0
    let k4 := vs.getD 1 0
    -- Inverse mapping: permWires σ x has bit w = bit (σ w) of x.
    -- To make permWires σ 6 = u' (6 has bits {2, 3}), we need σ k1 = 2, σ k2 = 3,
    -- σ k3 = 1, σ k4 = 4, σ k0 = 0!
    fun w =>
      if w = k0 then 0
      else if w = k3 then 1
      else if w = k1 then 2
      else if w = k2 then 3
      else 4
  have hbuild_ok : ∀ u' v' c' : Fin 32,
      wt5 u' = 2 → wt5 v' = 2 → wt5 c' = 4 →
      dist5 c' u' = 2 → dist5 c' v' = 2 → dist5 u' v' = 4 →
      Function.Bijective (buildPermFn u' v' c') ∧
      (∀ w : Fin 5, wireBit 6 (buildPermFn u' v' c' w) = wireBit u' w) ∧
      (∀ w : Fin 5, wireBit 9 (buildPermFn u' v' c' w) = wireBit v' w) ∧
      (∀ w : Fin 5, wireBit 15 (buildPermFn u' v' c' w) = wireBit c' w) := by
    let w2 : List (Fin 32) := (List.finRange 32).filter (fun x => decide (wt5 x = 2))
    let w4 : List (Fin 32) := (List.finRange 32).filter (fun x => decide (wt5 x = 4))
    have hchk :
        w2.all (fun u' =>
        w2.all (fun v' =>
        w4.all (fun c' =>
          if dist5 c' u' = 2 && dist5 c' v' = 2 && dist5 u' v' = 4 then
            let f := buildPermFn u' v' c'
            (List.finRange 5).all (fun a => (List.finRange 5).all (fun b => decide (f a = f b → a = b))) &&
            (List.finRange 5).all (fun y => (List.finRange 5).any (fun x => decide (f x = y))) &&
            (List.finRange 5).all (fun w => decide (wireBit 6 (f w) = wireBit u' w)) &&
            (List.finRange 5).all (fun w => decide (wireBit 9 (f w) = wireBit v' w)) &&
            (List.finRange 5).all (fun w => decide (wireBit 15 (f w) = wireBit c' w))
          else true))) = true := by
      decide +kernel
    intro u' v' c' hu' hv' hc' hcu' hcv' huv'
    have hu_m : u' ∈ w2 := by simp [w2, List.mem_filter, List.mem_finRange, hu']
    have hv_m : v' ∈ w2 := by simp [w2, List.mem_filter, List.mem_finRange, hv']
    have hc_m : c' ∈ w4 := by simp [w4, List.mem_filter, List.mem_finRange, hc']
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk u' hu_m) v' hv_m) c' hc_m
    simp only [hcu', hcv', huv', decide_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at h1
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a b hab
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h1.1.1.1.1 a (List.mem_finRange a)) b (List.mem_finRange b)) hab
    · intro y
      obtain ⟨x, _, hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp h1.1.1.1.2 y (List.mem_finRange y))
      exact ⟨x, of_decide_eq_true hx⟩
    · intro w; exact of_decide_eq_true (List.all_eq_true.mp h1.1.1.2 w (List.mem_finRange w))
    · intro w; exact of_decide_eq_true (List.all_eq_true.mp h1.1.2 w (List.mem_finRange w))
    · intro w; exact of_decide_eq_true (List.all_eq_true.mp h1.2 w (List.mem_finRange w))
  obtain ⟨hbij, h6, h9, h15⟩ := hbuild_ok u v c huwt hvwt hcwt hcu2 hcv2 huv4
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective (buildPermFn u v c) hbij
  have hfin_ext : ∀ x y : Fin 32, (∀ w : Fin 5, wireBit x w = wireBit y w) → x = y := by
    decide +kernel
  have hσu : permWires σ 6 = u := hfin_ext _ _ fun w => by rw [wireBit_permWires]; exact h6 w
  have hσv : permWires σ 9 = v := hfin_ext _ _ fun w => by rw [wireBit_permWires]; exact h9 w
  have hσc : permWires σ 15 = c := hfin_ext _ _ fun w => by rw [wireBit_permWires]; exact h15 w
  -- Every remaining element y ∈ T has wt5 y = 3, dist5 u y = 3, dist5 v y = 3, dist5 c y = 3!
  -- Wait: for fixed σ, let K := supportZero.image (permWires σ). Show T ⊆ K, hence T = K!
  let K : Finset (Fin 32) := supportZero.image (permWires σ)
  have hKcard : K.card = 8 := by
    rw [Finset.card_image_of_injective _ (permWires_injective σ)]
    decide
  have hTK : T ⊆ K := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      refine Finset.mem_image.mpr ⟨0, by decide, ?_⟩
      ext; simp [permWires, wireBit]
    · have hyE : y ∈ T.erase 0 := Finset.mem_erase.mpr ⟨hy0, hy⟩
      rcases h0range y hyE with hd2 | hd3 | hd4
      · have hyin : y ∈ (T.erase 0).filter (fun z => dist5 0 z = 2) :=
          Finset.mem_filter.mpr ⟨hyE, hd2⟩
        rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at hyin
        rcases hyin with rfl | rfl
        · exact Finset.mem_image.mpr ⟨6, by decide, hσu⟩
        · exact Finset.mem_image.mpr ⟨9, by decide, hσv⟩
      · -- wt5 y = 3: then y ∉ {0, u, v, c}, and dist5 u y = 3 and dist5 c y = 3!
        have hywt : wt5 y = 3 := by rwa [← hd0]
        have hy_neu : y ≠ u := fun h => by rw [h] at hywt; omega
        have hy_nev : y ≠ v := fun h => by rw [h] at hywt; omega
        have hy_nec : y ≠ c := fun h => by rw [h] at hywt; omega
        -- Check dist5 u y = 3 (cannot be 2 because {0, c} are the ONLY 2 at dist 2 from u;
        -- cannot be 4 because v is the ONLY 1 at dist 4 from u!)
        have huy3 : dist5 u y = 3 := by
          obtain ⟨_, huc2', _, huc4'⟩ := eq5_card8_distance_profile hTcard hT huT
          have hyEu : y ∈ T.erase u := Finset.mem_erase.mpr ⟨hy_neu, hy⟩
          rcases hurange y hyEu with h2 | h3 | h4
          · have hsub : ({0, c, y} : Finset (Fin 32)) ⊆ (T.erase u).filter (fun z => dist5 u z = 2) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu_ne0.symm, h0T⟩,
                  by rw [hdist_symm, hd0]; exact huwt⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu_nec.symm, hcT⟩,
                  by rw [hdist_symm]; exact hcu2⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy_neu, hy⟩, h2⟩
            have hc3 : ({0, c, y} : Finset (Fin 32)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hy_nec.symm]
              · intro h
                simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with h | h
                · exact hc_ne0 h.symm
                · exact hy0 h.symm
            have := Finset.card_le_card hsub; omega
          · exact h3
          · have hsub : ({v, y} : Finset (Fin 32)) ⊆ (T.erase u).filter (fun z => dist5 u z = 4) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · simp [Finset.mem_filter, Finset.mem_erase, hvT, huv.symm, huv4]
              · simp [Finset.mem_filter, Finset.mem_erase, hy, hy_neu, h4]
            have hc2 : ({v, y} : Finset (Fin 32)).card = 2 := by
              rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp [hy_nev.symm]
            have := Finset.card_le_card hsub; omega
        -- Check dist5 c y = 3 (cannot be 2 because {u, v} are the ONLY 2 at dist 2 from c;
        -- cannot be 4 because 0 is the ONLY 1 at dist 4 from c!)
        have hcy3 : dist5 c y = 3 := by
          have hyEc : y ∈ T.erase c := Finset.mem_erase.mpr ⟨hy_nec, hy⟩
          rcases hcrange y hyEc with h2 | h3 | h4
          · have hsub : ({u, v, y} : Finset (Fin 32)) ⊆ (T.erase c).filter (fun z => dist5 c z = 2) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · simp [Finset.mem_filter, Finset.mem_erase, huT, hu_nec, hcu2]
              · simp [Finset.mem_filter, Finset.mem_erase, hvT, hv_nec, hcv2]
              · simp [Finset.mem_filter, Finset.mem_erase, hy, hy_nec, h2]
            have hc3 : ({u, v, y} : Finset (Fin 32)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hy_nev.symm]
              · simp [huv, hy_neu.symm]
            have := Finset.card_le_card hsub; omega
          · exact h3
          · exact absurd (huniq_c4 y hyEc h4) hy0
        -- Now pull back z = permWires σ⁻¹ y: it has wt5 z = 3, dist5 6 z = 3, dist5 15 z = 3,
        -- hence z ∈ {19, 21, 26, 28} ⊆ supportZero!
        let z : Fin 32 := permWires σ.symm y
        have hperm_dist : ∀ (τ : Equiv.Perm (Fin 5)) (p q : Fin 32),
            dist5 (permWires τ p) (permWires τ q) = dist5 p q := by
          intro τ p q
          simp only [dist5, wt5]
          refine Finset.card_bij (fun w _ => τ w) ?_ ?_ ?_
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, wireBit_xor32,
              wireBit_permWires] at hw ⊢
            exact hw
          · intro w₁ _ w₂ _ h; exact τ.injective h
          · intro w hw
            refine ⟨τ.symm w, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, wireBit_xor32,
              wireBit_permWires, Equiv.apply_symm_apply] at hw ⊢
            exact hw
        have hperm_inv : ∀ p : Fin 32, permWires σ (permWires σ.symm p) = p := by
          intro p
          have hfin : ∀ x y : Fin 32, (∀ w : Fin 5, wireBit x w = wireBit y w) → x = y := by
            decide +kernel
          exact hfin _ _ fun w => by simp [wireBit_permWires]
        have hzwt : wt5 z = 3 := by
          have h0fix : permWires σ.symm 0 = 0 := by ext; simp [permWires, wireBit]
          have := hperm_dist σ.symm 0 y
          rw [h0fix, hd0, hd0] at this; exact this.trans hywt
        have hz6 : dist5 6 z = 3 := by
          have := hperm_dist σ 6 z
          rw [hσu, hperm_inv] at this; exact this.symm.trans huy3
        have hz15 : dist5 15 z = 3 := by
          have := hperm_dist σ 15 z
          rw [hσc, hperm_inv] at this; exact this.symm.trans hcy3
        have hz_mem : z ∈ supportZero := by
          have hcl : ∀ q : Fin 32, wt5 q = 3 → dist5 6 q = 3 → dist5 15 q = 3 →
              q ∈ supportZero := by
            decide +kernel
          exact hcl z hzwt hz6 hz15
        exact Finset.mem_image.mpr ⟨z, hz_mem, hperm_inv y⟩
      · have hyin : y ∈ (T.erase 0).filter (fun z => dist5 0 z = 4) :=
          Finset.mem_filter.mpr ⟨hyE, hd4⟩
        rw [hc_eq, Finset.mem_singleton] at hyin
        subst hyin
        exact Finset.mem_image.mpr ⟨15, by decide, hσc⟩
  have hTeqK : T = K := Finset.eq_of_subset_of_card_le hTK (by rw [hTcard, hKcard])
  refine ⟨a, σ, ?_⟩
  change S = K.image (xor32 a)
  rw [← hTeqK]
  ext x
  simp only [T, Finset.mem_image]
  constructor
  · intro hx; exact ⟨xor32 a x, ⟨x, hx, rfl⟩, xor32_involutive a x⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [xor32_involutive] using hy

/-- `supportOne` is obtained from `supportZero` by flipping wire 0 (and also by flipping all 5 wires). -/
theorem supportOne_eq_flip_supportZero :
    supportOne = supportZero.image (xor32 16) ∧
    supportOne = supportZero.image (xor32 31) := by
  decide +kernel

/-- Ordered list of the 8 elements of `supportZero`. -/
def supportZeroList : Fin 8 → Fin 32 := ![0, 6, 9, 15, 19, 21, 26, 28]

/-- Ordered list of the 8 elements of `supportOne` paired with `supportZeroList` via `xor32 16`. -/
def supportOneList : Fin 8 → Fin 32 := ![16, 22, 25, 31, 3, 5, 10, 12]

/-- Build an integer codeword on a given 8-element support from a sign bitmask `m : Fin 256`
(bit `i` true means `-1`, false means `+1`). -/
def signedOnSupport (supp : Fin 8 → Fin 32) (m : Fin 256) : IntState :=
  fun x =>
    ∑ i : Fin 8, if supp i = x then (if m.val.testBit i.val then -1 else 1) else 0

/-- Number of minus signs in a sign bitmask `m : Fin 256`. -/
def minusCount (m : Fin 256) : ℕ :=
  (Finset.univ.filter fun i : Fin 8 => m.val.testBit i.val).card

/-- Integer inner product on `IntState = Fin 32 → ℤ`. -/
def intInner (u v : IntState) : ℤ := ∑ x : Fin 32, u x * v x

/-- List of all 16 single-qubit errors `(wire, bitFlip, phaseFlip)`. -/
def all16Errors : Fin 16 → (Fin 5 × Bool × Bool) := fun i =>
  ((sourceTable i).wire, (sourceTable i).bitFlip, (sourceTable i).phaseFlip)

/-- Predicate that a single-state sign assignment on `supp` has pairwise orthogonal
images under all 16 single-qubit errors. -/
def IsValidSingleSign (supp : Fin 8 → Fin 32) (m : Fin 256) : Bool :=
  let v := signedOnSupport supp m
  (List.finRange 16).all fun i =>
  (List.finRange 16).all fun j =>
    if i.val < j.val then
      let ei := all16Errors i
      let ej := all16Errors j
      decide (intInner (intError ei.1 ei.2.1 ei.2.2 v) (intError ej.1 ej.2.1 ej.2.2 v) = 0)
    else true

/-- Predicate that a pair `(m₀, m₁)` of `±1` sign masks on `(supportZeroList, supportOneList)`
produces 32 mutually orthogonal single-qubit error states. -/
def IsValidCodePair (m₀ m₁ : Fin 256) : Bool :=
  IsValidSingleSign supportZeroList m₀ &&
  IsValidSingleSign supportOneList m₁ &&
  let v₀ := signedOnSupport supportZeroList m₀
  let v₁ := signedOnSupport supportOneList m₁
  (List.finRange 16).all fun i =>
  (List.finRange 16).all fun j =>
    let ei := all16Errors i
    let ej := all16Errors j
    decide (intInner (intError ei.1 ei.2.1 ei.2.2 v₀) (intError ej.1 ej.2.1 ej.2.2 v₁) = 0)

/-- The canonical Eq. (6) sign masks: `m₀ = 24` (`15, 19` negative: 2 minus signs),
`m₁ = 1 + 16 + 32 + 64 = 113` (`16, 3, 5, 10` negative: 4 minus signs). -/
def eq6Mask0 : Fin 256 := ⟨24, by decide⟩
def eq6Mask1 : Fin 256 := ⟨113, by decide⟩

/-- The canonical masks `eq6Mask0, eq6Mask1` reproduce `printedCodeword` of Eq. (6) verbatim. -/
theorem eq6Masks_eq_printedCodeword :
    (∀ x : Fin 32, signedOnSupport supportZeroList eq6Mask0 x = printedCodeword false x) ∧
    (∀ x : Fin 32, signedOnSupport supportOneList eq6Mask1 x = printedCodeword true x) := by
  decide +kernel

/-- Fast bit-level Z-mask parity `(-1)^{popcount(z ∧ x)}` on `Fin 32`. -/
def zParity (z x : Fin 32) : ℤ :=
  let b := z.val &&& x.val
  if ((b &&& 1) + ((b >>> 1) &&& 1) + ((b >>> 2) &&& 1) +
      ((b >>> 3) &&& 1) + ((b >>> 4) &&& 1)) % 2 = 1 then -1 else 1

/-- `zParity` agrees with the `Finset` bit-overlap parity on all `z, x : Fin 32`. -/
theorem zParity_eq_finset (z x : Fin 32) :
    zParity z x =
      if (Finset.univ.filter fun w : Fin 5 => wireBit z w && wireBit x w).card % 2 = 1 then -1 else 1 := by
  revert z x; decide +kernel

/-- Gauge-orbit membership predicate for `(m₀, m₁)` relative to Eq. (6):
`(m₀, m₁)` is obtained from Eq. (6) by a wire permutation `σ : Equiv.Perm (Fin 5)`,
a coordinated Z-flip mask `z : Fin 32`, and independent global signs `s₀, s₁ : Bool`. -/
def InEq6GaugeOrbit (m₀ m₁ : Fin 256) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 5)) (z : Fin 32) (s₀ s₁ : Bool),
    (∀ x : Fin 32, signedOnSupport supportZeroList m₀ x =
      (if s₀ then -1 else 1) * zParity z x * printedCodeword false (permWires σ x)) ∧
    (∀ x : Fin 32, signedOnSupport supportOneList m₁ x =
      (if s₁ then -1 else 1) * zParity z x * printedCodeword true (permWires σ x))

private def purePerm (pi : Fin 4) : Equiv.Perm (Fin 5) :=
  match pi.val with
  | 0 => Equiv.refl (Fin 5)
  | 1 => Equiv.swap (2 : Fin 5) 3
  | 2 => ⟨![0, 2, 4, 1, 3], ![0, 3, 1, 4, 2], by decide, by decide⟩
  | _ => ⟨![0, 3, 4, 1, 2], ![0, 3, 4, 1, 2], by decide, by decide⟩

private def purePermFn (pi : Fin 4) : Fin 5 → Fin 5 :=
  match pi.val with
  | 0 => ![0, 1, 2, 3, 4]
  | 1 => ![0, 1, 3, 2, 4]
  | 2 => ![0, 2, 4, 1, 3]
  | _ => ![0, 3, 4, 1, 2]

private def permWiresFast (pi : Fin 4) (x : Fin 32) : Fin 32 :=
  let p := purePermFn pi
  Fin.ofNat 32
    ((if wireBit x (p 0) then 16 else 0) +
     (if wireBit x (p 1) then 8 else 0) +
     (if wireBit x (p 2) then 4 else 0) +
     (if wireBit x (p 3) then 2 else 0) +
     (if wireBit x (p 4) then 1 else 0))

private theorem permWiresFast_eq (pi : Fin 4) (x : Fin 32) :
    permWires (purePerm pi) x = permWiresFast pi x := by
  revert pi x; decide +kernel

private def hornerBit (b : Bool) (r : ℕ) : ℕ :=
  (if b then 1 else 0) + 2 * r

private theorem testBit_hornerBit_zero (b : Bool) (r : ℕ) :
    (hornerBit b r).testBit 0 = b := by
  cases b <;> simp [hornerBit, Nat.testBit_zero]

private theorem testBit_hornerBit_succ (b : Bool) (r k : ℕ) :
    (hornerBit b r).testBit (k + 1) = r.testBit k := by
  cases b <;> simp [hornerBit, Nat.testBit_succ, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private def pack8Nat (f : Fin 8 → Bool) : ℕ :=
  hornerBit (f 0) (hornerBit (f 1) (hornerBit (f 2) (hornerBit (f 3)
    (hornerBit (f 4) (hornerBit (f 5) (hornerBit (f 6) (hornerBit (f 7) 0)))))))

private theorem pack8Nat_lt (f : Fin 8 → Bool) : pack8Nat f < 256 := by
  have hb : ∀ (b : Bool) (r n : ℕ), r < n → hornerBit b r < 2 * n := by
    intro b r n h; cases b <;> simp [hornerBit] <;> omega
  unfold pack8Nat
  have h7 := hb (f 7) 0 1 (by omega)
  have h6 := hb (f 6) _ 2 h7
  have h5 := hb (f 5) _ 4 h6
  have h4 := hb (f 4) _ 8 h5
  have h3 := hb (f 3) _ 16 h4
  have h2 := hb (f 2) _ 32 h3
  have h1 := hb (f 1) _ 64 h2
  have h0 := hb (f 0) _ 128 h1
  omega

private theorem testBit_pack8Nat (f : Fin 8 → Bool) (k : Fin 8) :
    (pack8Nat f).testBit k.val = f k := by
  fin_cases k <;>
    (dsimp; simp only [pack8Nat, testBit_hornerBit_succ, testBit_hornerBit_zero])

private def gaugeMaskNat (pi : Fin 4) (z : Fin 32) (s₀ s₁ : Bool) : ℕ × ℕ :=
  let f0 (k : Fin 8) : Bool :=
    let x := supportZeroList k
    decide ((if s₀ then -1 else 1) * zParity z x * printedCodeword false (permWiresFast pi x) = -1)
  let f1 (k : Fin 8) : Bool :=
    let x := supportOneList k
    decide ((if s₁ then -1 else 1) * zParity z x * printedCodeword true (permWiresFast pi x) = -1)
  (pack8Nat f0, pack8Nat f1)

private theorem gaugeMaskNat_in_orbit (pi : Fin 4) (z : Fin 32) (s₀ s₁ : Bool)
    (m₀ m₁ : Fin 256) (hm : gaugeMaskNat pi z s₀ s₁ = (m₀.val, m₁.val)) :
    InEq6GaugeOrbit m₀ m₁ := by
  have hm0 : m₀.val = pack8Nat (fun k : Fin 8 =>
      decide ((if s₀ then -1 else 1) * zParity z (supportZeroList k) *
        printedCodeword false (permWiresFast pi (supportZeroList k)) = -1)) :=
    (congrArg Prod.fst hm).symm
  have hm1 : m₁.val = pack8Nat (fun k : Fin 8 =>
      decide ((if s₁ then -1 else 1) * zParity z (supportOneList k) *
        printedCodeword true (permWiresFast pi (supportOneList k)) = -1)) :=
    (congrArg Prod.snd hm).symm
  have hpm0 : ∀ (p : Fin 4) (k : Fin 8),
      printedCodeword false (permWiresFast p (supportZeroList k)) = 1 ∨
      printedCodeword false (permWiresFast p (supportZeroList k)) = -1 := by
    decide +kernel
  have hpm1 : ∀ (p : Fin 4) (k : Fin 8),
      printedCodeword true (permWiresFast p (supportOneList k)) = 1 ∨
      printedCodeword true (permWiresFast p (supportOneList k)) = -1 := by
    decide +kernel
  have hout0 : ∀ (p : Fin 4) (x : Fin 32),
      (∀ k : Fin 8, supportZeroList k ≠ x) →
      printedCodeword false (permWiresFast p x) = 0 := by
    decide +kernel
  have hout1 : ∀ (p : Fin 4) (x : Fin 32),
      (∀ k : Fin 8, supportOneList k ≠ x) →
      printedCodeword true (permWiresFast p x) = 0 := by
    decide +kernel
  have hzp : ∀ (a b : Fin 32), zParity a b = 1 ∨ zParity a b = -1 := by
    intro a b; unfold zParity; dsimp only; split_ifs <;> simp
  have hinj0 : Function.Injective supportZeroList := by decide +kernel
  have hinj1 : Function.Injective supportOneList := by decide +kernel
  refine ⟨purePerm pi, z, s₀, s₁, ?_, ?_⟩
  · intro x
    rw [permWiresFast_eq]
    by_cases hex : ∃ k : Fin 8, supportZeroList k = x
    · obtain ⟨k, rfl⟩ := hex
      have hval : signedOnSupport supportZeroList m₀ (supportZeroList k) =
          if m₀.val.testBit k.val then -1 else 1 := by
        unfold signedOnSupport
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'
          have hne : supportZeroList k' ≠ supportZeroList k := fun h => hk' (hinj0 h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hval, hm0, testBit_pack8Nat]
      rcases hzp z (supportZeroList k) with hz | hz <;>
        rcases hpm0 pi k with hp | hp <;>
        cases s₀ <;> simp [hz, hp]
    · push Not at hex
      have h0 : signedOnSupport supportZeroList m₀ x = 0 := by
        unfold signedOnSupport
        exact Finset.sum_eq_zero fun k _ => by simp [hex k]
      rw [h0, hout0 pi x hex, mul_zero]
  · intro x
    rw [permWiresFast_eq]
    by_cases hex : ∃ k : Fin 8, supportOneList k = x
    · obtain ⟨k, rfl⟩ := hex
      have hval : signedOnSupport supportOneList m₁ (supportOneList k) =
          if m₁.val.testBit k.val then -1 else 1 := by
        unfold signedOnSupport
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'
          have hne : supportOneList k' ≠ supportOneList k := fun h => hk' (hinj1 h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hval, hm1, testBit_pack8Nat]
      rcases hzp z (supportOneList k) with hz | hz <;>
        rcases hpm1 pi k with hp | hp <;>
        cases s₁ <;> simp [hz, hp]
    · push Not at hex
      have h0 : signedOnSupport supportOneList m₁ x = 0 := by
        unfold signedOnSupport
        exact Finset.sum_eq_zero fun k _ => by simp [hex k]
      rw [h0, hout1 pi x hex, mul_zero]

private def minusCountFast (m : ℕ) : ℕ :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
  (if m.testBit 6 then 1 else 0) + (if m.testBit 7 then 1 else 0)

private theorem minusCount_eq_fast (m : Fin 256) : minusCount m = minusCountFast m.val := by
  revert m; decide +kernel

private def perm14 : Fin 8 → Fin 8 := ![2, 3, 0, 1, 6, 7, 4, 5]
private def perm23 : Fin 8 → Fin 8 := ![1, 0, 3, 2, 5, 4, 7, 6]
private def perm12 : Fin 8 → Fin 8 := ![7, 6, 5, 4, 3, 2, 1, 0]

private def fastSingleDot (w1 : Fin 5) (p1 : Bool) (w2 : Fin 5) (p2 : Bool)
    (perm : Fin 8 → Fin 8) (m : ℕ) : ℤ :=
  let t (k : Fin 8) : ℤ :=
    let x := supportZeroList k
    let y := supportZeroList (perm k)
    (if p1 && wireBit x w1 then (-1 : ℤ) else 1) *
    (if p2 && wireBit y w2 then (-1 : ℤ) else 1) *
    (if m.testBit k.val then (-1 : ℤ) else 1) *
    (if m.testBit (perm k).val then (-1 : ℤ) else 1)
  t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7

private def fastSingleOk (m : ℕ) : Bool :=
  decide (fastSingleDot 1 false 4 false perm14 m = 0) &&
  decide (fastSingleDot 1 false 4 true perm14 m = 0) &&
  decide (fastSingleDot 1 true 4 false perm14 m = 0) &&
  decide (fastSingleDot 1 true 4 true perm14 m = 0) &&
  decide (fastSingleDot 2 false 3 false perm23 m = 0) &&
  decide (fastSingleDot 2 false 3 true perm23 m = 0) &&
  decide (fastSingleDot 2 true 3 false perm23 m = 0) &&
  decide (fastSingleDot 2 true 3 true perm23 m = 0)

private def fastCross12Dot (p1 p2 : Bool) (m₀ m₁ : ℕ) : ℤ :=
  let t (k : Fin 8) : ℤ :=
    let x := supportZeroList k
    let y := supportOneList (perm12 k)
    (if p1 && wireBit x 1 then (-1 : ℤ) else 1) *
    (if p2 && wireBit y 2 then (-1 : ℤ) else 1) *
    (if m₀.testBit k.val then (-1 : ℤ) else 1) *
    (if m₁.testBit (perm12 k).val then (-1 : ℤ) else 1)
  t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7

private def fastCross12Ok (m₀ m₁ : ℕ) : Bool :=
  decide (fastCross12Dot false false m₀ m₁ = 0) &&
  decide (fastCross12Dot false true m₀ m₁ = 0) &&
  decide (fastCross12Dot true false m₀ m₁ = 0) &&
  decide (fastCross12Dot true true m₀ m₁ = 0)

private def eq6OrbitList : List (ℕ × ℕ) :=
  (List.finRange 4).flatMap fun pi =>
    (List.finRange 32).flatMap fun z =>
      ([false, true] : List Bool).flatMap fun s0 =>
        ([false, true] : List Bool).map fun s1 =>
          gaugeMaskNat pi z s0 s1

/-- **Sign-pattern and gauge-orbit uniqueness (`c008`)**:
For EVERY pair of `±1` sign assignments `(m₀, m₁) : Fin 256 × Fin 256` on
`(supportZero, supportOne)` whose 32 single-qubit error states are mutually orthogonal:
1. `(minusCount m₀, minusCount m₁)` is one of `(2, 4), (4, 2), (4, 6), (6, 4)` — i.e., up to
   overall global sign of each logical codeword (`2 ↔ 6`), one logical state ALWAYS has
   2 minus signs and the other ALWAYS has 4 minus signs!
2. `(m₀, m₁)` lies in the exact gauge orbit of Eq. (6) generated by a wire permutation
   `σ : Equiv.Perm (Fin 5)`, a coordinated Z-flip mask `z : Fin 32`, and independent logical
   global signs `s₀, s₁ : Bool`! -/
theorem sign_pattern_and_gauge_uniqueness (m₀ m₁ : Fin 256)
    (hvalid : IsValidCodePair m₀ m₁ = true) :
    ((minusCount m₀ = 2 ∧ minusCount m₁ = 4) ∨
     (minusCount m₀ = 4 ∧ minusCount m₁ = 2) ∨
     (minusCount m₀ = 4 ∧ minusCount m₁ = 6) ∨
     (minusCount m₀ = 6 ∧ minusCount m₁ = 4)) ∧
    InEq6GaugeOrbit m₀ m₁ := by
  have hvalid_parts :
      IsValidSingleSign supportZeroList m₀ = true ∧
      IsValidSingleSign supportOneList m₁ = true ∧
      ∀ i j : Fin 16,
        intInner (intError (all16Errors i).1 (all16Errors i).2.1 (all16Errors i).2.2
            (signedOnSupport supportZeroList m₀))
          (intError (all16Errors j).1 (all16Errors j).2.1 (all16Errors j).2.2
            (signedOnSupport supportOneList m₁)) = 0 := by
    simp only [IsValidCodePair, Bool.and_eq_true] at hvalid
    refine ⟨hvalid.1.1, hvalid.1.2, fun i j => ?_⟩
    have hi := List.all_eq_true.mp hvalid.2 i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    exact of_decide_eq_true hj
  have hsingle0 : ∀ i j : Fin 16, i.val < j.val →
      intInner (intError (all16Errors i).1 (all16Errors i).2.1 (all16Errors i).2.2
          (signedOnSupport supportZeroList m₀))
        (intError (all16Errors j).1 (all16Errors j).2.1 (all16Errors j).2.2
          (signedOnSupport supportZeroList m₀)) = 0 := by
    intro i j hij
    have hi := List.all_eq_true.mp hvalid_parts.1 i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    simp only [hij, ↓reduceIte] at hj
    exact of_decide_eq_true hj
  have hcross := hvalid_parts.2.2
  have hinj0 : Function.Injective supportZeroList := by decide +kernel
  have hinj1 : Function.Injective supportOneList := by decide +kernel
  have hzero_val : ∀ k : Fin 8,
      signedOnSupport supportZeroList m₀ (supportZeroList k) =
        if m₀.val.testBit k.val then -1 else 1 := by
    intro k; unfold signedOnSupport
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      have hne : supportZeroList k' ≠ supportZeroList k := fun h => hk' (hinj0 h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hone_val : ∀ k : Fin 8,
      signedOnSupport supportOneList m₁ (supportOneList k) =
        if m₁.val.testBit k.val then -1 else 1 := by
    intro k; unfold signedOnSupport
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      have hne : supportOneList k' ≠ supportOneList k := fun h => hk' (hinj1 h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hzero_out : ∀ x : Fin 32, (∀ k : Fin 8, supportZeroList k ≠ x) →
      signedOnSupport supportZeroList m₀ x = 0 := by
    intro x hx; unfold signedOnSupport
    exact Finset.sum_eq_zero fun k _ => by simp [hx k]
  have hone_out : ∀ x : Fin 32, (∀ k : Fin 8, supportOneList k ≠ x) →
      signedOnSupport supportOneList m₁ x = 0 := by
    intro x hx; unfold signedOnSupport
    exact Finset.sum_eq_zero fun k _ => by simp [hx k]
  -- Helper: reduce intInner of two bit-flip errors with support bijection to an 8-term Fin 8 sum
  have hsingle_dot : ∀ (w1 : Fin 5) (p1 : Bool) (w2 : Fin 5) (p2 : Bool) (perm : Fin 8 → Fin 8),
      (∀ k : Fin 8, flipWire (flipWire (supportZeroList k) w1) w2 = supportZeroList (perm k)) →
      intInner (intError w1 true p1 (signedOnSupport supportZeroList m₀))
        (intError w2 true p2 (signedOnSupport supportZeroList m₀)) =
      fastSingleDot w1 p1 w2 p2 perm m₀.val := by
    intro w1 p1 w2 p2 perm hperm
    have hflip_inv : ∀ (x : Fin 32) (w : Fin 5), flipWire (flipWire x w) w = x := by
      decide +kernel
    have hbij : Function.Injective (fun k : Fin 8 => flipWire (supportZeroList k) w1) := by
      intro a b h
      have := congrArg (fun z => flipWire z w1) h
      rw [hflip_inv, hflip_inv] at this
      exact hinj0 this
    unfold intInner intError
    simp only [↓reduceIte]
    have hsum_eq :
        (∑ x : Fin 32,
          (if p1 && wireBit (flipWire x w1) w1 then -signedOnSupport supportZeroList m₀ (flipWire x w1)
            else signedOnSupport supportZeroList m₀ (flipWire x w1)) *
          (if p2 && wireBit (flipWire x w2) w2 then -signedOnSupport supportZeroList m₀ (flipWire x w2)
            else signedOnSupport supportZeroList m₀ (flipWire x w2))) =
        ∑ k : Fin 8,
          (if p1 && wireBit (supportZeroList k) w1 then -signedOnSupport supportZeroList m₀ (supportZeroList k)
            else signedOnSupport supportZeroList m₀ (supportZeroList k)) *
          (if p2 && wireBit (supportZeroList (perm k)) w2 then -signedOnSupport supportZeroList m₀ (supportZeroList (perm k))
            else signedOnSupport supportZeroList m₀ (supportZeroList (perm k))) := by
      have hrew : (∑ k : Fin 8,
          (if p1 && wireBit (supportZeroList k) w1 then -signedOnSupport supportZeroList m₀ (supportZeroList k)
            else signedOnSupport supportZeroList m₀ (supportZeroList k)) *
          (if p2 && wireBit (supportZeroList (perm k)) w2 then -signedOnSupport supportZeroList m₀ (supportZeroList (perm k))
            else signedOnSupport supportZeroList m₀ (supportZeroList (perm k)))) =
          ∑ k : Fin 8,
          (if p1 && wireBit (flipWire (flipWire (supportZeroList k) w1) w1) w1 then
              -signedOnSupport supportZeroList m₀ (flipWire (flipWire (supportZeroList k) w1) w1)
            else signedOnSupport supportZeroList m₀ (flipWire (flipWire (supportZeroList k) w1) w1)) *
          (if p2 && wireBit (flipWire (flipWire (supportZeroList k) w1) w2) w2 then
              -signedOnSupport supportZeroList m₀ (flipWire (flipWire (supportZeroList k) w1) w2)
            else signedOnSupport supportZeroList m₀ (flipWire (flipWire (supportZeroList k) w1) w2)) := by
        refine Finset.sum_congr rfl fun k _ => by rw [hflip_inv, hperm k]
      have himg := Finset.sum_image
        (f := fun x : Fin 32 =>
          (if p1 && wireBit (flipWire x w1) w1 then -signedOnSupport supportZeroList m₀ (flipWire x w1)
            else signedOnSupport supportZeroList m₀ (flipWire x w1)) *
          (if p2 && wireBit (flipWire x w2) w2 then -signedOnSupport supportZeroList m₀ (flipWire x w2)
            else signedOnSupport supportZeroList m₀ (flipWire x w2)))
        (g := fun k : Fin 8 => flipWire (supportZeroList k) w1)
        (s := Finset.univ)
        (fun a _ b _ h => hbij h)
      rw [hrew, ← himg]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have hnot : ∀ k : Fin 8, supportZeroList k ≠ flipWire x w1 := by
        intro k hk
        apply hx
        refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
        rw [hk, hflip_inv]
      rw [hzero_out (flipWire x w1) hnot]
      split_ifs <;> simp
    rw [hsum_eq, Fin.sum_univ_eight]
    unfold fastSingleDot
    have hterm : ∀ k : Fin 8,
        (if p1 && wireBit (supportZeroList k) w1 then -signedOnSupport supportZeroList m₀ (supportZeroList k)
          else signedOnSupport supportZeroList m₀ (supportZeroList k)) *
        (if p2 && wireBit (supportZeroList (perm k)) w2 then -signedOnSupport supportZeroList m₀ (supportZeroList (perm k))
          else signedOnSupport supportZeroList m₀ (supportZeroList (perm k))) =
        (if p1 && wireBit (supportZeroList k) w1 then (-1 : ℤ) else 1) *
        (if p2 && wireBit (supportZeroList (perm k)) w2 then (-1 : ℤ) else 1) *
        (if m₀.val.testBit k.val then (-1 : ℤ) else 1) *
        (if m₀.val.testBit (perm k).val then (-1 : ℤ) else 1) := by
      intro k
      rw [hzero_val k, hzero_val (perm k)]
      cases p1 && wireBit (supportZeroList k) w1 <;>
        cases p2 && wireBit (supportZeroList (perm k)) w2 <;>
        cases m₀.val.testBit k.val <;> cases m₀.val.testBit (perm k).val <;> decide
    simp only [hterm]
  have hsingle_ok : fastSingleOk m₀.val = true := by
    have hp14 : ∀ k : Fin 8, flipWire (flipWire (supportZeroList k) 1) 4 = supportZeroList (perm14 k) := by
      decide +kernel
    have hp23 : ∀ k : Fin 8, flipWire (flipWire (supportZeroList k) 2) 3 = supportZeroList (perm23 k) := by
      decide +kernel
    have hcomm : ∀ u v : IntState, intInner u v = intInner v u := fun u v =>
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    have h01 : fastSingleDot 1 false 4 false perm14 m₀.val = 0 := by
      rw [← hsingle_dot 1 false 4 false perm14 hp14]
      exact hsingle0 3 7 (by decide)
    have h02 : fastSingleDot 1 false 4 true perm14 m₀.val = 0 := by
      rw [← hsingle_dot 1 false 4 true perm14 hp14, hcomm]
      exact hsingle0 2 3 (by decide)
    have h03 : fastSingleDot 1 true 4 false perm14 m₀.val = 0 := by
      rw [← hsingle_dot 1 true 4 false perm14 hp14]
      exact hsingle0 6 7 (by decide)
    have h04 : fastSingleDot 1 true 4 true perm14 m₀.val = 0 := by
      rw [← hsingle_dot 1 true 4 true perm14 hp14, hcomm]
      exact hsingle0 2 6 (by decide)
    have h05 : fastSingleDot 2 false 3 false perm23 m₀.val = 0 := by
      rw [← hsingle_dot 2 false 3 false perm23 hp23]
      exact hsingle0 12 13 (by decide)
    have h06 : fastSingleDot 2 false 3 true perm23 m₀.val = 0 := by
      rw [← hsingle_dot 2 false 3 true perm23 hp23]
      exact hsingle0 12 15 (by decide)
    have h07 : fastSingleDot 2 true 3 false perm23 m₀.val = 0 := by
      rw [← hsingle_dot 2 true 3 false perm23 hp23]
      exact hsingle0 1 13 (by decide)
    have h08 : fastSingleDot 2 true 3 true perm23 m₀.val = 0 := by
      rw [← hsingle_dot 2 true 3 true perm23 hp23]
      exact hsingle0 1 15 (by decide)
    simp [fastSingleOk, h01, h02, h03, h04, h05, h06, h07, h08]
  -- Step 1: The XOR mask d = m₀ ^^^ m₁ between paired positions (x, x ^^^ 16) is restricted to {102, 153, 105, 150}!
  have hd_four :
      m₁.val = m₀.val ^^^ 102 ∨ m₁.val = m₀.val ^^^ 153 ∨
      m₁.val = m₀.val ^^^ 105 ∨ m₁.val = m₀.val ^^^ 150 := by
    let d : Fin 256 := ⟨m₀.val ^^^ m₁.val, Nat.xor_lt_two_pow (n := 8) m₀.isLt m₁.isLt⟩
    have hrel : ∀ (i j : Fin 16),
        (all16Errors i).1 = 0 → (all16Errors i).2.1 = true →
        (all16Errors j).2.1 = false →
        intInner (intError 0 true (all16Errors i).2.2 (signedOnSupport supportZeroList m₀))
          (intError (all16Errors j).1 false (all16Errors j).2.2 (signedOnSupport supportOneList m₁)) =
        ∑ k : Fin 8,
          (if (all16Errors i).2.2 && wireBit (supportZeroList k) 0 then (-1 : ℤ) else 1) *
          (if (all16Errors j).2.2 && wireBit (supportOneList k) (all16Errors j).1 then (-1 : ℤ) else 1) *
          (if d.val.testBit k.val then (-1 : ℤ) else 1) := by
      intro i j hi1 hi2 hj2
      have hpair : ∀ k : Fin 8, flipWire (supportOneList k) 0 = supportZeroList k := by
        decide +kernel
      have hsign : ∀ (k : Fin 8),
          (if m₀.val.testBit k.val then (-1 : ℤ) else 1) *
          (if m₁.val.testBit k.val then (-1 : ℤ) else 1) =
          (if d.val.testBit k.val then (-1 : ℤ) else 1) := by
        intro k
        change (if m₀.val.testBit k.val then (-1 : ℤ) else 1) *
          (if m₁.val.testBit k.val then (-1 : ℤ) else 1) =
          if (m₀.val ^^^ m₁.val).testBit k.val then (-1 : ℤ) else 1
        rw [Nat.testBit_xor]
        cases m₀.val.testBit k.val <;> cases m₁.val.testBit k.val <;> decide
      unfold intInner intError
      simp only [↓reduceIte, Bool.false_eq_true]
      have hsum_eq :
          (∑ x : Fin 32,
            (if (all16Errors i).2.2 && wireBit (flipWire x 0) 0 then
                -signedOnSupport supportZeroList m₀ (flipWire x 0)
              else signedOnSupport supportZeroList m₀ (flipWire x 0)) *
            (if (all16Errors j).2.2 && wireBit x (all16Errors j).1 then
                -signedOnSupport supportOneList m₁ x
              else signedOnSupport supportOneList m₁ x)) =
          ∑ k : Fin 8,
            (if (all16Errors i).2.2 && wireBit (flipWire (supportOneList k) 0) 0 then
                -signedOnSupport supportZeroList m₀ (flipWire (supportOneList k) 0)
              else signedOnSupport supportZeroList m₀ (flipWire (supportOneList k) 0)) *
            (if (all16Errors j).2.2 && wireBit (supportOneList k) (all16Errors j).1 then
                -signedOnSupport supportOneList m₁ (supportOneList k)
              else signedOnSupport supportOneList m₁ (supportOneList k)) := by
        have himg := Finset.sum_image
          (f := fun x : Fin 32 =>
            (if (all16Errors i).2.2 && wireBit (flipWire x 0) 0 then
                -signedOnSupport supportZeroList m₀ (flipWire x 0)
              else signedOnSupport supportZeroList m₀ (flipWire x 0)) *
            (if (all16Errors j).2.2 && wireBit x (all16Errors j).1 then
                -signedOnSupport supportOneList m₁ x
              else signedOnSupport supportOneList m₁ x))
          (g := supportOneList)
          (s := Finset.univ)
          (fun a _ b _ h => hinj1 h)
        rw [← himg]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        have hnot : ∀ k : Fin 8, supportOneList k ≠ x := by
          intro k hk; exact hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
        rw [hone_out x hnot]
        split_ifs <;> simp
      rw [hsum_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hpair k, hzero_val k, hone_val k, ← hsign k]
      cases (all16Errors i).2.2 && wireBit (supportZeroList k) 0 <;>
        cases (all16Errors j).2.2 && wireBit (supportOneList k) (all16Errors j).1 <;>
        cases m₀.val.testBit k.val <;> cases m₁.val.testBit k.val <;> decide
    have hd_cond : ∀ (i : Fin 16), i ∈ ({11, 14} : List (Fin 16)) →
        ∀ (j : Fin 16), j ∈ ({0, 8, 9, 4, 10, 5} : List (Fin 16)) →
        (∑ k : Fin 8,
          (if (all16Errors i).2.2 && wireBit (supportZeroList k) 0 then (-1 : ℤ) else 1) *
          (if (all16Errors j).2.2 && wireBit (supportOneList k) (all16Errors j).1 then (-1 : ℤ) else 1) *
          (if d.val.testBit k.val then (-1 : ℤ) else 1)) = 0 := by
      intro i hi j hj
      have hi1 : (all16Errors i).1 = 0 ∧ (all16Errors i).2.1 = true := by
        revert hi; fin_cases i <;> decide
      have hj2 : (all16Errors j).2.1 = false := by
        revert hj; fin_cases j <;> decide
      have hc := hcross i j
      rw [hi1.1, hi1.2, hj2] at hc
      rw [← hrel i j hi1.1 hi1.2 hj2]
      exact hc
    have hd_classify : ∀ q : Fin 256,
        (([11, 14] : List (Fin 16)).all fun i =>
          ([0, 8, 9, 4, 10, 5] : List (Fin 16)).all fun j =>
            let term (k : Fin 8) : ℤ :=
              (if (all16Errors i).2.2 && wireBit (supportZeroList k) 0 then (-1 : ℤ) else 1) *
              (if (all16Errors j).2.2 && wireBit (supportOneList k) (all16Errors j).1 then (-1 : ℤ) else 1) *
              (if q.val.testBit k.val then (-1 : ℤ) else 1)
            decide (term 0 + term 1 + term 2 + term 3 + term 4 + term 5 + term 6 + term 7 = 0)) = true →
        q.val = 102 ∨ q.val = 153 ∨ q.val = 105 ∨ q.val = 150 := by
      decide +kernel
    have hdb :
        (([11, 14] : List (Fin 16)).all fun i =>
          ([0, 8, 9, 4, 10, 5] : List (Fin 16)).all fun j =>
            let term (k : Fin 8) : ℤ :=
              (if (all16Errors i).2.2 && wireBit (supportZeroList k) 0 then (-1 : ℤ) else 1) *
              (if (all16Errors j).2.2 && wireBit (supportOneList k) (all16Errors j).1 then (-1 : ℤ) else 1) *
              (if d.val.testBit k.val then (-1 : ℤ) else 1)
            decide (term 0 + term 1 + term 2 + term 3 + term 4 + term 5 + term 6 + term 7 = 0)) = true := by
      rw [List.all_eq_true]
      intro i hi
      rw [List.all_eq_true]
      intro j hj
      have hc := hd_cond i hi j hj
      rw [Fin.sum_univ_eight] at hc
      exact decide_eq_true hc
    have hdv := hd_classify d hdb
    have hxor_inv : m₁.val = m₀.val ^^^ d.val := by
      simp only [d, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rcases hdv with h | h | h | h <;> rw [h] at hxor_inv <;> simp [hxor_inv]
  -- Step 2: Extract the 4 wire-(1,2) cross-orthogonalities cutting 256 -> 128 pairs!
  have hcross12_ok : fastCross12Ok m₀.val m₁.val = true := by
    have hp12 : ∀ k : Fin 8, flipWire (flipWire (supportZeroList k) 1) 2 = supportOneList (perm12 k) := by
      decide +kernel
    have hflip_inv : ∀ (x : Fin 32) (w : Fin 5), flipWire (flipWire x w) w = x := by
      decide +kernel
    have hbij : Function.Injective (fun k : Fin 8 => flipWire (supportZeroList k) 1) := by
      intro a b h
      have := congrArg (fun z => flipWire z 1) h
      rw [hflip_inv, hflip_inv] at this
      exact hinj0 this
    have hcdot : ∀ p1 p2 : Bool,
        intInner (intError 1 true p1 (signedOnSupport supportZeroList m₀))
          (intError 2 true p2 (signedOnSupport supportOneList m₁)) =
        fastCross12Dot p1 p2 m₀.val m₁.val := by
      intro p1 p2
      unfold intInner intError
      simp only [↓reduceIte]
      have hsum_eq :
          (∑ x : Fin 32,
            (if p1 && wireBit (flipWire x 1) 1 then -signedOnSupport supportZeroList m₀ (flipWire x 1)
              else signedOnSupport supportZeroList m₀ (flipWire x 1)) *
            (if p2 && wireBit (flipWire x 2) 2 then -signedOnSupport supportOneList m₁ (flipWire x 2)
              else signedOnSupport supportOneList m₁ (flipWire x 2))) =
          ∑ k : Fin 8,
            (if p1 && wireBit (supportZeroList k) 1 then -signedOnSupport supportZeroList m₀ (supportZeroList k)
              else signedOnSupport supportZeroList m₀ (supportZeroList k)) *
            (if p2 && wireBit (supportOneList (perm12 k)) 2 then -signedOnSupport supportOneList m₁ (supportOneList (perm12 k))
              else signedOnSupport supportOneList m₁ (supportOneList (perm12 k))) := by
        have hrew : (∑ k : Fin 8,
            (if p1 && wireBit (supportZeroList k) 1 then -signedOnSupport supportZeroList m₀ (supportZeroList k)
              else signedOnSupport supportZeroList m₀ (supportZeroList k)) *
            (if p2 && wireBit (supportOneList (perm12 k)) 2 then -signedOnSupport supportOneList m₁ (supportOneList (perm12 k))
              else signedOnSupport supportOneList m₁ (supportOneList (perm12 k)))) =
            ∑ k : Fin 8,
            (if p1 && wireBit (flipWire (flipWire (supportZeroList k) 1) 1) 1 then
                -signedOnSupport supportZeroList m₀ (flipWire (flipWire (supportZeroList k) 1) 1)
              else signedOnSupport supportZeroList m₀ (flipWire (flipWire (supportZeroList k) 1) 1)) *
            (if p2 && wireBit (flipWire (flipWire (supportZeroList k) 1) 2) 2 then
                -signedOnSupport supportOneList m₁ (flipWire (flipWire (supportZeroList k) 1) 2)
              else signedOnSupport supportOneList m₁ (flipWire (flipWire (supportZeroList k) 1) 2)) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hflip_inv, hp12 k]
        have himg := Finset.sum_image
          (f := fun x : Fin 32 =>
            (if p1 && wireBit (flipWire x 1) 1 then -signedOnSupport supportZeroList m₀ (flipWire x 1)
              else signedOnSupport supportZeroList m₀ (flipWire x 1)) *
            (if p2 && wireBit (flipWire x 2) 2 then -signedOnSupport supportOneList m₁ (flipWire x 2)
              else signedOnSupport supportOneList m₁ (flipWire x 2)))
          (g := fun k : Fin 8 => flipWire (supportZeroList k) 1)
          (s := Finset.univ)
          (fun a _ b _ h => hbij h)
        rw [hrew, ← himg]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        have hnot : ∀ k : Fin 8, supportZeroList k ≠ flipWire x 1 := by
          intro k hk
          apply hx
          refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
          rw [hk, hflip_inv]
        rw [hzero_out (flipWire x 1) hnot]
        split_ifs <;> simp
      rw [hsum_eq, Fin.sum_univ_eight]
      unfold fastCross12Dot
      have hterm : ∀ k : Fin 8,
          (if p1 && wireBit (supportZeroList k) 1 then -signedOnSupport supportZeroList m₀ (supportZeroList k)
            else signedOnSupport supportZeroList m₀ (supportZeroList k)) *
          (if p2 && wireBit (supportOneList (perm12 k)) 2 then -signedOnSupport supportOneList m₁ (supportOneList (perm12 k))
            else signedOnSupport supportOneList m₁ (supportOneList (perm12 k))) =
          (if p1 && wireBit (supportZeroList k) 1 then (-1 : ℤ) else 1) *
          (if p2 && wireBit (supportOneList (perm12 k)) 2 then (-1 : ℤ) else 1) *
          (if m₀.val.testBit k.val then (-1 : ℤ) else 1) *
          (if m₁.val.testBit (perm12 k).val then (-1 : ℤ) else 1) := by
        intro k
        rw [hzero_val k, hone_val (perm12 k)]
        cases p1 && wireBit (supportZeroList k) 1 <;>
          cases p2 && wireBit (supportOneList (perm12 k)) 2 <;>
          cases m₀.val.testBit k.val <;> cases m₁.val.testBit (perm12 k).val <;> decide
      simp only [hterm]
    have hc1 : fastCross12Dot false false m₀.val m₁.val = 0 := by
      rw [← hcdot false false]; exact hcross 3 12
    have hc2 : fastCross12Dot false true m₀.val m₁.val = 0 := by
      rw [← hcdot false true]; exact hcross 3 1
    have hc3 : fastCross12Dot true false m₀.val m₁.val = 0 := by
      rw [← hcdot true false]; exact hcross 6 12
    have hc4 : fastCross12Dot true true m₀.val m₁.val = 0 := by
      rw [← hcdot true true]; exact hcross 6 1
    simp [fastCross12Ok, hc1, hc2, hc3, hc4]
  -- Step 3: Fast kernel check (zero Finset!) on the 64 × 4 = 256 candidates -> exact 128 orbit pairs!
  have h128 : ∀ (a : Fin 256) (d : ℕ),
      d ∈ ([102, 153, 105, 150] : List ℕ) →
      fastSingleOk a.val = true →
      fastCross12Ok a.val (a.val ^^^ d) = true →
      ((minusCountFast a.val = 2 ∧ minusCountFast (a.val ^^^ d) = 4) ∨
       (minusCountFast a.val = 4 ∧ minusCountFast (a.val ^^^ d) = 2) ∨
       (minusCountFast a.val = 4 ∧ minusCountFast (a.val ^^^ d) = 6) ∨
       (minusCountFast a.val = 6 ∧ minusCountFast (a.val ^^^ d) = 4)) ∧
      (a.val, a.val ^^^ d) ∈ eq6OrbitList := by
    decide +kernel
  have hres :
      ((minusCountFast m₀.val = 2 ∧ minusCountFast m₁.val = 4) ∨
       (minusCountFast m₀.val = 4 ∧ minusCountFast m₁.val = 2) ∨
       (minusCountFast m₀.val = 4 ∧ minusCountFast m₁.val = 6) ∨
       (minusCountFast m₀.val = 6 ∧ minusCountFast m₁.val = 4)) ∧
      (m₀.val, m₁.val) ∈ eq6OrbitList := by
    rcases hd_four with h | h | h | h
    · rw [h] at hcross12_ok ⊢; exact h128 m₀ 102 (by simp) hsingle_ok hcross12_ok
    · rw [h] at hcross12_ok ⊢; exact h128 m₀ 153 (by simp) hsingle_ok hcross12_ok
    · rw [h] at hcross12_ok ⊢; exact h128 m₀ 105 (by simp) hsingle_ok hcross12_ok
    · rw [h] at hcross12_ok ⊢; exact h128 m₀ 150 (by simp) hsingle_ok hcross12_ok
  refine ⟨?_, ?_⟩
  · simpa only [minusCount_eq_fast] using hres.1
  · have hmem := hres.2
    simp only [eq6OrbitList, List.mem_flatMap, List.mem_map] at hmem
    obtain ⟨pi, _, z, _, s0, _, s1, _, heq⟩ := hmem
    exact gaugeMaskNat_in_orbit pi z s0 s1 m₀ m₁ heq

/-! ## Section 5: Normalized unitary Fig. 1a/1b circuit, Eq. (6) Bell presentation, and
exact CPTP physical channel recovery (`c001`, `c007`, `c010`) -/

/-- Exact normalized `32 × 32` Hadamard gate `H_w` on wire `w : Fin 5`. -/
noncomputable def uHadamard (w : Fin 5) : Matrix (Fin 32) (Fin 32) ℂ :=
  Matrix.of fun i j =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((if j = i then (if wireBit i w then (-1 : ℂ) else 1) else 0) +
       (if j = flipWire i w then 1 else 0))

/-- Exact `32 × 32` CNOT gate with control `c` and target `t`. -/
def uCnot (c t : Fin 5) : Matrix (Fin 32) (Fin 32) ℂ :=
  Matrix.of fun i j =>
    if j = (if wireBit i c then flipWire i t else i) then 1 else 0

/-- Exact `32 × 32` diagonal conditional phase-`π` gate. -/
def uPhase (controls : List (Fin 5 × Bool)) : Matrix (Fin 32) (Fin 32) ℂ :=
  Matrix.of fun i j =>
    if i = j then
      if controls.all (fun (w, b) => wireBit i w == b) then -1 else 1
    else 0

/-- Exact `32 × 32` single-wire Pauli operator `X^b Z^s` on wire `w : Fin 5`. -/
def uError (w : Fin 5) (b s : Bool) : Matrix (Fin 32) (Fin 32) ℂ :=
  Matrix.of fun i j =>
    let k := if b then flipWire i w else i
    if j = k then (if s && wireBit k w then -1 else 1) else 0

theorem uHadamard_mulVec (w : Fin 5) (v : Fin 32 → ℂ) (i : Fin 32) :
    (uHadamard w *ᵥ v) i =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((if wireBit i w then -v i else v i) + v (flipWire i w)) := by
  simp only [uHadamard, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_add, add_mul,
    Finset.sum_add_distrib]
  have h1 : (∑ j : Fin 32, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (if j = i then (if wireBit i w then (-1 : ℂ) else 1) else 0) * v j) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if wireBit i w then -v i else v i) := by
    rw [Finset.sum_eq_single i]
    · cases wireBit i w <;> simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ j : Fin 32, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (if j = flipWire i w then (1 : ℂ) else 0) * v j) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * v (flipWire i w) := by
    rw [Finset.sum_eq_single (flipWire i w)]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  rw [h1, h2, ← mul_add]

theorem uCnot_mulVec (c t : Fin 5) (v : Fin 32 → ℂ) (i : Fin 32) :
    (uCnot c t *ᵥ v) i = v (if wireBit i c then flipWire i t else i) := by
  simp only [uCnot, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (if wireBit i c then flipWire i t else i)]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem uPhase_mulVec (controls : List (Fin 5 × Bool)) (v : Fin 32 → ℂ) (i : Fin 32) :
    (uPhase controls *ᵥ v) i =
      if controls.all (fun (w, b) => wireBit i w == b) then -v i else v i := by
  simp only [uPhase, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]; split_ifs <;> simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem uError_mulVec (w : Fin 5) (b s : Bool) (v : Fin 32 → ℂ) (i : Fin 32) :
    (uError w b s *ᵥ v) i =
      let k := if b then flipWire i w else i
      if s && wireBit k w then -v k else v k := by
  simp only [uError, Matrix.mulVec, dotProduct, Matrix.of_apply]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · cases s && wireBit i w <;> simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single (flipWire i w)]
    · cases s && wireBit (flipWire i w) w <;> simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Every single-wire Hadamard gate is Hermitian and unitary. -/
theorem uHadamard_hermitian_and_unitary (w : Fin 5) :
    (uHadamard w)ᴴ = uHadamard w ∧ (uHadamard w)ᴴ * uHadamard w = 1 := by
  have hflip_inv : ∀ i : Fin 32, flipWire (flipWire i w) w = i := by
    revert w; decide +kernel
  have hflip_ne : ∀ i : Fin 32, flipWire i w ≠ i := by
    revert w; decide +kernel
  have hflip_bit : ∀ i : Fin 32, wireBit (flipWire i w) w = !wireBit i w := by
    revert w; decide +kernel
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hherm : (uHadamard w)ᴴ = uHadamard w := by
    ext i j
    simp only [Matrix.conjTranspose_apply, uHadamard, Matrix.of_apply, star_mul', star_add,
      Complex.star_def, Complex.conj_ofReal]
    have hiff : i = flipWire j w ↔ j = flipWire i w := by
      constructor <;> intro h <;> rw [h, hflip_inv]
    by_cases hij : i = j
    · subst hij
      have h1 : (if i = flipWire i w then (1 : ℂ) else 0) = 0 := by
        simp [Ne.symm (hflip_ne i)]
      simp only [↓reduceIte, h1, add_zero, map_zero]
      cases wireBit i w <;> simp
    · by_cases hf : j = flipWire i w
      · have hf' : i = flipWire j w := hiff.mpr hf
        have h1 : (if i = flipWire j w then (1 : ℂ) else 0) = 1 := by simp [hf']
        have h2 : (if j = flipWire i w then (1 : ℂ) else 0) = 1 := by simp [hf]
        simp [hij, Ne.symm hij, h1, h2]
      · have hf' : i ≠ flipWire j w := fun h => hf (hiff.mp h)
        simp [hij, Ne.symm hij, hf, hf']
  refine ⟨hherm, ?_⟩
  rw [hherm]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hlin : (∑ k : Fin 32, uHadamard w i k * uHadamard w k j) =
      (uHadamard w *ᵥ (fun k => uHadamard w k j)) i := rfl
  rw [hlin, uHadamard_mulVec]
  simp only [uHadamard, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have h1 : (if i = flipWire i w then (1 : ℂ) else 0) = 0 := by simp [Ne.symm (hflip_ne i)]
    have h2 : (if i = flipWire (flipWire i w) w then (1 : ℂ) else 0) = 1 := by rw [hflip_inv]; simp
    have h3 : (if i = flipWire i w then (if wireBit (flipWire i w) w then (-1 : ℂ) else 1) else 0) = 0 := by
      simp [Ne.symm (hflip_ne i)]
    simp only [↓reduceIte, h1, h2, h3, add_zero, zero_add]
    cases wireBit i w <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_inv]
      ring_nf; simp only [hsq]; ring
  · by_cases hf : j = flipWire i w
    · subst hf
      have h1 : (if flipWire i w = i then (if wireBit i w then (-1 : ℂ) else 1) else 0) = 0 := by
        simp [hflip_ne i]
      have h2 : (if flipWire i w = flipWire (flipWire i w) w then (1 : ℂ) else 0) = 0 := by
        rw [hflip_inv]; simp [hflip_ne i]
      simp only [hij, ↓reduceIte, h1, h2, hflip_bit, add_zero, zero_add]
      cases wireBit i w <;> simp
    · have hf2 : j ≠ flipWire (flipWire i w) w := by rw [hflip_inv]; exact Ne.symm hij
      simp [hij, Ne.symm hij, hf, hf2]

/-- Every CNOT (`c ≠ t`) is Hermitian and unitary. -/
theorem uCnot_hermitian_and_unitary {c t : Fin 5} (hct : c ≠ t) :
    (uCnot c t)ᴴ = uCnot c t ∧ (uCnot c t)ᴴ * uCnot c t = 1 := by
  have hinv : ∀ i : Fin 32,
      (if wireBit (if wireBit i c then flipWire i t else i) c then
        flipWire (if wireBit i c then flipWire i t else i) t
      else (if wireBit i c then flipWire i t else i)) = i := by
    revert c t hct; decide +kernel
  have hiff : ∀ i j : Fin 32,
      i = (if wireBit j c then flipWire j t else j) ↔
      j = (if wireBit i c then flipWire i t else i) := by
    intro i j
    constructor <;> intro h <;> rw [h, hinv]
  have hherm : (uCnot c t)ᴴ = uCnot c t := by
    ext i j
    simp only [Matrix.conjTranspose_apply, uCnot, Matrix.of_apply]
    by_cases h : j = (if wireBit i c then flipWire i t else i)
    · have h1 : (if i = (if wireBit j c then flipWire j t else j) then (1 : ℂ) else 0) = 1 := by
        simp [(hiff i j).mpr h]
      have h2 : (if j = (if wireBit i c then flipWire i t else i) then (1 : ℂ) else 0) = 1 := by
        simp [h]
      simp [h1, h2]
    · have h1 : (if i = (if wireBit j c then flipWire j t else j) then (1 : ℂ) else 0) = 0 := by
        simp [show i ≠ (if wireBit j c then flipWire j t else j) from fun h' => h ((hiff i j).mp h')]
      have h2 : (if j = (if wireBit i c then flipWire i t else i) then (1 : ℂ) else 0) = 0 := by
        simp [h]
      simp [h1, h2]
  refine ⟨hherm, ?_⟩
  rw [hherm]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hlin : (∑ k : Fin 32, uCnot c t i k * uCnot c t k j) =
      (uCnot c t *ᵥ (fun k => uCnot c t k j)) i := rfl
  rw [hlin, uCnot_mulVec]
  simp only [uCnot, Matrix.of_apply, hinv]
  by_cases h : i = j <;> simp [h, Ne.symm]

/-- Every conditional phase-`π` gate is Hermitian and unitary. -/
theorem uPhase_hermitian_and_unitary (controls : List (Fin 5 × Bool)) :
    (uPhase controls)ᴴ = uPhase controls ∧ (uPhase controls)ᴴ * uPhase controls = 1 := by
  have hherm : (uPhase controls)ᴴ = uPhase controls := by
    ext i j
    simp only [Matrix.conjTranspose_apply, uPhase, Matrix.of_apply]
    by_cases h : i = j
    · subst h; split_ifs <;> simp
    · simp [h, Ne.symm h]
  refine ⟨hherm, ?_⟩
  rw [hherm]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hlin : (∑ k : Fin 32, uPhase controls i k * uPhase controls k j) =
      (uPhase controls *ᵥ (fun k => uPhase controls k j)) i := rfl
  rw [hlin, uPhase_mulVec]
  simp only [uPhase, Matrix.of_apply]
  by_cases h : i = j
  · subst h; split_ifs <;> simp
  · simp [h]

/-- The ordered list of 11 normalized unitary gates of Fig. 1a. -/
noncomputable def encoderUnitaryList : List (Matrix (Fin 32) (Fin 32) ℂ) :=
  [uHadamard 0, uHadamard 1, uHadamard 3,
   uPhase [(1, true), (2, true), (3, true)],
   uPhase [(1, false), (2, true), (3, false)],
   uCnot 2 4, uCnot 0 2, uCnot 0 4, uCnot 3 2, uCnot 1 4,
   uPhase [(3, true), (4, true)]]

/-- Compose a list of gates in execution order `[G₁, G₂, ..., Gₖ]` as `Gₖ * ... * G₂ * G₁`. -/
def composeGates (gs : List (Matrix (Fin 32) (Fin 32) ℂ)) : Matrix (Fin 32) (Fin 32) ℂ :=
  gs.foldl (fun acc g => g * acc) 1

/-- Exact normalized `32 × 32` Fig. 1a encoding unitary `U_enc`. -/
noncomputable def encoderUnitary : Matrix (Fin 32) (Fin 32) ℂ :=
  composeGates encoderUnitaryList

/-- Exact normalized `32 × 32` Fig. 1b decoding unitary (Fig. 1a run backwards). -/
noncomputable def decoderUnitary : Matrix (Fin 32) (Fin 32) ℂ :=
  composeGates encoderUnitaryList.reverse

theorem composeGates_mulVec (gs : List (Matrix (Fin 32) (Fin 32) ℂ)) (v : Fin 32 → ℂ) :
    composeGates gs *ᵥ v = gs.foldl (fun u g => g *ᵥ u) v := by
  have hgen : ∀ (l : List (Matrix (Fin 32) (Fin 32) ℂ)) (acc : Matrix (Fin 32) (Fin 32) ℂ),
      (l.foldl (fun a g => g * a) acc) *ᵥ v = l.foldl (fun u g => g *ᵥ u) (acc *ᵥ v) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons g rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (g * acc), Matrix.mulVec_mulVec]
  simpa [composeGates, Matrix.one_mulVec] using hgen gs 1

/-- **Fig. 1a/1b unitarity and exact reversal (`c010`)**:
`encoderUnitary` is unitary (`U_encᴴ U_enc = 1`, `U_enc U_encᴴ = 1`), and running the exact
same circuit backwards (`decoderUnitary`, Fig. 1b) equals `encoderUnitaryᴴ`. -/
theorem encoderUnitary_unitary_and_decoder_eq_adjoint :
    encoderUnitaryᴴ * encoderUnitary = 1 ∧
    encoderUnitary * encoderUnitaryᴴ = 1 ∧
    decoderUnitary = encoderUnitaryᴴ := by
  have hall : ∀ g ∈ encoderUnitaryList, gᴴ = g ∧ gᴴ * g = 1 := by
    intro g hg
    simp only [encoderUnitaryList, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact uHadamard_hermitian_and_unitary 0
    · exact uHadamard_hermitian_and_unitary 1
    · exact uHadamard_hermitian_and_unitary 3
    · exact uPhase_hermitian_and_unitary _
    · exact uPhase_hermitian_and_unitary _
    · exact uCnot_hermitian_and_unitary (by decide)
    · exact uCnot_hermitian_and_unitary (by decide)
    · exact uCnot_hermitian_and_unitary (by decide)
    · exact uCnot_hermitian_and_unitary (by decide)
    · exact uCnot_hermitian_and_unitary (by decide)
    · exact uPhase_hermitian_and_unitary _
  have hfold_mul : ∀ (l : List (Matrix (Fin 32) (Fin 32) ℂ)) (A : Matrix (Fin 32) (Fin 32) ℂ),
      l.foldl (fun a g => g * a) A = composeGates l * A := by
    intro l
    induction l with
    | nil => intro A; simp [composeGates]
    | cons g rest ih =>
      intro A
      simp only [composeGates, List.foldl_cons]
      rw [ih (g * A), ih (g * 1), Matrix.mul_one, Matrix.mul_assoc]
  have hcons : ∀ (g : Matrix (Fin 32) (Fin 32) ℂ) (rest : List (Matrix (Fin 32) (Fin 32) ℂ)),
      composeGates (g :: rest) = composeGates rest * g := by
    intro g rest
    simpa [composeGates, List.foldl_cons, Matrix.mul_one] using hfold_mul rest g
  have happend : ∀ (l₁ l₂ : List (Matrix (Fin 32) (Fin 32) ℂ)),
      composeGates (l₁ ++ l₂) = composeGates l₂ * composeGates l₁ := by
    intro l₁ l₂
    simp only [composeGates, List.foldl_append]
    exact hfold_mul l₂ (l₁.foldl (fun a g => g * a) 1)
  have hrev_adj : ∀ l : List (Matrix (Fin 32) (Fin 32) ℂ),
      (∀ g ∈ l, gᴴ = g) → composeGates l.reverse = (composeGates l)ᴴ := by
    intro l
    induction l with
    | nil => intro _; simp [composeGates]
    | cons g rest ih =>
      intro h
      rw [List.reverse_cons, happend, hcons g rest, Matrix.conjTranspose_mul, ih (fun x hx => h x (by simp [hx]))]
      have hsingle : composeGates [g] = g := by simp [composeGates]
      rw [hsingle, h g (by simp)]
  have hunit : ∀ l : List (Matrix (Fin 32) (Fin 32) ℂ),
      (∀ g ∈ l, gᴴ = g ∧ gᴴ * g = 1) →
      (composeGates l)ᴴ * composeGates l = 1 ∧ composeGates l * (composeGates l)ᴴ = 1 := by
    intro l
    induction l with
    | nil => intro _; simp [composeGates]
    | cons g rest ih =>
      intro h
      obtain ⟨hgh, hgu⟩ := h g (by simp)
      obtain ⟨hru1, hru2⟩ := ih (fun x hx => h x (by simp [hx]))
      have hgu2 : g * gᴴ = 1 := by rw [hgh]; simpa [hgh] using hgu
      rw [hcons, Matrix.conjTranspose_mul]
      constructor
      · calc
          gᴴ * (composeGates rest)ᴴ * (composeGates rest * g)
              = gᴴ * ((composeGates rest)ᴴ * composeGates rest) * g := by
                simp only [Matrix.mul_assoc]
          _ = gᴴ * 1 * g := by rw [hru1]
          _ = 1 := by rw [Matrix.mul_one, hgu]
      · calc
          composeGates rest * g * (gᴴ * (composeGates rest)ᴴ)
              = composeGates rest * (g * gᴴ) * (composeGates rest)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = composeGates rest * 1 * (composeGates rest)ᴴ := by rw [hgu2]
          _ = 1 := by rw [Matrix.mul_one, hru2]
  obtain ⟨hu1, hu2⟩ := hunit encoderUnitaryList hall
  exact ⟨hu1, hu2, hrev_adj encoderUnitaryList (fun g hg => (hall g hg).1)⟩

/-- Cast an integer state vector `IntState` to `Fin 32 → ℂ`. -/
def intToC (v : IntState) : Fin 32 → ℂ := fun i => (v i : ℂ)

/-- Standard computational basis vector `|i⟩` in `ℂ³²`. -/
def ket32 (i : Fin 32) : Fin 32 → ℂ := intToC (inputKet i)

/-- Normalized logical codeword `|q_L⟩` from Eq. (6) (`q = false` for `|0_L⟩`, `q = true` for `|1_L⟩`). -/
noncomputable def codeKet (q : Bool) : Fin 32 → ℂ :=
  (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) • intToC (printedCodeword q)

private theorem uHadamard_intToC (w : Fin 5) (v : IntState) :
    uHadamard w *ᵥ intToC v = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • intToC (intHadamard w v) := by
  funext i
  rw [uHadamard_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, intToC, intHadamard]
  cases wireBit i w <;> simp

private theorem uCnot_intToC (c t : Fin 5) (v : IntState) :
    uCnot c t *ᵥ intToC v = intToC (intCnot c t v) := by
  funext i; rw [uCnot_mulVec]; rfl

private theorem uPhase_intToC (controls : List (Fin 5 × Bool)) (v : IntState) :
    uPhase controls *ᵥ intToC v = intToC (intPhase controls v) := by
  funext i
  rw [uPhase_mulVec]
  simp only [intToC, intPhase]
  split_ifs <;> simp

private theorem uError_intToC (w : Fin 5) (b s : Bool) (v : IntState) :
    uError w b s *ᵥ intToC v = intToC (intError w b s v) := by
  funext i
  rw [uError_mulVec]
  simp only [intToC, intError]
  split_ifs <;> simp

private theorem inv_sqrt2_cube :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
      (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  norm_cast
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]
  nlinarith [hsq]

private theorem inv_two_sqrt2_sq :
    (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 8 : ℂ) := by
  norm_cast
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]
  rw [hsq]
  norm_num

private theorem encoderUnitary_intToC (v : IntState) :
    encoderUnitary *ᵥ intToC v =
      (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) • intToC (encoderGates.foldl (fun u g => g u) v) := by
  rw [encoderUnitary, composeGates_mulVec]
  simp only [encoderUnitaryList, encoderGates, List.foldl_cons, List.foldl_nil,
    uHadamard_intToC, Matrix.mulVec_smul, uPhase_intToC, uCnot_intToC, smul_smul]
  rw [inv_sqrt2_cube]

private theorem decoderUnitary_intToC (v : IntState) :
    decoderUnitary *ᵥ intToC v =
      (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) • intToC (encoderGates.reverse.foldl (fun u g => g u) v) := by
  rw [decoderUnitary, composeGates_mulVec]
  simp only [encoderUnitaryList, encoderGates, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil,
    uHadamard_intToC, Matrix.mulVec_smul, uPhase_intToC, uCnot_intToC, smul_smul]
  rw [inv_sqrt2_cube]

/-- **Eq. (6) normalized Bell-state presentation (`c007`)**:
The eight unnormalized three-qubit Bell states `b₁,…,b₈` of p. 3 assemble verbatim into the
exact Eq. (6) codewords `|0_L⟩` and `|1_L⟩`. -/
def bell3 (idx : Fin 8) (t : Fin 8) : ℤ :=
  match idx.val with
  | 0 => (if t.val = 0 then 1 else 0) + (if t.val = 7 then 1 else 0)  -- b1 = |000> + |111>
  | 1 => (if t.val = 0 then 1 else 0) - (if t.val = 7 then 1 else 0)  -- b2 = |000> - |111>
  | 2 => (if t.val = 4 then 1 else 0) + (if t.val = 3 then 1 else 0)  -- b3 = |100> + |011>
  | 3 => (if t.val = 4 then 1 else 0) - (if t.val = 3 then 1 else 0)  -- b4 = |100> - |011>
  | 4 => (if t.val = 2 then 1 else 0) + (if t.val = 5 then 1 else 0)  -- b5 = |010> + |101>
  | 5 => (if t.val = 2 then 1 else 0) - (if t.val = 5 then 1 else 0)  -- b6 = |010> - |101>
  | 6 => (if t.val = 6 then 1 else 0) + (if t.val = 1 then 1 else 0)  -- b7 = |110> + |001>
  | _ => (if t.val = 6 then 1 else 0) - (if t.val = 1 then 1 else 0)  -- b8 = |110> - |001>

/-- **Eq. (6) Bell-state formula (`c007`)**:
`|0_L⟩ = (|b₁⟩|00⟩ - |b₃⟩|11⟩ + |b₇⟩|10⟩ + |b₅⟩|01⟩) / (2√2)` and
`|1_L⟩ = (-|b₂⟩|11⟩ - |b₄⟩|00⟩ + |b₈⟩|01⟩ - |b₆⟩|10⟩) / (2√2)`. -/
theorem eq6_bell_state_presentation :
    (∀ i : Fin 32,
      let hi : Fin 8 := ⟨i.val / 4, by omega⟩
      let lo : ℕ := i.val % 4
      printedCodeword false i =
        (if lo = 0 then bell3 0 hi else 0) -
        (if lo = 3 then bell3 2 hi else 0) +
        (if lo = 2 then bell3 6 hi else 0) +
        (if lo = 1 then bell3 4 hi else 0)) ∧
    (∀ i : Fin 32,
      let hi : Fin 8 := ⟨i.val / 4, by omega⟩
      let lo : ℕ := i.val % 4
      printedCodeword true i =
        -(if lo = 3 then bell3 1 hi else 0) -
        (if lo = 0 then bell3 3 hi else 0) +
        (if lo = 1 then bell3 7 hi else 0) -
        (if lo = 2 then bell3 5 hi else 0)) := by
  decide +kernel

/-- **Fig. 1a exact normalized encoding of arbitrary complex superpositions (`c007`, `c010`)**:
For EVERY `α, β : ℂ`, applying `encoderUnitary` to `|00⟩ ⊗ (α|0⟩ + β|1⟩) ⊗ |00⟩` produces
exact `α|0_L⟩ + β|1_L⟩`. -/
theorem encoderUnitary_arbitrary_superposition (α β : ℂ) :
    encoderUnitary *ᵥ (α • ket32 (withLogical 0 false) + β • ket32 (withLogical 0 true)) =
      α • codeKet false + β • codeKet true := by
  have hbasis : ∀ q : Bool, encoderUnitary *ᵥ ket32 (withLogical 0 q) = codeKet q := by
    intro q
    simp only [ket32, codeKet, encoderUnitary_intToC]
    congr 1
    funext i
    simp [intToC, source_encoder_codewords q i]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hbasis false, hbasis true]

/-- Both Eq. (6) normalized codewords satisfy Eq. (5) for every `k ≠ l` (`c002`). -/
theorem eq6_codewords_satisfy_eq5 (q : Bool) (k l : Fin 5) (hkl : k ≠ l) :
    quadrantSum (codeKet q) k l false false = 1 / 4 ∧
    quadrantSum (codeKet q) k l false true = 1 / 4 ∧
    quadrantSum (codeKet q) k l true false = 1 / 4 ∧
    quadrantSum (codeKet q) k l true true = 1 / 4 := by
  have hval : ∀ (q' : Bool) (x : Fin 32),
      printedCodeword q' x = 0 ∨ printedCodeword q' x = 1 ∨ printedCodeword q' x = -1 := by
    decide +kernel
  have hcnt : ∀ (bk bl : Bool),
      (Finset.univ.filter fun x : Fin 32 =>
        x.val.testBit k.val = bk ∧ x.val.testBit l.val = bl ∧ printedCodeword q x ≠ 0).card = 2 := by
    revert q k l hkl; decide +kernel
  have hnorm : ∀ x : Fin 32,
      Complex.normSq (codeKet q x) = if printedCodeword q x = 0 then 0 else 1 / 8 := by
    intro x
    simp only [codeKet, Pi.smul_apply, smul_eq_mul, intToC, Complex.normSq_mul,
      Complex.normSq_ofReal]
    have hsq : ((2 * Real.sqrt 2)⁻¹ : ℝ) * (2 * Real.sqrt 2)⁻¹ = 1 / 8 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]; rw [h2]; norm_num
    rw [hsq]
    rcases hval q x with h | h | h <;> simp [h]
  have heval : ∀ (bk bl : Bool), quadrantSum (codeKet q) k l bk bl = 1 / 4 := by
    intro bk bl
    unfold quadrantSum
    simp_rw [hnorm]
    have hrew : (∑ x : Fin 32,
        if x.val.testBit k.val = bk ∧ x.val.testBit l.val = bl then
          (if printedCodeword q x = 0 then (0 : ℝ) else 1 / 8)
        else 0) =
        ∑ x : Fin 32,
        if x.val.testBit k.val = bk ∧ x.val.testBit l.val = bl ∧ printedCodeword q x ≠ 0 then
          (1 / 8 : ℝ)
        else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : x.val.testBit k.val = bk ∧ x.val.testBit l.val = bl
      · by_cases h2 : printedCodeword q x = 0 <;> simp [h1, h2]
      · have h1' : ¬ (x.val.testBit k.val = bk ∧ x.val.testBit l.val = bl ∧
            printedCodeword q x ≠ 0) := fun h => h1 ⟨h.1, h.2.1⟩
        simp [h1, h1']
    calc
      (∑ x : Fin 32,
          if x.val.testBit k.val = bk ∧ x.val.testBit l.val = bl then
            if printedCodeword q x = 0 then (0 : ℝ) else 1 / 8
          else 0)
          = ∑ x : Fin 32,
              if x.val.testBit k.val = bk ∧ x.val.testBit l.val = bl ∧ printedCodeword q x ≠ 0 then
                (1 / 8 : ℝ)
              else 0 := hrew
      _ = (Finset.univ.filter fun x : Fin 32 =>
            x.val.testBit k.val = bk ∧ x.val.testBit l.val = bl ∧ printedCodeword q x ≠ 0).card • (1 / 8 : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const]
      _ = 1 / 4 := by rw [hcnt bk bl]; norm_num
  exact ⟨heval false false, heval false true, heval true false, heval true true⟩

/-- All 32 single-qubit error images of `|0_L⟩, |1_L⟩` form an orthonormal basis of `ℂ³²` (`c001`, `c007`). -/
theorem eq6_32_error_states_orthonormal (r₁ r₂ : Fin 16) (q₁ q₂ : Bool) :
    innerC (n := 5)
           (uError (sourceTable r₁).wire (sourceTable r₁).bitFlip (sourceTable r₁).phaseFlip *ᵥ codeKet q₁)
           (uError (sourceTable r₂).wire (sourceTable r₂).bitFlip (sourceTable r₂).phaseFlip *ᵥ codeKet q₂) =
      if r₁ = r₂ ∧ q₁ = q₂ then 1 else 0 := by
  have hint : ∀ (a b : Fin 16) (qa qb : Bool),
      intInner
        (intError (sourceTable a).wire (sourceTable a).bitFlip (sourceTable a).phaseFlip (printedCodeword qa))
        (intError (sourceTable b).wire (sourceTable b).bitFlip (sourceTable b).phaseFlip (printedCodeword qb)) =
      if a = b ∧ qa = qb then 8 else 0 := by
    decide +kernel
  rw [codeKet, codeKet, Matrix.mulVec_smul, Matrix.mulVec_smul, uError_intToC, uError_intToC]
  simp only [innerC, Pi.smul_apply, smul_eq_mul, intToC, star_mul', Complex.star_def,
    Complex.conj_ofReal, map_intCast]
  have hfactor :
      (∑ x : Fin 32,
        (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (intError (sourceTable r₁).wire (sourceTable r₁).bitFlip (sourceTable r₁).phaseFlip
            (printedCodeword q₁) x : ℂ) *
        ((((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (intError (sourceTable r₂).wire (sourceTable r₂).bitFlip (sourceTable r₂).phaseFlip
            (printedCodeword q₂) x : ℂ))) =
      (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((intInner
          (intError (sourceTable r₁).wire (sourceTable r₁).bitFlip (sourceTable r₁).phaseFlip
            (printedCodeword q₁))
          (intError (sourceTable r₂).wire (sourceTable r₂).bitFlip (sourceTable r₂).phaseFlip
            (printedCodeword q₂)) : ℤ) : ℂ) := by
    unfold intInner
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  trans ((((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((intInner
        (intError (sourceTable r₁).wire (sourceTable r₁).bitFlip (sourceTable r₁).phaseFlip
          (printedCodeword q₁))
        (intError (sourceTable r₂).wire (sourceTable r₂).bitFlip (sourceTable r₂).phaseFlip
          (printedCodeword q₂)) : ℤ) : ℂ))
  · exact hfactor
  · rw [inv_two_sqrt2_sq, hint r₁ r₂ q₁ q₂]
    split_ifs <;> norm_num

/-- Encoding isometry `ι_enc : ℂ² → ℂ³²` mapping `|0⟩ ↦ |0_L⟩` and `|1⟩ ↦ |1_L⟩`. -/
noncomputable def encodeIso : Matrix (Fin 32) (Fin 2) ℂ :=
  Matrix.of fun i q => codeKet (q = 1) i

/-- Lookup the Table 1 conditional logical recovery `(logicalFlip, logicalPhase)` for syndrome `s`. -/
def corrForSyndrome (s : Fin 16) : Bool × Bool :=
  match (List.finRange 16).find? (fun r => decide ((sourceTable r).syndrome = s)) with
  | some r => ((sourceTable r).logicalFlip, (sourceTable r).logicalPhase)
  | none => (false, false)

/-- Table 1 single-qubit conditional unitary `Z^phase * X^flip` acting on the logical qubit `Q`. -/
def corrPauli (flip phase : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun q₁ q₂ =>
    let q' : Fin 2 := if flip then ⟨1 - q₁.val, by omega⟩ else q₁
    if q₂ = q' then (if phase && (q₁.val = 1) then -1 else 1) else 0

/-- Projective syndrome-measurement extraction operator `M_s : ℂ³² → ℂ²` projecting ancilla
wires `(a', b', c', d')` onto syndrome `s : Fin 16` and keeping the logical wire `Q`. -/
def syndromeExtract (s : Fin 16) : Matrix (Fin 2) (Fin 32) ℂ :=
  Matrix.of fun q i => if i = withLogical s (q = 1) then 1 else 0

/-- Full physical recovery Kraus operator `R_s = U_corr(s) * M_s * U_dec` for syndrome `s : Fin 16`,
combining Fig. 1b reverse decoding, 4-bit syndrome measurement, and Table 1 conditional recovery. -/
noncomputable def recoveryKraus (s : Fin 16) : Matrix (Fin 2) (Fin 32) ℂ :=
  corrPauli (corrForSyndrome s).1 (corrForSyndrome s).2 * syndromeExtract s * decoderUnitary

/-- Every conditional Pauli `corrPauli flip phase` is unitary (`Uᴴ U = 1`). -/
theorem corrPauli_unitary (flip phase : Bool) :
    (corrPauli flip phase)ᴴ * corrPauli flip phase = 1 := by
  cases flip <;> cases phase <;>
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [corrPauli, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- **CPTP completeness of the 16-outcome syndrome-measurement + recovery channel (`c001`, `c010`)**:
`∑_{s ∈ Fin 16} R_sᴴ R_s = I₃₂`. -/
theorem recoveryKraus_cptp :
    (∑ s : Fin 16, (recoveryKraus s)ᴴ * recoveryKraus s) = 1 := by
  have hdec : decoderUnitaryᴴ * decoderUnitary = 1 := by
    obtain ⟨hu1, hu2, hrev⟩ := encoderUnitary_unitary_and_decoder_eq_adjoint
    rw [hrev, Matrix.conjTranspose_conjTranspose]
    exact hu2
  have hterm : ∀ s : Fin 16,
      (recoveryKraus s)ᴴ * recoveryKraus s =
        decoderUnitaryᴴ * ((syndromeExtract s)ᴴ * syndromeExtract s) * decoderUnitary := by
    intro s
    unfold recoveryKraus
    calc
      (corrPauli (corrForSyndrome s).1 (corrForSyndrome s).2 * syndromeExtract s * decoderUnitary)ᴴ *
        (corrPauli (corrForSyndrome s).1 (corrForSyndrome s).2 * syndromeExtract s * decoderUnitary)
          = decoderUnitaryᴴ * (syndromeExtract s)ᴴ *
              ((corrPauli (corrForSyndrome s).1 (corrForSyndrome s).2)ᴴ *
                corrPauli (corrForSyndrome s).1 (corrForSyndrome s).2) *
              syndromeExtract s * decoderUnitary := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = decoderUnitaryᴴ * ((syndromeExtract s)ᴴ * syndromeExtract s) * decoderUnitary := by
            rw [corrPauli_unitary, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum]
  have hproj : (∑ s : Fin 16, (syndromeExtract s)ᴴ * syndromeExtract s) = 1 := by
    have hbij : ∀ i : Fin 32,
        ∃ sq : Fin 16 × Fin 2, i = withLogical sq.1 (sq.2 = 1) ∧
          ∀ sq' : Fin 16 × Fin 2, i = withLogical sq'.1 (sq'.2 = 1) → sq' = sq := by
      decide +kernel
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      syndromeExtract, Matrix.of_apply, Matrix.one_apply]
    obtain ⟨⟨s₀, q₀⟩, hsq₀, huniq⟩ := hbij i
    rw [Finset.sum_eq_single s₀]
    · rw [Finset.sum_eq_single q₀]
      · by_cases hij : i = j
        · subst hij; simp [hsq₀]
        · rw [← hsq₀]
          simp [hij, Ne.symm hij]
      · intro q _ hq
        have hne : i ≠ withLogical s₀ (q = 1) := fun h =>
          hq (congrArg Prod.snd (huniq (s₀, q) h))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ q₀) h
    · intro s _ hs
      refine Finset.sum_eq_zero fun q _ => ?_
      have hne : i ≠ withLogical s (q = 1) := fun h =>
        hs (congrArg Prod.fst (huniq (s, q) h))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ s₀) h
  rw [hproj, Matrix.mul_one, hdec]

/-- **Exact Kraus action on every single-qubit error row (`c010`)**:
For every row `r : Fin 16` of Table 1 and every measured syndrome `s : Fin 16`,
`R_s * E_r * ι_enc = (±1) • I₂` when `s = syndrome(r)` and `0` otherwise. -/
theorem recoveryKraus_on_error (r s : Fin 16) :
    recoveryKraus s *
      uError (sourceTable r).wire (sourceTable r).bitFlip (sourceTable r).phaseFlip *
      encodeIso =
    if s = (sourceTable r).syndrome then
      (if (sourceTable r).negative then (-1 : ℂ) else 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    else 0 := by
  have hlookup : corrForSyndrome (sourceTable r).syndrome =
      ((sourceTable r).logicalFlip, (sourceTable r).logicalPhase) := by
    revert r; decide +kernel
  have hdec_col : ∀ q : Fin 2,
      (decoderUnitary *ᵥ
        (uError (sourceTable r).wire (sourceTable r).bitFlip (sourceTable r).phaseFlip *ᵥ
          codeKet (q = 1))) =
      fun i =>
        (if (sourceTable r).negative != ((sourceTable r).logicalPhase && (q = 1)) then (-1 : ℂ) else 1) *
          ket32 (withLogical (sourceTable r).syndrome ((sourceTable r).logicalFlip != (q = 1))) i := by
    intro q
    have hpr : printedCodeword (q = 1) =
        encoderGates.foldl (fun v g => g v) (inputKet (withLogical 0 (q = 1))) :=
      funext fun x => (source_encoder_codewords (q = 1) x).symm
    simp only [codeKet, Matrix.mulVec_smul, uError_intToC, decoderUnitary_intToC, smul_smul,
      inv_two_sqrt2_sq]
    rw [hpr]
    funext i
    have hrow := source_syndrome_table r (q = 1) i
    change ((1 / 8 : ℂ) * (decodedBasis (sourceTable r) (q = 1) i : ℂ)) = _
    rw [hrow]
    simp only [tableBasis, ket32, intToC, inputKet]
    cases ((sourceTable r).negative != ((sourceTable r).logicalPhase && (q = 1))) <;>
      split_ifs <;> norm_num
  -- Compute matrix entries (q₁, q₂)
  ext q₁ q₂
  have hcol :
      (recoveryKraus s *
        uError (sourceTable r).wire (sourceTable r).bitFlip (sourceTable r).phaseFlip *
        encodeIso) q₁ q₂ =
      (corrPauli (corrForSyndrome s).1 (corrForSyndrome s).2 *ᵥ
        (syndromeExtract s *ᵥ
          (decoderUnitary *ᵥ
            (uError (sourceTable r).wire (sourceTable r).bitFlip (sourceTable r).phaseFlip *ᵥ
              codeKet (q₂ = 1))))) q₁ := by
    simp only [recoveryKraus]
    have h1 : ∀ (A : Matrix (Fin 2) (Fin 32) ℂ) (B : Matrix (Fin 32) (Fin 2) ℂ),
        (A * B) q₁ q₂ = (A *ᵥ (fun i => B i q₂)) q₁ := fun _ _ => rfl
    rw [h1]
    simp only [← Matrix.mulVec_mulVec]
    rfl
  rw [hcol, hdec_col q₂]
  have hsyn_extract :
      (syndromeExtract s *ᵥ fun i =>
        (if (sourceTable r).negative != ((sourceTable r).logicalPhase && (q₂ = 1)) then (-1 : ℂ) else 1) *
          ket32 (withLogical (sourceTable r).syndrome ((sourceTable r).logicalFlip != (q₂ = 1))) i) =
      if s = (sourceTable r).syndrome then
        fun q =>
          if (q = 1) = ((sourceTable r).logicalFlip != (q₂ = 1)) then
            (if (sourceTable r).negative != ((sourceTable r).logicalPhase && (q₂ = 1)) then (-1 : ℂ) else 1)
          else 0
      else 0 := by
    funext q
    simp only [syndromeExtract, Matrix.mulVec, dotProduct, Matrix.of_apply, ket32, intToC, inputKet]
    rw [Finset.sum_eq_single (withLogical s (q = 1))]
    · simp only [↓reduceIte, one_mul]
      have hinj : ∀ (s₁ s₂ : Fin 16) (b₁ b₂ : Bool),
          withLogical s₁ b₁ = withLogical s₂ b₂ ↔ s₁ = s₂ ∧ b₁ = b₂ := by
        decide +kernel
      simp only [hinj]
      by_cases hs : s = (sourceTable r).syndrome
      · subst hs; simp only [↓reduceIte, true_and]
        fin_cases q <;> fin_cases q₂ <;>
          cases (sourceTable r).logicalFlip <;>
          cases (sourceTable r).logicalPhase <;>
          cases (sourceTable r).negative <;>
          simp
      · simp [hs]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsyn_extract]
  by_cases hs : s = (sourceTable r).syndrome
  · subst hs
    simp only [↓reduceIte, hlookup]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, corrPauli, Matrix.mulVec,
      dotProduct, Matrix.of_apply, Fin.sum_univ_two]
    fin_cases q₁ <;> fin_cases q₂ <;>
      cases (sourceTable r).logicalFlip <;>
      cases (sourceTable r).logicalPhase <;>
      cases (sourceTable r).negative <;>
      simp
  · simp only [hs, ↓reduceIte]
    simp

/-- **Coherent multi-wire weight-≤1 error recovery (`c001`, `c010`)**:
For ANY complex linear combination `E = ∑ r, c r • E_r` of the 16 weight-≤1 single-qubit
Paulis (across all 5 wires simultaneously!) and ANY `2 × 2` matrix `ρ`, the syndrome-measurement
+ conditional-recovery channel yields `(∑ r, |c r|²) • ρ`. -/
theorem recoveryChannel_on_weight1_combination (c : Fin 16 → ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    let E : Matrix (Fin 32) (Fin 32) ℂ :=
      ∑ r : Fin 16, c r • uError (sourceTable r).wire (sourceTable r).bitFlip (sourceTable r).phaseFlip
    (∑ s : Fin 16,
      (recoveryKraus s * E * encodeIso) * ρ * (recoveryKraus s * E * encodeIso)ᴴ) =
    ((∑ r : Fin 16, (Complex.normSq (c r) : ℂ)) : ℂ) • ρ := by
  intro E
  have hsingle : ∀ s : Fin 16,
      recoveryKraus s * E * encodeIso =
        ∑ r : Fin 16, if s = (sourceTable r).syndrome then
          (c r * (if (sourceTable r).negative then (-1 : ℂ) else 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        else 0 := by
    intro s
    dsimp only [E]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, recoveryKraus_on_error]
    split_ifs <;> simp
  -- Since syndromes are bijective Fin 16 ≃ Fin 16, reindex s = (sourceTable r).syndrome
  have hbij : Function.Bijective (fun r : Fin 16 => (sourceTable r).syndrome) :=
    (Finite.injective_iff_bijective).mp source_syndromes_distinct
  let synEquiv : Fin 16 ≃ Fin 16 := Equiv.ofBijective _ hbij
  rw [← Equiv.sum_comp synEquiv]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hsingle (synEquiv r)]
  have hcollapse :
      (∑ r' : Fin 16, if synEquiv r = (sourceTable r').syndrome then
          (c r' * (if (sourceTable r').negative then (-1 : ℂ) else 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        else 0) =
      (c r * (if (sourceTable r).negative then (-1 : ℂ) else 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Finset.sum_eq_single r]
    · simp [synEquiv]
    · intro r' _ hr'
      have hne : synEquiv r ≠ (sourceTable r').syndrome := fun h =>
        hr' (source_syndromes_distinct h).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [hcollapse]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.mul_one, smul_smul]
  congr 1
  cases (sourceTable r).negative <;>
    simp [Complex.mul_conj, Complex.star_def, mul_comm]

/-- Lift an arbitrary `2 × 2` single-qubit operator `K` to act on physical wire `w : Fin 5`
of the 5-qubit register (`I ⊗ ... ⊗ K_w ⊗ ... ⊗ I`). -/
def liftWire (w : Fin 5) (K : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 32) (Fin 32) ℂ :=
  Matrix.of fun i j =>
    let bi : Fin 2 := if wireBit i w then 1 else 0
    let bj : Fin 2 := if wireBit j w then 1 else 0
    if j = i then K bi bi
    else if j = flipWire i w then K bi bj
    else 0

/-- Exact Pauli decomposition of ANY `2 × 2` operator `K` lifted to physical wire `w : Fin 5`:
`liftWire w K = c_I I + c_Z Z_w + c_X X_w + c_XZ (X_w Z_w)` with
`|c_I|² + |c_Z|² + |c_X|² + |c_XZ|² = (1/2) Tr(Kᴴ K)`. -/
theorem liftWire_pauli_decomp (w : Fin 5) (K : Matrix (Fin 2) (Fin 2) ℂ) :
    let cI : ℂ := (K 0 0 + K 1 1) / 2
    let cZ : ℂ := (K 0 0 - K 1 1) / 2
    let cX : ℂ := (K 0 1 + K 1 0) / 2
    let cXZ : ℂ := (K 1 0 - K 0 1) / 2
    liftWire w K =
      cI • uError 0 false false + cZ • uError w false true +
      cX • uError w true false + cXZ • uError w true true ∧
    (Complex.normSq cI : ℂ) + (Complex.normSq cZ : ℂ) +
      (Complex.normSq cX : ℂ) + (Complex.normSq cXZ : ℂ) =
      (1 / 2 : ℂ) * (Kᴴ * K).trace := by
  intro cI cZ cX cXZ
  have hflip_ne : ∀ i : Fin 32, flipWire i w ≠ i := by revert w; decide +kernel
  have hflip_bit : ∀ i : Fin 32, wireBit (flipWire i w) w = !wireBit i w := by
    revert w; decide +kernel
  constructor
  · ext i j
    simp only [liftWire, uError, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and, cI, cZ, cX, cXZ]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, Ne.symm (hflip_ne j)]
      cases wireBit j w <;> simp <;> ring
    · by_cases hjf : j = flipWire i w
      · subst hjf
        simp only [hji, ↓reduceIte, hflip_bit]
        cases wireBit i w <;> simp <;> ring
      · simp [hji, hjf]
  · simp only [cI, cZ, cX, cXZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]
    have hns : ∀ z : ℂ, (Complex.normSq z : ℂ) = star z * z := fun z => by
      apply Complex.ext
      · simp [Complex.normSq_apply, Complex.star_def, Complex.mul_re]
      · simp [Complex.star_def, Complex.mul_im]; ring
    simp only [hns, star_div₀, star_add, star_sub, star_ofNat]
    ring

/-- **Main Physical Channel Recovery Theorem (`c001`, `c010`)**:
For ANY physical wire `w : Fin 5`, ANY finite CPTP single-qubit noise channel `{K_a}`
(`∑_a K_aᴴ K_a = I₂`, subsuming arbitrary qubit-environment unitary interactions of
Eqs. (2)–(3) after tracing out the environment), and ANY arbitrary `2 × 2` complex matrix
(pure or mixed logical density matrix) `ρ`, executing:
  1. Fig. 1a normalized unitary encoding (`encodeIso`),
  2. Single-qubit CPTP noise channel `{liftWire w (K a)}` on wire `w`,
  3. Fig. 1b reverse unitary decoding + 4-bit syndrome measurement + Table 1 conditional
     unitary recovery (`recoveryKraus s`),
restores **`ρ` EXACTLY**! -/
theorem recoveryChannel_exact_on_single_qubit_channel {ι : Type*} [Fintype ι]
    (w : Fin 5) (K : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (hcptp : (∑ a : ι, (K a)ᴴ * K a) = 1)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ s : Fin 16, ∑ a : ι,
      (recoveryKraus s * liftWire w (K a) * encodeIso) * ρ *
      (recoveryKraus s * liftWire w (K a) * encodeIso)ᴴ) = ρ := by
  rw [Finset.sum_comm]
  -- For each wire w, locate the 4 rows in sourceTable for (I, Z_w, X_w, X_w Z_w)
  have hexZ : ∃ rZ : Fin 16, (sourceTable rZ).wire = w ∧ (sourceTable rZ).bitFlip = false ∧
      (sourceTable rZ).phaseFlip = true := source_errors_complete w false true (by simp)
  have hexX : ∃ rX : Fin 16, (sourceTable rX).wire = w ∧ (sourceTable rX).bitFlip = true ∧
      (sourceTable rX).phaseFlip = false := source_errors_complete w true false (by simp)
  have hexXZ : ∃ rXZ : Fin 16, (sourceTable rXZ).wire = w ∧ (sourceTable rXZ).bitFlip = true ∧
      (sourceTable rXZ).phaseFlip = true := source_errors_complete w true true (by simp)
  obtain ⟨rZ, hrZw, hrZb, hrZs⟩ := hexZ
  obtain ⟨rX, hrXw, hrXb, hrXs⟩ := hexX
  obtain ⟨rXZ, hrXZw, hrXZb, hrXZs⟩ := hexXZ
  have hr0 : (sourceTable 0).wire = 0 ∧ (sourceTable 0).bitFlip = false ∧
      (sourceTable 0).phaseFlip = false := by decide
  have hne0Z : (0 : Fin 16) ≠ rZ := fun h => by rw [← h] at hrZs; simp [hr0.2.2] at hrZs
  have hne0X : (0 : Fin 16) ≠ rX := fun h => by rw [← h] at hrXb; simp [hr0.2.1] at hrXb
  have hne0XZ : (0 : Fin 16) ≠ rXZ := fun h => by rw [← h] at hrXZb; simp [hr0.2.1] at hrXZb
  have hneZX : rZ ≠ rX := fun h => by rw [h] at hrZb; simp [hrXb] at hrZb
  have hneZXZ : rZ ≠ rXZ := fun h => by rw [h] at hrZb; simp [hrXZb] at hrZb
  have hneXXZ : rX ≠ rXZ := fun h => by rw [h] at hrXs; simp [hrXZs] at hrXs
  have hterm : ∀ a : ι,
      (∑ s : Fin 16,
        (recoveryKraus s * liftWire w (K a) * encodeIso) * ρ *
        (recoveryKraus s * liftWire w (K a) * encodeIso)ᴴ) =
      ((1 / 2 : ℂ) * ((K a)ᴴ * K a).trace) • ρ := by
    intro a
    obtain ⟨hdecomp, hnorm⟩ := liftWire_pauli_decomp w (K a)
    let cI : ℂ := (K a 0 0 + K a 1 1) / 2
    let cZ : ℂ := (K a 0 0 - K a 1 1) / 2
    let cX : ℂ := (K a 0 1 + K a 1 0) / 2
    let cXZ : ℂ := (K a 1 0 - K a 0 1) / 2
    let coeff : Fin 16 → ℂ := fun r =>
      if r = 0 then cI
      else if r = rZ then cZ
      else if r = rX then cX
      else if r = rXZ then cXZ
      else 0
    have hE : liftWire w (K a) =
        ∑ r : Fin 16, coeff r • uError (sourceTable r).wire (sourceTable r).bitFlip (sourceTable r).phaseFlip := by
      rw [hdecomp]
      have hsum4 :
          (∑ r : Fin 16, coeff r • uError (sourceTable r).wire (sourceTable r).bitFlip (sourceTable r).phaseFlip) =
            cI • uError (sourceTable 0).wire (sourceTable 0).bitFlip (sourceTable 0).phaseFlip +
            cZ • uError (sourceTable rZ).wire (sourceTable rZ).bitFlip (sourceTable rZ).phaseFlip +
            cX • uError (sourceTable rX).wire (sourceTable rX).bitFlip (sourceTable rX).phaseFlip +
            cXZ • uError (sourceTable rXZ).wire (sourceTable rXZ).bitFlip (sourceTable rXZ).phaseFlip := by
        have hsub : ({0, rZ, rX, rXZ} : Finset (Fin 16)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · simp [coeff, hne0Z.symm, hne0X.symm, hne0XZ.symm, hneZX.symm, hneZXZ.symm, hneXXZ.symm]
            abel
          · simp [hneXXZ]
          · simp [hneZX, hneZXZ]
          · simp [hne0Z, hne0X, hne0XZ]
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [coeff, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
      rw [hsum4, hr0.1, hr0.2.1, hr0.2.2, hrZw, hrZb, hrZs, hrXw, hrXb, hrXs, hrXZw, hrXZb, hrXZs]
    have hcsum : (∑ r : Fin 16, (Complex.normSq (coeff r) : ℂ)) =
        (1 / 2 : ℂ) * ((K a)ᴴ * K a).trace := by
      rw [← hnorm]
      have hsub : ({0, rZ, rX, rXZ} : Finset (Fin 16)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · simp only [coeff, cI, cZ, cX, cXZ, ↓reduceIte,
            hne0Z.symm, hne0X.symm, hne0XZ.symm, hneZX.symm, hneZXZ.symm, hneXXZ.symm]
          ring
        · simp [hneXXZ]
        · simp [hneZX, hneZXZ]
        · simp [hne0Z, hne0X, hne0XZ]
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [coeff, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
    rw [hE, recoveryChannel_on_weight1_combination, hcsum]
  simp_rw [hterm, ← Finset.sum_smul, ← Finset.mul_sum, ← Matrix.trace_sum, hcptp]
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
    simp [Matrix.trace, Matrix.diag]
  rw [htr1]
  norm_num

/-! ## Section 6: Independent Error Fidelity Expansion and Confirmed Typo `e002` (`c011`) -/

/-- Exact probability that at most one of 5 independent qubits suffers an error when each
qubit independently errs with probability `p`. -/
def independentErrorFidelity (p : ℝ) : ℝ :=
  (1 - p) ^ 5 + 5 * p * (1 - p) ^ 4

/-- **Eq. / p. 4 fidelity expansion (`c011`)**:
`independentErrorFidelity p = 1 - 10 p² + 20 p³ - 15 p⁴ + 4 p⁵` (matching `1 - c p² + ...`
with `c = 10`). -/
theorem independentErrorFidelity_eq (p : ℝ) :
    independentErrorFidelity p = 1 - 10 * p ^ 2 + 20 * p ^ 3 - 15 * p ^ 4 + 4 * p ^ 5 := by
  unfold independentErrorFidelity
  ring

/-- **Fidelity improvement regime (`c011`)**:
For every `0 < p ≤ 1 / 8` (in particular for `0 < p < 1 / 10`), the five-qubit code strictly
improves upon the uncorrected fidelity `1 - p`. -/
theorem independentErrorFidelity_improves {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 8) :
    1 - p < independentErrorFidelity p := by
  rw [independentErrorFidelity_eq]
  have hfact :
      (1 - 10 * p ^ 2 + 20 * p ^ 3 - 15 * p ^ 4 + 4 * p ^ 5) - (1 - p) =
        p * (1 - p) * (1 - 9 * p + 11 * p ^ 2 - 4 * p ^ 3) := by ring
  have h1 : 0 < 1 - p := by linarith
  have h2 : 0 < 1 - 9 * p + 11 * p ^ 2 - 4 * p ^ 3 := by
    have hp2 : p ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
    have hp3 : p ^ 3 ≤ p ^ 2 * (1 / 8) := by nlinarith [sq_nonneg p]
    nlinarith [sq_nonneg p]
  have hpos : 0 < p * (1 - p) * (1 - 9 * p + 11 * p ^ 2 - 4 * p ^ 3) :=
    mul_pos (mul_pos hp0 h1) h2
  linarith

/-- **Repaired leading-order threshold (`c011`)**:
For `c > 0` and `p > 0`, the leading-order fidelity `1 - c p²` improves on `1 - p`
if and only if `p < 1 / c` (equivalently `c * p < 1`). -/
theorem quadratic_fidelity_improves_iff {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    1 - p < 1 - c * p ^ 2 ↔ p < 1 / c := by
  rw [lt_div_iff₀ hc]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Confirmed Printed Typo `e002` (p. 4 `$c < p$`)**:
The source paper prints that `1 - c p² + ...` improves on `1 - p` "as long as `c < p`",
reversing the correct condition `p < 1 / c`:
1. For `c = 10` (indeed any `c ≥ 1`), `c < p` is impossible for every probability `p ∈ (0, 1)`.
2. At `p = 1 / 20`, `c < p` is false yet both exact and leading-order fidelities strictly
   improve upon `1 - p`.
3. Whenever `1 ≤ c` and `c < p`, the inequality goes the WRONG way (`1 - c p² < 1 - p`). -/
theorem erratum_e002_printed_c_lt_p_refutation :
    (∀ p : ℝ, 0 < p → p < 1 → ¬ ((10 : ℝ) < p)) ∧
    (1 - (1 / 20 : ℝ) < independentErrorFidelity (1 / 20) ∧
      1 - (1 / 20 : ℝ) < 1 - 10 * (1 / 20 : ℝ) ^ 2 ∧
      ¬ ((10 : ℝ) < 1 / 20)) ∧
    (∀ c p : ℝ, 1 ≤ c → c < p → 1 - c * p ^ 2 < 1 - p) := by
  refine ⟨fun p _ hp1 hlt => by linarith, ⟨?_, by norm_num, by norm_num⟩, ?_⟩
  · unfold independentErrorFidelity; norm_num
  · intro c p hc hcp
    have hp1 : 1 < p := by linarith
    have hcp_gt1 : 1 < c * p := by nlinarith
    nlinarith

end QatlibQuantumErrorCorrection.Papers.PerfectQEC96
