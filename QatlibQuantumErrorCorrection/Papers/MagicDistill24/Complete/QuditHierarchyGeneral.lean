/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumErrorCorrection.Papers.MagicDistill24.Complete.FiniteFieldAndMultinomial
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# QuditHierarchyGeneral — Prime-power qudit Clifford hierarchy and Lemma 3.1.1 for all `s ≥ 5`

Formalizes Section 2.2 (qudit Pauli/Clifford hierarchy, Eqs. (28)–(32), (55)–(56))
and **Lemma 3.1.1 (arXiv:2408.07764v2, pp. 22–24, Eqs. (120)–(141))** for **all**
prime powers `q = 2^s` with `s ≥ 5`:

* `U_1^{(7)} = ∑_{γ ∈ 𝔽_q} exp(iπ tr(γ^7)) |γ⟩⟨γ|` is unitary, lies in the third
  level of the single-qudit Clifford hierarchy `𝒞_{1,q}^{(3)}`, and is NOT in the
  Clifford group `𝒞_{1,q}^{(2)}`.
-/

namespace Qatlib.Papers.MagicDistill24.Complete

open scoped BigOperators
open Matrix

/-- Binary phase `(-1)^b ∈ {1, -1} ⊂ ℂ`. -/
def qPhaseGen (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

/-- `qPhaseGen 0 = 1`. -/
theorem qPhaseGen_zero : qPhaseGen 0 = 1 := by simp [qPhaseGen]

/-- `qPhaseGen 1 = -1`. -/
theorem qPhaseGen_one : qPhaseGen 1 = -1 := by simp [qPhaseGen]

/-- `qPhaseGen` is a homomorphism from `(ZMod 2, +)` to `(ℂ, *)`. -/
theorem qPhaseGen_add (a b : ZMod 2) : qPhaseGen (a + b) = qPhaseGen a * qPhaseGen b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [qPhaseGen, show (1 : ZMod 2) + 1 = 0 by decide]

/-- `qPhaseGen b` is real (fixed by `star`). -/
theorem qPhaseGen_conj (b : ZMod 2) : star (qPhaseGen b) = qPhaseGen b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [qPhaseGen]

/-- `qPhaseGen b * qPhaseGen b = 1`. -/
theorem qPhaseGen_mul_self (b : ZMod 2) : qPhaseGen b * qPhaseGen b = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [qPhaseGen]

/-- `qPhaseGen b ≠ 0`. -/
theorem qPhaseGen_ne_zero (b : ZMod 2) : qPhaseGen b ≠ 0 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [qPhaseGen]

/-- `qPhaseGen` is injective. -/
theorem qPhaseGen_inj {a b : ZMod 2} (h : qPhaseGen a = qPhaseGen b) : a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rfl
  · norm_num [qPhaseGen] at h
  · norm_num [qPhaseGen] at h
  · rfl

/-- `exp(iπ * (b.val : ℝ)) = qPhaseGen b`. -/
theorem expIpi_eq_qPhaseGen (b : ZMod 2) :
    Complex.exp (Complex.I * Real.pi * ((b.val : ℕ) : ℝ)) = qPhaseGen b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [qPhaseGen]
  · rw [ZMod.val_one, Nat.cast_one]
    have h : Complex.I * Real.pi * ((1 : ℝ) : ℂ) = Real.pi * Complex.I := by
      simp [mul_comm]
    rw [h, Complex.exp_mul_I, Complex.cos_pi, Complex.sin_pi]
    norm_num [qPhaseGen]

/-- `qPhaseGen b = I^(2 * b.val)`. -/
theorem qPhaseGen_eq_I_pow (b : ZMod 2) : qPhaseGen b = Complex.I ^ (2 * b.val) := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [qPhaseGen]
  · rw [qPhaseGen_one, ZMod.val_one]
    norm_num [Complex.I_sq]

/-! ## Single-qudit Pauli operators, Clifford group, and recursive Clifford hierarchy -/

/-- Single-qudit `X^β` operator on `ℂ^{2^s}` (Eq. (29)). -/
noncomputable def qX {s : ℕ} (β : GF2 s) : Matrix (GF2 s) (GF2 s) ℂ :=
  Matrix.of fun i j => if i = j + β then 1 else 0

/-- Single-qudit `Z^γ` operator on `ℂ^{2^s}` (Eq. (30)). -/
noncomputable def qZ {s : ℕ} (γ : GF2 s) : Matrix (GF2 s) (GF2 s) ℂ :=
  Matrix.diagonal fun η => qPhaseGen (gf2Trace s (γ * η))

/-- Single-qudit diagonal gate `U_β^{(r)} = ∑_γ exp(iπ tr(β γ^r)) |γ⟩⟨γ|` (Eq. (120)). -/
noncomputable def qDiagGate {s : ℕ} (β : GF2 s) (r : ℕ) : Matrix (GF2 s) (GF2 s) ℂ :=
  Matrix.diagonal fun γ =>
    Complex.exp (Complex.I * Real.pi * ((gf2Trace s (β * γ ^ r)).val : ℝ))

/-- The non-Clifford third-level gate `U_1^{(7)}` over `𝔽_{2^s}` (Eq. (120), (135)). -/
noncomputable def qU1Seventh (s : ℕ) : Matrix (GF2 s) (GF2 s) ℂ :=
  qDiagGate (s := s) 1 7

/-- Membership in the single-qudit Pauli group `𝒫_{1, 2^s}` (Eq. (28)). -/
def IsQuditPauliGen {s : ℕ} (M : Matrix (GF2 s) (GF2 s) ℂ) : Prop :=
  ∃ (a : ℕ) (β γ : GF2 s), M = ((Complex.I : ℂ) ^ a) • (qX β * qZ γ)

/-- Unitarity of a matrix `U * Uᴴ = 1 ∧ Uᴴ * U = 1`. -/
def IsUnitaryMat {α : Type*} [Fintype α] [DecidableEq α] (U : Matrix α α ℂ) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1

/-- Recursive single-qudit Clifford hierarchy `𝒞_{1, 2^s}^{(k)}` (Eqs. (55)–(56)).
Level 1 is the Pauli group; level `k + 1` consists of unitaries conjugating
every Pauli into level `k`. -/
def InQuditCliffordHierarchy {s : ℕ} : ℕ → Matrix (GF2 s) (GF2 s) ℂ → Prop
  | 0, _ => False
  | 1, U => IsQuditPauliGen U
  | k + 2, U => IsUnitaryMat U ∧ ∀ P, IsQuditPauliGen P → InQuditCliffordHierarchy (k + 1) (U * P * Uᴴ)

/-- Single-qudit Clifford group `𝒞_{1, 2^s} = 𝒞_{1, 2^s}^{(2)}` (Eq. (32)). -/
abbrev IsQuditCliffordGen {s : ℕ} (U : Matrix (GF2 s) (GF2 s) ℂ) : Prop :=
  InQuditCliffordHierarchy 2 U

/-- Third level of the single-qudit Clifford hierarchy `𝒞_{1, 2^s}^{(3)}`. -/
abbrev InQuditThirdLevelGen {s : ℕ} (U : Matrix (GF2 s) (GF2 s) ℂ) : Prop :=
  InQuditCliffordHierarchy 3 U

/-! ## Signed-shift calculus over general `𝔽_{2^s}` -/

/-- A signed shift operator `X^b * diag((-1)^{f(x)})`. -/
noncomputable def qSignedShift {s : ℕ} (b : GF2 s) (f : GF2 s → ZMod 2) :
    Matrix (GF2 s) (GF2 s) ℂ :=
  qX b * Matrix.diagonal (fun x => qPhaseGen (f x))

private theorem qX_zero {s : ℕ} : qX (0 : GF2 s) = 1 := by
  ext i j
  simp [qX, Matrix.one_apply]

private theorem qSignedShift_entry {s : ℕ} (b : GF2 s) (f : GF2 s → ZMod 2) (i j : GF2 s) :
    qSignedShift b f i j = if i = j + b then qPhaseGen (f j) else 0 := by
  simp [qSignedShift, Matrix.mul_diagonal, qX, ite_mul]

private theorem qXZ_entry {s : ℕ} (β γ i j : GF2 s) :
    (qX β * qZ γ) i j = if i = j + β then qPhaseGen (gf2Trace s (γ * j)) else 0 :=
  qSignedShift_entry β (fun x => gf2Trace s (γ * x)) i j

private theorem qSignedShift_mul {s : ℕ} (b c : GF2 s) (f g : GF2 s → ZMod 2) :
    qSignedShift b f * qSignedShift c g =
      qSignedShift (b + c) (fun x => f (x + c) + g x) := by
  ext i j
  simp only [Matrix.mul_apply, qSignedShift_entry]
  rw [Finset.sum_eq_single (j + c)]
  · by_cases h : i = j + (b + c)
    · subst h
      have he : j + (b + c) = j + c + b := by abel
      simp only [he, ↓reduceIte, qPhaseGen_add]
    · have he : i ≠ (j + c) + b := fun hc => h (by rw [hc]; abel)
      simp [he, h]
  · intro k _ hk
    simp [hk]
  · simp

private theorem qSignedShift_conjTranspose {s : ℕ} (b : GF2 s) (f : GF2 s → ZMod 2) :
    (qSignedShift b f)ᴴ = qSignedShift b (fun x => f (x + b)) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, qSignedShift_entry]
  by_cases h : i = j + b
  · subst i
    have hshift : (j + b) + b = j := by rw [add_assoc, gf2_add_self, add_zero]
    simp [hshift, qPhaseGen_conj]
  · have he : j ≠ i + b := fun hc => h (by rw [hc, add_assoc, gf2_add_self, add_zero])
    simp [h, he]

private theorem qSignedShift_unitary {s : ℕ} (b : GF2 s) (f : GF2 s → ZMod 2) :
    IsUnitaryMat (qSignedShift b f) := by
  have hz : ∀ x : GF2 s, f (x + b) + f (x + b) = 0 := fun x => by
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination h2 * f (x + b)
  have hz' : ∀ x : GF2 s, f ((x + b) + b) + f x = 0 := fun x => by
    have hshift : (x + b) + b = x := by rw [add_assoc, gf2_add_self, add_zero]
    rw [hshift]
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination h2 * f x
  constructor
  · rw [qSignedShift_conjTranspose, qSignedShift_mul, gf2_add_self]
    ext i j
    simp [qSignedShift_entry, hz, qPhaseGen_zero, Matrix.one_apply]
  · rw [qSignedShift_conjTranspose, qSignedShift_mul, gf2_add_self]
    ext i j
    simp [qSignedShift_entry, hz', qPhaseGen_zero, Matrix.one_apply]

/-- Every diagonal gate `U_β^{(r)}` is Hermitian and unitary. -/
theorem qDiagGate_hermitian_and_unitary {s : ℕ} (β : GF2 s) (r : ℕ) :
    (qDiagGate β r)ᴴ = qDiagGate β r ∧ IsUnitaryMat (qDiagGate β r) := by
  have hrew : qDiagGate β r = qSignedShift 0 (fun γ => gf2Trace s (β * γ ^ r)) := by
    rw [qSignedShift, qX_zero, Matrix.one_mul]
    unfold qDiagGate
    congr 1
    funext γ
    exact expIpi_eq_qPhaseGen _
  rw [hrew]
  refine ⟨?_, qSignedShift_unitary _ _⟩
  rw [qSignedShift_conjTranspose]
  simp

/-- `U_1^{(7)}` is unitary for all `s`. -/
theorem qU1Seventh_unitary (s : ℕ) : IsUnitaryMat (qU1Seventh s) :=
  (qDiagGate_hermitian_and_unitary (s := s) 1 7).2

private theorem ipow_smul_unitary {s : ℕ} (a : ℕ) {U : Matrix (GF2 s) (GF2 s) ℂ}
    (hU : IsUnitaryMat U) : IsUnitaryMat (Complex.I ^ a • U) := by
  have hc : Complex.I ^ a * star (Complex.I ^ a) = 1 := by
    rw [star_pow, ← mul_pow]; simp
  have hc' : star (Complex.I ^ a) * Complex.I ^ a = 1 := by
    rw [mul_comm]; exact hc
  constructor
  · rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc', one_smul, hU.1]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc', one_smul, hU.2]

private theorem ipow_signedShift_pauli {s : ℕ} (a : ℕ) (b c : GF2 s) (d : ZMod 2)
    (f : GF2 s → ZMod 2) (hf : ∀ x, f x = gf2Trace s (c * x) + d) :
    IsQuditPauliGen (Complex.I ^ a • qSignedShift b f) := by
  refine ⟨a + 2 * d.val, b, c, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, qSignedShift_entry, qXZ_entry, pow_add]
  by_cases h : i = j + b
  · simp only [h, ↓reduceIte, hf, qPhaseGen_add, ← qPhaseGen_eq_I_pow]
    ring
  · simp [h]

private def AffineDerivGen {s : ℕ} (f : GF2 s → ZMod 2) : Prop :=
  ∀ t, ∃ c d, ∀ x, f (x + t) + f x = gf2Trace s (c * x) + d

private theorem qSignedShift_clifford {s : ℕ} (b : GF2 s) (f : GF2 s → ZMod 2)
    (hf : AffineDerivGen f) : IsQuditCliffordGen (qSignedShift b f) := by
  refine ⟨qSignedShift_unitary b f, ?_⟩
  rintro P ⟨a, t, eta, rfl⟩
  change IsQuditPauliGen (qSignedShift b f *
    (Complex.I ^ a • qSignedShift t (fun x => gf2Trace s (eta * x))) * (qSignedShift b f)ᴴ)
  rw [Matrix.mul_smul, Matrix.smul_mul, qSignedShift_conjTranspose, qSignedShift_mul,
    qSignedShift_mul]
  have hb : b + t + b = t := by
    calc b + t + b = t + (b + b) := by abel
      _ = t := by rw [gf2_add_self, add_zero]
  rw [hb]
  obtain ⟨c, d, h⟩ := hf t
  apply ipow_signedShift_pauli a t (c + eta) (d + gf2Trace s ((c + eta) * b))
  intro x
  have hh := h (x + b)
  calc f (x + b + t) + gf2Trace s (eta * (x + b)) + f (x + b)
      = (f (x + b + t) + f (x + b)) + gf2Trace s (eta * (x + b)) := by abel
    _ = (gf2Trace s (c * (x + b)) + d) + gf2Trace s (eta * (x + b)) := by rw [hh]
    _ = gf2Trace s ((c + eta) * x) + (d + gf2Trace s ((c + eta) * b)) := by
        have tr_add : ∀ u v : GF2 s, gf2Trace s (u + v) = gf2Trace s u + gf2Trace s v :=
          fun u v => map_add (Algebra.trace (ZMod 2) (GF2 s)) u v
        simp only [mul_add, add_mul, tr_add]
        abel

private theorem ipow_smul_clifford {s : ℕ} (a : ℕ) {U : Matrix (GF2 s) (GF2 s) ℂ}
    (hU : IsQuditCliffordGen U) : IsQuditCliffordGen (Complex.I ^ a • U) := by
  refine ⟨ipow_smul_unitary a hU.1, ?_⟩
  intro P hP
  have hc : Complex.I ^ a * star (Complex.I ^ a) = 1 := by
    rw [star_pow, ← mul_pow]; simp
  have he : (Complex.I ^ a • U) * P * (Complex.I ^ a • U)ᴴ = U * P * Uᴴ := by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (star (Complex.I ^ a)) (Complex.I ^ a), hc, one_smul]
  rw [he]
  exact hU.2 P hP

/-! ## General `s ≥ 2` Frobenius trace folding and Lemma 3.1.1 for ALL `s ≥ 5` -/

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination h2 * a

private theorem tr_double_cancel {s : ℕ} (a b : GF2 s) :
    gf2Trace s (a + b) + gf2Trace s a = gf2Trace s b := by
  have hadd : gf2Trace s (a + b) = gf2Trace s a + gf2Trace s b :=
    map_add (Algebra.trace (ZMod 2) (GF2 s)) a b
  rw [hadd]
  calc gf2Trace s a + gf2Trace s b + gf2Trace s a
      = (gf2Trace s a + gf2Trace s a) + gf2Trace s b := by abel
    _ = gf2Trace s b := by rw [zmod2_add_self, zero_add]

private theorem tr_pow_four {s : ℕ} (x : GF2 s) : gf2Trace s (x ^ 4) = gf2Trace s x := by
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, gf2Trace_sq, gf2Trace_sq]

private theorem tr_mul_sq_gen {s : ℕ} (hs : 1 ≤ s) (a x : GF2 s) :
    gf2Trace s (a * x ^ 2) = gf2Trace s (a ^ (2 ^ (s - 1)) * x) := by
  have he : (a ^ (2 ^ (s - 1)) * x) ^ 2 = a * x ^ 2 := by
    rw [mul_pow, ← pow_mul, show 2 ^ (s - 1) * 2 = 2 ^ s by
      rw [← pow_succ, Nat.sub_add_cancel hs], gf2_pow_card (by omega)]
  rw [← he, gf2Trace_sq]

private theorem tr_mul_four_gen {s : ℕ} (hs : 2 ≤ s) (a x : GF2 s) :
    gf2Trace s (a * x ^ 4) = gf2Trace s (a ^ (2 ^ (s - 2)) * x) := by
  have he : (a ^ (2 ^ (s - 2)) * x) ^ 4 = a * x ^ 4 := by
    rw [mul_pow, ← pow_mul, show 2 ^ (s - 2) * 4 = 2 ^ s by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hs],
      gf2_pow_card (by omega)]
  rw [← he, tr_pow_four]

private theorem fold_sq6_gen {s : ℕ} (hs : 1 ≤ s) (b x : GF2 s) :
    (b ^ (2 ^ (s - 1)) * x ^ 3) ^ 2 = x ^ 6 * b := by
  rw [mul_pow, ← pow_mul, show 2 ^ (s - 1) * 2 = 2 ^ s by
    rw [← pow_succ, Nat.sub_add_cancel hs], gf2_pow_card (by omega)]
  ring

private theorem fold_four43_gen {s : ℕ} (hs : 2 ≤ s) (b x : GF2 s) :
    (b ^ (3 * 2 ^ (s - 2)) * x) ^ 4 = x ^ 4 * b ^ 3 := by
  rw [mul_pow, ← pow_mul, show 3 * 2 ^ (s - 2) * 4 = 2 ^ s * 3 by
    have h4 : 2 ^ (s - 2) * 4 = 2 ^ s := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hs]
    calc 3 * 2 ^ (s - 2) * 4 = (2 ^ (s - 2) * 4) * 3 := by ring
      _ = 2 ^ s * 3 := by rw [h4],
    pow_mul, gf2_pow_card (by omega)]
  ring

private theorem fold_sq25_gen {s : ℕ} (hs : 1 ≤ s) (b x : GF2 s) :
    (b ^ (5 * 2 ^ (s - 1)) * x) ^ 2 = x ^ 2 * b ^ 5 := by
  rw [mul_pow, ← pow_mul, show 5 * 2 ^ (s - 1) * 2 = 2 ^ s * 5 by
    have h2 : 2 ^ (s - 1) * 2 = 2 ^ s := by rw [← pow_succ, Nat.sub_add_cancel hs]
    calc 5 * 2 ^ (s - 1) * 2 = (2 ^ (s - 1) * 2) * 5 := by ring
      _ = 2 ^ s * 5 := by rw [h2],
    pow_mul, gf2_pow_card (by omega)]
  ring

private noncomputable def quadTraceGen {s : ℕ} (a b c d : GF2 s) (x : GF2 s) : ZMod 2 :=
  gf2Trace s (a * x ^ 5 + b * x ^ 3 + c * x + d)

private theorem quadTraceGen_affineDeriv {s : ℕ} (hs : 2 ≤ s) (a b c d : GF2 s) :
    AffineDerivGen (quadTraceGen a b c d) := by
  have hs1 : 1 ≤ s := by omega
  intro t
  refine ⟨(a * t) ^ (2 ^ (s - 2)) + (b * t) ^ (2 ^ (s - 1)) + a * t ^ 4 + b * t ^ 2,
    gf2Trace s (a * t ^ 5 + b * t ^ 3 + c * t), ?_⟩
  intro x
  have h2 : (2 : GF2 s) = 0 := CharTwo.two_eq_zero
  have he : a * (x + t) ^ 5 + b * (x + t) ^ 3 + c * (x + t) + d =
      (a * x ^ 5 + b * x ^ 3 + c * x + d) +
      ((a * t) * x ^ 4 + (b * t) * x ^ 2 + (a * t ^ 4 + b * t ^ 2) * x +
        (a * t ^ 5 + b * t ^ 3 + c * t)) := by
    linear_combination h2 * (a * (2 * x ^ 4 * t + 5 * x ^ 3 * t ^ 2 + 5 * x ^ 2 * t ^ 3 +
      2 * x * t ^ 4) + b * (x ^ 2 * t + x * t ^ 2))
  unfold quadTraceGen
  rw [he, tr_double_cancel]
  have tr_add : ∀ u v : GF2 s, gf2Trace s (u + v) = gf2Trace s u + gf2Trace s v :=
    fun u v => map_add (Algebra.trace (ZMod 2) (GF2 s)) u v
  simp only [tr_add]
  rw [tr_mul_four_gen hs, tr_mul_sq_gen hs1]
  simp only [add_mul, tr_add]
  abel

private theorem seventh_trace_deriv_gen {s : ℕ} (hs : 2 ≤ s) (b x : GF2 s) :
    gf2Trace s ((x + b) ^ 7) + gf2Trace s (x ^ 7) =
      quadTraceGen (b ^ 2) (b ^ (2 ^ (s - 1)) + b ^ 4)
        (b ^ (3 * 2 ^ (s - 2)) + b ^ (5 * 2 ^ (s - 1)) + b ^ 6) (b ^ 7) x := by
  have hs1 : 1 ≤ s := by omega
  have h2 : (2 : GF2 s) = 0 := CharTwo.two_eq_zero
  have he : (x + b) ^ 7 = x ^ 7 +
      (x ^ 6 * b + x ^ 5 * b ^ 2 + x ^ 4 * b ^ 3 + x ^ 3 * b ^ 4 +
       x ^ 2 * b ^ 5 + x * b ^ 6 + b ^ 7) := by
    linear_combination h2 * (3 * x ^ 6 * b + 10 * x ^ 5 * b ^ 2 + 17 * x ^ 4 * b ^ 3 +
      17 * x ^ 3 * b ^ 4 + 10 * x ^ 2 * b ^ 5 + 3 * x * b ^ 6)
  rw [he, tr_double_cancel]
  have tr_add : ∀ u v : GF2 s, gf2Trace s (u + v) = gf2Trace s u + gf2Trace s v :=
    fun u v => map_add (Algebra.trace (ZMod 2) (GF2 s)) u v
  simp only [tr_add]
  rw [← fold_sq6_gen hs1 b x, ← fold_four43_gen hs b x, ← fold_sq25_gen hs1 b x,
    gf2Trace_sq, tr_pow_four, gf2Trace_sq]
  simp only [quadTraceGen, add_mul, tr_add]
  rw [mul_comm (x ^ 5) (b ^ 2), mul_comm (x ^ 3) (b ^ 4), mul_comm x (b ^ 6)]
  abel

private theorem qSignedDiagonal_conj {s : ℕ} (a : ℕ) (b eta : GF2 s) (f : GF2 s → ZMod 2) :
    qSignedShift 0 f * (Complex.I ^ a • qSignedShift b (fun x => gf2Trace s (eta * x))) *
      (qSignedShift 0 f)ᴴ =
    Complex.I ^ a • qSignedShift b (fun x => f (x + b) + gf2Trace s (eta * x) + f x) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, qSignedShift_conjTranspose, qSignedShift_mul,
    qSignedShift_mul]
  simp only [zero_add, add_zero]

private theorem qU1Seventh_eq_signed {s : ℕ} :
    qU1Seventh s = qSignedShift 0 (fun x => gf2Trace s (x ^ 7)) := by
  rw [qSignedShift, qX_zero, Matrix.one_mul]
  unfold qU1Seventh qDiagGate
  congr 1
  funext x
  simpa [one_mul] using expIpi_eq_qPhaseGen (gf2Trace s (x ^ 7))

/-- `U_1^{(7)}` lies in the third level of the Clifford hierarchy for every `s ≥ 2`. -/
theorem qU1Seventh_in_third_level {s : ℕ} (hs : 2 ≤ s) :
    InQuditThirdLevelGen (qU1Seventh s) := by
  refine ⟨qU1Seventh_unitary s, ?_⟩
  rintro P ⟨a, b, eta, rfl⟩
  rw [qU1Seventh_eq_signed]
  change IsQuditCliffordGen (qSignedShift 0 (fun x => gf2Trace s (x ^ 7)) *
    (Complex.I ^ a • qSignedShift b (fun x => gf2Trace s (eta * x))) *
    (qSignedShift 0 (fun x => gf2Trace s (x ^ 7)))ᴴ)
  rw [qSignedDiagonal_conj]
  apply ipow_smul_clifford
  apply qSignedShift_clifford
  have he : (fun x => gf2Trace s ((x + b) ^ 7) + gf2Trace s (eta * x) + gf2Trace s (x ^ 7)) =
      quadTraceGen (b ^ 2) (b ^ (2 ^ (s - 1)) + b ^ 4)
        (b ^ (3 * 2 ^ (s - 2)) + b ^ (5 * 2 ^ (s - 1)) + b ^ 6 + eta) (b ^ 7) := by
    funext x
    have tr_add : ∀ u v : GF2 s, gf2Trace s (u + v) = gf2Trace s u + gf2Trace s v :=
      fun u v => map_add (Algebra.trace (ZMod 2) (GF2 s)) u v
    calc gf2Trace s ((x + b) ^ 7) + gf2Trace s (eta * x) + gf2Trace s (x ^ 7)
        = (gf2Trace s ((x + b) ^ 7) + gf2Trace s (x ^ 7)) + gf2Trace s (eta * x) := by abel
      _ = _ := by
          rw [seventh_trace_deriv_gen hs]
          simp only [quadTraceGen, add_mul, tr_add]
          abel
  rw [he]
  exact quadTraceGen_affineDeriv hs _ _ _ _

private theorem qSignedShift_pauli_affine {s : ℕ} {b : GF2 s} {f : GF2 s → ZMod 2}
    (hP : IsQuditPauliGen (qSignedShift b f)) :
    ∃ c d, ∀ x, f x = gf2Trace s (c * x) + d := by
  rcases hP with ⟨a, c, eta, he⟩
  have hc : c = b := by
    by_contra hn
    have hh := congrArg (fun M : Matrix (GF2 s) (GF2 s) ℂ => M b 0) he
    have hh0 : qPhaseGen (f 0) = 0 := by
      simpa [qSignedShift_entry, qXZ_entry, Ne.symm hn] using hh
    exact qPhaseGen_ne_zero (f 0) hh0
  subst c
  have he0 : qPhaseGen (f 0) = Complex.I ^ a := by
    have hh := congrArg (fun M : Matrix (GF2 s) (GF2 s) ℂ => M b 0) he
    simpa [qSignedShift_entry, qXZ_entry, gf2Trace, qPhaseGen_zero] using hh
  refine ⟨eta, f 0, ?_⟩
  intro x
  apply qPhaseGen_inj
  have hh := congrArg (fun M : Matrix (GF2 s) (GF2 s) ℂ => M (x + b) x) he
  have hhx : qPhaseGen (f x) = Complex.I ^ a * qPhaseGen (gf2Trace s (eta * x)) := by
    simpa only [Matrix.smul_apply, smul_eq_mul, qSignedShift_entry, qXZ_entry, ↓reduceIte] using hh
  rw [qPhaseGen_add, hhx, ← he0]
  exact mul_comm _ _

/-- For every `s ≥ 5`, there exists `y ∈ 𝔽_{2^s}` with `y^(2^(s-2)) + y^4 ≠ 0`
(since raising `y^(2^(s-2)) = y^4` to the 4th power would force `y^16 - y = 0`
for all `2^s ≥ 32` elements of `𝔽_{2^s}`). -/
private theorem exists_fourth_trace_polarizer_gen {s : ℕ} (hs : 5 ≤ s) :
    ∃ y : GF2 s, y ^ (2 ^ (s - 2)) + y ^ 4 ≠ 0 := by
  classical
  by_contra! hf
  have h16 : ∀ y : GF2 s, y ^ 16 - y = 0 := by
    intro y
    have hy4 : y ^ (2 ^ (s - 2)) = y ^ 4 := by
      have h0 := hf y
      have h2 : (2 : GF2 s) = 0 := CharTwo.two_eq_zero
      linear_combination h0 - h2 * y ^ 4
    have hpow4 := congrArg (fun z : GF2 s => z ^ 4) hy4
    rw [← pow_mul, show 2 ^ (s - 2) * 4 = 2 ^ s by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)],
      gf2_pow_card (by omega), ← pow_mul] at hpow4
    rw [← hpow4, sub_self]
  let p : Polynomial (GF2 s) := Polynomial.X ^ 16 - Polynomial.X
  have hdeg : p.natDegree ≤ 16 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp
  have hcard : 16 < Fintype.card (GF2 s) := by
    rw [card_GF2 s (by omega)]
    calc 16 < 32 := by norm_num
      _ = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hp0 : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    Function.injective_id (fun y => by simpa [p] using h16 y) (lt_of_le_of_lt hdeg hcard)
  have hcoeff := congrArg (fun q : Polynomial (GF2 s) => q.coeff 16) hp0
  simp only [p, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_zero, ↓reduceIte] at hcoeff
  have h116 : (1 : ℕ) ≠ 16 := by decide
  simp only [h116, ↓reduceIte, sub_zero] at hcoeff
  exact one_ne_zero hcoeff

/-- `U_1^{(7)}` is NOT Clifford for every `s ≥ 5`. -/
theorem qU1Seventh_not_clifford {s : ℕ} (hs : 5 ≤ s) :
    ¬ IsQuditCliffordGen (qU1Seventh s) := by
  have hs2 : 2 ≤ s := by omega
  intro hU
  have hp := hU.2 (Complex.I ^ 0 • qSignedShift 1 (fun x => gf2Trace s (0 * x))) ⟨0, 1, 0, rfl⟩
  have tr_zero : gf2Trace s 0 = 0 := map_zero (Algebra.trace (ZMod 2) (GF2 s))
  rw [qU1Seventh_eq_signed, qSignedDiagonal_conj] at hp
  simp only [pow_zero, one_smul, zero_mul, tr_zero, add_zero] at hp
  obtain ⟨c, d, h⟩ := qSignedShift_pauli_affine hp
  have h5 : ∀ x : GF2 s, gf2Trace s (x ^ 5 + x + 1) = gf2Trace s (c * x) + d := by
    intro x
    have he := seventh_trace_deriv_gen hs2 1 x
    simp only [one_pow, gf2_add_self, zero_add, quadTraceGen, one_mul, zero_mul, add_zero] at he
    exact he.symm.trans (h x)
  have tr_add : ∀ u v : GF2 s, gf2Trace s (u + v) = gf2Trace s u + gf2Trace s v :=
    fun u v => map_add (Algebra.trace (ZMod 2) (GF2 s)) u v
  have hpolar : ∀ x y : GF2 s, gf2Trace s (x ^ 4 * y + x * y ^ 4) = 0 := by
    intro x y
    have h2 : (2 : GF2 s) = 0 := CharTwo.two_eq_zero
    have he : (x + y) ^ 5 + (x + y) + 1 =
        (x ^ 5 + x + 1) + (y ^ 5 + y + 1) + (0 ^ 5 + 0 + 1) + (x ^ 4 * y + x * y ^ 4) := by
      linear_combination h2 * (2 * x ^ 4 * y + 5 * x ^ 3 * y ^ 2 + 5 * x ^ 2 * y ^ 3 +
        2 * x * y ^ 4 - 1)
    have ht : gf2Trace s ((x + y) ^ 5 + (x + y) + 1) =
        gf2Trace s (x ^ 5 + x + 1) + gf2Trace s (y ^ 5 + y + 1) +
        gf2Trace s (0 ^ 5 + 0 + 1) + gf2Trace s (x ^ 4 * y + x * y ^ 4) := by
      rw [he, tr_add, tr_add, tr_add]
    rw [h5 (x + y), h5 x, h5 y, h5 0, mul_add, tr_add, mul_zero, tr_zero, zero_add] at ht
    have h2z : (2 : ZMod 2) = 0 := by decide
    linear_combination -ht - h2z * d
  obtain ⟨y, hy⟩ := exists_fourth_trace_polarizer_gen hs
  apply hy
  apply gf2Trace_pair_nondegenerate
  intro x
  calc gf2Trace s ((y ^ (2 ^ (s - 2)) + y ^ 4) * x)
      = gf2Trace s (x ^ 4 * y + x * y ^ 4) := by
        rw [add_mul, tr_add, ← tr_mul_four_gen hs2 y x, ← tr_add]
        congr 1; ring
    _ = 0 := hpolar x y

/-- **Lemma 3.1.1 (arXiv:2408.07764v2, pp. 22–24, Eqs. (120), (139)–(141))**:
for EVERY `s ≥ 5` (`q = 2^s`), the diagonal gate `U_1^{(7)}` is unitary, lies in
the third level of the qudit Clifford hierarchy, and is non-Clifford. -/
theorem lemma_3_1_1_general (s : ℕ) (hs : 5 ≤ s) :
    InQuditThirdLevelGen (qU1Seventh s) ∧ ¬ IsQuditCliffordGen (qU1Seventh s) :=
  ⟨qU1Seventh_in_third_level (by omega), qU1Seventh_not_clifford hs⟩

end Qatlib.Papers.MagicDistill24.Complete
