/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Tactic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QatlibQuantumErrorCorrection.Papers.NLTSAnshu23.MainResults.Model.SourceModel

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# QuantumStatesAndFact3 — Density Matrices, CSS Hamiltonians, and Fact 3

Anshu–Breuckmann–Nirkhe, *NLTS Hamiltonians from good quantum codes*,
fixed arXiv:2206.13228v4 (STOC 2023; v4 dated 2024-12-05).

This module establishes from first principles:
1. Pure and mixed quantum states (`DensityMatrix n`: positive semidefinite,
   unit-trace `2^n × 2^n` complex matrices), the `n`-qubit Hadamard unitary
   `H^{⊗n}`, and the standard-basis (`D_z`) and Hadamard-basis (`D_x`)
   measurement distributions.
2. Exact CSS local-Hamiltonian energy identities:
   `tr(H_z ρ) = E_{y ~ D_z}[|H_z y|]` and `tr(H_x ρ) = E_{y ~ D_x}[|H_x y|]`,
   Markov concentration on approximate codewords `G_{ε₁}^z`, `G_{ε₁}^x` with
   mass `≥ 199/200`, and verification that the CSS Hamiltonian is Hermitian,
   positive semidefinite, commuting, `O(1)`-local, and frustration-free (with an
   explicit normalized zero-energy logical codeword state).
3. First-principles proof of **Fact 3** (p. 4 & Appendix p. 8) for ALL pure and
   mixed density matrices `ρ`:
   `D_x(T) ≤ 2 √(1 - D_z(S)) + |S| · |T| / 2^n`
   (and symmetrically with `D_x` and `D_z` swapped).
-/

noncomputable section

open scoped BigOperators Matrix ComplexOrder
open Matrix Qatlib.Papers.NLTSAnshu23.MainResults.Model

namespace Qatlib.Papers.NLTSAnshu23.Complete

private theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private theorem zmod2_add_self (b : ZMod 2) : b + b = 0 := by
  fin_cases b <;> decide

private theorem bitString_add_self {n : ℕ} (x : BitString n) : x + x = 0 := by
  ext i; exact zmod2_add_self (x i)

private theorem bitString_add_eq_zero_iff {n : ℕ} (x y : BitString n) : x + y = 0 ↔ x = y := by
  constructor
  · intro h; ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (y i) with hy | hy <;>
      simp_all
  · rintro rfl; exact bitString_add_self x

/-! ## Binary inner product, signs, and the `n`-qubit Hadamard transform -/

/-- Binary dot product `x · y = ∑_i x_i y_i ∈ 𝔽₂`. -/
def bitDot {n : ℕ} (x y : BitString n) : ZMod 2 :=
  ∑ i : Fin n, x i * y i

theorem bitDot_comm {n : ℕ} (x y : BitString n) : bitDot x y = bitDot y x := by
  unfold bitDot
  exact Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)

theorem bitDot_add_left {n : ℕ} (x y z : BitString n) :
    bitDot (x + y) z = bitDot x z + bitDot y z := by
  unfold bitDot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [add_mul]

theorem bitDot_add_right {n : ℕ} (x y z : BitString n) :
    bitDot x (y + z) = bitDot x y + bitDot x z := by
  rw [bitDot_comm, bitDot_add_left, bitDot_comm y x, bitDot_comm z x]

theorem bitDot_zero_left {n : ℕ} (y : BitString n) : bitDot 0 y = 0 := by
  simp [bitDot]

theorem bitDot_zero_right {n : ℕ} (x : BitString n) : bitDot x 0 = 0 := by
  simp [bitDot]

/-- Sign character `(-1)^b ∈ {±1} ⊂ ℂ` for `b ∈ 𝔽₂`. -/
def signZMod2 (b : ZMod 2) : ℂ :=
  if b = 0 then 1 else -1

theorem signZMod2_zero : signZMod2 0 = 1 := rfl

theorem signZMod2_one : signZMod2 1 = -1 := by simp [signZMod2]

theorem signZMod2_add (a b : ZMod 2) : signZMod2 (a + b) = signZMod2 a * signZMod2 b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [signZMod2, zmod2_add_self]

theorem signZMod2_star (b : ZMod 2) : star (signZMod2 b) = signZMod2 b := by
  fin_cases b <;> simp [signZMod2]

theorem signZMod2_sq (b : ZMod 2) : signZMod2 b * signZMod2 b = 1 := by
  fin_cases b <;> simp [signZMod2]

theorem signZMod2_norm (b : ZMod 2) : ‖signZMod2 b‖ = 1 := by
  fin_cases b <;> simp [signZMod2]

/-- Character orthogonality on `𝔽₂^n`: `∑_y (-1)^{x·y} = 2^n` if `x = 0`, else `0`. -/
theorem sum_signZMod2_bitDot {n : ℕ} (x : BitString n) :
    (∑ y : BitString n, signZMod2 (bitDot x y)) = if x = 0 then (2 : ℂ) ^ n else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte, bitDot_zero_left, signZMod2_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hxi0 : x i₀ = 1 := by
      rcases zmod2_cases (x i₀) with h | h
      · exact absurd h hi₀
      · exact h
    let e : BitString n := Pi.single i₀ 1
    have hdot_e : bitDot x e = 1 := by
      unfold bitDot
      rw [Finset.sum_eq_single i₀]
      · simp [e, hxi0]
      · intro j _ hji; simp [e, Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hshift : (∑ y : BitString n, signZMod2 (bitDot x y)) =
        ∑ y : BitString n, signZMod2 (bitDot x (y + e)) :=
      (Fintype.sum_equiv (Equiv.addRight e)
        (fun y => signZMod2 (bitDot x (y + e)))
        (fun y => signZMod2 (bitDot x y))
        fun _ => rfl).symm
    have hneg : (∑ y : BitString n, signZMod2 (bitDot x (y + e))) =
        -(∑ y : BitString n, signZMod2 (bitDot x y)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [bitDot_add_right, hdot_e, signZMod2_add, signZMod2_one, mul_neg_one]
    have heq : (∑ y : BitString n, signZMod2 (bitDot x y)) =
        -(∑ y : BitString n, signZMod2 (bitDot x y)) := hshift.trans hneg
    have h2 : (2 : ℂ) * (∑ y : BitString n, signZMod2 (bitDot x y)) = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The `n`-qubit Hadamard transform `H^{⊗n}` on the computational basis `{0, 1}^n`. -/
def hadamardMat (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun x y => (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * signZMod2 (bitDot x y)

theorem hadamardMat_isHermitian (n : ℕ) : (hadamardMat n)ᴴ = hadamardMat n := by
  ext x y
  simp only [Matrix.conjTranspose_apply, hadamardMat, Matrix.of_apply, star_mul',
    signZMod2_star, Complex.star_def, Complex.conj_ofReal, bitDot_comm]

theorem hadamardMat_mul_self (n : ℕ) : hadamardMat n * hadamardMat n = 1 := by
  ext x z
  simp only [Matrix.mul_apply, hadamardMat, Matrix.of_apply, Matrix.one_apply]
  have hrew : ∀ y : BitString n,
      (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * signZMod2 (bitDot x y) *
      ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * signZMod2 (bitDot y z)) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) * signZMod2 (bitDot (x + z) y) := by
    intro y
    rw [bitDot_add_left, signZMod2_add, bitDot_comm z y]
    have hsq : (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) = (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    linear_combination signZMod2 (bitDot x y) * signZMod2 (bitDot y z) * hsq
  simp_rw [hrew, ← Finset.mul_sum, sum_signZMod2_bitDot]
  rw [if_congr (bitString_add_eq_zero_iff x z) rfl rfl]
  split_ifs
  · have hne : ((2 : ℂ) ^ n) ≠ 0 := by positivity
    push_cast
    exact inv_mul_cancel₀ hne
  · simp

theorem hadamardMat_normSq_preserve {n : ℕ} (v : BitString n → ℂ) :
    ∑ x : BitString n, Complex.normSq ((hadamardMat n *ᵥ v) x) =
      ∑ x : BitString n, Complex.normSq (v x) := by
  have hinner : ∀ u : BitString n → ℂ,
      (∑ x : BitString n, (Complex.normSq (u x) : ℂ)) =
        ∑ x : BitString n, star (u x) * u x := by
    intro u
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hC : (∑ x : BitString n, (Complex.normSq ((hadamardMat n *ᵥ v) x) : ℂ)) =
      ∑ x : BitString n, (Complex.normSq (v x) : ℂ) := by
    rw [hinner, hinner]
    have h1 : (∑ x : BitString n, star ((hadamardMat n *ᵥ v) x) * (hadamardMat n *ᵥ v) x) =
        ∑ a : BitString n, ∑ b : BitString n,
          star (v a) * ((hadamardMat n)ᴴ * hadamardMat n) a b * v b := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.mul_apply,
        Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun x _ => by ring
    rw [h1, hadamardMat_isHermitian, hadamardMat_mul_self]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  exact_mod_cast hC

theorem hadamardMat_conj_zPauli {n : ℕ} (w : BitString n) :
    hadamardMat n * zPauliOp w * hadamardMat n = xPauliOp w := by
  ext a b
  simp only [Matrix.mul_apply, hadamardMat, Matrix.of_apply, zPauliOp, Matrix.diagonal_apply,
    xPauliOp]
  have hinner : ∀ x : BitString n,
      (∑ y : BitString n,
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * signZMod2 (bitDot a y) *
          (if y = x then (if (∑ i, w i * y i) = 0 then (1 : ℂ) else -1) else 0)) =
      (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * signZMod2 (bitDot a x) *
        signZMod2 (bitDot w x) := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp [signZMod2, bitDot]
    · intro y _ hyx; simp [hyx]
    · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [hinner]
  have hrew : ∀ x : BitString n,
      (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * signZMod2 (bitDot a x) * signZMod2 (bitDot w x) *
      ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * signZMod2 (bitDot x b)) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) * signZMod2 (bitDot (a + (b + w)) x) := by
    intro x
    rw [bitDot_add_left, bitDot_add_left, signZMod2_add, signZMod2_add, bitDot_comm b x]
    have hsq : (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) = (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    linear_combination signZMod2 (bitDot a x) * signZMod2 (bitDot w x) * signZMod2 (bitDot x b) * hsq
  simp_rw [hrew, ← Finset.mul_sum, sum_signZMod2_bitDot]
  rw [if_congr (bitString_add_eq_zero_iff a (b + w)) rfl rfl]
  split_ifs
  · push_cast
    exact inv_mul_cancel₀ (by positivity)
  · simp

theorem hadamardMat_conj_xPauli {n : ℕ} (w : BitString n) :
    hadamardMat n * xPauliOp w * hadamardMat n = zPauliOp w := by
  rw [← hadamardMat_conj_zPauli w]
  calc hadamardMat n * (hadamardMat n * zPauliOp w * hadamardMat n) * hadamardMat n
      = (hadamardMat n * hadamardMat n) * zPauliOp w * (hadamardMat n * hadamardMat n) := by
        simp only [Matrix.mul_assoc]
    _ = zPauliOp w := by rw [hadamardMat_mul_self, Matrix.one_mul, Matrix.mul_one]

/-! ## Quantum states (pure & mixed density matrices) and `D_z`, `D_x` -/

/-- A normalized pure quantum state on `n` qubits. -/
def IsPureState {n : ℕ} (ψ : BitString n → ℂ) : Prop :=
  ∑ x : BitString n, Complex.normSq (ψ x) = 1

/-- Density matrix `|ψ⟩⟨ψ|` of a pure state `ψ`. -/
def pureDensity {n : ℕ} (ψ : BitString n → ℂ) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun a b => ψ a * star (ψ b)

/-- A valid mixed quantum state (density matrix) on `n` qubits:
positive semidefinite with unit trace. -/
structure DensityMatrix (n : ℕ) where
  mat : Matrix (BitString n) (BitString n) ℂ
  posSemidef : mat.PosSemidef
  trace_eq_one : Matrix.trace mat = 1

theorem pureDensity_posSemidef {n : ℕ} (ψ : BitString n → ℂ) :
    (pureDensity ψ).PosSemidef := by
  have hH : (pureDensity ψ).IsHermitian := by
    ext a b
    simp [Matrix.conjTranspose_apply, pureDensity, mul_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v => ?_⟩
  have heq : star v ⬝ᵥ (pureDensity ψ *ᵥ v) =
      star (∑ b : BitString n, star (ψ b) * v b) * (∑ b : BitString n, star (ψ b) * v b) := by
    simp only [dotProduct, Matrix.mulVec, pureDensity, Matrix.of_apply, Pi.star_apply,
      star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [heq, mul_comm, Complex.star_def, Complex.mul_conj]
  exact_mod_cast Complex.normSq_nonneg _

theorem pureDensity_trace {n : ℕ} {ψ : BitString n → ℂ} (hψ : IsPureState ψ) :
    Matrix.trace (pureDensity ψ) = 1 := by
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply]
  have hrew : ∀ x : BitString n, ψ x * star (ψ x) = (Complex.normSq (ψ x) : ℂ) := fun x => by
    rw [Complex.star_def, Complex.mul_conj]
  simp_rw [hrew]
  exact_mod_cast hψ

/-- Package a normalized pure state as a `DensityMatrix`. -/
def DensityMatrix.ofPure {n : ℕ} (ψ : BitString n → ℂ) (hψ : IsPureState ψ) :
    DensityMatrix n where
  mat := pureDensity ψ
  posSemidef := pureDensity_posSemidef ψ
  trace_eq_one := pureDensity_trace hψ

/-- Standard-basis (`Z`) measurement distribution `D_z(x) = ⟨x| ρ |x⟩`. -/
def distZ {n : ℕ} (ρ : DensityMatrix n) : Distribution n :=
  fun x => (ρ.mat x x).re

/-- Hadamard-basis (`X`) measurement distribution `D_x(x) = ⟨x| H^{⊗n} ρ H^{⊗n} |x⟩`. -/
def distX {n : ℕ} (ρ : DensityMatrix n) : Distribution n :=
  fun x => ((hadamardMat n * ρ.mat * hadamardMat n) x x).re

/-- Pure-state standard-basis distribution `D_z(x) = |ψ(x)|²`. -/
def pureDistZ {n : ℕ} (ψ : BitString n → ℂ) : Distribution n :=
  fun x => Complex.normSq (ψ x)

/-- Pure-state Hadamard-basis distribution `D_x(x) = |(H^{⊗n} ψ)(x)|²`. -/
def pureDistX {n : ℕ} (ψ : BitString n → ℂ) : Distribution n :=
  fun x => Complex.normSq ((hadamardMat n *ᵥ ψ) x)

theorem distZ_ofPure {n : ℕ} (ψ : BitString n → ℂ) (hψ : IsPureState ψ) :
    distZ (DensityMatrix.ofPure ψ hψ) = pureDistZ ψ := by
  ext x
  simp only [distZ, DensityMatrix.ofPure, pureDensity, Matrix.of_apply, pureDistZ,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem distX_ofPure {n : ℕ} (ψ : BitString n → ℂ) (hψ : IsPureState ψ) :
    distX (DensityMatrix.ofPure ψ hψ) = pureDistX ψ := by
  ext x
  simp only [distX, DensityMatrix.ofPure, pureDistX]
  have hmat : (hadamardMat n * pureDensity ψ * hadamardMat n) x x =
      (hadamardMat n *ᵥ ψ) x * star ((hadamardMat n *ᵥ ψ) x) := by
    simp only [Matrix.mul_apply, pureDensity, Matrix.of_apply, Matrix.mulVec, dotProduct,
      star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    have hH : star (hadamardMat n x b) = hadamardMat n b x := by
      have := congrFun (congrFun (hadamardMat_isHermitian n) b) x
      simpa [Matrix.conjTranspose_apply] using this
    rw [hH]
    ring
  rw [hmat, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- Conjugate of a density matrix by `H^{⊗n}` is again a density matrix. -/
def DensityMatrix.hadamardConj {n : ℕ} (ρ : DensityMatrix n) : DensityMatrix n where
  mat := hadamardMat n * ρ.mat * hadamardMat n
  posSemidef := by
    have h := ρ.posSemidef.conjTranspose_mul_mul_same (hadamardMat n)
    rwa [hadamardMat_isHermitian] at h
  trace_eq_one := by
    rw [Matrix.trace_mul_cycle, hadamardMat_mul_self, Matrix.one_mul, ρ.trace_eq_one]

theorem distZ_hadamardConj {n : ℕ} (ρ : DensityMatrix n) :
    distZ ρ.hadamardConj = distX ρ := rfl

theorem distX_hadamardConj {n : ℕ} (ρ : DensityMatrix n) :
    distX ρ.hadamardConj = distZ ρ := by
  ext x
  simp only [distX, distZ, DensityMatrix.hadamardConj]
  have h : hadamardMat n * (hadamardMat n * ρ.mat * hadamardMat n) * hadamardMat n = ρ.mat := by
    calc hadamardMat n * (hadamardMat n * ρ.mat * hadamardMat n) * hadamardMat n
        = (hadamardMat n * hadamardMat n) * ρ.mat * (hadamardMat n * hadamardMat n) := by
          simp only [Matrix.mul_assoc]
      _ = ρ.mat := by rw [hadamardMat_mul_self, Matrix.one_mul, Matrix.mul_one]
  rw [h]

theorem distZ_isProbability {n : ℕ} (ρ : DensityMatrix n) : (distZ ρ).IsProbability := by
  constructor
  · intro x
    have hdiag := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 (Pi.single x 1)
    have hval : star (Pi.single x (1 : ℂ)) ⬝ᵥ (ρ.mat *ᵥ Pi.single x 1) = ρ.mat x x := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval] at hdiag
    exact (Complex.nonneg_iff.mp hdiag).1
  · have htr := congrArg Complex.re ρ.trace_eq_one
    simpa [distZ, Matrix.trace, Matrix.diag] using htr

theorem distX_isProbability {n : ℕ} (ρ : DensityMatrix n) : (distX ρ).IsProbability :=
  distZ_isProbability ρ.hadamardConj

/-! ## Spectral decomposition of density matrices -/

/-- Any density matrix `ρ` decomposes as a convex combination of normalized pure
states (its orthonormal eigenbasis). -/
theorem densityMatrix_spectral_decomp {n : ℕ} (ρ : DensityMatrix n) :
    ∃ (lam : BitString n → ℝ) (v : BitString n → BitString n → ℂ),
      (∀ i, 0 ≤ lam i) ∧
      (∑ i, lam i = 1) ∧
      (∀ i, IsPureState (v i)) ∧
      ρ.mat = ∑ i : BitString n, (lam i : ℂ) • pureDensity (v i) := by
  have hH : ρ.mat.IsHermitian := ρ.posSemidef.isHermitian
  let lam : BitString n → ℝ := hH.eigenvalues
  let v : BitString n → BitString n → ℂ := fun i x => hH.eigenvectorBasis i x
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => ρ.posSemidef.eigenvalues_nonneg i
  have hv_norm : ∀ i, IsPureState (v i) := by
    intro i
    unfold IsPureState
    have hunit : ‖hH.eigenvectorBasis i‖ = 1 :=
      (Orthonormal.norm_eq_one hH.eigenvectorBasis.orthonormal i)
    have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = ∑ x : BitString n, Complex.normSq (v i x) := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.normSq_eq_norm_sq]
    rw [← hsq, hunit, one_pow]
  have hmat_eq : ρ.mat = ∑ i : BitString n, (lam i : ℂ) • pureDensity (v i) := by
    have hspec := hH.spectral_theorem
    -- `hH.spectral_theorem` says `ρ = U * diagonal eigenvalues * Uᴴ`
    ext a b
    have hab := congrFun (congrFun hspec a) b
    rw [hab]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
      pureDensity, Matrix.of_apply, smul_eq_mul, Function.comp_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v, lam]
    have hcoe : (RCLike.ofReal (hH.eigenvalues i) : ℂ) = (hH.eigenvalues i : ℂ) := rfl
    rw [hcoe]
    ring
  have hlam_sum : ∑ i, lam i = 1 := by
    have htr := ρ.trace_eq_one
    rw [hmat_eq, Matrix.trace_sum] at htr
    have htr' : (∑ i : BitString n, (lam i : ℂ)) = 1 := by
      rw [← htr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.trace_smul, smul_eq_mul, pureDensity_trace (hv_norm i), mul_one]
    exact_mod_cast htr'
  exact ⟨lam, v, hlam_nn, hlam_sum, hv_norm, hmat_eq⟩

/-! ## First-principles proof of Fact 3 (Appendix p. 8) -/

/-- **Fact 3 for pure states (Appendix p. 8)**:
For ANY normalized `n`-qubit pure state `ψ` and ANY subsets `S, T ⊆ {0, 1}^n`,
`D_x(T) ≤ 2 √(1 - D_z(S)) + |S| · |T| / 2^n`. -/
theorem fact3_pure {n : ℕ} (ψ : BitString n → ℂ) (hψ : IsPureState ψ)
    (S T : Finset (BitString n)) :
    (pureDistX ψ).mass T ≤
      2 * Real.sqrt (1 - (pureDistZ ψ).mass S) +
        (S.card : ℝ) * (T.card : ℝ) / (2 : ℝ) ^ n := by
  let C : ℝ := (pureDistZ ψ).mass S
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
  have hC_le1 : C ≤ 1 := by
    have hle : ∑ x ∈ S, Complex.normSq (ψ x) ≤ ∑ x : BitString n, Complex.normSq (ψ x) :=
      Finset.sum_le_univ_sum_of_nonneg fun x => Complex.normSq_nonneg _
    rwa [hψ] at hle
  have hT_le1 : (pureDistX ψ).mass T ≤ 1 := by
    have hle : ∑ x ∈ T, Complex.normSq ((hadamardMat n *ᵥ ψ) x) ≤
        ∑ x : BitString n, Complex.normSq ((hadamardMat n *ᵥ ψ) x) :=
      Finset.sum_le_univ_sum_of_nonneg fun x => Complex.normSq_nonneg _
    rw [hadamardMat_normSq_preserve, hψ] at hle
    exact hle
  by_cases hC0 : C = 0
  · have hRHS : 2 * Real.sqrt (1 - C) = 2 := by rw [hC0, sub_zero, Real.sqrt_one, mul_one]
    have hcard_nn : 0 ≤ (S.card : ℝ) * (T.card : ℝ) / (2 : ℝ) ^ n := by positivity
    dsimp only [C] at hRHS
    linarith
  · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
    have hsqrtC_pos : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC_pos
    -- Normalized projection `ψ'` of `ψ` onto `S`:
    let ψ' : BitString n → ℂ := fun x =>
      if x ∈ S then ((Real.sqrt C)⁻¹ : ℝ) • ψ x else 0
    have hψ'_norm : IsPureState ψ' := by
      unfold IsPureState
      have hrew : ∀ x : BitString n, Complex.normSq (ψ' x) =
          if x ∈ S then C⁻¹ * Complex.normSq (ψ x) else 0 := by
        intro x
        by_cases hx : x ∈ S
        · simp only [ψ', hx, ↓reduceIte, Complex.real_smul, map_mul, Complex.normSq_ofReal]
          rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hC_pos)]
        · simp [ψ', hx]
      simp_rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.mul_sum]
      exact inv_mul_cancel₀ (ne_of_gt hC_pos)
    -- Step 1: Bound `D_x(ψ', T) ≤ |S| · |T| / 2^n` via Cauchy–Schwarz on `S`:
    have hψ'_bound : (pureDistX ψ').mass T ≤ (S.card : ℝ) * (T.card : ℝ) / (2 : ℝ) ^ n := by
      have hpt : ∀ x : BitString n, Complex.normSq ((hadamardMat n *ᵥ ψ') x) ≤
          (S.card : ℝ) / (2 : ℝ) ^ n := by
        intro x
        have hmv : (hadamardMat n *ᵥ ψ') x =
            (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
              ∑ z ∈ S, signZMod2 (bitDot x z) * ψ' z := by
          simp only [Matrix.mulVec, dotProduct, hadamardMat, Matrix.of_apply, mul_assoc,
            ← Finset.mul_sum]
          congr 1
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun z _ hz => ?_
          simp [ψ', hz]
        rw [hmv, map_mul, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by positivity)]
        have hcs : Complex.normSq (∑ z ∈ S, signZMod2 (bitDot x z) * ψ' z) ≤
            (S.card : ℝ) * ∑ z ∈ S, Complex.normSq (ψ' z) := by
          rw [Complex.normSq_eq_norm_sq]
          have htri : ‖∑ z ∈ S, signZMod2 (bitDot x z) * ψ' z‖ ≤ ∑ z ∈ S, ‖ψ' z‖ := by
            calc ‖∑ z ∈ S, signZMod2 (bitDot x z) * ψ' z‖
                ≤ ∑ z ∈ S, ‖signZMod2 (bitDot x z) * ψ' z‖ := norm_sum_le _ _
              _ = ∑ z ∈ S, ‖ψ' z‖ := Finset.sum_congr rfl fun z _ => by
                    rw [norm_mul, signZMod2_norm, one_mul]
          have hsq_le : ‖∑ z ∈ S, signZMod2 (bitDot x z) * ψ' z‖ ^ 2 ≤ (∑ z ∈ S, ‖ψ' z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          have hcs_real : (∑ z ∈ S, (1 : ℝ) * ‖ψ' z‖) ^ 2 ≤
              (∑ z ∈ S, (1 : ℝ) ^ 2) * (∑ z ∈ S, ‖ψ' z‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun z => ‖ψ' z‖)
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs_real
          have hns : ∑ z ∈ S, ‖ψ' z‖ ^ 2 = ∑ z ∈ S, Complex.normSq (ψ' z) :=
            Finset.sum_congr rfl fun z _ => (Complex.normSq_eq_norm_sq _).symm
          rw [hns] at hcs_real
          exact le_trans hsq_le hcs_real
        have hsum_S : ∑ z ∈ S, Complex.normSq (ψ' z) = 1 := by
          rw [← hψ'_norm]
          refine Finset.sum_subset (Finset.subset_univ S) fun z _ hz => ?_
          simp [ψ', hz]
        rw [hsum_S, mul_one] at hcs
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hcs (by positivity)
      calc (pureDistX ψ').mass T
          = ∑ x ∈ T, Complex.normSq ((hadamardMat n *ᵥ ψ') x) := rfl
        _ ≤ ∑ _x ∈ T, ((S.card : ℝ) / (2 : ℝ) ^ n) := Finset.sum_le_sum fun x _ => hpt x
        _ = (S.card : ℝ) * (T.card : ℝ) / (2 : ℝ) ^ n := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
    -- Step 2: Trace-distance bound `D_x(ψ, T) - D_x(ψ', T) ≤ 2 √(1 - C)` via
    -- `|u_x|² - |w_x|² = Re((u_x - w_x) conj(u_x + w_x))` + Cauchy–Schwarz!
    let u : BitString n → ℂ := hadamardMat n *ᵥ ψ
    let w : BitString n → ℂ := hadamardMat n *ᵥ ψ'
    have hdiff_le : (pureDistX ψ).mass T - (pureDistX ψ').mass T ≤ 2 * Real.sqrt (1 - C) := by
      have hterm : ∀ x : BitString n,
          Complex.normSq (u x) - Complex.normSq (w x) ≤ ‖u x - w x‖ * ‖u x + w x‖ := by
        intro x
        have hre : ((u x - w x) * star (u x + w x)).re =
            Complex.normSq (u x) - Complex.normSq (w x) := by
          simp only [Complex.star_def, Complex.normSq_apply, Complex.mul_re, Complex.sub_re,
            Complex.sub_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
          ring
        rw [← hre]
        calc ((u x - w x) * star (u x + w x)).re
            ≤ ‖(u x - w x) * star (u x + w x)‖ := Complex.re_le_norm _
          _ = ‖u x - w x‖ * ‖u x + w x‖ := by rw [norm_mul, norm_star]
      have hsum_le : (pureDistX ψ).mass T - (pureDistX ψ').mass T ≤
          ∑ x ∈ T, ‖u x - w x‖ * ‖u x + w x‖ := by
        simp only [Distribution.mass, pureDistX, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun x _ => hterm x
      have hcs : (∑ x ∈ T, ‖u x - w x‖ * ‖u x + w x‖) ^ 2 ≤
          (∑ x ∈ T, ‖u x - w x‖ ^ 2) * (∑ x ∈ T, ‖u x + w x‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq T (fun x => ‖u x - w x‖) (fun x => ‖u x + w x‖)
      unfold IsPureState at hψ hψ'_norm
      have hsub_tot : ∑ x : BitString n, ‖u x - w x‖ ^ 2 = 2 - 2 * Real.sqrt C := by
        have hlin : ∀ x, u x - w x = (hadamardMat n *ᵥ (ψ - ψ')) x := fun x => by
          simp [u, w, Matrix.mulVec_sub]
        simp_rw [hlin, ← Complex.normSq_eq_norm_sq]
        rw [hadamardMat_normSq_preserve]
        have hpt : ∀ x, Complex.normSq ((ψ - ψ') x) =
            Complex.normSq (ψ x) + Complex.normSq (ψ' x) -
              (if x ∈ S then 2 * (Real.sqrt C)⁻¹ * Complex.normSq (ψ x) else 0) := by
          intro x
          by_cases hx : x ∈ S
          · simp only [Pi.sub_apply, ψ', hx, ↓reduceIte, Complex.real_smul, Complex.normSq_apply,
              Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im]
            ring
          · simp [Pi.sub_apply, ψ', hx]
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hψ, hψ'_norm,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
        have hmul : 2 * (Real.sqrt C)⁻¹ * C = 2 * Real.sqrt C := by
          calc 2 * (Real.sqrt C)⁻¹ * C
              = 2 * (Real.sqrt C)⁻¹ * (Real.sqrt C * Real.sqrt C) := by
                rw [Real.mul_self_sqrt (le_of_lt hC_pos)]
            _ = 2 * Real.sqrt C := by field_simp [ne_of_gt hsqrtC_pos]
        dsimp only [C, Distribution.mass, pureDistZ] at hmul ⊢
        linarith
      have hadd_tot : ∑ x : BitString n, ‖u x + w x‖ ^ 2 = 2 + 2 * Real.sqrt C := by
        have hlin : ∀ x, u x + w x = (hadamardMat n *ᵥ (ψ + ψ')) x := fun x => by
          simp [u, w, Matrix.mulVec_add]
        simp_rw [hlin, ← Complex.normSq_eq_norm_sq]
        rw [hadamardMat_normSq_preserve]
        have hpt : ∀ x, Complex.normSq ((ψ + ψ') x) =
            Complex.normSq (ψ x) + Complex.normSq (ψ' x) +
              (if x ∈ S then 2 * (Real.sqrt C)⁻¹ * Complex.normSq (ψ x) else 0) := by
          intro x
          by_cases hx : x ∈ S
          · simp only [Pi.add_apply, ψ', hx, ↓reduceIte, Complex.real_smul, Complex.normSq_apply,
              Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im]
            ring
          · simp [Pi.add_apply, ψ', hx]
        simp_rw [hpt, Finset.sum_add_distrib, hψ, hψ'_norm,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
        have hmul : 2 * (Real.sqrt C)⁻¹ * C = 2 * Real.sqrt C := by
          calc 2 * (Real.sqrt C)⁻¹ * C
              = 2 * (Real.sqrt C)⁻¹ * (Real.sqrt C * Real.sqrt C) := by
                rw [Real.mul_self_sqrt (le_of_lt hC_pos)]
            _ = 2 * Real.sqrt C := by field_simp [ne_of_gt hsqrtC_pos]
        dsimp only [C, Distribution.mass, pureDistZ] at hmul ⊢
        linarith
      have hT_sub : ∑ x ∈ T, ‖u x - w x‖ ^ 2 ≤ 2 - 2 * Real.sqrt C := by
        rw [← hsub_tot]
        exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
      have hT_add : ∑ x ∈ T, ‖u x + w x‖ ^ 2 ≤ 2 + 2 * Real.sqrt C := by
        rw [← hadd_tot]
        exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
      have hprod_le : (∑ x ∈ T, ‖u x - w x‖ * ‖u x + w x‖) ^ 2 ≤ (2 * Real.sqrt (1 - C)) ^ 2 := by
        have h1 : (2 - 2 * Real.sqrt C) * (2 + 2 * Real.sqrt C) = (2 * Real.sqrt (1 - C)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
          have hsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt (le_of_lt hC_pos)
          nlinarith
        rw [← h1]
        exact le_trans hcs (mul_le_mul hT_sub hT_add
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by have := Real.sqrt_le_one.mpr hC_le1; linarith))
      have hS_le : ∑ x ∈ T, ‖u x - w x‖ * ‖u x + w x‖ ≤ 2 * Real.sqrt (1 - C) := by
        nlinarith [Real.sqrt_nonneg (1 - C),
          Finset.sum_nonneg fun x (_ : x ∈ T) => mul_nonneg (norm_nonneg (u x - w x)) (norm_nonneg (u x + w x))]
      exact le_trans hsum_le hS_le
    linarith

/-- **Fact 3 for ALL mixed density matrices `ρ` (p. 4 & Appendix p. 8)**:
`D_x(T) ≤ 2 √(1 - D_z(S)) + |S| · |T| / 2^n`. -/
theorem fact3_density {n : ℕ} (ρ : DensityMatrix n) (S T : Finset (BitString n)) :
    (distX ρ).mass T ≤
      2 * Real.sqrt (1 - (distZ ρ).mass S) +
        (S.card : ℝ) * (T.card : ℝ) / (2 : ℝ) ^ n := by
  obtain ⟨lam, v, hlam_nn, hlam_sum, hv_norm, hmat⟩ := densityMatrix_spectral_decomp ρ
  have hDz : ∀ x, distZ ρ x = ∑ i : BitString n, lam i * pureDistZ (v i) x := by
    intro x
    simp only [distZ, hmat, Matrix.sum_apply, Matrix.smul_apply, pureDensity, Matrix.of_apply,
      smul_eq_mul, pureDistZ, Complex.star_def, Complex.mul_conj, Complex.re_sum,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hDx : ∀ x, distX ρ x = ∑ i : BitString n, lam i * pureDistX (v i) x := by
    intro x
    simp only [distX, hmat, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpt := congrFun (distX_ofPure (v i) (hv_norm i)) x
    simp only [distX, DensityMatrix.ofPure] at hpt
    rw [← hpt]
    have hre : ((lam i : ℂ) * (hadamardMat n * pureDensity (v i) * hadamardMat n) x x).re =
        lam i * ((hadamardMat n * pureDensity (v i) * hadamardMat n) x x).re := by
      simp [Complex.mul_re]
    exact hre
  have hDzS : (distZ ρ).mass S = ∑ i : BitString n, lam i * (pureDistZ (v i)).mass S := by
    simp only [Distribution.mass, hDz]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hDxT : (distX ρ).mass T = ∑ i : BitString n, lam i * (pureDistX (v i)).mass T := by
    simp only [Distribution.mass, hDx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hDxT]
  have hpure_sum : (∑ i : BitString n, lam i * (pureDistX (v i)).mass T) ≤
      2 * (∑ i : BitString n, lam i * Real.sqrt (1 - (pureDistZ (v i)).mass S)) +
        (S.card : ℝ) * (T.card : ℝ) / (2 : ℝ) ^ n := by
    calc (∑ i : BitString n, lam i * (pureDistX (v i)).mass T)
        ≤ ∑ i : BitString n, lam i * (2 * Real.sqrt (1 - (pureDistZ (v i)).mass S) +
            (S.card : ℝ) * (T.card : ℝ) / (2 : ℝ) ^ n) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (fact3_pure (v i) (hv_norm i) S T) (hlam_nn i)
      _ = 2 * (∑ i : BitString n, lam i * Real.sqrt (1 - (pureDistZ (v i)).mass S)) +
            (∑ i : BitString n, lam i) * ((S.card : ℝ) * (T.card : ℝ) / (2 : ℝ) ^ n) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = 2 * (∑ i : BitString n, lam i * Real.sqrt (1 - (pureDistZ (v i)).mass S)) +
            (S.card : ℝ) * (T.card : ℝ) / (2 : ℝ) ^ n := by rw [hlam_sum, one_mul]
  -- Concavity of `√·` via Cauchy–Schwarz:
  have hjensen : ∑ i : BitString n, lam i * Real.sqrt (1 - (pureDistZ (v i)).mass S) ≤
      Real.sqrt (1 - (distZ ρ).mass S) := by
    have h1sub : ∀ i, 0 ≤ 1 - (pureDistZ (v i)).mass S := fun i => by
      have hle : ∑ x ∈ S, Complex.normSq (v i x) ≤ ∑ x : BitString n, Complex.normSq (v i x) :=
        Finset.sum_le_univ_sum_of_nonneg fun x => Complex.normSq_nonneg _
      rw [hv_norm i] at hle
      simp only [Distribution.mass, pureDistZ]
      linarith
    have hrew : ∀ i, lam i * Real.sqrt (1 - (pureDistZ (v i)).mass S) =
        Real.sqrt (lam i) * Real.sqrt (lam i * (1 - (pureDistZ (v i)).mass S)) := fun i => by
      rw [Real.sqrt_mul (hlam_nn i), ← mul_assoc, Real.mul_self_sqrt (hlam_nn i)]
    simp_rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BitString n))
      (fun i => Real.sqrt (lam i)) (fun i => Real.sqrt (lam i * (1 - (pureDistZ (v i)).mass S)))
    have hleft : ∑ i : BitString n, Real.sqrt (lam i) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hlam_nn _)]
      exact hlam_sum
    have hright : ∑ i : BitString n, Real.sqrt (lam i * (1 - (pureDistZ (v i)).mass S)) ^ 2 =
        1 - (distZ ρ).mass S := by
      simp_rw [Real.sq_sqrt (mul_nonneg (hlam_nn _) (h1sub _)), mul_sub, mul_one,
        Finset.sum_sub_distrib, hlam_sum, hDzS]
    rw [hleft, one_mul, hright] at hcs
    have hnn_sum : 0 ≤ ∑ i : BitString n,
        Real.sqrt (lam i) * Real.sqrt (lam i * (1 - (pureDistZ (v i)).mass S)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1sub_tot : 0 ≤ 1 - (distZ ρ).mass S := by
      rw [← hright]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [Real.sq_sqrt h1sub_tot, Real.sqrt_nonneg (1 - (distZ ρ).mass S)]
  linarith

/-- Symmetric Fact 3 (swapping `Z` and `X` bases by conjugating `ρ` by `H^{⊗n}`). -/
theorem fact3_density_symm {n : ℕ} (ρ : DensityMatrix n) (S T : Finset (BitString n)) :
    (distZ ρ).mass T ≤
      2 * Real.sqrt (1 - (distX ρ).mass S) +
        (S.card : ℝ) * (T.card : ℝ) / (2 : ℝ) ^ n := by
  simpa [distZ_hadamardConj, distX_hadamardConj] using fact3_density ρ.hadamardConj S T

/-! ## CSS Hamiltonian Energy Identities, Markov Bound, and Frustration-Freeness -/

/-- Indexed `Z`-check Hamiltonian `H_z = ∑_{i=1}^{m_z} (I - Z^{b_i}) / 2`. -/
def cssHzOp {n k : ℕ} (code : CssCode n k) : Matrix (BitString n) (BitString n) ℂ :=
  ∑ i : Fin code.mz, (zTerm (fun q => code.Hz i q)).op

/-- Indexed `X`-check Hamiltonian `H_x = ∑_{j=1}^{m_x} (I - X^{a_j}) / 2`. -/
def cssHxOp {n k : ℕ} (code : CssCode n k) : Matrix (BitString n) (BitString n) ℂ :=
  ∑ j : Fin code.mx, (xTerm (fun q => code.Hx j q)).op

/-- Total CSS Hamiltonian `H = H_x + H_z` (Eq. (1)–(2), p. 2). -/
def cssHamOp {n k : ℕ} (code : CssCode n k) : Matrix (BitString n) (BitString n) ℂ :=
  cssHxOp code + cssHzOp code

/-- Diagonal formula for `H_z`: `H_z |y⟩ = |H_z y| · |y⟩`! -/
theorem cssHzOp_eq_diagonal {n k : ℕ} (code : CssCode n k) :
    cssHzOp code = Matrix.diagonal (fun y : BitString n => (syndromeWeight code.Hz y : ℂ)) := by
  ext a b
  simp only [cssHzOp, zTerm, zPauliOp, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hterm : ∀ i : Fin code.mz,
        (1 / 2 : ℂ) * (1 - if (∑ q, code.Hz i q * a q) = 0 then (1 : ℂ) else -1) =
        if (code.Hz *ᵥ a) i ≠ 0 then 1 else 0 := by
      intro i
      have hmv : (code.Hz *ᵥ a) i = ∑ q, code.Hz i q * a q := rfl
      rw [hmv]
      by_cases h0 : (∑ q, code.Hz i q * a q) = 0 <;> simp [h0]; norm_num
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  · simp [hab]

/-- Exact `Z`-energy identity: `tr(H_z ρ) = E_{y ~ D_z}[|H_z y|]`! -/
theorem trace_cssHzOp_eq_expected_syndrome {n k : ℕ} (code : CssCode n k) (ρ : DensityMatrix n) :
    (Matrix.trace (cssHzOp code * ρ.mat)).re =
      ∑ y : BitString n, distZ ρ y * (syndromeWeight code.Hz y : ℝ) := by
  rw [cssHzOp_eq_diagonal]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum, distZ]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Complex.mul_re, mul_comm]

/-- Conjugating `H_x` by `H^{⊗n}` diagonalizes it to `|H_x y|`:
`H^{⊗n} H_x H^{⊗n} = diag(|H_x y|)`! -/
theorem hadamard_conj_cssHxOp {n k : ℕ} (code : CssCode n k) :
    hadamardMat n * cssHxOp code * hadamardMat n =
      Matrix.diagonal (fun y : BitString n => (syndromeWeight code.Hx y : ℂ)) := by
  have hterm : ∀ j : Fin code.mx,
      hadamardMat n * (xTerm (fun q => code.Hx j q)).op * hadamardMat n =
        (zTerm (fun q => code.Hx j q)).op := by
    intro j
    simp only [xTerm, zTerm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hadamardMat_mul_self, hadamardMat_conj_xPauli]
  calc hadamardMat n * cssHxOp code * hadamardMat n
      = ∑ j : Fin code.mx, hadamardMat n * (xTerm (fun q => code.Hx j q)).op * hadamardMat n := by
        simp only [cssHxOp, Matrix.mul_sum, Matrix.sum_mul]
    _ = ∑ j : Fin code.mx, (zTerm (fun q => code.Hx j q)).op :=
        Finset.sum_congr rfl fun j _ => hterm j
    _ = Matrix.diagonal (fun y : BitString n => (syndromeWeight code.Hx y : ℂ)) := by
        let codeFlip : CssCode n k :=
          { mx := code.mz, mz := code.mx, Hx := code.Hz, Hz := code.Hx,
            Cx := code.Cz, Cz := code.Cx, Cxperp := code.Czperp, Czperp := code.Cxperp }
        exact cssHzOp_eq_diagonal codeFlip

/-- Exact `X`-energy identity: `tr(H_x ρ) = E_{y ~ D_x}[|H_x y|]`! -/
theorem trace_cssHxOp_eq_expected_syndrome {n k : ℕ} (code : CssCode n k) (ρ : DensityMatrix n) :
    (Matrix.trace (cssHxOp code * ρ.mat)).re =
      ∑ y : BitString n, distX ρ y * (syndromeWeight code.Hx y : ℝ) := by
  have hcyc : Matrix.trace (cssHxOp code * ρ.mat) =
      Matrix.trace ((hadamardMat n * cssHxOp code * hadamardMat n) * ρ.hadamardConj.mat) := by
    simp only [DensityMatrix.hadamardConj]
    symm
    calc Matrix.trace ((hadamardMat n * cssHxOp code * hadamardMat n) *
            (hadamardMat n * ρ.mat * hadamardMat n))
        = Matrix.trace (hadamardMat n * cssHxOp code * (hadamardMat n * hadamardMat n) *
            ρ.mat * hadamardMat n) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (hadamardMat n * (cssHxOp code * ρ.mat) * hadamardMat n) := by
          rw [hadamardMat_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((hadamardMat n * hadamardMat n) * (cssHxOp code * ρ.mat)) := by
          rw [Matrix.trace_mul_cycle]
      _ = Matrix.trace (cssHxOp code * ρ.mat) := by rw [hadamardMat_mul_self, Matrix.one_mul]
  rw [hcyc, hadamard_conj_cssHxOp]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum, distX,
    DensityMatrix.hadamardConj]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Complex.mul_re, mul_comm]

/-- Total CSS energy `tr(H ρ) = E_{D_x}[|H_x y|] + E_{D_z}[|H_z y|]`. -/
theorem trace_cssHamOp_eq {n k : ℕ} (code : CssCode n k) (ρ : DensityMatrix n) :
    (Matrix.trace (cssHamOp code * ρ.mat)).re =
      (∑ y : BitString n, distX ρ y * (syndromeWeight code.Hx y : ℝ)) +
      (∑ y : BitString n, distZ ρ y * (syndromeWeight code.Hz y : ℝ)) := by
  simp only [cssHamOp, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
    trace_cssHxOp_eq_expected_syndrome, trace_cssHzOp_eq_expected_syndrome]

/-- Set `G_δ^z = { y ∈ {0, 1}^n : |H_z y| ≤ δ m_z }` of approximate `Z`-codewords (p. 2). -/
def approxCodewordsZ {n k : ℕ} (code : CssCode n k) (δ : ℝ) : Finset (BitString n) :=
  Finset.univ.filter fun y => (syndromeWeight code.Hz y : ℝ) ≤ δ * (code.mz : ℝ)

/-- Set `G_δ^x = { y ∈ {0, 1}^n : |H_x y| ≤ δ m_x }` of approximate `X`-codewords (p. 2). -/
def approxCodewordsX {n k : ℕ} (code : CssCode n k) (δ : ℝ) : Finset (BitString n) :=
  Finset.univ.filter fun y => (syndromeWeight code.Hx y : ℝ) ≤ δ * (code.mx : ℝ)

/-- **Markov concentration bound (§2, p. 4)**:
If `tr(H ρ) ≤ ε n`, `m_x, m_z > 0`, and `ε₁ > 0` satisfies
`(200 * n / min(m_x, m_z)) * ε ≤ ε₁`, then BOTH
`D_z(G_{ε₁}^z) ≥ 199 / 200` and `D_x(G_{ε₁}^x) ≥ 199 / 200`! -/
theorem markov_approxCodewords_mass {n k : ℕ} (code : CssCode n k) (ρ : DensityMatrix n)
    {ε ε₁ : ℝ} (hε₁ : 0 < ε₁) (hmx : 0 < code.mx) (hmz : 0 < code.mz)
    (hrel : 200 * ε * (n : ℝ) ≤ ε₁ * (min code.mx code.mz : ℝ))
    (henergy : (Matrix.trace (cssHamOp code * ρ.mat)).re ≤ ε * (n : ℝ)) :
    (199 : ℝ) / 200 ≤ (distZ ρ).mass (approxCodewordsZ code ε₁) ∧
    (199 : ℝ) / 200 ≤ (distX ρ).mass (approxCodewordsX code ε₁) := by
  have htot := trace_cssHamOp_eq code ρ
  have hDx_prob := distX_isProbability ρ
  have hDz_prob := distZ_isProbability ρ
  have hEx_nn : 0 ≤ ∑ y : BitString n, distX ρ y * (syndromeWeight code.Hx y : ℝ) :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hDx_prob.1 y) (Nat.cast_nonneg _)
  have hEz_nn : 0 ≤ ∑ y : BitString n, distZ ρ y * (syndromeWeight code.Hz y : ℝ) :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hDz_prob.1 y) (Nat.cast_nonneg _)
  have hEz_le : ∑ y : BitString n, distZ ρ y * (syndromeWeight code.Hz y : ℝ) ≤ ε * (n : ℝ) := by
    linarith
  have hEx_le : ∑ y : BitString n, distX ρ y * (syndromeWeight code.Hx y : ℝ) ≤ ε * (n : ℝ) := by
    linarith
  have hmarkov : ∀ {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (D : Distribution n),
      D.IsProbability → 0 < m →
      (∑ y : BitString n, D y * (syndromeWeight H y : ℝ)) ≤ ε * (n : ℝ) →
      200 * ε * (n : ℝ) ≤ ε₁ * (m : ℝ) →
      (199 : ℝ) / 200 ≤ D.mass (Finset.univ.filter fun y => (syndromeWeight H y : ℝ) ≤ ε₁ * (m : ℝ)) := by
    intro m H D hD hm hE hrelm
    let G := Finset.univ.filter fun y : BitString n => (syndromeWeight H y : ℝ) ≤ ε₁ * (m : ℝ)
    let Gc := Finset.univ.filter fun y : BitString n => ¬ ((syndromeWeight H y : ℝ) ≤ ε₁ * (m : ℝ))
    have hsplit : D.mass G + D.mass Gc = 1 := by
      simp only [Distribution.mass, G, Gc]
      rw [Finset.sum_filter_add_sum_filter_not]
      exact hD.2
    have htail : ε₁ * (m : ℝ) * D.mass Gc ≤ ∑ y : BitString n, D y * (syndromeWeight H y : ℝ) := by
      calc ε₁ * (m : ℝ) * D.mass Gc
          = ∑ y ∈ Gc, D y * (ε₁ * (m : ℝ)) := by
            simp only [Distribution.mass, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ ∑ y ∈ Gc, D y * (syndromeWeight H y : ℝ) := Finset.sum_le_sum fun y hy => by
            have hgt : ε₁ * (m : ℝ) < (syndromeWeight H y : ℝ) :=
              lt_of_not_ge (Finset.mem_filter.mp hy).2
            exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (hD.1 y)
        _ ≤ ∑ y : BitString n, D y * (syndromeWeight H y : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun y => mul_nonneg (hD.1 y) (Nat.cast_nonneg _)
    have hm_pos : (0 : ℝ) < ε₁ * (m : ℝ) := mul_pos hε₁ (Nat.cast_pos.mpr hm)
    have hGc_le : D.mass Gc ≤ 1 / 200 := by
      have : ε₁ * (m : ℝ) * D.mass Gc ≤ ε₁ * (m : ℝ) * (1 / 200) := by linarith
      nlinarith
    linarith
  have hmin_le_z : (min code.mx code.mz : ℝ) ≤ (code.mz : ℝ) := by exact_mod_cast min_le_right _ _
  have hmin_le_x : (min code.mx code.mz : ℝ) ≤ (code.mx : ℝ) := by exact_mod_cast min_le_left _ _
  exact ⟨hmarkov code.Hz (distZ ρ) hDz_prob hmz hEz_le (by nlinarith),
    hmarkov code.Hx (distX ρ) hDx_prob hmx hEx_le (by nlinarith)⟩

/-! ## Structural properties of the CSS local Hamiltonian (`SourceModel.LocalHamiltonian`) -/

theorem zTerm_isHermitian {n : ℕ} (w : BitString n) : (zTerm w).IsHermitian := by
  ext a b
  simp only [zTerm, zPauliOp, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, star_mul', star_sub]
  by_cases hab : a = b
  · subst hab; split_ifs <;> simp
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba]

theorem xTerm_isHermitian {n : ℕ} (w : BitString n) : (xTerm w).IsHermitian := by
  ext a b
  simp only [xTerm, xPauliOp, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul, star_mul', star_sub]
  have heq : b = a + w ↔ a = b + w := by
    constructor
    · rintro rfl; ext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
    · rintro rfl; ext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
  by_cases hab : a = b
  · subst hab; rw [if_congr heq rfl rfl]; split_ifs <;> simp
  · have hba : b ≠ a := Ne.symm hab
    simp only [hba, hab, ↓reduceIte]
    rw [if_congr heq rfl rfl]
    split_ifs <;> simp

theorem zPauli_mul_comm {n : ℕ} (u v : BitString n) :
    zPauliOp u * zPauliOp v = zPauliOp v * zPauliOp u := by
  simp only [zPauliOp, Matrix.diagonal_mul_diagonal]
  congr 1; ext x; ring

theorem xPauli_mul_comm {n : ℕ} (u v : BitString n) :
    xPauliOp u * xPauliOp v = xPauliOp v * xPauliOp u := by
  have h := congrArg (fun M => hadamardMat n * M * hadamardMat n) (zPauli_mul_comm u v)
  have hmul : ∀ A B : Matrix (BitString n) (BitString n) ℂ,
      hadamardMat n * (A * B) * hadamardMat n =
        (hadamardMat n * A * hadamardMat n) * (hadamardMat n * B * hadamardMat n) := fun A B => by
    calc hadamardMat n * (A * B) * hadamardMat n
        = hadamardMat n * A * (hadamardMat n * hadamardMat n) * B * hadamardMat n := by
          rw [hadamardMat_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (hadamardMat n * A * hadamardMat n) * (hadamardMat n * B * hadamardMat n) := by
          simp only [Matrix.mul_assoc]
  rw [hmul, hmul, hadamardMat_conj_zPauli, hadamardMat_conj_zPauli] at h
  exact h

theorem xPauli_zPauli_comm_of_orth {n : ℕ} (u v : BitString n) (horth : bitDot u v = 0) :
    xPauliOp u * zPauliOp v = zPauliOp v * xPauliOp u := by
  ext a b
  simp only [Matrix.mul_apply, xPauliOp, zPauliOp, Matrix.diagonal_apply, mul_ite, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hab : a = b + u
  · subst hab
    simp only [↓reduceIte, one_mul, mul_one]
    have hdot : (∑ i, v i * (b + u) i) = ∑ i, v i * b i := by
      have : bitDot v (b + u) = bitDot v b := by
        rw [bitDot_add_right, bitDot_comm v u, horth, add_zero]
      exact this
    rw [hdot]
  · simp [hab]

/-- The CSS local Hamiltonian `code.localHamiltonian` is Hermitian, PSD, commuting
(when `H_x H_z^T = 0`), `q`-local (when row weights are `≤ q`), and frustration-free
(when `rowSpace(H_x) ⊆ C_x^⊥ ⊆ ker(H_z)`), with explicit normalized zero-energy
ground state `|0̄⟩ = |C_x^⊥|^{-1/2} ∑_{x ∈ C_x^⊥} |x⟩`! -/
theorem css_localHamiltonian_properties {n k q : ℕ} (code : CssCode n k)
    (hcomm : ∀ (i : Fin code.mx) (j : Fin code.mz), bitDot (code.Hx i) (code.Hz j) = 0)
    (hlocX : ∀ i : Fin code.mx, hammingWeight (code.Hx i) ≤ q)
    (hlocZ : ∀ j : Fin code.mz, hammingWeight (code.Hz j) ≤ q)
    (hHx_mem : ∀ i : Fin code.mx, (fun c => code.Hx i c) ∈ code.Cxperp)
    (hCxperp_ker : ∀ x ∈ code.Cxperp, code.Hz *ᵥ x = 0) :
    let H := code.localHamiltonian
    H.IsHermitian ∧ H.IsPsd ∧ H.Commuting ∧ H.IsLocal q ∧ H.IsFrustrationFree := by
  intro H
  have hmem_term : ∀ t ∈ H.terms,
      (∃ j : Fin code.mz, t = zTerm (fun c => code.Hz j c)) ∨
      (∃ i : Fin code.mx, t = xTerm (fun c => code.Hx i c)) := by
    intro t ht
    simp only [H, CssCode.localHamiltonian, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at ht
    rcases ht with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  have hHerm : H.IsHermitian := by
    intro t ht
    rcases hmem_term t ht with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact zTerm_isHermitian _
    · exact xTerm_isHermitian _
  have hPsd : H.IsPsd := by
    intro t ht ψ
    rcases hmem_term t ht with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · have hexp : (∑ a, ∑ b, star (ψ a) * (zTerm (fun c => code.Hz j c)).op a b * ψ b).re =
          ∑ a : BitString n, Complex.normSq (ψ a) *
            (if (∑ c, code.Hz j c * a c) = 0 then (0 : ℝ) else 1) := by
        simp only [zTerm, zPauliOp, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.diagonal_apply, smul_eq_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
          split_ifs
          · simp
          · have h1 : (1 / 2 : ℂ) * (1 - -1) = 1 := by norm_num
            rw [h1, mul_one, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, mul_one]
        · intro b _ hba; simp [hba.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hexp]
      exact Finset.sum_nonneg fun a _ =>
        mul_nonneg (Complex.normSq_nonneg _) (by split_ifs <;> norm_num)
    · -- Conjugate into the Hadamard basis where `xTerm` is diagonal!
      let φ : BitString n → ℂ := hadamardMat n *ᵥ ψ
      have hexp_eq : (∑ a, ∑ b, star (ψ a) * (xTerm (fun c => code.Hx i c)).op a b * ψ b) =
          ∑ a, ∑ b, star (φ a) * (zTerm (fun c => code.Hx i c)).op a b * φ b := by
        have hconj : (xTerm (fun c => code.Hx i c)).op =
            hadamardMat n * (zTerm (fun c => code.Hx i c)).op * hadamardMat n := by
          simp only [xTerm, zTerm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
            Matrix.sub_mul, Matrix.mul_one, hadamardMat_mul_self, hadamardMat_conj_zPauli]
        have hquad : ∀ (u : BitString n → ℂ) (M : Matrix (BitString n) (BitString n) ℂ),
            (∑ a, ∑ b, star (u a) * M a b * u b) = star u ⬝ᵥ (M *ᵥ u) := fun u M => by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
        have hvec : star ψ ᵥ* hadamardMat n = star φ := by
          ext x
          simp only [φ, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
            star_mul']
          refine Finset.sum_congr rfl fun a _ => ?_
          have hH : star (hadamardMat n x a) = hadamardMat n a x := by
            have := congrFun (congrFun (hadamardMat_isHermitian n) a) x
            simpa [Matrix.conjTranspose_apply] using this
          rw [hH, mul_comm]
        rw [hconj, hquad, hquad, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, hvec]
      rw [hexp_eq]
      have hdiag : (∑ a, ∑ b, star (φ a) * (zTerm (fun c => code.Hx i c)).op a b * φ b).re =
          ∑ a : BitString n, Complex.normSq (φ a) *
            (if (∑ c, code.Hx i c * a c) = 0 then (0 : ℝ) else 1) := by
        simp only [zTerm, zPauliOp, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.diagonal_apply, smul_eq_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
          split_ifs
          · simp
          · have h1 : (1 / 2 : ℂ) * (1 - -1) = 1 := by norm_num
            rw [h1, mul_one, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, mul_one]
        · intro b _ hba; simp [hba.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hdiag]
      exact Finset.sum_nonneg fun a _ =>
        mul_nonneg (Complex.normSq_nonneg _) (by split_ifs <;> norm_num)
  have hComm : H.Commuting := by
    intro t₁ ht₁ t₂ ht₂
    have hcomm_of_pauli : ∀ A B : Matrix (BitString n) (BitString n) ℂ, A * B = B * A →
        ((1 / 2 : ℂ) • (1 - A)) * ((1 / 2 : ℂ) • (1 - B)) =
        ((1 / 2 : ℂ) • (1 - B)) * ((1 / 2 : ℂ) • (1 - A)) := fun A B hAB => by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, smul_sub, hAB]
      abel
    rcases hmem_term t₁ ht₁ with ⟨j₁, rfl⟩ | ⟨i₁, rfl⟩ <;>
    rcases hmem_term t₂ ht₂ with ⟨j₂, rfl⟩ | ⟨i₂, rfl⟩
    · exact hcomm_of_pauli _ _ (zPauli_mul_comm _ _)
    · exact hcomm_of_pauli _ _ (xPauli_zPauli_comm_of_orth _ _ (hcomm i₂ j₁)).symm
    · exact hcomm_of_pauli _ _ (xPauli_zPauli_comm_of_orth _ _ (hcomm i₁ j₂))
    · exact hcomm_of_pauli _ _ (xPauli_mul_comm _ _)
  have hLoc : H.IsLocal q := by
    intro t ht
    rcases hmem_term t ht with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact hlocZ j
    · exact hlocX i
  -- Frustration-freeness via explicit ground state `|0̄⟩ = |C_x^⊥|^{-1/2} ∑_{x ∈ C_x^⊥} |x⟩`!
  have hFF : H.IsFrustrationFree := by
    classical
    let S : Finset (BitString n) := Finset.univ.filter fun x => x ∈ code.Cxperp
    have h0S : (0 : BitString n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, code.Cxperp.zero_mem⟩
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0S⟩)
    let ψ₀ : BitString n → ℂ := fun x =>
      if x ∈ S then ((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) else 0
    have hψ₀_norm : ∑ x : BitString n, Complex.normSq (ψ₀ x) = 1 := by
      have hrew : ∀ x, Complex.normSq (ψ₀ x) = if x ∈ S then ((S.card : ℝ))⁻¹ else 0 := by
        intro x
        by_cases hx : x ∈ S
        · simp only [ψ₀, hx, ↓reduceIte, Complex.normSq_ofReal]
          rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hS_pos)]
        · simp [ψ₀, hx]
      simp_rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (ne_of_gt hS_pos)
    refine ⟨ψ₀, hψ₀_norm, fun t ht => ?_⟩
    rcases hmem_term t ht with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · -- Every `Z`-check vanishes on every `a ∈ C_x^⊥`:
      have hzero : (∑ a, ∑ b, star (ψ₀ a) * (zTerm (fun c => code.Hz j c)).op a b * ψ₀ b) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases ha : a ∈ S
        · by_cases hab : a = b
          · subst hab
            have hker := congrFun (hCxperp_ker a (Finset.mem_filter.mp ha).2) j
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hker
            simp [zTerm, zPauliOp, hker]
          · simp [zTerm, zPauliOp, hab]
        · simp [ψ₀, ha]
      rw [hzero, Complex.zero_re]
    · -- Every `X`-check `X^{a_i}` preserves `ψ₀` because `a_i ∈ C_x^⊥`:
      let w : BitString n := fun c => code.Hx i c
      have hw : w ∈ code.Cxperp := hHx_mem i
      have hadd_cancel : ∀ u : BitString n, (u + w) + w = u := fun u => by
        rw [add_assoc, bitString_add_self, add_zero]
      have hinv : ∀ b : BitString n, ψ₀ (b + w) = ψ₀ b := by
        intro b
        have hiff : b + w ∈ S ↔ b ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hbw
            rw [← hadd_cancel b]
            exact code.Cxperp.add_mem hbw hw
          · intro hb; exact code.Cxperp.add_mem hb hw
        simp only [ψ₀, hiff]
      have hzero : (∑ a, ∑ b, star (ψ₀ a) * (xTerm w).op a b * ψ₀ b) = 0 := by
        have hX_fix : (xTerm w).op *ᵥ ψ₀ = 0 := by
          ext a
          simp only [xTerm, xPauliOp, Matrix.mulVec, dotProduct, Matrix.smul_apply,
            Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, Pi.zero_apply]
          have h1 : (∑ b : BitString n, (1 / 2 : ℂ) * ((if a = b then (1 : ℂ) else 0) -
              (if a = b + w then 1 else 0)) * ψ₀ b) =
              (1 / 2 : ℂ) * (ψ₀ a - ψ₀ (a + w)) := by
            simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
            have hleft : (∑ b : BitString n, (if a = b then (1 : ℂ) else 0) * ψ₀ b) = ψ₀ a := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hba; simp [Ne.symm hba]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hright : (∑ b : BitString n, (if a = b + w then (1 : ℂ) else 0) * ψ₀ b) =
                ψ₀ (a + w) := by
              rw [Finset.sum_eq_single (a + w)]
              · rw [hadd_cancel a]; simp
              · intro b _ hne
                have hne' : a ≠ b + w := fun h => hne (by rw [h, hadd_cancel])
                simp [hne']
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hleft, hright]
          rw [h1, hinv a, sub_self, mul_zero]
        have hmv : (∑ a, ∑ b, star (ψ₀ a) * (xTerm w).op a b * ψ₀ b) =
            ∑ a, star (ψ₀ a) * ((xTerm w).op *ᵥ ψ₀) a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        rw [hmv, hX_fix]
        simp
      rw [hzero, Complex.zero_re]
  exact ⟨hHerm, hPsd, hComm, hLoc, hFF⟩

/-- When the rows of `H_x` and `H_z` are pairwise distinct and nonzero,
`code.localHamiltonian` has exact cardinality `m_x + m_z` and exact energy
equal to `(trace (cssHamOp code * pureDensity ψ)).re`! -/
theorem localHamiltonian_eq_cssHamOp {n k : ℕ} (code : CssCode n k)
    (hHz_inj : Function.Injective fun j : Fin code.mz => (fun c => code.Hz j c))
    (hHx_inj : Function.Injective fun i : Fin code.mx => (fun c => code.Hx i c))
    (hHx_ne0 : ∀ i : Fin code.mx, (fun c => code.Hx i c) ≠ 0) :
    code.localHamiltonian.numTerms = code.mz + code.mx ∧
    ∀ ψ : BitString n → ℂ,
      code.localHamiltonian.energy ψ = (Matrix.trace (cssHamOp code * pureDensity ψ)).re := by
  classical
  let Sz := Finset.univ.image fun j : Fin code.mz => zTerm (fun c => code.Hz j c)
  let Sx := Finset.univ.image fun i : Fin code.mx => xTerm (fun c => code.Hx i c)
  have hz_inj : Function.Injective fun j : Fin code.mz => zTerm (fun c => code.Hz j c) := by
    intro j₁ j₂ h
    apply hHz_inj
    have hsup := congrArg LocalTerm.support h
    ext c
    have hiff : code.Hz j₁ c ≠ 0 ↔ code.Hz j₂ c ≠ 0 := by
      have hc := Finset.ext_iff.mp hsup c
      simpa [zTerm] using hc
    rcases zmod2_cases (code.Hz j₁ c) with h1 | h1 <;>
    rcases zmod2_cases (code.Hz j₂ c) with h2 | h2 <;> simp_all
  have hx_inj : Function.Injective fun i : Fin code.mx => xTerm (fun c => code.Hx i c) := by
    intro i₁ i₂ h
    apply hHx_inj
    have hsup := congrArg LocalTerm.support h
    ext c
    have hiff : code.Hx i₁ c ≠ 0 ↔ code.Hx i₂ c ≠ 0 := by
      have hc := Finset.ext_iff.mp hsup c
      simpa [xTerm] using hc
    rcases zmod2_cases (code.Hx i₁ c) with h1 | h1 <;>
    rcases zmod2_cases (code.Hx i₂ c) with h2 | h2 <;> simp_all
  have hdisj : Disjoint Sz Sx := by
    rw [Finset.disjoint_left]
    intro t htz htx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp htz
    obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp htx
    have hop := congrFun (congrFun (congrArg LocalTerm.op hEq) 0) (fun c => code.Hx i c)
    have hne0 := hHx_ne0 i
    have h0eq : (0 : BitString n) = (fun c => code.Hx i c) + (fun c => code.Hx i c) :=
      (bitString_add_self _).symm
    simp only [xTerm, zTerm, xPauliOp, zPauliOp, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, h0eq, ↓reduceIte] at hop
    simp [hne0] at hop
  constructor
  · simp only [LocalHamiltonian.numTerms, CssCode.localHamiltonian]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hz_inj,
      Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  · intro ψ
    have hexp_tr : ∀ M : Matrix (BitString n) (BitString n) ℂ,
        expectation ψ M = Matrix.trace (M * pureDensity ψ) := fun M => by
      simp only [expectation, Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [LocalHamiltonian.energy, CssCode.localHamiltonian, cssHamOp, cssHxOp, cssHzOp,
      Matrix.add_mul, Matrix.sum_mul, Matrix.trace_add, Matrix.trace_sum]
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hz_inj h),
      Finset.sum_image (fun _ _ _ _ h => hx_inj h), add_comm]
    simp only [Complex.add_re, Complex.re_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => congrArg Complex.re (hexp_tr _)
    · exact Finset.sum_congr rfl fun j _ => congrArg Complex.re (hexp_tr _)

end Qatlib.Papers.NLTSAnshu23.Complete
