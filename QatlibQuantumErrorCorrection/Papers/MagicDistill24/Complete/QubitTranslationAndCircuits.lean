/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumErrorCorrection.Papers.MagicDistill24.Complete.TriorthogonalGeneral
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# QubitTranslationAndCircuits — Self-dual basis, `ψ`/`θ` isomorphisms, `C^k Z` decomposition,
  twirling, gate teleportation, and `|CCZ⟩ ↔ |U_s⟩` conversion

Formalizes ALL circuit-level constructions of Wills–Hsieh–Yamasaki,
*Constant-Overhead Magic State Distillation*, arXiv:2408.07764v2 (Section 2.2,
Section 4.2, Section 4.3, Section 4.4):

* **Self-dual basis** (Definition 2.1.1, Eq. (17)): `tr(α_i α_j) = δ_{ij}`.
* **Qudit-to-`s`-qubit isomorphisms `ψ` and `θ`** (Section 2.2, Eqs. (34)–(56),
  Section 4.3, Eqs. (191)–(195)):
  - `ψ : (𝔽_{2^s} → ℂ) ≃ (𝔽₂^s → ℂ)` is unitary (`ψᴴ ψ = 1`, `ψ ψᴴ = 1`).
  - `θ(U) = P_ψ U P_ψᴴ` is a unitary group isomorphism `U(ℂ^{2^s}) ≃* U((ℂ²)^{⊗s})`.
  - `θ` restricts to isomorphisms of Pauli groups `𝒫_{1,2^s} ≃ 𝒫_{s,2}` (matching `θ_P`),
    Clifford groups `𝒞_{1,2^s} ≃ 𝒞_{s,2}`, and EVERY level `k` of the Clifford hierarchy
    (and diagonal `k`-th level gates).
  - Transversal qubit gate: `θ(U_1^{(7)})^{⊗n} |b_1…b_k⟩ = θ(U_1^{(7)})^{⊗k} |b_1…b_k⟩`
    (Eq. (195)).
* **Unique `C^k Z` decomposition of `±1`-diagonal `s`-qubit unitaries & `1 ≤ C ≤ C(s, 3)`**
  (Section 4.4, p. 35, self-contained proof of [49, Lemma 1]):
  - Every `±1`-diagonal `s`-qubit gate decomposes UNIQUELY as a product of commuting
    multi-controlled `Z` gates `C^{|S|-1} Z_S` (via Boolean Möbius inversion).
  - Using Lemma A.0.1, `θ(U_1^{(7)})` decomposes uniquely into commuting `Z`, `CZ`,
    and `CCZ` gates (no `|S| ≥ 4` terms!), with `C` `CCZ` gates satisfying
    `1 ≤ C ≤ s.choose 3` for every `s ≥ 5` (in particular **`1 ≤ C ≤ 120`** for `s = 10`).
* **`|CCZ⟩` Twirling** (Section 4.2, Eqs. (177)–(178), (185)–(187)):
  - Stabilizers `S^{(d)} = CCZ · X^d · CCZ` (`d ∈ 𝔽₂^3`) are 3-qubit Cliffords;
    `{|M_b^{(3)}⟩ = Z^b |CCZ⟩}` is an orthonormal eigenbasis with eigenvalues `(-1)^{b·d}`;
    the twirling CPTP map `ρ ↦ (1/8) ∑_d S^{(d)} ρ S^{(d)}` dephases ANY 3-qubit
    density matrix into a diagonal mixture of `Z^b |CCZ⟩⟨CCZ| Z^b` with error weight
    `∑_{b ≠ 0} p_b = 1 - ⟨CCZ| ρ |CCZ⟩`.
* **Gate teleportation** (Section 4.3, Eq. (190) & Section 4.4, p. 35):
  - Qudit `SUM = ∑_γ |γ⟩⟨γ| ⊗ X^γ` gate teleportation implements `U_1^{(7)} |ψ⟩`
    using Clifford operations (`SUM` and `U_1^{(7)} X^β U_1^{(7)}`) for every outcome `β`,
    and propagates a `Z^δ` error on `|M⟩` to `Z^δ U_1^{(7)} |ψ⟩`.
  - Qubit `CCZ` gate teleportation implements `CCZ |ψ⟩` using `CNOT^{⊗3}` and
    `CCZ X^b CCZ` for every outcome `b ∈ 𝔽₂^3`, propagating `Z^e` to `Z^e CCZ |ψ⟩`.
* **Forward & Four-Step Reverse `|CCZ⟩ ↔ |U_s⟩` Conversion** (Section 4.4, p. 36):
  - Consuming `C` copies of `|CCZ⟩` (+ Cliffords `Z, CZ`) prepares `|U_s⟩ = θ(U) |+⟩^{⊗s}`.
  - Measuring the `s - 3` qubits outside any active `CCZ` triple `{a, b, c}` in the
    `Z`-basis and applying the 4 conditional Clifford correction steps (p. 36)
    produces `|CCZ⟩` on `{a, b, c}` (up to global `±1` phase) for ALL `2^{s-3}` outcomes.
-/

namespace Qatlib.Papers.MagicDistill24.Complete

open scoped BigOperators
open Matrix

/-! ## Self-Dual Basis and Coordinate Equivalence -/

/-- A self-dual basis `(α_i)_{i : Fin s}` of `𝔽_{2^s}` over `𝔽₂` (Definition 2.1.1, Eq. (17)). -/
structure SelfDualBasis (s : ℕ) where
  vec : Fin s → GF2 s
  selfDual : ∀ i j : Fin s, gf2Trace s (vec i * vec j) = if i = j then 1 else 0

/-- Linear independence of a self-dual basis over `𝔽₂`. -/
theorem SelfDualBasis.linearIndependent {s : ℕ} (B : SelfDualBasis s) :
    LinearIndependent (ZMod 2) B.vec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 : gf2Trace s (B.vec j * ∑ i, algebraMap (ZMod 2) (GF2 s) (c i) * B.vec i) = 0 := by
    have hsum : ∑ i, algebraMap (ZMod 2) (GF2 s) (c i) * B.vec i = 0 := by
      simpa [Algebra.smul_def] using hc
    rw [hsum, mul_zero]
    exact map_zero (Algebra.trace (ZMod 2) (GF2 s))
  unfold gf2Trace at h0
  rw [Finset.mul_sum, map_sum (Algebra.trace (ZMod 2) (GF2 s))] at h0
  have hterm : ∀ i : Fin s,
      gf2Trace s (B.vec j * (algebraMap (ZMod 2) (GF2 s) (c i) * B.vec i)) =
        if j = i then c i else 0 := by
    intro i
    have hrew : B.vec j * (algebraMap (ZMod 2) (GF2 s) (c i) * B.vec i) =
        c i • (B.vec j * B.vec i) := by
      rw [Algebra.smul_def]; ring
    unfold gf2Trace
    rw [hrew, map_smul (Algebra.trace (ZMod 2) (GF2 s)), smul_eq_mul]
    change c i * gf2Trace s (B.vec j * B.vec i) = if j = i then c i else 0
    rw [B.selfDual j i]
    by_cases hji : j = i <;> simp [hji]
  have hsum_eq : ∑ i : Fin s,
      gf2Trace s (B.vec j * (algebraMap (ZMod 2) (GF2 s) (c i) * B.vec i)) = c j := by
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    simp
  exact hsum_eq.symm.trans h0

/-- The coordinate map `b ↦ ∑_i b_i α_i : 𝔽₂^s → 𝔽_{2^s}` (Eq. (34)). -/
noncomputable def SelfDualBasis.fromBits {s : ℕ} (B : SelfDualBasis s) :
    (Fin s → ZMod 2) →ₗ[ZMod 2] GF2 s where
  toFun b := ∑ i : Fin s, b i • B.vec i
  map_add' b c := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a b := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- The inverse coordinate map `β ↦ (tr(β α_i))_i : 𝔽_{2^s} → 𝔽₂^s`. -/
noncomputable def SelfDualBasis.toBits {s : ℕ} (B : SelfDualBasis s) :
    GF2 s →ₗ[ZMod 2] (Fin s → ZMod 2) where
  toFun β := fun i => gf2Trace s (β * B.vec i)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, add_mul]
    exact map_add (Algebra.trace (ZMod 2) (GF2 s)) _ _
  map_smul' a x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h : (a • x) * B.vec i = a • (x * B.vec i) := by rw [smul_mul_assoc]
    rw [h]
    exact (map_smul (Algebra.trace (ZMod 2) (GF2 s)) a _).trans (smul_eq_mul _ _)

/-- `toBits ∘ fromBits = id`. -/
theorem SelfDualBasis.toBits_fromBits {s : ℕ} (B : SelfDualBasis s) (b : Fin s → ZMod 2) :
    B.toBits (B.fromBits b) = b := by
  ext j
  change gf2Trace s ((∑ i, b i • B.vec i) * B.vec j) = b j
  unfold gf2Trace
  rw [Finset.sum_mul, map_sum (Algebra.trace (ZMod 2) (GF2 s))]
  have hterm : ∀ i : Fin s,
      (Algebra.trace (ZMod 2) (GF2 s)) ((b i • B.vec i) * B.vec j) = if i = j then b i else 0 := by
    intro i
    rw [smul_mul_assoc, map_smul (Algebra.trace (ZMod 2) (GF2 s)), smul_eq_mul]
    change b i * gf2Trace s (B.vec i * B.vec j) = if i = j then b i else 0
    rw [B.selfDual i j]
    by_cases hij : i = j <;> simp [hij]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp

/-- `fromBits ∘ toBits = id` (proved for all `s ≥ 1` via cardinality + injectivity). -/
theorem SelfDualBasis.fromBits_toBits {s : ℕ} (hs : 0 < s) (B : SelfDualBasis s) (β : GF2 s) :
    B.fromBits (B.toBits β) = β := by
  have hinj : Function.Injective B.fromBits :=
    Function.LeftInverse.injective B.toBits_fromBits
  have hcard : Fintype.card (Fin s → ZMod 2) = Fintype.card (GF2 s) := by
    rw [Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ, Fintype.card_fin,
      card_GF2 s hs]
  have hsurj : Function.Surjective B.fromBits :=
    (Fintype.bijective_iff_injective_and_card B.fromBits).mpr ⟨hinj, hcard⟩ |>.2
  obtain ⟨b, rfl⟩ := hsurj β
  rw [B.toBits_fromBits]

/-- Equivalence `𝔽_{2^s} ≃ (𝔽₂)^s` induced by a self-dual basis. -/
noncomputable def SelfDualBasis.bitEquiv {s : ℕ} (hs : 0 < s) (B : SelfDualBasis s) :
    GF2 s ≃ (Fin s → ZMod 2) where
  toFun := B.toBits
  invFun := B.fromBits
  left_inv := B.fromBits_toBits hs
  right_inv := B.toBits_fromBits

/-- Trace inner product equals standard binary dot product in a self-dual basis (p. 11). -/
theorem SelfDualBasis.trace_mul_eq_dot {s : ℕ} (hs : 0 < s) (B : SelfDualBasis s)
    (β γ : GF2 s) :
    gf2Trace s (β * γ) = ∑ i : Fin s, B.toBits β i * B.toBits γ i := by
  conv_lhs => rw [← B.fromBits_toBits hs β, ← B.fromBits_toBits hs γ]
  change gf2Trace s ((∑ i, B.toBits β i • B.vec i) * (∑ j, B.toBits γ j • B.vec j)) = _
  unfold gf2Trace
  rw [Finset.sum_mul, map_sum (Algebra.trace (ZMod 2) (GF2 s))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum (Algebra.trace (ZMod 2) (GF2 s))]
  have hterm : ∀ j : Fin s,
      (Algebra.trace (ZMod 2) (GF2 s)) ((B.toBits β i • B.vec i) * (B.toBits γ j • B.vec j)) =
        if i = j then B.toBits β i * B.toBits γ j else 0 := by
    intro j
    have hrew : (B.toBits β i • B.vec i) * (B.toBits γ j • B.vec j) =
        (B.toBits β i * B.toBits γ j) • (B.vec i * B.vec j) := by
      simp only [Algebra.smul_def, map_mul]; ring
    rw [hrew, map_smul (Algebra.trace (ZMod 2) (GF2 s)), smul_eq_mul]
    change (B.toBits β i * B.toBits γ j) * gf2Trace s (B.vec i * B.vec j) = _
    rw [B.selfDual i j]
    by_cases hij : i = j <;> simp [hij]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  simp

/-! ## `s`-Qubit Pauli Group, Clifford Group, and Clifford Hierarchy -/

/-- `s`-qubit bit-string type `𝔽₂^s`. -/
abbrev QubitBits (s : ℕ) := Fin s → ZMod 2

/-- `s`-qubit Pauli `X^b` operator (Eq. (36)). -/
def qbX {s : ℕ} (b : QubitBits s) : Matrix (QubitBits s) (QubitBits s) ℂ :=
  Matrix.of fun e e' => if e = e' + b then 1 else 0

/-- `s`-qubit Pauli `Z^c` operator (Eq. (36)). -/
def qbZ {s : ℕ} (c : QubitBits s) : Matrix (QubitBits s) (QubitBits s) ℂ :=
  Matrix.diagonal fun e => qPhaseGen (∑ i : Fin s, c i * e i)

/-- Membership in the `s`-qubit Pauli group `𝒫_{s, 2}` (Eq. (35)). -/
def IsQubitPauli {s : ℕ} (M : Matrix (QubitBits s) (QubitBits s) ℂ) : Prop :=
  ∃ (a : ℕ) (b c : QubitBits s), M = ((Complex.I : ℂ) ^ a) • (qbX b * qbZ c)

/-- Recursive `s`-qubit Clifford hierarchy `𝒞_{s, 2}^{(k)}` (Eqs. (53), (55)–(56)). -/
def InQubitCliffordHierarchy {s : ℕ} : ℕ → Matrix (QubitBits s) (QubitBits s) ℂ → Prop
  | 0, _ => False
  | 1, U => IsQubitPauli U
  | k + 2, U => IsUnitaryMat U ∧ ∀ P, IsQubitPauli P → InQubitCliffordHierarchy (k + 1) (U * P * Uᴴ)

/-- `s`-qubit Clifford group `𝒞_{s, 2} = 𝒞_{s, 2}^{(2)}` (Eq. (53)). -/
abbrev IsQubitClifford {s : ℕ} (U : Matrix (QubitBits s) (QubitBits s) ℂ) : Prop :=
  InQubitCliffordHierarchy 2 U

/-- Third level of the `s`-qubit Clifford hierarchy `𝒞_{s, 2}^{(3)}`. -/
abbrev InQubitThirdLevel {s : ℕ} (U : Matrix (QubitBits s) (QubitBits s) ℂ) : Prop :=
  InQubitCliffordHierarchy 3 U

/-! ## Maps `ψ` and `θ` (Section 2.2, Eqs. (34)–(56), Section 4.3, Eqs. (191)–(195)) -/

/-- The basis-relabeling linear isomorphism `ψ : ℂ^{2^s} → (ℂ²)^{⊗s}` (Eq. (34)). -/
noncomputable def psiMap {s : ℕ} (B : SelfDualBasis s) (v : GF2 s → ℂ) : QubitBits s → ℂ :=
  fun b => v (B.fromBits b)

/-- The inverse map `ψ⁻¹ : (ℂ²)^{⊗s} → ℂ^{2^s}`. -/
noncomputable def psiInv {s : ℕ} (B : SelfDualBasis s) (w : QubitBits s → ℂ) : GF2 s → ℂ :=
  fun γ => w (B.toBits γ)

/-- The operator translation `θ(U) = ψ U ψ⁻¹` on matrices (Eqs. (42)–(43)). -/
noncomputable def thetaMap {s : ℕ} (B : SelfDualBasis s)
    (U : Matrix (GF2 s) (GF2 s) ℂ) : Matrix (QubitBits s) (QubitBits s) ℂ :=
  Matrix.of fun b c => U (B.fromBits b) (B.fromBits c)

/-- The inverse operator translation `θ⁻¹`. -/
noncomputable def thetaInv {s : ℕ} (B : SelfDualBasis s)
    (V : Matrix (QubitBits s) (QubitBits s) ℂ) : Matrix (GF2 s) (GF2 s) ℂ :=
  Matrix.of fun γ η => V (B.toBits γ) (B.toBits η)

/-- `θ` preserves multiplication, adjoint, scalar multiplication, identity, and diagonal matrices;
`θ` and `θ⁻¹` are mutual inverses, and `θ(U) (ψ v) = ψ (U v)` (Eqs. (43)–(46)). -/
theorem thetaMap_algebra_iso {s : ℕ} (hs : 0 < s) (B : SelfDualBasis s) :
    (∀ U, thetaInv B (thetaMap B U) = U) ∧
    (∀ V, thetaMap B (thetaInv B V) = V) ∧
    (∀ U₁ U₂, thetaMap B (U₁ * U₂) = thetaMap B U₁ * thetaMap B U₂) ∧
    (∀ U, thetaMap B (Uᴴ) = (thetaMap B U)ᴴ) ∧
    (∀ (c : ℂ) U, thetaMap B (c • U) = c • thetaMap B U) ∧
    (thetaMap B 1 = 1) ∧
    (∀ U v, thetaMap B U *ᵥ psiMap B v = psiMap B (U *ᵥ v)) ∧
    (∀ U, IsUnitaryMat (thetaMap B U) ↔ IsUnitaryMat U) := by
  let e := B.bitEquiv hs
  have hinv1 : ∀ U, thetaInv B (thetaMap B U) = U := fun U => by
    ext γ η; simp [thetaInv, thetaMap, B.fromBits_toBits hs]
  have hinv2 : ∀ V, thetaMap B (thetaInv B V) = V := fun V => by
    ext b c; simp [thetaInv, thetaMap, B.toBits_fromBits]
  have hmul : ∀ U₁ U₂, thetaMap B (U₁ * U₂) = thetaMap B U₁ * thetaMap B U₂ := fun U₁ U₂ => by
    ext b c
    simp only [thetaMap, Matrix.of_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e.symm (fun γ => U₁ (B.fromBits b) γ * U₂ γ (B.fromBits c))).symm
  have hadj : ∀ U, thetaMap B (Uᴴ) = (thetaMap B U)ᴴ := fun U => by
    ext b c; simp [thetaMap, Matrix.conjTranspose_apply]
  have hsmul : ∀ (c : ℂ) U, thetaMap B (c • U) = c • thetaMap B U := fun c U => by
    ext b c'; simp [thetaMap]
  have hone : thetaMap B 1 = 1 := by
    ext b c
    simp only [thetaMap, Matrix.of_apply, Matrix.one_apply]
    have hinj : B.fromBits b = B.fromBits c ↔ b = c := e.symm.injective.eq_iff
    simp [hinj]
  have hact : ∀ U v, thetaMap B U *ᵥ psiMap B v = psiMap B (U *ᵥ v) := fun U v => by
    ext b
    simp only [Matrix.mulVec, dotProduct, thetaMap, psiMap, Matrix.of_apply]
    exact Equiv.sum_comp e.symm (fun γ => U (B.fromBits b) γ * v γ)
  refine ⟨hinv1, hinv2, hmul, hadj, hsmul, hone, hact, fun U => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [← hinv1 (U * Uᴴ), hmul, hadj, h1, ← hone, hinv1]
    · rw [← hinv1 (Uᴴ * U), hmul, hadj, h2, ← hone, hinv1]
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← hadj, ← hmul, h1, hone], by rw [← hadj, ← hmul, h2, hone]⟩

/-- **Section 2.2 Pauli isomorphism (Eqs. (37)–(52))**: `θ(i^a X^β Z^γ) = i^a X^b Z^c`
where `b = toBits β`, `c = toBits γ`, so `θ` restricts to a bijection between
`𝒫_{1, 2^s}` and `𝒫_{s, 2}`. -/
theorem thetaMap_pauli_iso {s : ℕ} (hs : 0 < s) (B : SelfDualBasis s) :
    (∀ (a : ℕ) (β γ : GF2 s),
      thetaMap B (((Complex.I : ℂ) ^ a) • (qX β * qZ γ)) =
        ((Complex.I : ℂ) ^ a) • (qbX (B.toBits β) * qbZ (B.toBits γ))) ∧
    (∀ U, IsQubitPauli (thetaMap B U) ↔ IsQuditPauliGen U) := by
  have halg := thetaMap_algebra_iso hs B
  have hX : ∀ β : GF2 s, thetaMap B (qX β) = qbX (B.toBits β) := fun β => by
    ext b c
    simp only [thetaMap, qX, qbX, Matrix.of_apply]
    have hiff : B.fromBits b = B.fromBits c + β ↔ b = c + B.toBits β := by
      have h1 : B.fromBits (c + B.toBits β) = B.fromBits c + β := by
        rw [map_add, B.fromBits_toBits hs]
      rw [← h1]
      exact (B.bitEquiv hs).symm.injective.eq_iff
    simp [hiff]
  have hZ : ∀ γ : GF2 s, thetaMap B (qZ γ) = qbZ (B.toBits γ) := fun γ => by
    ext b c
    simp only [thetaMap, qZ, qbZ, Matrix.of_apply, Matrix.diagonal_apply]
    have hiff : B.fromBits b = B.fromBits c ↔ b = c := (B.bitEquiv hs).symm.injective.eq_iff
    by_cases hbc : b = c
    · subst hbc
      simp only [↓reduceIte, B.trace_mul_eq_dot hs, B.toBits_fromBits]
    · have hne : B.fromBits b ≠ B.fromBits c := fun hc => hbc (hiff.mp hc)
      simp [hne, hbc]
  have hP : ∀ (a : ℕ) (β γ : GF2 s),
      thetaMap B (((Complex.I : ℂ) ^ a) • (qX β * qZ γ)) =
        ((Complex.I : ℂ) ^ a) • (qbX (B.toBits β) * qbZ (B.toBits γ)) := by
    intro a β γ
    rw [halg.2.2.2.2.1, halg.2.2.1, hX, hZ]
  refine ⟨hP, fun U => ?_⟩
  constructor
  · rintro ⟨a, b, c, hV⟩
    refine ⟨a, B.fromBits b, B.fromBits c, ?_⟩
    have h2 := hP a (B.fromBits b) (B.fromBits c)
    rw [B.toBits_fromBits, B.toBits_fromBits] at h2
    have heq := halg.1 U
    rw [hV, ← h2, halg.1] at heq
    exact heq.symm
  · rintro ⟨a, β, γ, rfl⟩
    exact ⟨a, B.toBits β, B.toBits γ, hP a β γ⟩

/-- **Section 2.2 Clifford Hierarchy Isomorphism (Eqs. (53)–(56))**: for EVERY level `k`,
`θ(U) ∈ 𝒞_{s, 2}^{(k)} ↔ U ∈ 𝒞_{1, 2^s}^{(k)}` (preserving Clifford group at `k = 2`,
third level at `k = 3`, and diagonal matrices). -/
theorem thetaMap_preserves_hierarchy {s : ℕ} (hs : 0 < s) (B : SelfDualBasis s) :
    ∀ (k : ℕ) (U : Matrix (GF2 s) (GF2 s) ℂ),
      InQubitCliffordHierarchy k (thetaMap B U) ↔ InQuditCliffordHierarchy k U := by
  have halg := thetaMap_algebra_iso hs B
  have hpauli := thetaMap_pauli_iso hs B
  intro k
  induction k with
  | zero => intro U; simp [InQubitCliffordHierarchy, InQuditCliffordHierarchy]
  | succ k ih =>
    cases k with
    | zero => exact hpauli.2
    | succ k' =>
      intro U
      simp only [InQubitCliffordHierarchy, InQuditCliffordHierarchy]
      rw [halg.2.2.2.2.2.2.2]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h P hP
        have h1 := h (thetaMap B P) ((hpauli.2 P).mpr hP)
        rw [← halg.2.2.2.1, ← halg.2.2.1, ← halg.2.2.1] at h1
        exact (ih _).mp h1
      · intro h Q hQ
        have hP : IsQuditPauliGen (thetaInv B Q) := by
          rw [← hpauli.2, halg.2.1]
          exact hQ
        have h1 := h (thetaInv B Q) hP
        have h2 := (ih _).mpr h1
        rw [halg.2.2.1, halg.2.2.1, halg.2.2.2.1, halg.2.1] at h2
        exact h2

/-- Corollary (Section 4.3, p. 33): for every `s ≥ 5` and any self-dual basis `B`,
`θ(U_1^{(7)})` is an `s`-qubit diagonal unitary in **exact** third level of the
qubit Clifford hierarchy (`InQubitThirdLevel` and `¬ IsQubitClifford`). -/
theorem theta_u1Seventh_exact_third_level {s : ℕ} (hs : 5 ≤ s) (B : SelfDualBasis s) :
    InQubitThirdLevel (thetaMap B (qU1Seventh s)) ∧
    ¬ IsQubitClifford (thetaMap B (qU1Seventh s)) := by
  have hs0 : 0 < s := by omega
  have h311 := lemma_3_1_1_general s hs
  exact ⟨(thetaMap_preserves_hierarchy hs0 B 3 _).mpr h311.1,
    fun hc => h311.2 ((thetaMap_preserves_hierarchy hs0 B 2 _).mp hc)⟩

/-- **Section 4.3, Eq. (195)**: Transversal qubit gate action on `n` blocks of `s` qubits:
`θ(U)^{⊗n} |b_1…b_k⟩ = θ(U)^{⊗k} |b_1…b_k⟩`. -/
theorem qubit_transversal_gate_eq_195 {s m n k : ℕ} (_hs : 0 < s) (B : SelfDualBasis s)
    (D : TriorthogonalMatrix s m n k) (b : Fin k → QubitBits s) :
    let u : Fin k → GF2 s := fun a => B.fromBits (b a)
    let cwQubit : (Fin n → QubitBits s) → ℂ := fun x => cssCodewordGen D u (fun i => B.fromBits (x i))
    let thetaUTensor : Matrix (Fin n → QubitBits s) (Fin n → QubitBits s) ℂ :=
      Matrix.diagonal fun x => ∏ i : Fin n, thetaMap B (qU1Seventh s) (x i) (x i)
    thetaUTensor *ᵥ cwQubit =
      (∏ a : Fin k, thetaMap B (qU1Seventh s) (b a) (b a)) • cwQubit := by
  intro u cwQubit thetaUTensor
  have h322 := (lemma_3_2_2_general D).1 u
  have hdiag : ∀ x : QubitBits s,
      thetaMap B (qU1Seventh s) x x =
        Complex.exp (Complex.I * Real.pi * ((gf2Trace s ((B.fromBits x) ^ 7)).val : ℝ)) := by
    intro x
    simp [thetaMap, qU1Seventh, qDiagGate, Matrix.diagonal_apply]
  have hprod_k : (∏ a : Fin k, thetaMap B (qU1Seventh s) (b a) (b a)) =
      Complex.exp (Complex.I * Real.pi * ((gf2Trace s (∑ a, u a ^ 7)).val : ℝ)) := by
    simp_rw [hdiag, expIpi_eq_qPhaseGen]
    unfold gf2Trace
    rw [map_sum (Algebra.trace (ZMod 2) (GF2 s))]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp [qPhaseGen_zero]
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, qPhaseGen_add, ih]
  ext x
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hprod_k]
  have hval := congrFun h322 (fun i => B.fromBits (x i))
  rw [qU1SeventhTensor, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hval
  simpa [cwQubit, hdiag] using hval

/-! ## Unique `C^k Z` Decomposition and `1 ≤ C ≤ C(s, 3)` (Section 4.4, p. 35) -/

/-- Multi-controlled `Z` gate `C^{|S|-1} Z` acting on the qubit subset `S ⊆ Fin s`
(diagonal entry `-1` iff every bit in `S` is `1`). For `|S| = 1` this is `Z_i`,
for `|S| = 2` it is `CZ_{i,j}`, and for `|S| = 3` it is `CCZ_{i,j,k}`. -/
def multiCZ {s : ℕ} (S : Finset (Fin s)) : Matrix (QubitBits s) (QubitBits s) ℂ :=
  Matrix.diagonal fun b => qPhaseGen (∏ i ∈ S, b i)

/-- Every `multiCZ` gate is diagonal, Hermitian, unitary, and involutive (`(C^k Z)^2 = 1`),
and any two `multiCZ` gates commute. -/
theorem multiCZ_basic {s : ℕ} (S T : Finset (Fin s)) :
    multiCZ S * multiCZ T = multiCZ T * multiCZ S ∧
    multiCZ S * multiCZ S = 1 ∧
    IsUnitaryMat (multiCZ S) := by
  have hcomm : multiCZ S * multiCZ T = multiCZ T * multiCZ S := by
    ext x y
    simp only [multiCZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp [mul_comm]
    · simp [h]
  have hsq : multiCZ S * multiCZ S = 1 := by
    ext x y
    simp only [multiCZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp [qPhaseGen_mul_self]
    · simp [h]
  have hadj : (multiCZ S)ᴴ = multiCZ S := by
    ext x y
    simp only [multiCZ, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp [qPhaseGen_conj]
    · simp [h, Ne.symm h]
  exact ⟨hcomm, hsq, ⟨by rw [hadj]; exact hsq, by rw [hadj]; exact hsq⟩⟩

/-- Product of commuting `multiCZ (f a)` gates over a finite index set `𝒢`. -/
def multiCZFamilyProd {α : Type*} {s : ℕ} (𝒢 : Finset α) (f : α → Finset (Fin s)) :
    Matrix (QubitBits s) (QubitBits s) ℂ :=
  Matrix.diagonal fun b => qPhaseGen (∑ a ∈ 𝒢, ∏ i ∈ f a, b i)

theorem multiCZFamilyProd_empty {α : Type*} {s : ℕ} (f : α → Finset (Fin s)) :
    multiCZFamilyProd (∅ : Finset α) f = 1 := by
  ext x y; simp [multiCZFamilyProd, qPhaseGen_zero, Matrix.diagonal_apply, Matrix.one_apply]

theorem multiCZFamilyProd_insert {α : Type*} [DecidableEq α] {s : ℕ}
    (a : α) (𝒢 : Finset α) (ha : a ∉ 𝒢) (f : α → Finset (Fin s)) :
    multiCZFamilyProd (insert a 𝒢) f = multiCZ (f a) * multiCZFamilyProd 𝒢 f := by
  ext x y
  simp only [multiCZFamilyProd, multiCZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Finset.sum_insert ha, qPhaseGen_add]

/-- `multiCZFamilyProd` equals the explicit ordered matrix product `(L.map (multiCZ ∘ f)).prod`
for EVERY duplicate-free ordering `L` of `𝒢`! -/
theorem multiCZFamilyProd_eq_list_prod {α : Type*} [DecidableEq α] {s : ℕ}
    (L : List α) (hL : L.Nodup) (f : α → Finset (Fin s)) :
    multiCZFamilyProd L.toFinset f = (L.map fun a => multiCZ (f a)).prod := by
  induction L with
  | nil => simp [multiCZFamilyProd_empty]
  | cons a tl ih =>
    obtain ⟨ha, hnd⟩ := List.nodup_cons.mp hL
    rw [List.toFinset_cons, multiCZFamilyProd_insert a tl.toFinset (by simpa using ha) f,
      ih hnd, List.map_cons, List.prod_cons]

/-- Product of `multiCZ` gates over a family `ℱ ⊆ 𝒫(Fin s)` of subsets (order-independent,
matching `(L.map multiCZ).prod` for every duplicate-free ordering `L` of `ℱ`). -/
def multiCZProd {s : ℕ} (ℱ : Finset (Finset (Fin s))) : Matrix (QubitBits s) (QubitBits s) ℂ :=
  multiCZFamilyProd ℱ id

theorem multiCZProd_eq_list_prod {s : ℕ} (L : List (Finset (Fin s))) (hL : L.Nodup) :
    multiCZProd L.toFinset = (L.map multiCZ).prod :=
  multiCZFamilyProd_eq_list_prod L hL id

/-- Characteristic vector `1_T ∈ 𝔽₂^s` of a subset `T ⊆ Fin s`. -/
def subsetBits {s : ℕ} (T : Finset (Fin s)) : QubitBits s :=
  fun i => if i ∈ T then 1 else 0

/-- `∏_{i ∈ S} (1_T)_i = 1` iff `S ⊆ T`, else `0`. -/
theorem prod_subsetBits {s : ℕ} (S T : Finset (Fin s)) :
    (∏ i ∈ S, subsetBits T i) = if S ⊆ T then 1 else 0 := by
  by_cases h : S ⊆ T
  · simp only [h, ↓reduceIte]
    exact Finset.prod_eq_one fun i hi => by simp [subsetBits, h hi]
  · simp only [h, ↓reduceIte]
    rw [Finset.not_subset] at h
    obtain ⟨i, hiS, hiT⟩ := h
    exact Finset.prod_eq_zero hiS (by simp [subsetBits, hiT])

/-- **Boolean Möbius inversion (Section 4.4 / [49, Lemma 1])**: EVERY `±1`-valued
diagonal `s`-qubit gate `diag((-1)^{f(b)})` has a **UNIQUE** subset family
`ℱ ⊆ 𝒫(Fin s)` such that `diag((-1)^{f(b)}) = ∏_{S ∈ ℱ} multiCZ S` (up to global
sign `∅ ∈ ℱ`, or exact equality including `∅`). -/
theorem unique_multiCZ_decomposition {s : ℕ} (f : QubitBits s → ZMod 2) :
    ∃! ℱ : Finset (Finset (Fin s)),
      Matrix.diagonal (fun b => qPhaseGen (f b)) = multiCZProd ℱ := by
  classical
  -- Möbius transform over `ZMod 2`: `a(S) = ∑_{T ⊆ S} f(1_T)`.
  let coeff : Finset (Fin s) → ZMod 2 := fun S => ∑ T ∈ S.powerset, f (subsetBits T)
  let ℱ₀ : Finset (Finset (Fin s)) := Finset.univ.filter fun S => coeff S = 1
  have hval_bits : ∀ b : QubitBits s, subsetBits (Finset.univ.filter fun i => b i = 1) = b := by
    intro b; ext i
    rcases zmod2_eq_zero_or_one (b i) with h | h <;> simp [subsetBits, h]
  have hsum_coeff : ∀ U : Finset (Fin s), (∑ S ∈ U.powerset, coeff S) = f (subsetBits U) := by
    intro U
    dsimp [coeff]
    have hswap : (∑ S ∈ U.powerset, ∑ T ∈ S.powerset, f (subsetBits T)) =
        ∑ T ∈ U.powerset, (∑ S ∈ U.powerset.filter (fun S => T ⊆ S), f (subsetBits T)) := by
      have h1 : ∀ S ∈ U.powerset,
          (∑ T ∈ S.powerset, f (subsetBits T)) =
            ∑ T ∈ U.powerset, if T ⊆ S then f (subsetBits T) else 0 := by
        intro S hS
        rw [← Finset.sum_filter]
        congr 1
        ext T
        simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun hTS => ⟨hTS.trans (Finset.mem_powerset.mp hS), hTS⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun T _ => by rw [Finset.sum_filter]
    rw [hswap]
    rw [Finset.sum_eq_single U]
    · have hfilt : U.powerset.filter (fun S => U ⊆ S) = {U} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun h => Finset.Subset.antisymm h.1 h.2, fun h => by subst h; exact ⟨le_rfl, le_rfl⟩⟩
      rw [hfilt, Finset.sum_singleton]
    · intro T hTU hne
      rw [Finset.sum_const, nsmul_eq_mul]
      have hTsub : T ⊆ U := Finset.mem_powerset.mp hTU
      have hcard : (U.powerset.filter (fun S => T ⊆ S)).card = 2 ^ (U \ T).card := by
        have hbij : (U.powerset.filter (fun S => T ⊆ S)).card = (U \ T).powerset.card := by
          refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
            exact Finset.sdiff_subset_sdiff hS.1 le_rfl
          · intro S₁ hS₁ S₂ hS₂ heq
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
            have h1 : S₁ = (S₁ \ T) ∪ T := (Finset.sdiff_union_of_subset hS₁.2).symm
            have h2 : S₂ = (S₂ \ T) ∪ T := (Finset.sdiff_union_of_subset hS₂.2).symm
            rw [h1, h2, heq]
          · intro R hR
            simp only [Finset.mem_powerset] at hR
            refine ⟨R ∪ T, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hTsub, Finset.subset_union_right⟩
            · have hdisj : Disjoint R T :=
                Disjoint.mono_left hR Finset.sdiff_disjoint
              exact Finset.union_sdiff_cancel_right hdisj
        rw [hbij, Finset.card_powerset]
      have hpos : 0 < (U \ T).card := by
        rw [Finset.card_pos, Finset.sdiff_nonempty]
        intro hUT
        exact hne (Finset.Subset.antisymm hTsub hUT)
      have h2dvd : 2 ∣ 2 ^ (U \ T).card := dvd_pow_self 2 (Nat.ne_of_gt hpos)
      obtain ⟨q, hq⟩ := h2dvd
      rw [hcard, hq]
      have h0 : ((2 * q : ℕ) : ZMod 2) = 0 := by
        rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_powerset.mpr le_rfl) h
  have hrepr : ∀ b : QubitBits s, (∑ S ∈ ℱ₀, ∏ i ∈ S, b i) = f b := by
    intro b
    let U := Finset.univ.filter fun i => b i = 1
    have hb : b = subsetBits U := (hval_bits b).symm
    conv_lhs => rw [hb]
    simp_rw [prod_subsetBits]
    have h1 : (∑ S ∈ ℱ₀, if S ⊆ U then (1 : ZMod 2) else 0) =
        ∑ S ∈ U.powerset, coeff S := by
      rw [← Finset.sum_filter]
      have hfilt : (ℱ₀.filter fun S => S ⊆ U) = U.powerset.filter fun S => coeff S = 1 := by
        ext S
        simp only [ℱ₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
        exact and_comm
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      rcases zmod2_eq_zero_or_one (coeff S) with h | h <;> simp [h]
    rw [h1, hsum_coeff, ← hb]
  refine ⟨ℱ₀, ?_, ?_⟩
  · ext x y
    simp only [multiCZProd, multiCZFamilyProd, id_eq, Matrix.diagonal_apply, hrepr]
  · intro ℱ hℱ
    have hpt : ∀ b : QubitBits s, f b = ∑ S ∈ ℱ, ∏ i ∈ S, b i := by
      intro b
      have hdiag := congrArg (fun M : Matrix (QubitBits s) (QubitBits s) ℂ => M b b) hℱ
      simp only [multiCZProd, multiCZFamilyProd, id_eq, Matrix.diagonal_apply, ↓reduceIte] at hdiag
      exact qPhaseGen_inj hdiag
    -- Recover `ℱ` via Möbius inversion: `S ∈ ℱ ↔ coeff S = 1`.
    have hmob : ∀ S : Finset (Fin s), coeff S = if S ∈ ℱ then 1 else 0 := by
      intro S
      dsimp [coeff]
      simp_rw [hpt, prod_subsetBits]
      rw [Finset.sum_comm]
      have hterm : ∀ R ∈ ℱ,
          (∑ T ∈ S.powerset, if R ⊆ T then (1 : ZMod 2) else 0) = if R = S then 1 else 0 := by
        intro R _
        by_cases hRS : R ⊆ S
        · by_cases heq : R = S
          · rw [heq]
            simp only [↓reduceIte, ← Finset.sum_filter]
            have hf : Finset.filter (fun T => S ⊆ T) S.powerset = {S} := by
              ext T
              simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
              exact ⟨fun h => Finset.Subset.antisymm h.1 h.2, fun h => by subst h; exact ⟨le_rfl, le_rfl⟩⟩
            rw [hf, Finset.sum_singleton]
          · simp only [heq, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hbij : (Finset.filter (fun T => R ⊆ T) S.powerset).card = (S \ R).powerset.card := by
              refine Finset.card_bij (fun T _ => T \ R) ?_ ?_ ?_
              · intro T hT
                simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
                exact Finset.sdiff_subset_sdiff hT.1 le_rfl
              · intro T₁ hT₁ T₂ hT₂ heq'
                simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
                rw [(Finset.sdiff_union_of_subset hT₁.2).symm,
                  (Finset.sdiff_union_of_subset hT₂.2).symm, heq']
              · intro Q hQ
                simp only [Finset.mem_powerset] at hQ
                refine ⟨Q ∪ R, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_powerset]
                  exact ⟨Finset.union_subset (hQ.trans Finset.sdiff_subset) hRS, Finset.subset_union_right⟩
                · exact Finset.union_sdiff_cancel_right (Disjoint.mono_left hQ Finset.sdiff_disjoint)
            rw [hbij, Finset.card_powerset]
            have hpos : 0 < (S \ R).card := by
              rw [Finset.card_pos, Finset.sdiff_nonempty]
              intro hSR; exact heq (Finset.Subset.antisymm hRS hSR)
            obtain ⟨q, hq⟩ := dvd_pow_self 2 (Nat.ne_of_gt hpos)
            rw [hq, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
        · have hne : R ≠ S := fun hc => hRS (by rw [hc])
          simp only [hne, ↓reduceIte]
          refine Finset.sum_eq_zero fun T hT => ?_
          have hnotRT : ¬ R ⊆ T := fun hRT => hRS (hRT.trans (Finset.mem_powerset.mp hT))
          simp [hnotRT]
      rw [Finset.sum_congr rfl hterm]
      by_cases hS : S ∈ ℱ <;> simp [hS]
    ext S
    simp only [ℱ₀, Finset.mem_filter, Finset.mem_univ, true_and, hmob]
    by_cases hS : S ∈ ℱ <;> simp [hS]

/-- Every `multiCZ S` with `|S| ≤ 2` (`I, Z_i, CZ_{i,j}`) is an `s`-qubit Clifford gate! -/
theorem multiCZ_clifford_of_card_le_two {s : ℕ} {S : Finset (Fin s)} (hS : S.card ≤ 2) :
    IsQubitClifford (multiCZ S) := by
  refine ⟨(multiCZ_basic S S).2.2, ?_⟩
  rintro P ⟨a, t, eta, rfl⟩
  -- Compute `multiCZ S * (I^a • (qbX t * qbZ eta)) * (multiCZ S)ᴴ`.
  have hadj : (multiCZ S)ᴴ = multiCZ S := by
    ext x y
    simp only [multiCZ, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp [qPhaseGen_conj]
    · simp [h, Ne.symm h]
  rw [hadj]
  -- Derivative of `∏_{i ∈ S} x_i`: since `|S| ≤ 2`, `(∏_{i ∈ S} (x_i + t_i)) + (∏_{i ∈ S} x_i)`
  -- is affine in `x`!
  have hderiv : ∃ (c : QubitBits s) (d : ZMod 2),
      ∀ x : QubitBits s, (∏ i ∈ S, (x i + t i)) + (∏ i ∈ S, x i) = (∑ i, c i * x i) + d := by
    rcases Nat.le_iff_lt_or_eq.mp hS with hlt | h2
    · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
      · have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
        subst hSe
        refine ⟨0, 0, fun x => ?_⟩
        simp [show (1 : ZMod 2) + 1 = 0 by decide]
      · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1
        refine ⟨0, t i₀, fun x => ?_⟩
        simp only [Finset.prod_singleton, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        have hz2 : (2 : ZMod 2) = 0 := by decide
        linear_combination hz2 * x i₀
    · obtain ⟨i₁, i₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
      refine ⟨fun j => if j = i₁ then t i₂ else if j = i₂ then t i₁ else 0, t i₁ * t i₂, fun x => ?_⟩
      simp only [Finset.prod_pair hne]
      have hsum : ∑ j : Fin s, (if j = i₁ then t i₂ else if j = i₂ then t i₁ else 0) * x j =
          t i₂ * x i₁ + t i₁ * x i₂ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase i₁).erase i₂,
            (if j = i₁ then t i₂ else if j = i₂ then t i₁ else 0) * x j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have h1 : j ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have h2 : j ≠ i₂ := Finset.ne_of_mem_erase hj
          simp [h1, h2]
        rw [hrest, add_zero]
        simp [hne.symm]
      rw [hsum]
      have hz2 : (2 : ZMod 2) = 0 := by decide
      linear_combination hz2 * (x i₁ * x i₂)
  obtain ⟨c, d, hcd⟩ := hderiv
  refine ⟨a + 2 * d.val, t, c + eta, ?_⟩
  ext x y
  simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    multiCZ, Matrix.diagonal_mul, Matrix.mul_diagonal, qbX, qbZ, Matrix.of_apply, pow_add]
  by_cases hxy : x = y + t
  · subst hxy
    simp only [↓reduceIte, one_mul]
    have hph : qPhaseGen (∏ i ∈ S, (y + t) i) *
        (Complex.I ^ a * qPhaseGen (∑ i, eta i * y i)) *
        qPhaseGen (∏ i ∈ S, y i) =
      Complex.I ^ a * qPhaseGen d * qPhaseGen (∑ i, (c + eta) i * y i) := by
      have h1 : qPhaseGen (∏ i ∈ S, (y + t) i) * qPhaseGen (∏ i ∈ S, y i) =
          qPhaseGen ((∑ i, c i * y i) + d) := by
        rw [← qPhaseGen_add, ← hcd y]
        rfl
      have h2 : ∑ i, (c + eta) i * y i = (∑ i, c i * y i) + ∑ i, eta i * y i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp [add_mul]
      rw [h2, qPhaseGen_add]
      calc qPhaseGen (∏ i ∈ S, (y + t) i) *
            (Complex.I ^ a * qPhaseGen (∑ i, eta i * y i)) * qPhaseGen (∏ i ∈ S, y i)
          = Complex.I ^ a * (qPhaseGen (∏ i ∈ S, (y + t) i) * qPhaseGen (∏ i ∈ S, y i)) *
              qPhaseGen (∑ i, eta i * y i) := by ring
        _ = Complex.I ^ a * qPhaseGen ((∑ i, c i * y i) + d) *
              qPhaseGen (∑ i, eta i * y i) := by rw [h1]
        _ = Complex.I ^ a * qPhaseGen d *
              (qPhaseGen (∑ i, c i * y i) * qPhaseGen (∑ i, eta i * y i)) := by
            rw [qPhaseGen_add]; ring
    calc Complex.I ^ a * (qPhaseGen (∏ i ∈ S, (y + t) i) * qPhaseGen (∑ i, eta i * y i)) *
            qPhaseGen (∏ i ∈ S, y i)
        = qPhaseGen (∏ i ∈ S, (y + t) i) *
            (Complex.I ^ a * qPhaseGen (∑ i, eta i * y i)) * qPhaseGen (∏ i ∈ S, y i) := by ring
      _ = Complex.I ^ a * qPhaseGen d * qPhaseGen (∑ i, (c + eta) i * y i) := hph
      _ = Complex.I ^ a * Complex.I ^ (2 * d.val) * qPhaseGen (∑ i, (c + eta) i * y i) := by
          rw [qPhaseGen_eq_I_pow]
  · simp [hxy]

/-- A product of Clifford unitaries is Clifford. -/
theorem qubitClifford_mul {s : ℕ} {U V : Matrix (QubitBits s) (QubitBits s) ℂ}
    (hU : IsQubitClifford U) (hV : IsQubitClifford V) :
    IsQubitClifford (U * V) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · calc (U * V) * (U * V)ᴴ = U * (V * Vᴴ) * Uᴴ := by rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by rw [hV.1.1]
      _ = 1 := by rw [Matrix.mul_one, hU.1.1]
  · calc (U * V)ᴴ * (U * V) = Vᴴ * (Uᴴ * U) * V := by rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = Vᴴ * 1 * V := by rw [hU.1.2]
      _ = 1 := by rw [Matrix.mul_one, hV.1.2]
  · intro P hP
    have h1 : (U * V) * P * (U * V)ᴴ = U * (V * P * Vᴴ) * Uᴴ := by
      rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
    rw [h1]
    exact hU.2 _ (hV.2 P hP)

/-- The identity matrix is an `s`-qubit Clifford. -/
theorem qubitClifford_one (s : ℕ) : IsQubitClifford (1 : Matrix (QubitBits s) (QubitBits s) ℂ) :=
  ⟨⟨by simp, by simp⟩, fun P hP => by show IsQubitPauli _; simpa using hP⟩

/-- A `multiCZFamilyProd` of gates with `|f a| ≤ 2` (`I, Z, CZ`) is Clifford. -/
theorem multiCZFamilyProd_clifford {α : Type*} [DecidableEq α] {s : ℕ}
    (𝒢 : Finset α) (f : α → Finset (Fin s)) (h𝒢 : ∀ a ∈ 𝒢, (f a).card ≤ 2) :
    IsQubitClifford (multiCZFamilyProd 𝒢 f) := by
  induction 𝒢 using Finset.induction_on with
  | empty => rw [multiCZFamilyProd_empty]; exact qubitClifford_one s
  | insert a 𝒢' ha ih =>
    rw [multiCZFamilyProd_insert a 𝒢' ha f]
    exact qubitClifford_mul
      (multiCZ_clifford_of_card_le_two (h𝒢 a (Finset.mem_insert_self _ _)))
      (ih fun b hb => h𝒢 b (Finset.mem_insert_of_mem hb))

/-- **Section 4.4 Exact `Z / CZ / CCZ` Decomposition & `1 ≤ C ≤ C(s, 3)` Bound**
(pp. 35–36; in particular `1 ≤ C ≤ 120` at `s = 10`!):
For ANY `s ≥ 5` and ANY self-dual basis `B` of `𝔽_{2^s}` over `𝔽₂`, the unique
`C^k Z` decomposition `ℱ` of `θ(U_1^{(7)})` uses ONLY subsets of size `1, 2, 3`
(`Z`, `CZ`, `CCZ` gates — zero global sign and zero `C^k Z` gates with `k ≥ 3`!),
and the number `C = |{S ∈ ℱ | |S| = 3}|` of `CCZ` gates satisfies:
`1 ≤ C ≤ s.choose 3` (hence `1 ≤ C ≤ 120` for `s = 10`). -/
theorem theta_u1Seventh_ccz_decomposition {s : ℕ} (hs : 5 ≤ s) (B : SelfDualBasis s) :
    ∃! ℱ : Finset (Finset (Fin s)),
      thetaMap B (qU1Seventh s) = multiCZProd ℱ ∧
      (∀ S ∈ ℱ, 1 ≤ S.card ∧ S.card ≤ 3) ∧
      1 ≤ (ℱ.filter fun S => S.card = 3).card ∧
      (ℱ.filter fun S => S.card = 3).card ≤ s.choose 3 := by
  classical
  have hs0 : 0 < s := by omega
  let f : QubitBits s → ZMod 2 := fun b => gf2Trace s ((B.fromBits b) ^ 7)
  have htheta_diag : thetaMap B (qU1Seventh s) = Matrix.diagonal (fun b => qPhaseGen (f b)) := by
    ext b c
    simp only [thetaMap, qU1Seventh, qDiagGate, Matrix.of_apply, Matrix.diagonal_apply]
    have hiff : B.fromBits b = B.fromBits c ↔ b = c := (B.bitEquiv hs0).symm.injective.eq_iff
    by_cases hbc : b = c
    · subst hbc
      simp only [↓reduceIte, one_mul, f]
      exact expIpi_eq_qPhaseGen _
    · have hne : B.fromBits b ≠ B.fromBits c := fun h => hbc (hiff.mp h)
      simp [hne, hbc]
  -- Express `f(b)` using Lemma A.0.1 as a `ZMod 2` polynomial of degree ≤ 3 with zero constant term!
  have hf_deg3 : ∃ ℱ : Finset (Finset (Fin s)),
      (∀ S ∈ ℱ, 1 ≤ S.card ∧ S.card ≤ 3) ∧
      ∀ b : QubitBits s, f b = ∑ S ∈ ℱ, ∏ i ∈ S, b i := by
    have hzpow : ∀ (x : ZMod 2) (r : ℕ), 0 < r → x ^ r = x := by
      intro x r hr
      rcases zmod2_eq_zero_or_one x with rfl | rfl
      · exact zero_pow (Nat.ne_of_gt hr)
      · exact one_pow r
    let rawCoeff : Finset (Fin s) → ZMod 2 := fun S =>
      ∑ t₁ : Fin s, ∑ t₂ : Fin s, ∑ t₃ : Fin s,
        if ({t₁, t₂, t₃} : Finset (Fin s)) = S then
          gf2Trace s (B.vec t₁ ^ 4 * B.vec t₂ ^ 2 * B.vec t₃)
        else 0
    refine ⟨Finset.univ.filter (fun S => rawCoeff S = 1), ?_, ?_⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hne0 : rawCoeff S ≠ 0 := by rw [hS]; exact one_ne_zero
      by_contra hbounds
      apply hne0
      refine Finset.sum_eq_zero fun t₁ _ => Finset.sum_eq_zero fun t₂ _ =>
        Finset.sum_eq_zero fun t₃ _ => ?_
      have hne : ({t₁, t₂, t₃} : Finset (Fin s)) ≠ S := by
        intro heq; apply hbounds; rw [← heq]
        constructor
        · exact Finset.card_pos.mpr ⟨t₁, by simp⟩
        · exact le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
              (Nat.succ_le_succ (by simp))))
      simp [hne]
    · intro b
      dsimp [f, SelfDualBasis.fromBits]
      rw [sum_pow_seven_triple_char2]
      have hterm : ∀ t₁ t₂ t₃ : Fin s,
          (b t₁ • B.vec t₁) ^ 4 * (b t₂ • B.vec t₂) ^ 2 * (b t₃ • B.vec t₃) =
            (∏ i ∈ ({t₁, t₂, t₃} : Finset (Fin s)), b i) •
              (B.vec t₁ ^ 4 * B.vec t₂ ^ 2 * B.vec t₃) := by
        intro t₁ t₂ t₃
        have h1 : (b t₁ • B.vec t₁) ^ 4 * (b t₂ • B.vec t₂) ^ 2 * (b t₃ • B.vec t₃) =
            (b t₁ ^ 4 * b t₂ ^ 2 * b t₃) • (B.vec t₁ ^ 4 * B.vec t₂ ^ 2 * B.vec t₃) := by
          simp only [Algebra.smul_def, mul_pow, map_pow, map_mul]; ring
        rw [h1]
        congr 1
        rw [hzpow _ 4 (by norm_num), hzpow _ 2 (by norm_num)]
        have hmem_prod : b t₁ * b t₂ * b t₃ = ∏ i ∈ ({t₁, t₂, t₃} : Finset (Fin s)), b i := by
          by_cases h12 : t₁ = t₂
          · subst h12
            by_cases h13 : t₁ = t₃
            · subst h13
              simp only [Finset.insert_eq_of_mem, Finset.mem_singleton]
              rw [Finset.prod_singleton]
              rcases zmod2_eq_zero_or_one (b t₁) with h | h <;> simp [h]
            · rw [Finset.insert_eq_of_mem (by simp : t₁ ∈ ({t₁, t₃} : Finset _)),
                Finset.prod_pair h13]
              rcases zmod2_eq_zero_or_one (b t₁) with h | h <;> simp [h]
          · by_cases h13 : t₁ = t₃
            · subst h13
              have hset : ({t₁, t₂, t₁} : Finset (Fin s)) = {t₁, t₂} := by ext x; simp; tauto
              rw [hset, Finset.prod_pair h12]
              rcases zmod2_eq_zero_or_one (b t₁) with h | h <;> simp [h, mul_comm]
            · by_cases h23 : t₂ = t₃
              · subst h23
                have hset : ({t₁, t₂, t₂} : Finset (Fin s)) = {t₁, t₂} := by ext x; simp
                rw [hset, Finset.prod_pair h12]
                rcases zmod2_eq_zero_or_one (b t₂) with h | h <;> simp [h]
              · rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23, mul_assoc]
        exact hmem_prod
      simp_rw [hterm]
      unfold gf2Trace
      rw [map_sum (Algebra.trace (ZMod 2) (GF2 s))]
      simp_rw [map_sum (Algebra.trace (ZMod 2) (GF2 s)),
        map_smul (Algebra.trace (ZMod 2) (GF2 s)), smul_eq_mul]
      -- Group by `S = {t₁, t₂, t₃}`.
      have hgroup :
          (∑ t₁ : Fin s, ∑ t₂ : Fin s, ∑ t₃ : Fin s,
            (∏ i ∈ ({t₁, t₂, t₃} : Finset (Fin s)), b i) *
              (Algebra.trace (ZMod 2) (GF2 s)) (B.vec t₁ ^ 4 * B.vec t₂ ^ 2 * B.vec t₃)) =
          ∑ S : Finset (Fin s), rawCoeff S * (∏ i ∈ S, b i) := by
        have hstep : ∀ t₁ t₂ t₃ : Fin s,
            (∏ i ∈ ({t₁, t₂, t₃} : Finset (Fin s)), b i) *
              (Algebra.trace (ZMod 2) (GF2 s)) (B.vec t₁ ^ 4 * B.vec t₂ ^ 2 * B.vec t₃) =
            ∑ S : Finset (Fin s),
              (if ({t₁, t₂, t₃} : Finset (Fin s)) = S then
                gf2Trace s (B.vec t₁ ^ 4 * B.vec t₂ ^ 2 * B.vec t₃) else 0) *
                (∏ i ∈ S, b i) := by
          intro t₁ t₂ t₃
          rw [Finset.sum_eq_single ({t₁, t₂, t₃} : Finset (Fin s))]
          · simp [gf2Trace, mul_comm]
          · intro S _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hstep]
        rw [Finset.sum_comm]
        have hswap1 : ∀ t₂ : Fin s,
            (∑ t₁ : Fin s, ∑ t₃ : Fin s, ∑ S : Finset (Fin s),
              (if ({t₁, t₂, t₃} : Finset (Fin s)) = S then
                gf2Trace s (B.vec t₁ ^ 4 * B.vec t₂ ^ 2 * B.vec t₃) else 0) * (∏ i ∈ S, b i)) =
            ∑ S : Finset (Fin s), ∑ t₁ : Fin s, ∑ t₃ : Fin s,
              (if ({t₁, t₂, t₃} : Finset (Fin s)) = S then
                gf2Trace s (B.vec t₁ ^ 4 * B.vec t₂ ^ 2 * B.vec t₃) else 0) * (∏ i ∈ S, b i) := by
          intro t₂
          have h1 : ∀ t₁ : Fin s,
              (∑ t₃ : Fin s, ∑ S : Finset (Fin s),
                (if ({t₁, t₂, t₃} : Finset (Fin s)) = S then
                  gf2Trace s (B.vec t₁ ^ 4 * B.vec t₂ ^ 2 * B.vec t₃) else 0) * (∏ i ∈ S, b i)) =
              ∑ S : Finset (Fin s), ∑ t₃ : Fin s,
                (if ({t₁, t₂, t₃} : Finset (Fin s)) = S then
                  gf2Trace s (B.vec t₁ ^ 4 * B.vec t₂ ^ 2 * B.vec t₃) else 0) * (∏ i ∈ S, b i) :=
            fun _ => Finset.sum_comm
          simp_rw [h1]
          exact Finset.sum_comm
        simp_rw [hswap1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        dsimp [rawCoeff]
        simp only [Finset.sum_mul]
        exact Finset.sum_comm
      rw [hgroup]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      rcases zmod2_eq_zero_or_one (rawCoeff S) with h | h <;> simp [h]
  obtain ⟨ℱ, hdeg, hpt⟩ := hf_deg3
  have hprod_eq : thetaMap B (qU1Seventh s) = multiCZProd ℱ := by
    rw [htheta_diag]
    ext x y
    simp only [multiCZProd, multiCZFamilyProd, id_eq, Matrix.diagonal_apply, hpt]
  have huniq := unique_multiCZ_decomposition f
  have hC_ge1 : 1 ≤ (ℱ.filter fun S => S.card = 3).card := by
    by_contra hlt
    have h0 : (ℱ.filter fun S => S.card = 3).card = 0 := by omega
    have hle2 : ∀ S ∈ ℱ, S.card ≤ 2 := by
      intro S hS
      have h3 := (hdeg S hS).2
      have hne3 : S.card ≠ 3 := by
        intro hc
        have hmem : S ∈ ℱ.filter fun T => T.card = 3 := Finset.mem_filter.mpr ⟨hS, hc⟩
        exact absurd (Finset.card_pos.mpr ⟨S, hmem⟩) (by omega)
      omega
    have hcl : IsQubitClifford (multiCZProd ℱ) :=
      multiCZFamilyProd_clifford ℱ id hle2
    rw [← hprod_eq] at hcl
    exact (theta_u1Seventh_exact_third_level hs B).2 hcl
  have hC_le : (ℱ.filter fun S => S.card = 3).card ≤ s.choose 3 := by
    have hsub : (ℱ.filter fun S => S.card = 3) ⊆ Finset.powersetCard 3 (Finset.univ : Finset (Fin s)) := by
      intro S hS
      simp only [Finset.mem_filter] at hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.2⟩
    calc (ℱ.filter fun S => S.card = 3).card
        ≤ (Finset.powersetCard 3 (Finset.univ : Finset (Fin s))).card := Finset.card_le_card hsub
      _ = (Finset.univ : Finset (Fin s)).card.choose 3 := Finset.card_powersetCard 3 _
      _ = s.choose 3 := by simp
  refine ⟨ℱ, ⟨hprod_eq, hdeg, hC_ge1, hC_le⟩, ?_⟩
  rintro ℱ' ⟨hprod', _, _, _⟩
  rw [htheta_diag] at hprod_eq hprod'
  exact (huniq.unique hprod' hprod_eq)

/-- At `s = 10`, `1 ≤ C ≤ 120` (Section 4.4, p. 35). -/
theorem ccz_count_le_120 (B : SelfDualBasis 10) :
    ∃! ℱ : Finset (Finset (Fin 10)),
      thetaMap B (qU1Seventh 10) = multiCZProd ℱ ∧
      (∀ S ∈ ℱ, 1 ≤ S.card ∧ S.card ≤ 3) ∧
      1 ≤ (ℱ.filter fun S => S.card = 3).card ∧
      (ℱ.filter fun S => S.card = 3).card ≤ 120 := by
  have h := theta_u1Seventh_ccz_decomposition (s := 10) (by norm_num) B
  simpa [show (10 : ℕ).choose 3 = 120 by decide] using h

/-! ## Section 4.2: Twirling of `|CCZ⟩` (Eqs. (176)–(178), (185)–(187)) -/

/-- The 3-qubit `CCZ` gate `multiCZ {0, 1, 2}`. -/
def cczGate : Matrix (QubitBits 3) (QubitBits 3) ℂ :=
  multiCZ (Finset.univ : Finset (Fin 3))

/-- The normalized 3-qubit `|+⟩^{⊗3}` state `2^{-3/2} ∑_x |x⟩`. -/
noncomputable def plus3State : QubitBits 3 → ℂ :=
  fun _ => (1 / (Real.sqrt 8 : ℂ))

/-- The normalized magic state `|CCZ⟩ = CCZ |+⟩^{⊗3}` (Eq. (176)). -/
noncomputable def cczState : QubitBits 3 → ℂ :=
  cczGate *ᵥ plus3State

/-- The `|CCZ⟩` stabilizer basis `|M_b^{(3)}⟩ = Z^b |CCZ⟩` (`b ∈ 𝔽₂^3`, Eq. (186)). -/
noncomputable def cczBasisState (b : QubitBits 3) : QubitBits 3 → ℂ :=
  qbZ b *ᵥ cczState

/-- The 8 stabilizers `S^{(d)} = CCZ · X^d · CCZ` of `|CCZ⟩` (Eq. (178)). -/
def cczStabilizer (d : QubitBits 3) : Matrix (QubitBits 3) (QubitBits 3) ℂ :=
  cczGate * qbX d * cczGate

/-- The `|CCZ⟩` twirling CPTP channel `ρ ↦ (1/8) ∑_{d ∈ 𝔽₂^3} S^{(d)} ρ S^{(d)}` (Eq. (177)). -/
noncomputable def cczTwirl (ρ : Matrix (QubitBits 3) (QubitBits 3) ℂ) :
    Matrix (QubitBits 3) (QubitBits 3) ℂ :=
  (1 / 8 : ℂ) • ∑ d : QubitBits 3, cczStabilizer d * ρ * cczStabilizer d

/-- **Section 4.2 Twirling Theorem (arXiv:2408.07764v2, pp. 29–32, Eqs. (177)–(178), (185)–(187))**:
1. Every `S^{(d)}` is Hermitian, unitary, and a **3-qubit Clifford** gate.
2. `{|M_b^{(3)}⟩}` is an orthonormal basis of `ℂ^8` and `S^{(d)} |M_b^{(3)}⟩ = (-1)^{b·d} |M_b^{(3)}⟩`.
3. Twirling dephases ANY 3-qubit matrix `ρ` into the exact diagonal mixture
   `∑_{b ∈ 𝔽₂^3} ⟨M_b^{(3)}| ρ |M_b^{(3)}⟩ · |M_b^{(3)}⟩⟨M_b^{(3)}|`.
4. For any unit-trace `ρ`, the total nontrivial `Z`-error weight equals `1 - ⟨CCZ| ρ |CCZ⟩`. -/
theorem ccz_twirling_complete :
    (∀ d : QubitBits 3, IsQubitClifford (cczStabilizer d) ∧ (cczStabilizer d)ᴴ = cczStabilizer d) ∧
    (∀ b c : QubitBits 3, ∑ x : QubitBits 3, star (cczBasisState b x) * cczBasisState c x =
      if b = c then 1 else 0) ∧
    (∀ d b : QubitBits 3,
      cczStabilizer d *ᵥ cczBasisState b = qPhaseGen (∑ i : Fin 3, b i * d i) • cczBasisState b) ∧
    (∀ ρ : Matrix (QubitBits 3) (QubitBits 3) ℂ,
      cczTwirl ρ = ∑ b : QubitBits 3,
        (∑ x, ∑ y, star (cczBasisState b x) * ρ x y * cczBasisState b y) •
          Matrix.of (fun x y => cczBasisState b x * star (cczBasisState b y))) ∧
    (∀ ρ : Matrix (QubitBits 3) (QubitBits 3) ℂ, Matrix.trace ρ = 1 →
      (∑ b ∈ Finset.univ.erase (0 : QubitBits 3),
        (∑ x, ∑ y, star (cczBasisState b x) * ρ x y * cczBasisState b y)) =
        1 - (∑ x, ∑ y, star (cczState x) * ρ x y * cczState y)) := by
  have hsqrt8 : (Real.sqrt 8 : ℂ) * (Real.sqrt 8 : ℂ) = 8 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hconj_s8 : star (1 / (Real.sqrt 8 : ℂ)) = 1 / (Real.sqrt 8 : ℂ) := by
    simp [Complex.conj_ofReal]
  have hccz_entry : ∀ x : QubitBits 3,
      cczState x = qPhaseGen (∏ i : Fin 3, x i) * (1 / (Real.sqrt 8 : ℂ)) := fun x => by
    simp [cczState, cczGate, multiCZ, plus3State, Matrix.mulVec_diagonal]
  have hbasis_entry : ∀ b x : QubitBits 3,
      cczBasisState b x = qPhaseGen (∑ i : Fin 3, b i * x i) *
        qPhaseGen (∏ i : Fin 3, x i) * (1 / (Real.sqrt 8 : ℂ)) := fun b x => by
    simp [cczBasisState, qbZ, Matrix.mulVec_diagonal, hccz_entry, mul_assoc]
  have hortho : ∀ b c : QubitBits 3,
      ∑ x : QubitBits 3, star (cczBasisState b x) * cczBasisState c x =
        if b = c then 1 else 0 := by
    intro b c
    have hterm : ∀ x : QubitBits 3,
        star (cczBasisState b x) * cczBasisState c x =
          (1 / 8 : ℂ) * qPhaseGen (∑ i : Fin 3, (b i + c i) * x i) := by
      intro x
      rw [hbasis_entry, hbasis_entry]
      simp only [star_mul, qPhaseGen_conj, hconj_s8]
      have hsq : (1 / (Real.sqrt 8 : ℂ)) * (1 / (Real.sqrt 8 : ℂ)) = 1 / 8 := by
        rw [one_div_mul_one_div, hsqrt8]
      have hsum : (∑ i : Fin 3, (b i + c i) * x i) =
          (∑ i : Fin 3, b i * x i) + ∑ i : Fin 3, c i * x i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, qPhaseGen_add]
      calc (1 / (Real.sqrt 8 : ℂ)) * (qPhaseGen (∏ i : Fin 3, x i) * qPhaseGen (∑ i : Fin 3, b i * x i)) *
            (qPhaseGen (∑ i : Fin 3, c i * x i) * qPhaseGen (∏ i : Fin 3, x i) * (1 / (Real.sqrt 8 : ℂ)))
          = ((1 / (Real.sqrt 8 : ℂ)) * (1 / (Real.sqrt 8 : ℂ))) *
              (qPhaseGen (∏ i : Fin 3, x i) * qPhaseGen (∏ i : Fin 3, x i)) *
              (qPhaseGen (∑ i : Fin 3, b i * x i) * qPhaseGen (∑ i : Fin 3, c i * x i)) := by ring
        _ = (1 / 8 : ℂ) * (qPhaseGen (∑ i : Fin 3, b i * x i) * qPhaseGen (∑ i : Fin 3, c i * x i)) := by
            rw [hsq, qPhaseGen_mul_self, mul_one]
    rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.mul_sum]
    by_cases hbc : b = c
    · subst hbc
      simp only [↓reduceIte]
      have hz : ∀ x : QubitBits 3, ∑ i : Fin 3, (b i + b i) * x i = 0 := fun x =>
        Finset.sum_eq_zero fun i _ => by
          have h2 : (2 : ZMod 2) = 0 := by decide
          have : b i + b i = 0 := by linear_combination h2 * b i
          rw [this, zero_mul]
      simp [hz, qPhaseGen_zero]
    · simp only [hbc, ↓reduceIte]
      -- Find a coordinate `i₀` where `b i₀ + c i₀ = 1`; flip `x i₀` to cancel the sum!
      have hex : ∃ i₀ : Fin 3, b i₀ + c i₀ = 1 := by
        by_contra hall
        push Not at hall
        apply hbc
        ext i
        have h0 : b i + c i = 0 := (zmod2_eq_zero_or_one _).resolve_right (hall i)
        have h2 : (2 : ZMod 2) = 0 := by decide
        linear_combination h0 - h2 * c i
      obtain ⟨i₀, hi₀⟩ := hex
      let e : QubitBits 3 ≃ QubitBits 3 :=
        { toFun := fun x => Function.update x i₀ (x i₀ + 1)
          invFun := fun x => Function.update x i₀ (x i₀ + 1)
          left_inv := fun x => by
            ext j; by_cases hj : j = i₀
            · subst hj; simp [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]
            · simp [hj]
          right_inv := fun x => by
            ext j; by_cases hj : j = i₀
            · subst hj; simp [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]
            · simp [hj] }
      have hneg : ∑ x : QubitBits 3, qPhaseGen (∑ i : Fin 3, (b i + c i) * x i) =
          -(∑ x : QubitBits 3, qPhaseGen (∑ i : Fin 3, (b i + c i) * x i)) := by
        conv_lhs => rw [← Equiv.sum_comp e]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hshift : (∑ i : Fin 3, (b i + c i) * e x i) =
            (∑ i : Fin 3, (b i + c i) * x i) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ (fun i => (b i + c i) * x i) (Finset.mem_univ i₀)]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, (b i + c i) * e x i =
              ∑ i ∈ Finset.univ.erase i₀, (b i + c i) * x i :=
            Finset.sum_congr rfl fun i hi => by
              simp [e, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hrest]
          dsimp [e]
          simp only [Function.update_self, hi₀, one_mul]
          abel
        rw [hshift, qPhaseGen_add, qPhaseGen_one, mul_neg_one]
      have hsum0 : ∑ x : QubitBits 3, qPhaseGen (∑ i : Fin 3, (b i + c i) * x i) = 0 := by
        have h2 : (2 : ℂ) * ∑ x : QubitBits 3, qPhaseGen (∑ i : Fin 3, (b i + c i) * x i) = 0 := by
          linear_combination hneg
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hsum0, mul_zero]
  have hstab_herm : ∀ d : QubitBits 3, (cczStabilizer d)ᴴ = cczStabilizer d := fun d => by
    have hcczH : cczGateᴴ = cczGate := by
      ext x y; simp only [cczGate, multiCZ, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : x = y
      · subst h; simp [qPhaseGen_conj]
      · simp [h, Ne.symm h]
    have hXH : (qbX d)ᴴ = qbX d := by
      ext x y; simp only [qbX, Matrix.conjTranspose_apply, Matrix.of_apply]
      have hdd : ∀ u : QubitBits 3, u + d + d = u := fun u => by
        ext i; simp only [Pi.add_apply]
        have h2 : (2 : ZMod 2) = 0 := by decide
        linear_combination h2 * d i
      have hiff : y = x + d ↔ x = y + d :=
        ⟨fun h => by rw [h, hdd], fun h => by rw [h, hdd]⟩
      simp only [hiff]
      split_ifs <;> simp
    simp [cczStabilizer, Matrix.conjTranspose_mul, hcczH, hXH, Matrix.mul_assoc]
  have hstab_cl : ∀ d : QubitBits 3, IsQubitClifford (cczStabilizer d) := by
    intro d
    -- Explicit Clifford formula: `CCZ X^d CCZ = X^d * diag((-1)^{q_d(x)})` where `q_d` has degree ≤ 2!
    have hccz_eq : cczStabilizer d = qbX d * Matrix.diagonal (fun x : QubitBits 3 =>
        qPhaseGen ((∏ i : Fin 3, (x i + d i)) + (∏ i : Fin 3, x i))) := by
      ext x y
      simp only [cczStabilizer, cczGate, multiCZ, qbX, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.of_apply]
      by_cases h : x = y + d
      · subst h
        simp only [↓reduceIte, one_mul, mul_one, qPhaseGen_add]
        rfl
      · simp [h]
    rw [hccz_eq]
    have hX_cl : IsQubitClifford (qbX d) := by
      have hdd : ∀ u : QubitBits 3, u + d + d = u := fun u => by
        ext i; simp only [Pi.add_apply]
        have h2 : (2 : ZMod 2) = 0 := by decide
        linear_combination h2 * d i
      have hXH : (qbX d)ᴴ = qbX d := by
        ext u v; simp only [qbX, Matrix.conjTranspose_apply, Matrix.of_apply]
        have hiff : v = u + d ↔ u = v + d :=
          ⟨fun h => by rw [h, hdd], fun h => by rw [h, hdd]⟩
        simp only [hiff]
        split_ifs <;> simp
      have hXu : IsUnitaryMat (qbX d) := by
        have hXsq : qbX d * qbX d = 1 := by
          ext x y
          simp only [Matrix.mul_apply, qbX, Matrix.of_apply, Matrix.one_apply]
          rw [Finset.sum_eq_single (y + d)]
          · rw [hdd]; by_cases h : x = y <;> simp [h]
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact ⟨by rw [hXH]; exact hXsq, by rw [hXH]; exact hXsq⟩
      refine ⟨hXu, ?_⟩
      rintro P ⟨a, b, c, rfl⟩
      refine ⟨a + 2 * (∑ i : Fin 3, c i * d i).val, b, c, ?_⟩
      rw [hXH]
      ext x y
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        pow_add]
      have hXZ_ent : ∀ u v : QubitBits 3, (qbX b * qbZ c) u v =
          if u = v + b then qPhaseGen (∑ i : Fin 3, c i * v i) else 0 := fun u v => by
        simp [qbX, qbZ, Matrix.mul_diagonal]
      have hLHS : (qbX d * (qbX b * qbZ c) * qbX d) x y =
          (qbX b * qbZ c) (x + d) (y + d) := by
        simp only [Matrix.mul_apply, qbX, Matrix.of_apply]
        rw [Finset.sum_eq_single (y + d)]
        · rw [Finset.sum_eq_single (x + d)]
          · simp [hdd]
          · intro k _ hk
            have hne : x ≠ k + d := fun hc => hk (by rw [hc, hdd])
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLHS, hXZ_ent, hXZ_ent]
      have h3 : (x + d = (y + d) + b) ↔ x = y + b := by
        constructor
        · intro h; have := congrArg (· + d) h
          have h1 : (y + d) + b + d = y + b := by
            calc (y + d) + b + d = (y + d + d) + b := by abel
              _ = y + b := by rw [hdd]
          rwa [hdd, h1] at this
        · intro h; rw [h]; abel
      simp only [h3]
      by_cases hxy : x = y + b
      · simp only [hxy, ↓reduceIte]
        have hdot : ∑ i : Fin 3, c i * (y + d) i =
            (∑ i : Fin 3, c i * y i) + ∑ i : Fin 3, c i * d i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp [mul_add]
        rw [hdot, qPhaseGen_add, ← qPhaseGen_eq_I_pow]
        ring
      · simp [hxy]
    -- The diagonal factor has degree ≤ 2 in `x`, hence is a product of `multiCZ` with `|S| ≤ 2`, hence Clifford!
    have hdiag_cl : IsQubitClifford (Matrix.diagonal (fun x : QubitBits 3 =>
        qPhaseGen ((∏ i : Fin 3, (x i + d i)) + (∏ i : Fin 3, x i)))) := by
      obtain ⟨ℱ, hℱ, _⟩ := unique_multiCZ_decomposition
        (fun x : QubitBits 3 => (∏ i : Fin 3, (x i + d i)) + (∏ i : Fin 3, x i))
      rw [hℱ]
      have hnot3 : ∀ S ∈ ℱ, S.card ≤ 2 := by
        intro S hS
        by_contra hgt
        have hcard3 : S.card = 3 := by
          have hle : S.card ≤ 3 := by simpa using Finset.card_le_univ S
          omega
        have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard3)
        subst hSuniv
        have hsum_all : ∑ x : QubitBits 3,
            ((∏ i : Fin 3, (x i + d i)) + (∏ i : Fin 3, x i)) = 0 := by
          rw [Finset.sum_add_distrib]
          have hshift : (∑ x : QubitBits 3, ∏ i : Fin 3, (x i + d i)) =
              ∑ x : QubitBits 3, ∏ i : Fin 3, x i := by
            let e : QubitBits 3 ≃ QubitBits 3 :=
              { toFun := fun x => x + d, invFun := fun x => x + d
                left_inv := fun x => by
                  ext i; simp only [Pi.add_apply]
                  have h2 : (2 : ZMod 2) = 0 := by decide
                  linear_combination h2 * d i
                right_inv := fun x => by
                  ext i; simp only [Pi.add_apply]
                  have h2 : (2 : ZMod 2) = 0 := by decide
                  linear_combination h2 * d i }
            exact Equiv.sum_comp e (fun x => ∏ i : Fin 3, x i)
          rw [hshift]
          have h2 : (2 : ZMod 2) = 0 := by decide
          linear_combination h2 * (∑ x : QubitBits 3, ∏ i : Fin 3, x i)
        have hpt : ∀ x : QubitBits 3,
            ((∏ i : Fin 3, (x i + d i)) + (∏ i : Fin 3, x i)) = ∑ R ∈ ℱ, ∏ i ∈ R, x i := by
          intro x
          have hh := congrArg (fun M : Matrix (QubitBits 3) (QubitBits 3) ℂ => M x x) hℱ
          simp only [multiCZProd, multiCZFamilyProd, id_eq, Matrix.diagonal_apply, ↓reduceIte] at hh
          exact qPhaseGen_inj hh
        simp_rw [hpt] at hsum_all
        rw [Finset.sum_comm] at hsum_all
        have hR : ∀ R ∈ ℱ, (∑ x : QubitBits 3, ∏ i ∈ R, x i) = if R = Finset.univ then 1 else 0 := by
          intro R _
          by_cases hRu : R = Finset.univ
          · subst hRu
            simp only [↓reduceIte]
            rw [Finset.sum_eq_single (fun _ => (1 : ZMod 2))]
            · simp
            · intro x _ hx
              have hex : ∃ i, x i = 0 := by
                by_contra hall; push Not at hall; apply hx; ext i
                exact (zmod2_eq_zero_or_one (x i)).resolve_left (hall i)
              obtain ⟨i, hi⟩ := hex
              exact Finset.prod_eq_zero (Finset.mem_univ i) hi
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hRu, ↓reduceIte]
            have hex : ∃ i₀ : Fin 3, i₀ ∉ R := by
              by_contra hall; push Not at hall
              exact hRu (Finset.eq_univ_iff_forall.mpr hall)
            obtain ⟨i₀, hi₀⟩ := hex
            have hsplit : (∑ x : QubitBits 3, ∏ i ∈ R, x i) =
                (∑ x ∈ Finset.univ.filter (fun x : QubitBits 3 => x i₀ = 0), ∏ i ∈ R, x i) +
                (∑ x ∈ Finset.univ.filter (fun x : QubitBits 3 => x i₀ = 1), ∏ i ∈ R, x i) := by
              rw [← Finset.sum_union]
              · congr 1; ext x
                simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
                exact zmod2_eq_zero_or_one (x i₀)
              · rw [Finset.disjoint_filter]; intro x _ h0 h1; rw [h0] at h1; exact zero_ne_one h1
            have heq_halves :
                (∑ x ∈ Finset.univ.filter (fun x : QubitBits 3 => x i₀ = 0), ∏ i ∈ R, x i) =
                (∑ x ∈ Finset.univ.filter (fun x : QubitBits 3 => x i₀ = 1), ∏ i ∈ R, x i) := by
              refine Finset.sum_bij (fun x _ => Function.update x i₀ 1) ?_ ?_ ?_ ?_
              · intro x _; simp
              · intro x₁ hx₁ x₂ hx₂ heq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
                ext j
                by_cases hj : j = i₀
                · subst hj; rw [hx₁, hx₂]
                · have h := congrFun heq j; simpa [Function.update_of_ne hj] using h
              · intro y hy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                refine ⟨Function.update y i₀ 0, by simp, ?_⟩
                ext j
                by_cases hj : j = i₀
                · subst hj; simp [hy]
                · simp [Function.update_of_ne hj]
              · intro x _
                refine Finset.prod_congr rfl fun i hi => ?_
                have hne : i ≠ i₀ := fun hc => hi₀ (hc ▸ hi)
                simp [Function.update_of_ne hne]
            rw [hsplit, heq_halves]
            have h2 : (2 : ZMod 2) = 0 := by decide
            linear_combination h2 * (∑ x ∈ Finset.univ.filter (fun x : QubitBits 3 => x i₀ = 1), ∏ i ∈ R, x i)
        rw [Finset.sum_congr rfl hR] at hsum_all
        simp [hS] at hsum_all
      exact multiCZFamilyProd_clifford ℱ id hnot3
    exact qubitClifford_mul hX_cl hdiag_cl
  have heig : ∀ d b : QubitBits 3,
      cczStabilizer d *ᵥ cczBasisState b = qPhaseGen (∑ i : Fin 3, b i * d i) • cczBasisState b := by
    intro d b
    have hX_plus : qbX d *ᵥ plus3State = plus3State := by
      ext x
      simp only [Matrix.mulVec, dotProduct, qbX, plus3State, Matrix.of_apply]
      rw [Finset.sum_eq_single (x + d)]
      · have hx : (x + d) + d = x := by
          ext i; simp only [Pi.add_apply]
          have h2 : (2 : ZMod 2) = 0 := by decide
          linear_combination h2 * d i
        simp only [hx, ↓reduceIte, one_mul]
      · intro k _ hk
        have hne : x ≠ k + d := fun hc => hk (by
          ext i; have hi := congrFun hc i; simp only [Pi.add_apply] at hi ⊢
          have h2 : (2 : ZMod 2) = 0 := by decide
          linear_combination -hi - h2 * d i)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hXZ_comm : qbX d * qbZ b = qPhaseGen (∑ i : Fin 3, b i * d i) • (qbZ b * qbX d) := by
      ext x y
      simp only [qbX, qbZ, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul]
      by_cases h : x = y + d
      · subst h
        simp only [↓reduceIte, one_mul, mul_one]
        have hsum : ∑ i : Fin 3, b i * (y + d) i =
            (∑ i : Fin 3, b i * y i) + ∑ i : Fin 3, b i * d i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp [mul_add]
        rw [hsum, qPhaseGen_add]
        calc qPhaseGen (∑ i : Fin 3, b i * y i)
            = (qPhaseGen (∑ i : Fin 3, b i * d i) * qPhaseGen (∑ i : Fin 3, b i * d i)) *
                qPhaseGen (∑ i : Fin 3, b i * y i) := by rw [qPhaseGen_mul_self, one_mul]
          _ = qPhaseGen (∑ i : Fin 3, b i * d i) *
                (qPhaseGen (∑ i : Fin 3, b i * y i) * qPhaseGen (∑ i : Fin 3, b i * d i)) := by ring
      · simp [h]
    have hccz_Z : cczGate * qbZ b = qbZ b * cczGate := by
      ext x y
      simp only [cczGate, multiCZ, qbZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases h : x = y <;> simp [h, mul_comm]
    have hccz_sq : cczGate * cczGate = 1 := (multiCZ_basic Finset.univ Finset.univ).2.1
    calc cczStabilizer d *ᵥ cczBasisState b
        = (cczGate * qbX d * cczGate * qbZ b * cczGate) *ᵥ plus3State := by
          simp [cczStabilizer, cczBasisState, cczState, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (cczGate * (qbX d * qbZ b) * (cczGate * cczGate)) *ᵥ plus3State := by
          congr 1
          calc cczGate * qbX d * cczGate * qbZ b * cczGate
              = cczGate * qbX d * (cczGate * qbZ b) * cczGate := by simp [Matrix.mul_assoc]
            _ = cczGate * qbX d * (qbZ b * cczGate) * cczGate := by rw [hccz_Z]
            _ = cczGate * (qbX d * qbZ b) * (cczGate * cczGate) := by simp [Matrix.mul_assoc]
      _ = qPhaseGen (∑ i : Fin 3, b i * d i) • ((qbZ b * cczGate) *ᵥ (qbX d *ᵥ plus3State)) := by
          rw [hccz_sq, Matrix.mul_one, hXZ_comm, Matrix.mul_smul, Matrix.smul_mulVec,
            ← Matrix.mul_assoc, hccz_Z, ← Matrix.mulVec_mulVec]
      _ = qPhaseGen (∑ i : Fin 3, b i * d i) • cczBasisState b := by
          rw [hX_plus, ← Matrix.mulVec_mulVec]; rfl
  -- Expand `ρ` in the orthonormal basis `{|M_b^{(3)}⟩}`:
  have hcomplete : ∑ b : QubitBits 3,
      Matrix.of (fun x y => cczBasisState b x * star (cczBasisState b y)) = 1 := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply, hbasis_entry]
    have hterm : ∀ b : QubitBits 3,
        (qPhaseGen (∑ i : Fin 3, b i * x i) * qPhaseGen (∏ i : Fin 3, x i) * (1 / (Real.sqrt 8 : ℂ))) *
        star (qPhaseGen (∑ i : Fin 3, b i * y i) * qPhaseGen (∏ i : Fin 3, y i) * (1 / (Real.sqrt 8 : ℂ))) =
        (1 / 8 : ℂ) * qPhaseGen (∏ i : Fin 3, x i) * qPhaseGen (∏ i : Fin 3, y i) *
          qPhaseGen (∑ i : Fin 3, b i * (x i + y i)) := by
      intro b
      simp only [star_mul, qPhaseGen_conj, hconj_s8]
      have hsq : (1 / (Real.sqrt 8 : ℂ)) * (1 / (Real.sqrt 8 : ℂ)) = 1 / 8 := by
        rw [one_div_mul_one_div, hsqrt8]
      have hsum : ∑ i : Fin 3, b i * (x i + y i) =
          (∑ i : Fin 3, b i * x i) + ∑ i : Fin 3, b i * y i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, qPhaseGen_add]
      calc (qPhaseGen (∑ i : Fin 3, b i * x i) * qPhaseGen (∏ i : Fin 3, x i) * (1 / (Real.sqrt 8 : ℂ))) *
            ((1 / (Real.sqrt 8 : ℂ)) * (qPhaseGen (∏ i : Fin 3, y i) * qPhaseGen (∑ i : Fin 3, b i * y i)))
          = ((1 / (Real.sqrt 8 : ℂ)) * (1 / (Real.sqrt 8 : ℂ))) *
              qPhaseGen (∏ i : Fin 3, x i) * qPhaseGen (∏ i : Fin 3, y i) *
              (qPhaseGen (∑ i : Fin 3, b i * x i) * qPhaseGen (∑ i : Fin 3, b i * y i)) := by ring
        _ = _ := by rw [hsq]
    rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.mul_sum]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have hz : ∀ b : QubitBits 3, ∑ i : Fin 3, b i * (x i + x i) = 0 := fun b =>
        Finset.sum_eq_zero fun i _ => by
          have h2 : (2 : ZMod 2) = 0 := by decide
          have : x i + x i = 0 := by linear_combination h2 * x i
          rw [this, mul_zero]
      simp only [hz, qPhaseGen_zero, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, ZMod.card, Fintype.card_fin]
      calc (1 / 8 : ℂ) * qPhaseGen (∏ i : Fin 3, x i) * qPhaseGen (∏ i : Fin 3, x i) * ((2 ^ 3 : ℕ) • (1 : ℂ))
          = (1 / 8 : ℂ) * (qPhaseGen (∏ i : Fin 3, x i) * qPhaseGen (∏ i : Fin 3, x i)) * 8 := by norm_num; ring
        _ = 1 := by rw [qPhaseGen_mul_self]; norm_num
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ i₀ : Fin 3, x i₀ + y i₀ = 1 := by
        by_contra hall; push Not at hall; apply hxy; ext i
        have h0 : x i + y i = 0 := (zmod2_eq_zero_or_one _).resolve_right (hall i)
        have h2 : (2 : ZMod 2) = 0 := by decide
        linear_combination h0 - h2 * y i
      obtain ⟨i₀, hi₀⟩ := hex
      let e : QubitBits 3 ≃ QubitBits 3 :=
        { toFun := fun b => Function.update b i₀ (b i₀ + 1)
          invFun := fun b => Function.update b i₀ (b i₀ + 1)
          left_inv := fun b => by
            ext j; by_cases hj : j = i₀
            · subst hj; simp [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]
            · simp [hj]
          right_inv := fun b => by
            ext j; by_cases hj : j = i₀
            · subst hj; simp [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]
            · simp [hj] }
      have hneg : ∑ b : QubitBits 3, qPhaseGen (∑ i : Fin 3, b i * (x i + y i)) =
          -(∑ b : QubitBits 3, qPhaseGen (∑ i : Fin 3, b i * (x i + y i))) := by
        conv_lhs => rw [← Equiv.sum_comp e]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hshift : (∑ i : Fin 3, e b i * (x i + y i)) =
            (∑ i : Fin 3, b i * (x i + y i)) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ (fun i => b i * (x i + y i)) (Finset.mem_univ i₀)]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, e b i * (x i + y i) =
              ∑ i ∈ Finset.univ.erase i₀, b i * (x i + y i) :=
            Finset.sum_congr rfl fun i hi => by
              simp [e, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hrest]; dsimp [e]; simp only [Function.update_self, hi₀, mul_one]; abel
        rw [hshift, qPhaseGen_add, qPhaseGen_one, mul_neg_one]
      have hsum0 : ∑ b : QubitBits 3, qPhaseGen (∑ i : Fin 3, b i * (x i + y i)) = 0 := by
        have h2 : (2 : ℂ) * ∑ b : QubitBits 3, qPhaseGen (∑ i : Fin 3, b i * (x i + y i)) = 0 := by
          linear_combination hneg
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hsum0, mul_zero]
  have htwirl : ∀ ρ : Matrix (QubitBits 3) (QubitBits 3) ℂ,
      cczTwirl ρ = ∑ b : QubitBits 3,
        (∑ x, ∑ y, star (cczBasisState b x) * ρ x y * cczBasisState b y) •
          Matrix.of (fun x y => cczBasisState b x * star (cczBasisState b y)) := by
    intro ρ
    -- Write `ρ = 1 * ρ * 1 = ∑_b ∑_c ⟨M_b|ρ|M_c⟩ |M_b⟩⟨M_c|`, apply `S^{(d)}`, average over `d`.
    let P : QubitBits 3 → Matrix (QubitBits 3) (QubitBits 3) ℂ :=
      fun b => Matrix.of (fun x y => cczBasisState b x * star (cczBasisState b y))
    have hconj_bc : ∀ (d b c : QubitBits 3),
        cczStabilizer d * (P b * ρ * P c) * cczStabilizer d =
          (qPhaseGen (∑ i : Fin 3, (b i + c i) * d i)) • (P b * ρ * P c) := by
      intro d b c
      have hleft : cczStabilizer d * P b = qPhaseGen (∑ i : Fin 3, b i * d i) • P b := by
        ext x y
        simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        have h1 : ∑ z, cczStabilizer d x z * (cczBasisState b z * star (cczBasisState b y)) =
            (cczStabilizer d *ᵥ cczBasisState b) x * star (cczBasisState b y) := by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by ring
        rw [h1, heig d b, Pi.smul_apply, smul_eq_mul, mul_assoc]
      have hright : P c * cczStabilizer d = qPhaseGen (∑ i : Fin 3, c i * d i) • P c := by
        ext x y
        simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        have h1 : ∑ z, cczBasisState c x * star (cczBasisState c z) * cczStabilizer d z y =
            cczBasisState c x * star ((cczStabilizer d *ᵥ cczBasisState c) y) := by
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hh := congrArg (fun M : Matrix _ _ ℂ => M z y) (hstab_herm d)
          simp only [Matrix.conjTranspose_apply] at hh
          rw [← hh]
          ring
        rw [h1, heig d c, Pi.smul_apply, smul_eq_mul, star_mul, qPhaseGen_conj]
        ring
      have hsum : ∑ i : Fin 3, (b i + c i) * d i =
          (∑ i : Fin 3, b i * d i) + ∑ i : Fin 3, c i * d i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      calc cczStabilizer d * (P b * ρ * P c) * cczStabilizer d
          = (cczStabilizer d * P b) * ρ * (P c * cczStabilizer d) := by simp [Matrix.mul_assoc]
        _ = (qPhaseGen (∑ i : Fin 3, b i * d i) * qPhaseGen (∑ i : Fin 3, c i * d i)) •
              (P b * ρ * P c) := by
            rw [hleft, hright]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rw [mul_comm]
        _ = qPhaseGen (∑ i : Fin 3, (b i + c i) * d i) • (P b * ρ * P c) := by
            rw [hsum, qPhaseGen_add]
    have hdecomp : ρ = ∑ b : QubitBits 3, ∑ c : QubitBits 3, P b * ρ * P c := by
      calc ρ = 1 * ρ * 1 := by simp
        _ = (∑ b : QubitBits 3, P b) * ρ * (∑ c : QubitBits 3, P c) := by rw [hcomplete]
        _ = (∑ b : QubitBits 3, P b * ρ) * (∑ c : QubitBits 3, P c) := by rw [Finset.sum_mul]
        _ = ∑ b : QubitBits 3, ∑ c : QubitBits 3, P b * ρ * P c := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
    have hdiag_P : ∀ b : QubitBits 3,
        P b * ρ * P b = (∑ x, ∑ y, star (cczBasisState b x) * ρ x y * cczBasisState b y) • P b := by
      intro b
      ext u v
      simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : (∑ x, ∑ y, star (cczBasisState b x) * ρ x y * cczBasisState b y) *
            (cczBasisState b u * star (cczBasisState b v)) =
          ∑ x, ∑ y, (cczBasisState b u * star (cczBasisState b x) * ρ x y) *
            (cczBasisState b y * star (cczBasisState b v)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
    unfold cczTwirl
    conv_lhs => rw [hdecomp]
    simp_rw [Finset.mul_sum, Finset.sum_mul, hconj_bc]
    rw [Finset.sum_comm]
    have hinner : ∀ b : QubitBits 3,
        (∑ d : QubitBits 3, ∑ c : QubitBits 3,
          qPhaseGen (∑ i : Fin 3, (b i + c i) * d i) • (P b * ρ * P c)) =
        (8 : ℂ) • (P b * ρ * P b) := by
      intro b
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single b]
      · have hz : ∀ d : QubitBits 3, ∑ i : Fin 3, (b i + b i) * d i = 0 := fun d =>
          Finset.sum_eq_zero fun i _ => by
            have h2 : (2 : ZMod 2) = 0 := by decide
            have : b i + b i = 0 := by linear_combination h2 * b i
            rw [this, zero_mul]
        simp only [hz, qPhaseGen_zero, one_smul, Finset.sum_const, Finset.card_univ,
          Fintype.card_pi, Finset.prod_const, ZMod.card, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℂ]; norm_num
      · intro c _ hcb
        rw [← Finset.sum_smul]
        have h0 : ∑ d : QubitBits 3, qPhaseGen (∑ i : Fin 3, (b i + c i) * d i) = 0 := by
          have ho := hortho b c
          simp only [hcb.symm, ↓reduceIte] at ho
          have hterm : ∀ d : QubitBits 3,
              star (cczBasisState b d) * cczBasisState c d =
                (1 / 8 : ℂ) * qPhaseGen (∑ i : Fin 3, (b i + c i) * d i) := by
            intro d
            rw [hbasis_entry, hbasis_entry]
            simp only [star_mul, qPhaseGen_conj, hconj_s8]
            have hsq : (1 / (Real.sqrt 8 : ℂ)) * (1 / (Real.sqrt 8 : ℂ)) = 1 / 8 := by
              rw [one_div_mul_one_div, hsqrt8]
            have hsum : (∑ i : Fin 3, (b i + c i) * d i) =
                (∑ i : Fin 3, b i * d i) + ∑ i : Fin 3, c i * d i := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [hsum, qPhaseGen_add]
            calc (1 / (Real.sqrt 8 : ℂ)) * (qPhaseGen (∏ i : Fin 3, d i) * qPhaseGen (∑ i : Fin 3, b i * d i)) *
                  (qPhaseGen (∑ i : Fin 3, c i * d i) * qPhaseGen (∏ i : Fin 3, d i) * (1 / (Real.sqrt 8 : ℂ)))
                = ((1 / (Real.sqrt 8 : ℂ)) * (1 / (Real.sqrt 8 : ℂ))) *
                    (qPhaseGen (∏ i : Fin 3, d i) * qPhaseGen (∏ i : Fin 3, d i)) *
                    (qPhaseGen (∑ i : Fin 3, b i * d i) * qPhaseGen (∑ i : Fin 3, c i * d i)) := by ring
              _ = _ := by rw [hsq, qPhaseGen_mul_self, mul_one]
          rw [Finset.sum_congr rfl fun d _ => hterm d, ← Finset.mul_sum] at ho
          exact (mul_eq_zero.mp ho).resolve_left (by norm_num)
        rw [h0, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun b _ => hinner b, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul, show (1 / 8 : ℂ) * 8 = 1 by norm_num, one_smul, hdiag_P]
  refine ⟨fun d => ⟨hstab_cl d, hstab_herm d⟩, hortho, heig, htwirl, ?_⟩
  intro ρ htr
  have hsum_all : (∑ b : QubitBits 3,
      ∑ x, ∑ y, star (cczBasisState b x) * ρ x y * cczBasisState b y) = Matrix.trace ρ := by
    have h1 : (∑ b : QubitBits 3,
        ∑ x, ∑ y, star (cczBasisState b x) * ρ x y * cczBasisState b y) =
        ∑ x, ∑ y, ρ x y * (∑ b : QubitBits 3, cczBasisState b y * star (cczBasisState b x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h1]
    have hcomp_xy : ∀ x y : QubitBits 3,
        (∑ b : QubitBits 3, cczBasisState b y * star (cczBasisState b x)) = if y = x then 1 else 0 := by
      intro x y
      have hc := congrArg (fun M : Matrix _ _ ℂ => M y x) hcomplete
      simpa [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply] using hc
    simp_rw [hcomp_xy]
    simp [Matrix.trace, Matrix.diag]
  have h0_eq : cczBasisState 0 = cczState := by
    ext x; simp [cczBasisState, qbZ, qPhaseGen_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : QubitBits 3)), h0_eq, htr] at hsum_all
  linear_combination hsum_all

/-! ## Section 4.3 & 4.4: Gate Teleportation & `|CCZ⟩ ↔ |U_s⟩` Conversion -/

/-- The 2-qudit `SUM = ∑_γ |γ⟩⟨γ| ⊗ X^γ` gate (Eq. (190)). -/
noncomputable def quditSUM (s : ℕ) :
    Matrix (GF2 s × GF2 s) (GF2 s × GF2 s) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0

/-- **Section 4.3 Qudit Gate Teleportation (Eq. (190), exact with global phase for arbitrary `Z^δ` error)**:
Starting from `(Z^δ |M⟩) ⊗ |ψ⟩`, applying `SUM`, measuring outcome `β`, and applying
the Clifford gate `U_1^{(7)} X^β U_1^{(7)}` outputs `(-1)^{tr(δβ)} · Z^δ U_1^{(7)} |ψ⟩`
(exactly `U_1^{(7)} |ψ⟩` when `δ = 0`, and purely a `Z^δ` error up to global sign
for any `Z^δ` error on `|M⟩`). -/
theorem qudit_gate_teleportation {s : ℕ} (hs : 2 ≤ s) (δ β : GF2 s) (ψ : GF2 s → ℂ) :
    let U := qU1Seventh s
    let Mnoisy : GF2 s → ℂ := fun γ => qPhaseGen (gf2Trace s (δ * γ)) * U γ γ
    let init : GF2 s × GF2 s → ℂ := fun p => Mnoisy p.1 * ψ p.2
    let afterSUM : GF2 s × GF2 s → ℂ := quditSUM s *ᵥ init
    let postMeas : GF2 s → ℂ := fun γ => afterSUM (γ, β)
    let corr := U * qX β * U
    IsQuditCliffordGen corr ∧
    corr *ᵥ postMeas = qPhaseGen (gf2Trace s (δ * β)) • (qZ δ *ᵥ (U *ᵥ ψ)) := by
  intro U Mnoisy init afterSUM postMeas corr
  have hU_herm : Uᴴ = U := (qDiagGate_hermitian_and_unitary (s := s) 1 7).1
  have hcorr_cl : IsQuditCliffordGen corr := by
    have h3 := (qU1Seventh_in_third_level hs).2 (qX β) ⟨0, β, 0, by
      ext i j
      simp only [pow_zero, one_smul, qZ, zero_mul, gf2Trace, map_zero, qPhaseGen_zero,
        Matrix.mul_diagonal, mul_one]⟩
    simpa [corr, U, hU_herm] using h3
  refine ⟨hcorr_cl, ?_⟩
  have hafter : ∀ γ : GF2 s, postMeas γ = Mnoisy γ * ψ (γ + β) := by
    intro γ
    simp only [postMeas, afterSUM, Matrix.mulVec, dotProduct, quditSUM, Matrix.of_apply, init]
    rw [Finset.sum_eq_single (γ, γ + β)]
    · have hadd : (γ + β) + γ = β := by
        calc (γ + β) + γ = β + (γ + γ) := by abel
          _ = β := by rw [gf2_add_self, add_zero]
      simp [hadd]
    · intro p _ hp
      by_cases h1 : γ = p.1
      · have h2 : β ≠ p.2 + p.1 := by
          intro h2; apply hp
          ext
          · exact h1.symm
          · calc p.2 = (p.2 + p.1) + p.1 := by rw [add_assoc, gf2_add_self, add_zero]
              _ = β + γ := by rw [← h2, ← h1]
              _ = γ + β := add_comm _ _
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext γ
  have hU_sq : ∀ x : GF2 s, U x x * U x x = 1 := fun x => by
    unfold U qU1Seventh qDiagGate
    simp only [Matrix.diagonal_apply, ↓reduceIte, expIpi_eq_qPhaseGen, qPhaseGen_mul_self]
  have h1 : ∀ v : GF2 s → ℂ, (U *ᵥ v) γ = U γ γ * v γ := fun v => by
    simp [U, qU1Seventh, qDiagGate, Matrix.mulVec_diagonal]
  have h2 : ∀ v : GF2 s → ℂ, (qX β *ᵥ v) γ = v (γ + β) := fun v => by
    simp only [Matrix.mulVec, dotProduct, qX, Matrix.of_apply]
    rw [Finset.sum_eq_single (γ + β)]
    · have hshift : (γ + β) + β = γ := by rw [add_assoc, gf2_add_self, add_zero]
      simp [hshift]
    · intro k _ hk
      have hne : γ ≠ k + β := fun hc => hk (by rw [hc, add_assoc, gf2_add_self, add_zero])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul : (corr *ᵥ postMeas) γ = U γ γ * (U (γ + β) (γ + β) * postMeas (γ + β)) := by
    simp only [corr, ← Matrix.mulVec_mulVec]
    rw [h1, h2]
    simp [U, qU1Seventh, qDiagGate, Matrix.mulVec_diagonal]
  have hshift : (γ + β) + β = γ := by rw [add_assoc, gf2_add_self, add_zero]
  rw [hmul, hafter (γ + β), hshift]
  simp only [Mnoisy, Pi.smul_apply, smul_eq_mul, qZ, Matrix.mulVec_diagonal, h1, mul_add]
  have htr : gf2Trace s (δ * γ + δ * β) = gf2Trace s (δ * γ) + gf2Trace s (δ * β) :=
    map_add (Algebra.trace (ZMod 2) (GF2 s)) _ _
  rw [htr, qPhaseGen_add]
  calc U γ γ * (U (γ + β) (γ + β) * ((qPhaseGen (gf2Trace s (δ * γ)) * qPhaseGen (gf2Trace s (δ * β))) *
          U (γ + β) (γ + β) * ψ γ))
      = qPhaseGen (gf2Trace s (δ * β)) * (qPhaseGen (gf2Trace s (δ * γ)) * (U γ γ * ψ γ)) *
          (U (γ + β) (γ + β) * U (γ + β) (γ + β)) := by ring
    _ = qPhaseGen (gf2Trace s (δ * β)) * (qPhaseGen (gf2Trace s (δ * γ)) * (U γ γ * ψ γ)) := by
        rw [hU_sq, mul_one]

/-- **Section 4.4 Qubit `CCZ` Gate Teleportation (p. 35)**:
Using one `|CCZ⟩` state (possibly with `Z^e` error), applying `CNOT^{⊗3}`,
measuring the second 3-qubit register with outcome `b ∈ 𝔽₂^3`, and applying the
Clifford correction `S^{(b)} = CCZ · X^b · CCZ` yields
`(-1)^{e·b} · Z^e CCZ |ψ⟩` (exact `CCZ |ψ⟩` when `e = 0`). -/
theorem ccz_gate_teleportation (e b : QubitBits 3) (ψ : QubitBits 3 → ℂ) :
    let cnot3 : Matrix (QubitBits 3 × QubitBits 3) (QubitBits 3 × QubitBits 3) ℂ :=
      Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0
    let ccze : QubitBits 3 → ℂ := fun x => qPhaseGen (∑ i : Fin 3, e i * x i) * cczGate x x
    let init : QubitBits 3 × QubitBits 3 → ℂ := fun p => ccze p.1 * ψ p.2
    let postMeas : QubitBits 3 → ℂ := fun x => (cnot3 *ᵥ init) (x, b)
    IsQubitClifford (cczStabilizer b) ∧
    cczStabilizer b *ᵥ postMeas =
      qPhaseGen (∑ i : Fin 3, e i * b i) • (qbZ e *ᵥ (cczGate *ᵥ ψ)) := by
  intro cnot3 ccze init postMeas
  refine ⟨(ccz_twirling_complete.1 b).1, ?_⟩
  have h2z : ∀ x : QubitBits 3, x + x = 0 := fun x => by
    ext i; simp only [Pi.add_apply, Pi.zero_apply]
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination h2 * x i
  have hafter : ∀ x : QubitBits 3, postMeas x = ccze x * ψ (x + b) := by
    intro x
    simp only [postMeas, Matrix.mulVec, dotProduct, cnot3, Matrix.of_apply, init]
    rw [Finset.sum_eq_single (x, x + b)]
    · have hadd : (x + b) + x = b := by
        calc (x + b) + x = b + (x + x) := by abel
          _ = b := by rw [h2z, add_zero]
      simp [hadd]
    · intro p _ hp
      by_cases h1 : x = p.1
      · have h2 : b ≠ p.2 + p.1 := by
          intro h2; apply hp
          apply Prod.ext
          · exact h1.symm
          · calc p.2 = (p.2 + p.1) + p.1 := by rw [add_assoc, h2z, add_zero]
              _ = b + x := by rw [← h2, ← h1]
              _ = x + b := add_comm _ _
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext x
  have hsq : ∀ y : QubitBits 3, cczGate y y * cczGate y y = 1 := fun y => by
    simp [cczGate, multiCZ, qPhaseGen_mul_self]
  have h1 : ∀ (v : QubitBits 3 → ℂ) (y : QubitBits 3), (cczGate *ᵥ v) y = cczGate y y * v y :=
    fun v y => by simp [cczGate, multiCZ, Matrix.mulVec_diagonal]
  have h2 : ∀ v : QubitBits 3 → ℂ, (qbX b *ᵥ v) x = v (x + b) := fun v => by
    simp only [Matrix.mulVec, dotProduct, qbX, Matrix.of_apply]
    rw [Finset.sum_eq_single (x + b)]
    · have hshift : (x + b) + b = x := by rw [add_assoc, h2z, add_zero]
      simp [hshift]
    · intro k _ hk
      have hne : x ≠ k + b := fun hc => hk (by rw [hc, add_assoc, h2z, add_zero])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul : (cczStabilizer b *ᵥ postMeas) x =
      cczGate x x * (cczGate (x + b) (x + b) * postMeas (x + b)) := by
    simp only [cczStabilizer, ← Matrix.mulVec_mulVec]
    rw [h1, h2, h1]
  have hshift : (x + b) + b = x := by rw [add_assoc, h2z, add_zero]
  rw [hmul, hafter (x + b), hshift]
  simp only [ccze, Pi.smul_apply, smul_eq_mul, qbZ, Matrix.mulVec_diagonal, h1]
  have hdot : ∑ i : Fin 3, e i * (x + b) i =
      (∑ i : Fin 3, e i * x i) + ∑ i : Fin 3, e i * b i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_add]
  rw [hdot, qPhaseGen_add]
  calc cczGate x x * (cczGate (x + b) (x + b) *
          ((qPhaseGen (∑ i : Fin 3, e i * x i) * qPhaseGen (∑ i : Fin 3, e i * b i)) *
            cczGate (x + b) (x + b) * ψ x))
      = qPhaseGen (∑ i : Fin 3, e i * b i) *
          (qPhaseGen (∑ i : Fin 3, e i * x i) * (cczGate x x * ψ x)) *
          (cczGate (x + b) (x + b) * cczGate (x + b) (x + b)) := by ring
    _ = _ := by rw [hsq, mul_one]

/-- **Section 4.4 Four-Step Reverse Conversion `|U_s⟩ → |CCZ⟩` (p. 36)**:
Given ANY `s`-qubit magic state `|U_s⟩ = (∏_{S ∈ ℱ} multiCZ S) |+⟩^{⊗s}` where
every `S ∈ ℱ` has `1 ≤ |S| ≤ 3` and some triple `T = {a, b, c} ∈ ℱ` (`a, b, c`
distinct), measuring the remaining `s - 3` qubits outside `T` in the `Z`-basis
with ANY outcome `m : Fin s → ZMod 2` (read on `i ∉ T`) and applying the exact
4-step Clifford correction (Steps 1–4 on p. 36 — products of `Z` and `CZ` on `T`)
produces the EXACT state `± |CCZ⟩` on the three qubits `{a, b, c}` for ALL
measurement outcomes `m`! -/
theorem reverse_conversion_four_step {s : ℕ} (ℱ : Finset (Finset (Fin s)))
    (hdeg : ∀ S ∈ ℱ, 1 ≤ S.card ∧ S.card ≤ 3)
    (a b c : Fin s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : ({a, b, c} : Finset (Fin s)) ∈ ℱ)
    (m : QubitBits s) :
    let T : Finset (Fin s) := {a, b, c}
    -- The 4-step conditional Clifford correction on `T` (p. 36, Steps 1–4):
    -- For every `S ∈ ℱ` with `S ≠ T` and `1 ≤ |S ∩ T| ≤ 2`: if `∏_{j ∈ S \ T} m j = 1`,
    -- apply `multiCZ (S ∩ T)` (which is `Z` when `|S ∩ T| = 1` and `CZ` when `|S ∩ T| = 2`!).
    let corrSubsets : Finset (Finset (Fin s)) :=
      (ℱ.erase T).filter (fun S => (S ∩ T).Nonempty ∧ (∏ j ∈ S \ T, m j) = 1)
    let corrGate : Matrix (QubitBits 3) (QubitBits 3) ℂ :=
      let idx : Fin 3 → Fin s := ![a, b, c]
      multiCZFamilyProd corrSubsets (fun S => Finset.univ.filter fun r : Fin 3 => idx r ∈ S)
    let embed : QubitBits 3 → QubitBits s :=
      fun x i => if i = a then x 0 else if i = b then x 1 else if i = c then x 2 else m i
    let postState : QubitBits 3 → ℂ :=
      fun x => qPhaseGen (∑ S ∈ ℱ, ∏ i ∈ S, embed x i) * (1 / (Real.sqrt 8 : ℂ))
    IsQubitClifford corrGate ∧
    ∃ globalSign : ZMod 2,
      corrGate *ᵥ postState = qPhaseGen globalSign • cczState := by
  intro T corrSubsets corrGate embed postState
  let idx : Fin 3 → Fin s := ![a, b, c]
  have hidx_inj : Function.Injective idx := by
    intro r₁ r₂ h
    fin_cases r₁ <;> fin_cases r₂ <;> simp [idx, hab, hac, hbc, hab.symm, hac.symm, hbc.symm] at h ⊢
  have hidx_mem : ∀ r : Fin 3, idx r ∈ T := by
    intro r; fin_cases r <;> simp [idx, T]
  -- Every subset in `corrSubsets` intersects `T` in at most 2 elements (since `S ≠ T` and `|S| ≤ 3`).
  have hcorr_le2 : ∀ S ∈ corrSubsets,
      (Finset.univ.filter fun r : Fin 3 => idx r ∈ S).card ≤ 2 := by
    intro S hS
    simp only [corrSubsets, Finset.mem_filter, Finset.mem_erase] at hS
    have hS3 : S.card ≤ 3 := (hdeg S hS.1.2).2
    by_contra hgt
    have hcard3 : (Finset.univ.filter fun r : Fin 3 => idx r ∈ S).card = 3 := by
      have hle := Finset.card_le_univ (Finset.univ.filter fun r : Fin 3 => idx r ∈ S)
      rw [Fintype.card_fin] at hle
      omega
    have hall : ∀ r : Fin 3, idx r ∈ S := by
      have hu := Finset.eq_univ_of_card (Finset.univ.filter fun r : Fin 3 => idx r ∈ S)
        (by rw [Fintype.card_fin]; exact hcard3)
      intro r
      have hr : r ∈ Finset.univ.filter (fun r : Fin 3 => idx r ∈ S) := by rw [hu]; exact Finset.mem_univ r
      exact (Finset.mem_filter.mp hr).2
    have hTsub : T ⊆ S := by
      intro i hi
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hall 0
      · exact hall 1
      · exact hall 2
    have hTcard : T.card = 3 := by
      simp [T, Finset.card_insert_of_notMem, hab, hac, hbc]
    have hSeqT : S = T := (Finset.eq_of_subset_of_card_le hTsub (by omega)).symm
    exact hS.1.1 hSeqT
  have hcorr_cl : IsQubitClifford corrGate :=
    multiCZFamilyProd_clifford corrSubsets (fun S => Finset.univ.filter fun r : Fin 3 => idx r ∈ S) hcorr_le2
  -- Global sign comes from terms `S ∈ ℱ` disjoint from `T` (depending only on `m`).
  refine ⟨hcorr_cl, ∑ S ∈ ℱ.filter (fun S => Disjoint S T), ∏ i ∈ S, m i, ?_⟩
  have hprod_split : ∀ (S : Finset (Fin s)) (x : QubitBits 3),
      (∏ i ∈ S, embed x i) =
        (∏ r ∈ Finset.univ.filter (fun r : Fin 3 => idx r ∈ S), x r) * (∏ j ∈ S \ T, m j) := by
    intro S x
    have hdisj : Disjoint (S ∩ T) (S \ T) := Disjoint.mono_left Finset.inter_subset_right Finset.sdiff_disjoint.symm
    have hunion : (S ∩ T) ∪ (S \ T) = S := by ext i; simp; tauto
    conv_lhs => rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · refine (Finset.prod_bij (fun r _ => idx r) ?_ ?_ ?_ ?_).symm
      · intro r hr
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hr).2, hidx_mem r⟩
      · intro r₁ _ r₂ _ h; exact hidx_inj h
      · intro i hi
        obtain ⟨hiS, hiT⟩ := Finset.mem_inter.mp hi
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hiT
        rcases hiT with rfl | rfl | rfl
        · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩, rfl⟩
        · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩, rfl⟩
        · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩, rfl⟩
      · intro r _
        fin_cases r <;> simp [idx, embed, hab.symm, hac.symm, hbc.symm]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hjT : j ∉ T := (Finset.mem_sdiff.mp hj).2
      have hja : j ≠ a := fun h => hjT (by simp [T, h])
      have hjb : j ≠ b := fun h => hjT (by simp [T, h])
      have hjc : j ≠ c := fun h => hjT (by simp [T, h])
      simp [embed, hja, hjb, hjc]
  -- Evaluate `corrGate` as a diagonal matrix:
  have hcorr_diag : ∀ x : QubitBits 3,
      (corrGate *ᵥ postState) x =
        qPhaseGen (∑ S ∈ corrSubsets, ∏ r ∈ Finset.univ.filter (fun r : Fin 3 => idx r ∈ S), x r) *
          postState x := by
    intro x
    simp [corrGate, multiCZFamilyProd, Matrix.mulVec_diagonal, idx]
  ext x
  rw [hcorr_diag x]
  simp only [postState, cczState, cczGate, multiCZ, plus3State, Matrix.mulVec_diagonal,
    Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← qPhaseGen_add, ← mul_assoc, ← qPhaseGen_add]
  congr 1
  congr 1
  -- Show the `ZMod 2` phase exponents agree identically!
  rw [← Finset.add_sum_erase _ _ hT]
  have hT_term : (∏ i ∈ T, embed x i) = ∏ r : Fin 3, x r := by
    rw [hprod_split T x, Finset.sdiff_self, Finset.prod_empty, mul_one]
    have hfilt : Finset.univ.filter (fun r : Fin 3 => idx r ∈ T) = Finset.univ :=
      Finset.filter_true_of_mem fun r _ => hidx_mem r
    rw [hfilt]
  rw [hT_term]
  -- Split `ℱ.erase T` into subsets with `(S ∩ T).Nonempty` vs `Disjoint S T`:
  have hsplit_er : (∑ S ∈ ℱ.erase T, ∏ i ∈ S, embed x i) =
      (∑ S ∈ (ℱ.erase T).filter (fun S => (S ∩ T).Nonempty), ∏ i ∈ S, embed x i) +
      (∑ S ∈ (ℱ.erase T).filter (fun S => ¬ (S ∩ T).Nonempty), ∏ i ∈ S, embed x i) := by
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit_er]
  have hnonempty_cancel :
      (∑ S ∈ corrSubsets, ∏ r ∈ Finset.univ.filter (fun r : Fin 3 => idx r ∈ S), x r) +
      (∑ S ∈ (ℱ.erase T).filter (fun S => (S ∩ T).Nonempty), ∏ i ∈ S, embed x i) = 0 := by
    have heq : (∑ S ∈ (ℱ.erase T).filter (fun S => (S ∩ T).Nonempty), ∏ i ∈ S, embed x i) =
        ∑ S ∈ corrSubsets, ∏ r ∈ Finset.univ.filter (fun r : Fin 3 => idx r ∈ S), x r := by
      simp_rw [hprod_split]
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hne : (S ∩ T).Nonempty
      · rcases zmod2_eq_zero_or_one (∏ j ∈ S \ T, m j) with h0 | h1
        · simp [hne, h0]
        · simp [hne, h1]
      · simp [hne]
    rw [heq]
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination h2 * (∑ S ∈ corrSubsets, ∏ r ∈ Finset.univ.filter (fun r : Fin 3 => idx r ∈ S), x r)
  have hdisj_eq :
      (∑ S ∈ (ℱ.erase T).filter (fun S => ¬ (S ∩ T).Nonempty), ∏ i ∈ S, embed x i) =
      ∑ S ∈ ℱ.filter (fun S => Disjoint S T), ∏ i ∈ S, m i := by
    have hset : (ℱ.erase T).filter (fun S => ¬ (S ∩ T).Nonempty) =
        ℱ.filter (fun S => Disjoint S T) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.not_nonempty_iff_eq_empty,
        Finset.disjoint_iff_inter_eq_empty]
      constructor
      · intro h; exact ⟨h.1.2, h.2⟩
      · intro h
        refine ⟨⟨?_, h.1⟩, h.2⟩
        intro hc; subst hc
        have : a ∈ T ∩ T := by simp [T]
        rw [h.2] at this
        exact Finset.notMem_empty a this
    rw [hset]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hdisj : Disjoint S T := (Finset.mem_filter.mp hS).2
    refine Finset.prod_congr rfl fun i hi => ?_
    have hiT : i ∉ T := Finset.disjoint_left.mp hdisj hi
    have hia : i ≠ a := fun h => hiT (by simp [T, h])
    have hib : i ≠ b := fun h => hiT (by simp [T, h])
    have hic : i ≠ c := fun h => hiT (by simp [T, h])
    simp [embed, hia, hib, hic]
  rw [hdisj_eq]
  linear_combination hnonempty_cancel

end Qatlib.Papers.MagicDistill24.Complete
