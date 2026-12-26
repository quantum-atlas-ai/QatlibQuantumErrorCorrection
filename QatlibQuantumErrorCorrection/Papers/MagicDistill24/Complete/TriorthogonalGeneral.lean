/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumErrorCorrection.Papers.MagicDistill24.Complete.QuditHierarchyGeneral
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

/-!
# TriorthogonalGeneral — General `𝔽_{2^s}` triorthogonal CSS codes (Section 3.2 & Section 5.2)

Formalizes ALL claims of Section 3.2 and the linear-algebraic claims of Section 5.2
for **arbitrary** prime-power dimension `q = 2^s` (`s ≥ 1`) in Wills–Hsieh–Yamasaki,
*Constant-Overhead Magic State Distillation*, arXiv:2408.07764v2:

* **Lemma 3.2.1 (`c003`)**: `G₁` rows linearly independent and `𝒢₀ ∩ 𝒢₁ = {0}`.
* **Encoded qudit count (`c004`)**: `dim_ℂ CSS(X, 𝒢₀; Z, 𝒢^⊥) = q^k` with explicit
  codeword basis `{|ū⟩ : u ∈ 𝔽_q^k}`.
* **Claim 3.2.2 (`c011`)**: `𝒢₀^⊥ = m_σ(𝒢₁) ⊕ 𝒢^⊥` (direct sum).
* **Claim 3.2.1 (`c005`)**: `d_Z ≤ d_X` (so code distance `min d_X d_Z = d_Z`), plus
  the classical lower bound `d_cl(𝒢₀^⊥) ≤ d_Z`.
* **Claim 3.2.3 (`c006`)**: Logical Pauli operators `X̄_a^β = X^{β g^a}`,
  `Z̄_a^γ = Z^{γ ĝ^a}` commute with all stabilizers, obey
  `X̄_a^β Z̄_b^γ = (-1)^{tr(βγ) δ_{ab}} Z̄_b^γ X̄_a^β`, AND act on codewords as
  `X̄_a^β |ū⟩ = |u + β e_a⟩` and `Z̄_a^γ |ū⟩ = (-1)^{tr(γ u_a)} |ū⟩`.
* **Lemma 3.2.2 (`c008`)**: Transversal `(U_1^{(7)})^{⊗n}` acts identically to
  encoded `(U_1^{(7)})^{⊗k}` on EVERY state `ψ ∈ CSS(X, 𝒢₀; Z, 𝒢^⊥)`.
* **Claim 5.2.1 (`c016`)**: `(m_w(C))^⊥ = m_{w⁻¹}(C^⊥)` with Hamming-weight and
  classical distance preservation.
* **Section 5.2 puncturing (`c009`)**: Puncturing a standard-form generator
  `G̃ = [[I_k, G₁], [0, G₀]]` of a sevenfold- and `w^5`-pair-orthogonal code yields
  a valid `TriorthogonalMatrix` over `𝔽_{2^s}` with `σ_i = w_{k+i}^5, τ_a = w_a^5`.
-/

namespace Qatlib.Papers.MagicDistill24.Complete

open scoped BigOperators
open Matrix

/-! ## General `𝔽_{2^s}` triorthogonal matrices and CSS codes -/

/-- Triple triorthogonality condition Eq. (118) / Eq. (207) over `𝔽_{2^s}`. -/
def TriTripleGen {s m n : ℕ} (G : Matrix (Fin m) (Fin n) (GF2 s)) (k : ℕ) : Prop :=
  ∀ a b c : Fin m,
    ∑ i, (G a i) ^ 4 * (G b i) ^ 2 * (G c i) =
      if (a : ℕ) = (b : ℕ) ∧ (b : ℕ) = (c : ℕ) ∧ (a : ℕ) < k then 1 else 0

/-- Weighted pair triorthogonality condition Eq. (119) / Eq. (208) over `𝔽_{2^s}`. -/
def TriPairGen {s m n : ℕ} (G : Matrix (Fin m) (Fin n) (GF2 s)) (k : ℕ)
    (σ : Fin n → GF2 s) (τ : Fin k → GF2 s) : Prop :=
  ∀ a b : Fin m,
    ∑ i, σ i * G a i * G b i =
      if h : (a : ℕ) = (b : ℕ) ∧ (a : ℕ) < k then τ ⟨(a : ℕ), h.2⟩ else 0

/-- A triorthogonal matrix over `𝔽_{2^s}` (Definitions 3.0.1 & 5.0.1). -/
structure TriorthogonalMatrix (s m n k : ℕ) where
  hk : k ≤ m
  G : Matrix (Fin m) (Fin n) (GF2 s)
  σ : Fin n → GF2 s
  τ : Fin k → GF2 s
  hσ : ∀ i, σ i ≠ 0
  hτ : ∀ a, τ a ≠ 0
  triTriple : TriTripleGen G k
  triPair : TriPairGen G k σ τ

/-- Row space of a matrix over `𝔽_{2^s}`. -/
def rowSpaceGen {s : ℕ} {ι κ : Type*} (M : Matrix ι κ (GF2 s)) :
    Submodule (GF2 s) (κ → GF2 s) :=
  Submodule.span (GF2 s) (Set.range fun a : ι => M a)

/-- Standard bilinear dot product `y ↦ ∑_i x_i y_i` over `𝔽_{2^s}`. -/
def dotLinGen {s n : ℕ} (x : Fin n → GF2 s) : (Fin n → GF2 s) →ₗ[GF2 s] GF2 s where
  toFun y := ∑ i, x i * y i
  map_add' y z := by
    simp only [Pi.add_apply, mul_add]
    rw [Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Dual code `S^⊥` with respect to the standard bilinear dot product over `𝔽_{2^s}`. -/
def dualCodeGen {s n : ℕ} (S : Submodule (GF2 s) (Fin n → GF2 s)) :
    Submodule (GF2 s) (Fin n → GF2 s) :=
  ⨅ x ∈ S, LinearMap.ker (dotLinGen x)

/-- Componentwise scaling map `m_w(v)_i = w_i v_i` (Definitions 3.2.1 & 5.1.1). -/
def scaleMapGen {s n : ℕ} (w : Fin n → GF2 s) :
    (Fin n → GF2 s) →ₗ[GF2 s] (Fin n → GF2 s) where
  toFun v := fun i => w i * v i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

/-- Hamming weight over `𝔽_{2^s}`. -/
def hammingWeightGen {s n : ℕ} (v : Fin n → GF2 s) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

/-- Classical minimum distance of a linear code `C ≤ 𝔽_{2^s}^n` (`ℕ∞`-valued). -/
def classicalDistGen {s n : ℕ} (C : Submodule (GF2 s) (Fin n → GF2 s)) : ℕ∞ :=
  sInf {w : ℕ∞ | ∃ f, f ∈ C ∧ f ≠ 0 ∧ (hammingWeightGen f : ℕ∞) = w}

/-- Membership characterization for `dualCodeGen`. -/
theorem mem_dualCodeGen_iff {s n : ℕ} (S : Submodule (GF2 s) (Fin n → GF2 s))
    (y : Fin n → GF2 s) :
    y ∈ dualCodeGen S ↔ ∀ x ∈ S, ∑ i, x i * y i = 0 := by
  simp only [dualCodeGen, Submodule.mem_iInf, LinearMap.mem_ker, dotLinGen,
    LinearMap.coe_mk, AddHom.coe_mk]

/-- Componentwise scaling by a nowhere-zero vector preserves Hamming weight. -/
theorem hammingWeightGen_scaleMap {s n : ℕ} {w : Fin n → GF2 s} (hw : ∀ i, w i ≠ 0)
    (v : Fin n → GF2 s) :
    hammingWeightGen (scaleMapGen w v) = hammingWeightGen v := by
  unfold hammingWeightGen scaleMapGen
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  ext i
  simp [hw i]

/-- **Claim 5.2.1 (arXiv:2408.07764v2, p. 42, Eqs. (252)–(255))** for ALL `q = 2^s`:
`(m_w(C))^⊥ = m_{w⁻¹}(C^⊥)` AND `m_{w⁻¹}` preserves Hamming weight and classical distance. -/
theorem claim_5_2_1_general {s n : ℕ}
    (C : Submodule (GF2 s) (Fin n → GF2 s)) (w : Fin n → GF2 s) (hw : ∀ i, w i ≠ 0) :
    dualCodeGen (Submodule.map (scaleMapGen w) C) =
      Submodule.map (scaleMapGen (fun i => (w i)⁻¹)) (dualCodeGen C) ∧
    (∀ v : Fin n → GF2 s, hammingWeightGen (scaleMapGen (fun i => (w i)⁻¹) v) = hammingWeightGen v) ∧
    classicalDistGen (dualCodeGen (Submodule.map (scaleMapGen w) C)) =
      classicalDistGen (dualCodeGen C) := by
  have hdual :
      dualCodeGen (Submodule.map (scaleMapGen w) C) =
        Submodule.map (scaleMapGen (fun i => (w i)⁻¹)) (dualCodeGen C) := by
    ext x
    rw [mem_dualCodeGen_iff]
    constructor
    · intro hx
      have hwx : (fun i => w i * x i) ∈ dualCodeGen C := by
        rw [mem_dualCodeGen_iff]
        intro y hy
        have hmem : scaleMapGen w y ∈ Submodule.map (scaleMapGen w) C :=
          Submodule.mem_map.mpr ⟨y, hy, rfl⟩
        have h0 := hx _ hmem
        simpa [scaleMapGen, mul_comm, mul_left_comm] using h0
      refine Submodule.mem_map.mpr ⟨_, hwx, ?_⟩
      ext i
      simp [scaleMapGen, inv_mul_cancel_left₀ (hw i)]
    · rintro ⟨z, hz, rfl⟩ y hy
      obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hy
      have hsum : (∑ i, scaleMapGen w c i * scaleMapGen (fun j => (w j)⁻¹) z i) =
          ∑ i, c i * z i :=
        Finset.sum_congr rfl fun i _ => by
          simp only [scaleMapGen, LinearMap.coe_mk, AddHom.coe_mk]
          field_simp [hw i]
      rw [hsum]
      exact (mem_dualCodeGen_iff C z).mp hz c hc
  have hw_inv : ∀ i, (w i)⁻¹ ≠ 0 := fun i => inv_ne_zero (hw i)
  have hwt : ∀ v, hammingWeightGen (scaleMapGen (fun i => (w i)⁻¹) v) = hammingWeightGen v :=
    fun v => hammingWeightGen_scaleMap hw_inv v
  refine ⟨hdual, hwt, ?_⟩
  rw [hdual]
  unfold classicalDistGen
  congr 1
  ext d
  constructor
  · rintro ⟨f, hf, hf0, rfl⟩
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hf
    have hv0 : v ≠ 0 := by
      intro h0; subst h0; simp at hf0
    exact ⟨v, hv, hv0, (congrArg Nat.cast (hwt v)).symm⟩
  · rintro ⟨v, hv, hv0, rfl⟩
    refine ⟨scaleMapGen (fun i => (w i)⁻¹) v, Submodule.mem_map.mpr ⟨v, hv, rfl⟩, ?_, ?_⟩
    · intro h0
      apply hv0
      ext i
      have hi := congrFun h0 i
      simp only [scaleMapGen, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (hw_inv i)
    · exact congrArg Nat.cast (hwt v)

/-! ## Subspaces `𝒢`, `𝒢₁`, `𝒢₀`, `X`/`Z` operators, and CSS codespace -/

/-- The `a'`-th row of the bottom submatrix `G₀`. -/
def g0Row {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) (a' : Fin (m - k)) :
    Fin n → GF2 s :=
  D.G ((Fin.cast (by have hk := D.hk; omega) : Fin (k + (m - k)) → Fin m) (Fin.natAdd k a'))

/-- Full row space `𝒢`. -/
def spanG {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) : Submodule (GF2 s) (Fin n → GF2 s) :=
  rowSpaceGen D.G

/-- Top `k`-row span `𝒢₁`. -/
def spanG1 {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) : Submodule (GF2 s) (Fin n → GF2 s) :=
  Submodule.span (GF2 s) (Set.range fun a : Fin k => D.G (Fin.castLE D.hk a))

/-- Bottom `(m - k)`-row span `𝒢₀`. -/
def spanG0 {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) : Submodule (GF2 s) (Fin n → GF2 s) :=
  Submodule.span (GF2 s) (Set.range fun a' : Fin (m - k) => g0Row D a')

/-- Logical `Z` vector `ĝ^a_i = τ_a⁻¹ σ_i g^a_i` (Eq. (161)). -/
noncomputable def gHatGen {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) (a : Fin k) :
    Fin n → GF2 s :=
  fun i => (D.τ a)⁻¹ * D.σ i * D.G (Fin.castLE D.hk a) i

/-- `n`-qudit Pauli `X^v` over `𝔽_{2^s}`. -/
noncomputable def qXVec {s n : ℕ} (v : Fin n → GF2 s) :
    Matrix (Fin n → GF2 s) (Fin n → GF2 s) ℂ :=
  Matrix.of fun w w' => if w = w' + v then 1 else 0

/-- `n`-qudit Pauli `Z^w` over `𝔽_{2^s}`. -/
noncomputable def qZVec {s n : ℕ} (w : Fin n → GF2 s) :
    Matrix (Fin n → GF2 s) (Fin n → GF2 s) ℂ :=
  Matrix.diagonal fun u => qPhaseGen (∑ i, gf2Trace s (w i * u i))

/-- Tensor product of single-qudit diagonal gate `U_1^{(7)}` on `n` qudits. -/
noncomputable def qU1SeventhTensor (s n : ℕ) :
    Matrix (Fin n → GF2 s) (Fin n → GF2 s) ℂ :=
  Matrix.diagonal fun u =>
    ∏ j : Fin n, Complex.exp (Complex.I * Real.pi * ((gf2Trace s (u j ^ 7)).val : ℝ))

/-- The CSS codespace `CSS(X, 𝒢₀; Z, 𝒢^⊥)` over `𝔽_{2^s}` (Eq. (58)). -/
def cssCodespaceGen {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) :
    Submodule ℂ ((Fin n → GF2 s) → ℂ) :=
  (⨅ v ∈ spanG0 D, LinearMap.ker ((qXVec v).mulVecLin - LinearMap.id)) ⊓
  (⨅ w ∈ dualCodeGen (spanG D), LinearMap.ker ((qZVec w).mulVecLin - LinearMap.id))

/-- Logical coset `∑_a u_a g^a + 𝒢₀`. -/
def cssCosetGen {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) (u : Fin k → GF2 s) :
    Set (Fin n → GF2 s) :=
  (fun g i => ∑ a, u a * D.G (Fin.castLE D.hk a) i + g i) '' (spanG0 D : Set (Fin n → GF2 s))

/-- Unnormalized logical computational basis state `|ū⟩ = ∑_{g ∈ 𝒢₀} |∑_a u_a g^a + g⟩` (Eq. (165)). -/
noncomputable def cssCodewordGen {s m n k : ℕ} (D : TriorthogonalMatrix s m n k)
    (u : Fin k → GF2 s) : (Fin n → GF2 s) → ℂ :=
  (cssCosetGen D u).indicator fun _ => 1

/-- `X`-distance `d_X = min_{f ∈ 𝒢 \ 𝒢₀} |f|`. -/
def distXGen {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) : ℕ∞ :=
  sInf {w : ℕ∞ | ∃ f, f ∈ spanG D ∧ f ∉ spanG0 D ∧ (hammingWeightGen f : ℕ∞) = w}

/-- `Z`-distance `d_Z = min_{f ∈ 𝒢₀^⊥ \ 𝒢^⊥} |f|`. -/
def distZGen {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) : ℕ∞ :=
  sInf {w : ℕ∞ | ∃ f, f ∈ dualCodeGen (spanG0 D) ∧ f ∉ dualCodeGen (spanG D) ∧
    (hammingWeightGen f : ℕ∞) = w}

/-! ## Proofs of Lemma 3.2.1, Claim 3.2.2, Claim 3.2.1, Claim 3.2.3, Encodes k, Lemma 3.2.2 -/

private theorem triPairGen_rows {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) (a b : Fin k) :
    ∑ i, D.σ i * D.G (Fin.castLE D.hk b) i * D.G (Fin.castLE D.hk a) i =
      if a = b then D.τ b else 0 := by
  have h := D.triPair (Fin.castLE D.hk b) (Fin.castLE D.hk a)
  simp only [Fin.val_castLE] at h
  by_cases hab : a = b
  · subst hab
    have hcond : (a : ℕ) = (a : ℕ) ∧ (a : ℕ) < k := ⟨rfl, a.isLt⟩
    simp only [hcond, Fin.eta] at h
    simpa using h
  · have hcond : ¬ ((b : ℕ) = (a : ℕ) ∧ (b : ℕ) < k) := fun hc => hab (Fin.val_inj.mp hc.1.symm)
    simp only [hcond, ↓reduceDIte] at h
    simpa [hab] using h

private theorem triPairGen_g1_g0 {s m n k : ℕ} (D : TriorthogonalMatrix s m n k)
    (b : Fin k) (a' : Fin (m - k)) :
    ∑ i, D.σ i * D.G (Fin.castLE D.hk b) i * g0Row D a' i = 0 := by
  have hb : (b : ℕ) < k := b.isLt
  have h := D.triPair (Fin.castLE D.hk b)
    ((Fin.cast (by have hk := D.hk; omega) : Fin (k + (m - k)) → Fin m) (Fin.natAdd k a'))
  simp only [Fin.val_castLE, Fin.val_natAdd, Fin.val_cast] at h
  have hcond : ¬ ((b : ℕ) = k + (a' : ℕ) ∧ (b : ℕ) < k) := fun hc => by have := hc.1; omega
  simp only [hcond, ↓reduceDIte] at h
  exact h

private theorem triPairGen_g0_g0 {s m n k : ℕ} (D : TriorthogonalMatrix s m n k)
    (a' a'' : Fin (m - k)) :
    ∑ i, D.σ i * g0Row D a' i * g0Row D a'' i = 0 := by
  have h := D.triPair
    ((Fin.cast (by have hk := D.hk; omega) : Fin (k + (m - k)) → Fin m) (Fin.natAdd k a'))
    ((Fin.cast (by have hk := D.hk; omega) : Fin (k + (m - k)) → Fin m) (Fin.natAdd k a''))
  simp only [Fin.val_natAdd, Fin.val_cast] at h
  have hcond : ¬ (k + (a' : ℕ) = k + (a'' : ℕ) ∧ k + (a' : ℕ) < k) := fun hc => by have := hc.2; omega
  simp only [hcond, ↓reduceDIte] at h
  exact h

private theorem mem_spanG0_iff {s m n k : ℕ} (D : TriorthogonalMatrix s m n k)
    (v : Fin n → GF2 s) :
    v ∈ spanG0 D ↔ ∃ d : Fin (m - k) → GF2 s, ∀ i, v i = ∑ a', d a' * g0Row D a' i := by
  constructor
  · intro hv
    rw [spanG0, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨d, hd⟩ := hv
    exact ⟨d, fun i => by simpa [Finset.sum_apply] using (congrFun hd i).symm⟩
  · rintro ⟨d, hd⟩
    rw [spanG0, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨d, funext fun i => by simpa [Finset.sum_apply] using (hd i).symm⟩

private theorem mem_spanG1_iff {s m n k : ℕ} (D : TriorthogonalMatrix s m n k)
    (v : Fin n → GF2 s) :
    v ∈ spanG1 D ↔ ∃ c : Fin k → GF2 s, ∀ i, v i = ∑ a, c a * D.G (Fin.castLE D.hk a) i := by
  constructor
  · intro hv
    rw [spanG1, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, hc⟩ := hv
    exact ⟨c, fun i => by simpa [Finset.sum_apply] using (congrFun hc i).symm⟩
  · rintro ⟨c, hc⟩
    rw [spanG1, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c, funext fun i => by simpa [Finset.sum_apply] using (hc i).symm⟩

private theorem spanG_eq_sup {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) :
    spanG D = spanG1 D ⊔ spanG0 D := by
  refine le_antisymm ?_ ?_
  · rw [spanG, rowSpaceGen, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    rcases Nat.lt_or_ge (t : ℕ) k with hlt | hge
    · refine Submodule.mem_sup_left ?_
      have he : Fin.castLE D.hk ⟨(t : ℕ), hlt⟩ = t := Fin.ext rfl
      exact Submodule.subset_span ⟨⟨(t : ℕ), hlt⟩, congrArg D.G he⟩
    · refine Submodule.mem_sup_right ?_
      have he : (Fin.cast (by have hk := D.hk; omega) : Fin (k + (m - k)) → Fin m)
          (Fin.natAdd k ⟨(t : ℕ) - k, by omega⟩) = t :=
        Fin.ext (by simp only [Fin.val_natAdd, Fin.val_cast]; omega)
      exact Submodule.subset_span ⟨⟨(t : ℕ) - k, by omega⟩, congrArg D.G he⟩
  · refine sup_le ?_ ?_
    · rw [spanG1, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨Fin.castLE D.hk a, rfl⟩
    · rw [spanG0, Submodule.span_le]
      rintro _ ⟨a', rfl⟩
      exact Submodule.subset_span ⟨_, rfl⟩

private theorem sigma_pair_g0 {s m n k : ℕ} (D : TriorthogonalMatrix s m n k)
    (b : Fin k) {v : Fin n → GF2 s} (hv : v ∈ spanG0 D) :
    ∑ i, D.σ i * D.G (Fin.castLE D.hk b) i * v i = 0 := by
  obtain ⟨d, hd⟩ := (mem_spanG0_iff D v).mp hv
  calc ∑ i, D.σ i * D.G (Fin.castLE D.hk b) i * v i
      = ∑ i, ∑ a', D.σ i * D.G (Fin.castLE D.hk b) i * (d a' * g0Row D a' i) :=
        Finset.sum_congr rfl fun i _ => by rw [hd i, Finset.mul_sum]
    _ = ∑ a', d a' * ∑ i, D.σ i * D.G (Fin.castLE D.hk b) i * g0Row D a' i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a' _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := Finset.sum_eq_zero fun a' _ => by rw [triPairGen_g1_g0, mul_zero]

private theorem sigma_pair_g1 {s m n k : ℕ} (D : TriorthogonalMatrix s m n k)
    (b : Fin k) (c : Fin k → GF2 s) :
    ∑ i, D.σ i * D.G (Fin.castLE D.hk b) i * (∑ a, c a * D.G (Fin.castLE D.hk a) i) =
      c b * D.τ b := by
  calc ∑ i, D.σ i * D.G (Fin.castLE D.hk b) i * (∑ a, c a * D.G (Fin.castLE D.hk a) i)
      = ∑ a, c a * ∑ i, D.σ i * D.G (Fin.castLE D.hk b) i * D.G (Fin.castLE D.hk a) i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ a, c a * (if a = b then D.τ b else 0) :=
        Finset.sum_congr rfl fun a _ => by rw [triPairGen_rows]
    _ = c b * D.τ b := by simp

/-- **Lemma 3.2.1 (arXiv:2408.07764v2, p. 25, Eqs. (143)–(145))** for ALL `q = 2^s`:
1. the `k` rows of `G₁` are linearly independent over `𝔽_q`; and
2. `𝒢₀ ∩ 𝒢₁ = {0}`. -/
theorem lemma_3_2_1_general {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) :
    LinearIndependent (GF2 s) (fun a : Fin k => D.G (Fin.castLE D.hk a)) ∧
    spanG1 D ⊓ spanG0 D = ⊥ := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hz : ∀ i, ∑ a, c a * D.G (Fin.castLE D.hk a) i = 0 := fun i => by
      have hi := congrFun hc i
      simpa [Finset.sum_apply] using hi
    have hkey := sigma_pair_g1 D b c
    simp only [hz, mul_zero, Finset.sum_const_zero] at hkey
    exact (mul_eq_zero.mp hkey.symm).resolve_right (D.hτ b)
  · rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨c, hc⟩ := (mem_spanG1_iff D x).mp hx.1
    have hc0 : ∀ b, c b = 0 := by
      intro b
      have h1 : ∑ i, D.σ i * D.G (Fin.castLE D.hk b) i * x i = c b * D.τ b := by
        rw [Finset.sum_congr rfl fun i _ => by rw [hc i]]
        exact sigma_pair_g1 D b c
      have h2 := sigma_pair_g0 D b hx.2
      exact (mul_eq_zero.mp (h1.symm.trans h2)).resolve_right (D.hτ b)
    ext i
    rw [hc i]
    exact Finset.sum_eq_zero fun a _ => by rw [hc0 a, zero_mul]

/-- **Claim 3.2.2 (arXiv:2408.07764v2, pp. 26–27, Eqs. (153)–(158))** for ALL `q = 2^s`:
`𝒢₀^⊥ = m_σ(𝒢₁) + 𝒢^⊥` with `m_σ(𝒢₁) ∩ 𝒢^⊥ = {0}`. -/
theorem claim_3_2_2_general {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) :
    dualCodeGen (spanG0 D) =
      Submodule.map (scaleMapGen D.σ) (spanG1 D) ⊔ dualCodeGen (spanG D) ∧
    Submodule.map (scaleMapGen D.σ) (spanG1 D) ⊓ dualCodeGen (spanG D) = ⊥ := by
  let lift : (Fin k → GF2 s) → (Fin n → GF2 s) :=
    fun c => ∑ a, c a • scaleMapGen D.σ (D.G (Fin.castLE D.hk a))
  have hlift_dot : ∀ c b, dotLinGen (D.G (Fin.castLE D.hk b)) (lift c) = c b * D.τ b := by
    intro c b
    have hp : ∀ a, dotLinGen (D.G (Fin.castLE D.hk b))
        (scaleMapGen D.σ (D.G (Fin.castLE D.hk a))) = if a = b then D.τ b else 0 := fun a => by
      change (∑ i, D.G (Fin.castLE D.hk b) i * (D.σ i * D.G (Fin.castLE D.hk a) i)) = _
      calc _ = ∑ i, D.σ i * D.G (Fin.castLE D.hk b) i * D.G (Fin.castLE D.hk a) i :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = _ := triPairGen_rows D a b
    simp [lift, map_sum, map_smul, smul_eq_mul, hp]
  have hlift_g0dual : ∀ c, lift c ∈ dualCodeGen (spanG0 D) := by
    intro c
    rw [mem_dualCodeGen_iff]
    intro v hv
    change dotLinGen v (lift c) = 0
    have hp : ∀ a, dotLinGen v (scaleMapGen D.σ (D.G (Fin.castLE D.hk a))) = 0 := fun a => by
      change (∑ i, v i * (D.σ i * D.G (Fin.castLE D.hk a) i)) = 0
      calc _ = ∑ i, D.σ i * D.G (Fin.castLE D.hk a) i * v i :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := sigma_pair_g0 D a hv
    simp [lift, map_sum, map_smul, smul_eq_mul, hp]
  have hlift_img : ∀ c, lift c ∈ Submodule.map (scaleMapGen D.σ) (spanG1 D) := by
    intro c
    refine ⟨∑ a, c a • D.G (Fin.castLE D.hk a), ?_, by simp [lift, map_sum, map_smul]⟩
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have himg_lift : ∀ x ∈ Submodule.map (scaleMapGen D.σ) (spanG1 D), ∃ c, x = lift c := by
    rintro x ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, spanG1, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, hc⟩ := hv
    exact ⟨c, by rw [← hc]; simp [lift, map_sum, map_smul]⟩
  have hg0_le : spanG0 D ≤ spanG D := by rw [spanG_eq_sup]; exact le_sup_right
  have hdual_le : dualCodeGen (spanG D) ≤ dualCodeGen (spanG0 D) := fun x hx =>
    (mem_dualCodeGen_iff _ _).mpr fun v hv => (mem_dualCodeGen_iff _ _).mp hx v (hg0_le hv)
  have himg_le : Submodule.map (scaleMapGen D.σ) (spanG1 D) ≤ dualCodeGen (spanG0 D) := by
    intro x hx
    obtain ⟨c, rfl⟩ := himg_lift x hx
    exact hlift_g0dual c
  constructor
  · apply le_antisymm
    · intro x hx
      let c : Fin k → GF2 s := fun a => dotLinGen (D.G (Fin.castLE D.hk a)) x / D.τ a
      have hrest : x - lift c ∈ dualCodeGen (spanG D) := by
        rw [mem_dualCodeGen_iff]
        have hker : spanG D ≤ LinearMap.ker (dotLinGen (x - lift c)) := by
          rw [spanG, rowSpaceGen, Submodule.span_le]
          rintro _ ⟨a, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          have hsym : dotLinGen (x - lift c) (D.G a) = dotLinGen (D.G a) (x - lift c) := by
            change ∑ i, (x - lift c) i * D.G a i = ∑ i, D.G a i * (x - lift c) i
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [hsym, map_sub]
          by_cases ha : (a : ℕ) < k
          · let b : Fin k := ⟨a, ha⟩
            have hab : Fin.castLE D.hk b = a := Fin.ext rfl
            rw [← hab, hlift_dot]
            dsimp [c]
            rw [div_mul_cancel₀ _ (D.hτ b), sub_self]
          · have hrow : D.G a ∈ spanG0 D := by
              refine Submodule.subset_span ⟨⟨(a : ℕ) - k, by have := a.isLt; omega⟩, ?_⟩
              dsimp [g0Row]
              congr 1
              apply Fin.ext
              show k + ((a : ℕ) - k) = (a : ℕ)
              omega
            have hx0 : dotLinGen (D.G a) x = 0 := (mem_dualCodeGen_iff _ _).mp hx _ hrow
            have hl0 : dotLinGen (D.G a) (lift c) = 0 :=
              (mem_dualCodeGen_iff _ _).mp (hlift_g0dual c) _ hrow
            rw [hx0, hl0, sub_self]
        intro v hv
        have h0 := hker hv
        change ∑ i, (x - lift c) i * v i = 0 at h0
        simpa [mul_comm] using h0
      exact Submodule.mem_sup.mpr ⟨lift c, hlift_img c, x - lift c, hrest, by abel⟩
    · exact sup_le himg_le hdual_le
  · rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨c, rfl⟩ := himg_lift x hx.1
    have hc : ∀ b, c b = 0 := fun b => by
      have h0 : dotLinGen (D.G (Fin.castLE D.hk b)) (lift c) = 0 :=
        (mem_dualCodeGen_iff _ _).mp hx.2 _ (Submodule.subset_span ⟨Fin.castLE D.hk b, rfl⟩)
      rw [hlift_dot] at h0
      exact (mul_eq_zero.mp h0).resolve_right (D.hτ b)
    change lift c = 0
    simp [lift, hc]

/-- **Claim 3.2.1 (arXiv:2408.07764v2, p. 26, Eq. (148))** for ALL `q = 2^s`:
`d_Z ≤ d_X` (so `min d_X d_Z = d_Z`), and `d_cl(𝒢₀^⊥) ≤ d_Z` (Eq. (262)). -/
theorem claim_3_2_1_general {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) :
    distZGen D ≤ distXGen D ∧ classicalDistGen (dualCodeGen (spanG0 D)) ≤ distZGen D := by
  constructor
  · unfold distZGen distXGen
    refine sInf_le_sInf ?_
    rintro w ⟨f, hfG, hf0, rfl⟩
    rw [spanG_eq_sup] at hfG
    obtain ⟨g1, hg1, g0, hg0, hsum⟩ := Submodule.mem_sup.mp hfG
    have hms_g0_dualG : scaleMapGen D.σ g0 ∈ dualCodeGen (spanG D) := by
      rw [mem_dualCodeGen_iff]
      intro v hv
      rw [spanG_eq_sup] at hv
      obtain ⟨v1, hv1, v0, hv0, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨c, hc⟩ := (mem_spanG1_iff D v1).mp hv1
      obtain ⟨d0, hd0⟩ := (mem_spanG0_iff D v0).mp hv0
      obtain ⟨e0, he0⟩ := (mem_spanG0_iff D g0).mp hg0
      have hsplit : ∑ i, (v1 i + v0 i) * (D.σ i * g0 i) =
          (∑ i, v1 i * (D.σ i * g0 i)) + ∑ i, v0 i * (D.σ i * g0 i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      change ∑ i, (v1 i + v0 i) * (D.σ i * g0 i) = 0
      rw [hsplit]
      have hA : ∑ i, v1 i * (D.σ i * g0 i) = 0 := by
        calc ∑ i, v1 i * (D.σ i * g0 i)
            = ∑ a, c a * ∑ i, D.σ i * D.G (Fin.castLE D.hk a) i * g0 i := by
              simp_rw [hc, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := Finset.sum_eq_zero fun a _ => by rw [sigma_pair_g0 D a hg0, mul_zero]
      have hB : ∑ i, v0 i * (D.σ i * g0 i) = 0 := by
        calc ∑ i, v0 i * (D.σ i * g0 i)
            = ∑ a', d0 a' * ∑ b', e0 b' * ∑ i, D.σ i * g0Row D a' i * g0Row D b' i := by
              have hexp : ∀ i, v0 i * (D.σ i * g0 i) =
                  ∑ a', ∑ b', d0 a' * (e0 b' * (D.σ i * g0Row D a' i * g0Row D b' i)) := by
                intro i
                rw [hd0 i, he0 i, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a' _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun b' _ => by ring
              rw [Finset.sum_congr rfl fun i _ => hexp i, Finset.sum_comm]
              refine Finset.sum_congr rfl fun a' _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b' _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
          _ = 0 := Finset.sum_eq_zero fun a' _ => by
              rw [Finset.sum_eq_zero fun b' _ => by rw [triPairGen_g0_g0, mul_zero], mul_zero]
      rw [hA, hB, add_zero]
    have hms_f_eq : scaleMapGen D.σ f = scaleMapGen D.σ g1 + scaleMapGen D.σ g0 := by
      rw [← hsum, map_add]
    have h322 := claim_3_2_2_general D
    have hmem_g0d : scaleMapGen D.σ f ∈ dualCodeGen (spanG0 D) := by
      rw [hms_f_eq, h322.1]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨g1, hg1, rfl⟩))
        (Submodule.mem_sup_right hms_g0_dualG)
    have hnot_gd : scaleMapGen D.σ f ∉ dualCodeGen (spanG D) := by
      intro hmem
      have hmg1 : scaleMapGen D.σ g1 ∈ dualCodeGen (spanG D) := by
        have hsub := Submodule.sub_mem _ hmem hms_g0_dualG
        rwa [hms_f_eq, add_sub_cancel_right] at hsub
      have hinf : scaleMapGen D.σ g1 ∈
          Submodule.map (scaleMapGen D.σ) (spanG1 D) ⊓ dualCodeGen (spanG D) :=
        ⟨Submodule.mem_map.mpr ⟨g1, hg1, rfl⟩, hmg1⟩
      rw [h322.2, Submodule.mem_bot] at hinf
      have hg1_zero : g1 = 0 := by
        ext i
        have hi := congrFun hinf i
        simp only [scaleMapGen, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi
        exact (mul_eq_zero.mp hi).resolve_left (D.hσ i)
      apply hf0
      rw [← hsum, hg1_zero, zero_add]
      exact hg0
    exact ⟨scaleMapGen D.σ f, hmem_g0d, hnot_gd,
      by rw [hammingWeightGen_scaleMap D.hσ]⟩
  · unfold classicalDistGen distZGen
    refine sInf_le_sInf ?_
    rintro w ⟨f, hf, hfnot, rfl⟩
    have hf0 : f ≠ 0 := fun h0 => by subst h0; exact hfnot (Submodule.zero_mem _)
    exact ⟨f, hf, hf0, rfl⟩

/-! ## Logical Paulis (Claim 3.2.3), Encodes `k` (c004), and Transversal Gate (Lemma 3.2.2) -/

private theorem qXVec_mulVec {s n : ℕ} (v : Fin n → GF2 s) (ψ : (Fin n → GF2 s) → ℂ)
    (x : Fin n → GF2 s) :
    (qXVec v *ᵥ ψ) x = ψ (x + v) := by
  have hshift : ∀ y : Fin n → GF2 s, (y + v) + v = y := fun y => by
    ext i; simp [add_assoc, gf2_add_self]
  simp only [Matrix.mulVec, dotProduct, qXVec, Matrix.of_apply]
  have hterm : ∀ y : Fin n → GF2 s,
      (if x = y + v then (1 : ℂ) else 0) * ψ y = if y = x + v then ψ y else 0 := by
    intro y
    by_cases hy : y = x + v
    · subst hy
      simp [hshift]
    · have hx : x ≠ y + v := fun hc => hy (by rw [hc, hshift])
      simp [hy, hx]
  rw [Finset.sum_congr rfl fun y _ => hterm y]
  simp

private theorem qZVec_mulVec {s n : ℕ} (w : Fin n → GF2 s) (ψ : (Fin n → GF2 s) → ℂ)
    (x : Fin n → GF2 s) :
    (qZVec w *ᵥ ψ) x = qPhaseGen (∑ i, gf2Trace s (w i * x i)) * ψ x := by
  simp [qZVec, Matrix.mulVec_diagonal]

/-- Commutation relation `X^v Z^w = (-1)^{tr(v·w)} Z^w X^v` over `𝔽_{2^s}` (Eq. (59)). -/
theorem qXVec_qZVec_comm {s n : ℕ} (v w : Fin n → GF2 s) :
    qXVec v * qZVec w =
      qPhaseGen (∑ i, gf2Trace s (v i * w i)) • (qZVec w * qXVec v) := by
  ext x y
  have hmulXZ : (qXVec v * qZVec w) x y =
      if x = y + v then qPhaseGen (∑ i, gf2Trace s (w i * y i)) else 0 := by
    simp [qXVec, qZVec, Matrix.mul_diagonal]
  have hmulZX : (qZVec w * qXVec v) x y =
      if x = y + v then qPhaseGen (∑ i, gf2Trace s (w i * x i)) else 0 := by
    simp [qXVec, qZVec, Matrix.diagonal_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, hmulXZ, hmulZX]
  by_cases h : x = y + v
  · simp only [h, ↓reduceIte]
    have hsum : ∑ i, gf2Trace s (w i * (y + v) i) =
        (∑ i, gf2Trace s (w i * y i)) + ∑ i, gf2Trace s (v i * w i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.add_apply, mul_add, mul_comm (w i) (v i)]
      exact map_add (Algebra.trace (ZMod 2) (GF2 s)) _ _
    rw [hsum, qPhaseGen_add, ← mul_assoc, mul_comm (qPhaseGen (∑ i, gf2Trace s (v i * w i))),
      mul_assoc, qPhaseGen_mul_self, mul_one]
  · simp [h]

private def rVecGen {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) (u : Fin k → GF2 s) :
    Fin n → GF2 s :=
  fun i => ∑ a, u a * D.G (Fin.castLE D.hk a) i

private theorem mem_cssCosetGen_iff {s m n k : ℕ} (D : TriorthogonalMatrix s m n k)
    (u : Fin k → GF2 s) (x : Fin n → GF2 s) :
    x ∈ cssCosetGen D u ↔ x + rVecGen D u ∈ spanG0 D := by
  constructor
  · rintro ⟨g, hg, hxg⟩
    have hfun : x + rVecGen D u = g := by
      ext i
      have h2 : x i = rVecGen D u i + g i := (congrFun hxg i).symm
      simp only [Pi.add_apply, h2]
      calc rVecGen D u i + g i + rVecGen D u i
          = g i + (rVecGen D u i + rVecGen D u i) := by abel
        _ = g i := by rw [gf2_add_self, add_zero]
    rwa [hfun]
  · intro h
    refine ⟨x + rVecGen D u, h, ?_⟩
    ext i
    simp only [Pi.add_apply, rVecGen]
    calc (∑ a, u a * D.G (Fin.castLE D.hk a) i) + (x i + ∑ a, u a * D.G (Fin.castLE D.hk a) i)
        = x i + ((∑ a, u a * D.G (Fin.castLE D.hk a) i) + ∑ a, u a * D.G (Fin.castLE D.hk a) i) := by
          abel
      _ = x i := by rw [gf2_add_self, add_zero]

/-- **Claim 3.2.3 (arXiv:2408.07764v2, p. 27, Eqs. (159)–(163))** for ALL `q = 2^s`:
`X̄_a^β = X^{β g^a}` and `Z̄_a^γ = Z^{γ ĝ^a}` commute with all stabilizers, satisfy
the logical Pauli commutation relation `X̄_a^β Z̄_b^γ = (-1)^{tr(βγ) δ_{ab}} Z̄_b^γ X̄_a^β`,
AND act on logical basis states `|ū⟩` as logical `X^β` and `Z^γ` on the `a`-th qudit. -/
theorem claim_3_2_3_general {s m n k : ℕ} (D : TriorthogonalMatrix s m n k)
    (a b : Fin k) (β γ : GF2 s) :
    (∀ w ∈ dualCodeGen (spanG D),
      qXVec (β • D.G (Fin.castLE D.hk a)) * qZVec w =
        qZVec w * qXVec (β • D.G (Fin.castLE D.hk a))) ∧
    (∀ v ∈ spanG0 D,
      qZVec (γ • gHatGen D a) * qXVec v =
        qXVec v * qZVec (γ • gHatGen D a)) ∧
    (qXVec (β • D.G (Fin.castLE D.hk a)) * qZVec (γ • gHatGen D b) =
      qPhaseGen (gf2Trace s (β * γ) * if a = b then 1 else 0) •
        (qZVec (γ • gHatGen D b) * qXVec (β • D.G (Fin.castLE D.hk a)))) ∧
    (∀ u : Fin k → GF2 s,
      qXVec (β • D.G (Fin.castLE D.hk a)) *ᵥ cssCodewordGen D u =
        cssCodewordGen D (Function.update u a (u a + β))) ∧
    (∀ u : Fin k → GF2 s,
      qZVec (γ • gHatGen D a) *ᵥ cssCodewordGen D u =
        qPhaseGen (gf2Trace s (γ * u a)) • cssCodewordGen D u) := by
  have htr_sum : ∀ f : Fin n → GF2 s, ∑ i, gf2Trace s (f i) = gf2Trace s (∑ i, f i) := fun f =>
    (map_sum (Algebra.trace (ZMod 2) (GF2 s)) f Finset.univ).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hphase : ∑ i, gf2Trace s ((β • D.G (Fin.castLE D.hk a)) i * w i) = 0 := by
      rw [htr_sum]
      have hsum : ∑ i, (β • D.G (Fin.castLE D.hk a)) i * w i =
          β * ∑ i, D.G (Fin.castLE D.hk a) i * w i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
      rw [hsum, (mem_dualCodeGen_iff _ _).mp hw _ (Submodule.subset_span ⟨Fin.castLE D.hk a, rfl⟩),
        mul_zero]
      exact map_zero (Algebra.trace (ZMod 2) (GF2 s))
    rw [qXVec_qZVec_comm, hphase, qPhaseGen_zero, one_smul]
  · intro v hv
    have hphase : ∑ i, gf2Trace s (v i * (γ • gHatGen D a) i) = 0 := by
      rw [htr_sum]
      have hsum : ∑ i, v i * (γ • gHatGen D a) i =
          (γ * (D.τ a)⁻¹) * ∑ i, D.σ i * D.G (Fin.castLE D.hk a) i * v i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [gHatGen]; ring
      rw [hsum, sigma_pair_g0 D a hv, mul_zero]
      exact map_zero (Algebra.trace (ZMod 2) (GF2 s))
    have hc := qXVec_qZVec_comm v (γ • gHatGen D a)
    rw [hphase, qPhaseGen_zero, one_smul] at hc
    exact hc.symm
  · have hphase : ∑ i, gf2Trace s ((β • D.G (Fin.castLE D.hk a)) i * (γ • gHatGen D b) i) =
        gf2Trace s (β * γ) * (if a = b then 1 else 0) := by
      rw [htr_sum]
      have hsum : ∑ i, (β • D.G (Fin.castLE D.hk a)) i * (γ • gHatGen D b) i =
          (β * γ * (D.τ b)⁻¹) *
            ∑ i, D.σ i * D.G (Fin.castLE D.hk b) i * D.G (Fin.castLE D.hk a) i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [gHatGen]; ring
      rw [hsum, triPairGen_rows D a b]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, mul_one]
        rw [mul_assoc, inv_mul_cancel₀ (D.hτ b), mul_one]
      · simp only [hab, ↓reduceIte, mul_zero]
        exact map_zero (Algebra.trace (ZMod 2) (GF2 s))
    rw [qXVec_qZVec_comm, hphase]
  · intro u
    ext x
    rw [qXVec_mulVec]
    have hrup : rVecGen D (Function.update u a (u a + β)) =
        rVecGen D u + β • D.G (Fin.castLE D.hk a) := by
      ext i
      simp only [rVecGen, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ (fun j => u j * D.G (Fin.castLE D.hk j) i) (Finset.mem_univ a)]
      have hrest : ∑ j ∈ Finset.univ.erase a,
          Function.update u a (u a + β) j * D.G (Fin.castLE D.hk j) i =
          ∑ j ∈ Finset.univ.erase a, u j * D.G (Fin.castLE D.hk j) i :=
        Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Function.update_self, hrest]
      ring
    have hiff : x + β • D.G (Fin.castLE D.hk a) ∈ cssCosetGen D u ↔
        x ∈ cssCosetGen D (Function.update u a (u a + β)) := by
      rw [mem_cssCosetGen_iff, mem_cssCosetGen_iff, hrup]
      have heq : x + β • D.G (Fin.castLE D.hk a) + rVecGen D u =
          x + (rVecGen D u + β • D.G (Fin.castLE D.hk a)) := by abel
      rw [heq]
    unfold cssCodewordGen
    by_cases hx : x ∈ cssCosetGen D (Function.update u a (u a + β))
    · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (fun hc => hx (hiff.mp hc)), Set.indicator_of_notMem hx]
  · intro u
    ext x
    rw [qZVec_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ cssCosetGen D u
    · obtain ⟨g, hg0, hxg⟩ := hx
      have hdot : ∑ i, (γ • gHatGen D a) i * x i = γ * u a := by
        have hxcoord : ∀ i, x i = rVecGen D u i + g i := fun i => (congrFun hxg i).symm
        calc ∑ i, (γ • gHatGen D a) i * x i
            = (γ * (D.τ a)⁻¹) *
                ((∑ i, D.σ i * D.G (Fin.castLE D.hk a) i * rVecGen D u i) +
                 (∑ i, D.σ i * D.G (Fin.castLE D.hk a) i * g i)) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Pi.smul_apply, smul_eq_mul, gHatGen, hxcoord i]
              ring
          _ = (γ * (D.τ a)⁻¹) * (u a * D.τ a + 0) := by
              dsimp only [rVecGen]
              rw [sigma_pair_g1 D a u, sigma_pair_g0 D a hg0]
          _ = γ * u a := by
              rw [add_zero]
              calc (γ * (D.τ a)⁻¹) * (u a * D.τ a)
                  = γ * u a * ((D.τ a)⁻¹ * D.τ a) := by ring
                _ = γ * u a := by rw [inv_mul_cancel₀ (D.hτ a), mul_one]
      rw [htr_sum, hdot]
    · unfold cssCodewordGen
      rw [Set.indicator_of_notMem hx, mul_zero, mul_zero]

/-! ## Codespace dimension `q^k` (Encodes `k`, c004) for ALL `q = 2^s` -/

private noncomputable def toDualMapGen {s n : ℕ} (S : Submodule (GF2 s) (Fin n → GF2 s)) :
    (Fin n → GF2 s) →ₗ[GF2 s] (S →ₗ[GF2 s] GF2 s) where
  toFun y := (dotLinGen y).comp (Submodule.subtype S)
  map_add' y z := by
    ext v
    show (∑ i, (y i + z i) * (v : Fin n → GF2 s) i) =
      (∑ i, y i * (v : Fin n → GF2 s) i) + ∑ i, z i * (v : Fin n → GF2 s) i
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  map_smul' c y := by
    ext v
    show (∑ i, c * y i * (v : Fin n → GF2 s) i) = c * ∑ i, y i * (v : Fin n → GF2 s) i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem dual_dual_eq_gen {s n : ℕ} (S : Submodule (GF2 s) (Fin n → GF2 s)) :
    dualCodeGen (dualCodeGen S) = S := by
  have hker : ∀ T : Submodule (GF2 s) (Fin n → GF2 s),
      LinearMap.ker (toDualMapGen T) = dualCodeGen T := fun T => by
    ext y
    rw [LinearMap.mem_ker, mem_dualCodeGen_iff]
    constructor
    · intro h x hx
      have h1 := congrArg (fun (φ : T →ₗ[GF2 s] GF2 s) => φ ⟨x, hx⟩) h
      change ∑ i, y i * x i = 0 at h1
      simpa [mul_comm] using h1
    · intro h
      ext ⟨x, hx⟩
      change ∑ i, y i * x i = 0
      simpa [mul_comm] using h x hx
  have hsurj : ∀ T : Submodule (GF2 s) (Fin n → GF2 s),
      Function.Surjective (toDualMapGen T) := fun T φ => by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend φ
    refine ⟨fun i => g (fun j => if i = j then 1 else 0), ?_⟩
    ext v
    have hexp : (v : Fin n → GF2 s) =
        ∑ i, (v : Fin n → GF2 s) i • (fun j => if i = j then (1 : GF2 s) else 0) :=
      pi_eq_sum_univ (v : Fin n → GF2 s)
    change ∑ i, g (fun j => if i = j then 1 else 0) * (v : Fin n → GF2 s) i = φ v
    have hL : ∑ i, g (fun j => if i = j then 1 else 0) * (v : Fin n → GF2 s) i =
        g (v : Fin n → GF2 s) := by
      conv_rhs => rw [hexp, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    rw [hL]
    exact LinearMap.congr_fun hg v
  have hfinrank : ∀ T : Submodule (GF2 s) (Fin n → GF2 s),
      Module.finrank (GF2 s) ↥T + Module.finrank (GF2 s) (dualCodeGen T) = n := fun T => by
    have h := LinearMap.finrank_range_add_finrank_ker (toDualMapGen T)
    rw [Module.finrank_fin_fun, hker T, LinearMap.range_eq_top.mpr (hsurj T),
      finrank_top, Subspace.dual_finrank_eq] at h
    exact h
  have hle : S ≤ dualCodeGen (dualCodeGen S) := fun x hx =>
    (mem_dualCodeGen_iff _ _).mpr fun y hy => by
      simpa [mul_comm] using (mem_dualCodeGen_iff _ _).mp hy x hx
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 := hfinrank S
  have h2 := hfinrank (dualCodeGen S)
  omega

private theorem mem_cssCodespaceGen_iff {s m n k : ℕ} (D : TriorthogonalMatrix s m n k)
    (ψ : (Fin n → GF2 s) → ℂ) :
    ψ ∈ cssCodespaceGen D ↔
      (∀ v ∈ spanG0 D, qXVec v *ᵥ ψ = ψ) ∧
      (∀ w ∈ dualCodeGen (spanG D), qZVec w *ᵥ ψ = ψ) := by
  simp only [cssCodespaceGen, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  exact ⟨fun h => ⟨fun v hv => sub_eq_zero.mp (h.1 v hv), fun w hw => sub_eq_zero.mp (h.2 w hw)⟩,
    fun h => ⟨fun v hv => sub_eq_zero.mpr (h.1 v hv), fun w hw => sub_eq_zero.mpr (h.2 w hw)⟩⟩

private theorem cssCosetGen_unique {s m n k : ℕ} (D : TriorthogonalMatrix s m n k)
    {x : Fin n → GF2 s} {u u' : Fin k → GF2 s}
    (h : x ∈ cssCosetGen D u) (h' : x ∈ cssCosetGen D u') : u = u' := by
  have h1 := (mem_cssCosetGen_iff D u x).mp h
  have h2 := (mem_cssCosetGen_iff D u' x).mp h'
  have hsum : rVecGen D u + rVecGen D u' ∈ spanG0 D := by
    have heq : (x + rVecGen D u) + (x + rVecGen D u') = rVecGen D u + rVecGen D u' := by
      ext i
      simp only [Pi.add_apply]
      calc x i + rVecGen D u i + (x i + rVecGen D u' i)
          = (x i + x i) + (rVecGen D u i + rVecGen D u' i) := by abel
        _ = rVecGen D u i + rVecGen D u' i := by rw [gf2_add_self, zero_add]
    rw [← heq]
    exact Submodule.add_mem _ h1 h2
  have hmem1 : rVecGen D u + rVecGen D u' ∈ spanG1 D :=
    Submodule.add_mem _
      ((mem_spanG1_iff D _).mpr ⟨u, fun _ => rfl⟩)
      ((mem_spanG1_iff D _).mpr ⟨u', fun _ => rfl⟩)
  have h0 : rVecGen D u + rVecGen D u' = 0 := by
    have hinf : rVecGen D u + rVecGen D u' ∈ spanG1 D ⊓ spanG0 D := ⟨hmem1, hsum⟩
    rw [(lemma_3_2_1_general D).2, Submodule.mem_bot] at hinf
    exact hinf
  have hlin : ∑ a, (u a + u' a) • D.G (Fin.castLE D.hk a) = 0 := by
    ext i
    have hi := congrFun h0 i
    simp only [Pi.add_apply, rVecGen, Pi.zero_apply] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    calc ∑ a, (u a + u' a) * D.G (Fin.castLE D.hk a) i
        = (∑ a, u a * D.G (Fin.castLE D.hk a) i) + ∑ a, u' a * D.G (Fin.castLE D.hk a) i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := hi
  have hu := Fintype.linearIndependent_iff.mp (lemma_3_2_1_general D).1 _ hlin
  ext a
  have ha := hu a
  calc u a = u a + (u' a + u' a) := by rw [gf2_add_self, add_zero]
    _ = (u a + u' a) + u' a := by abel
    _ = u' a := by rw [ha, zero_add]

/-- The CSS codespace equals the complex span of the logical codewords `{|ū⟩}`,
which are linearly independent. -/
theorem cssCodespaceGen_eq_span_and_indep {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) :
    cssCodespaceGen D = Submodule.span ℂ (Set.range (cssCodewordGen D)) ∧
    LinearIndependent ℂ (cssCodewordGen D) := by
  have hcw_mem : ∀ u, cssCodewordGen D u ∈ cssCodespaceGen D := by
    intro u
    rw [mem_cssCodespaceGen_iff]
    constructor
    · intro v hv
      ext x
      rw [qXVec_mulVec]
      have hiff : x + v ∈ cssCosetGen D u ↔ x ∈ cssCosetGen D u := by
        rw [mem_cssCosetGen_iff, mem_cssCosetGen_iff]
        have hcomm : x + v + rVecGen D u = (x + rVecGen D u) + v := by abel
        rw [hcomm]
        constructor
        · intro h
          have h2 := Submodule.add_mem _ h hv
          have hcancel : (x + rVecGen D u) + v + v = x + rVecGen D u := by
            ext i; simp [add_assoc, gf2_add_self]
          rwa [hcancel] at h2
        · intro h
          exact Submodule.add_mem _ h hv
      unfold cssCodewordGen
      by_cases hx : x ∈ cssCosetGen D u
      · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem (fun hc => hx (hiff.mp hc)), Set.indicator_of_notMem hx]
    · intro w hw
      ext x
      rw [qZVec_mulVec]
      by_cases hx : x ∈ cssCosetGen D u
      · obtain ⟨g, hg0, hxg⟩ := hx
        have hxG : x ∈ spanG D := by
          rw [spanG_eq_sup]
          refine Submodule.mem_sup.mpr ⟨rVecGen D u, (mem_spanG1_iff D _).mpr ⟨u, fun _ => rfl⟩,
            g, hg0, hxg⟩
        have hdot : ∑ i, w i * x i = 0 := by
          simpa [mul_comm] using (mem_dualCodeGen_iff _ _).mp hw x hxG
        have hph : ∑ i, gf2Trace s (w i * x i) = 0 := by
          unfold gf2Trace
          rw [← map_sum (Algebra.trace (ZMod 2) (GF2 s)), hdot]
          exact map_zero (Algebra.trace (ZMod 2) (GF2 s))
        rw [hph, qPhaseGen_zero, one_mul]
      · unfold cssCodewordGen
        rw [Set.indicator_of_notMem hx, mul_zero]
  have hr_mem : ∀ u, rVecGen D u ∈ cssCosetGen D u := fun u => by
    rw [mem_cssCosetGen_iff]
    have hz : rVecGen D u + rVecGen D u = 0 := by ext i; exact gf2_add_self _
    rw [hz]
    exact Submodule.zero_mem _
  constructor
  · apply le_antisymm
    · intro ψ hψ
      obtain ⟨hX, hZ⟩ := (mem_cssCodespaceGen_iff D ψ).mp hψ
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun u => ψ (rVecGen D u), ?_⟩
      ext x
      rw [Finset.sum_apply]
      by_cases hx : x ∈ spanG D
      · rw [spanG_eq_sup] at hx
        obtain ⟨g1, hg1, g0, hg0, hfg⟩ := Submodule.mem_sup.mp hx
        obtain ⟨u, hu⟩ := (mem_spanG1_iff D g1).mp hg1
        have hru : rVecGen D u = g1 := funext fun i => (hu i).symm
        have hxu : x ∈ cssCosetGen D u := ⟨g0, hg0, by rw [← hfg, ← hru]; rfl⟩
        have hx_r : x + rVecGen D u ∈ spanG0 D := (mem_cssCosetGen_iff D u x).mp hxu
        have hψr : ψ (rVecGen D u) = ψ x := by
          have hv := congrFun (hX (x + rVecGen D u) hx_r) x
          rw [qXVec_mulVec] at hv
          have hsimp : x + (x + rVecGen D u) = rVecGen D u := by
            ext i; simp only [Pi.add_apply]; rw [← add_assoc, gf2_add_self, zero_add]
          rwa [hsimp] at hv
        rw [Finset.sum_eq_single u]
        · simp [cssCodewordGen, Set.indicator_of_mem hxu, hψr]
        · intro u' _ hu'
          simp [cssCodewordGen,
            Set.indicator_of_notMem (fun hc => hu' (cssCosetGen_unique D hc hxu))]
        · intro h; exact absurd (Finset.mem_univ u) h
      · -- `x ∉ spanG D`, so `ψ x = 0` and `x` lies in no coset.
        have hψ0 : ψ x = 0 := by
          obtain ⟨t₀, ht₀⟩ := gf2Trace_surjective s 1
          have hnd : x ∉ dualCodeGen (dualCodeGen (spanG D)) := by
            rwa [dual_dual_eq_gen]
          obtain ⟨y, hy, hne⟩ : ∃ y ∈ dualCodeGen (spanG D), ∑ i, y i * x i ≠ 0 := by
            by_contra hcon
            push Not at hcon
            exact hnd ((mem_dualCodeGen_iff _ _).mpr hcon)
          let w := ((∑ i, y i * x i)⁻¹ * t₀) • y
          have hw : w ∈ dualCodeGen (spanG D) := Submodule.smul_mem _ _ hy
          have hval := congrFun (hZ w hw) x
          rw [qZVec_mulVec] at hval
          have hph : ∑ i, gf2Trace s (w i * x i) = 1 := by
            unfold gf2Trace
            rw [← map_sum (Algebra.trace (ZMod 2) (GF2 s))]
            have hsum : ∑ i, w i * x i = t₀ := by
              have h1 : ∑ i, w i * x i = ((∑ i, y i * x i)⁻¹ * t₀) * ∑ i, y i * x i := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by simp [w]; ring
              rw [h1, mul_assoc, mul_comm t₀, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
            rw [hsum]
            exact ht₀
          rw [hph, qPhaseGen_one] at hval
          have h2 : (2 : ℂ) * ψ x = 0 := by linear_combination -hval
          exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
        rw [hψ0]
        refine Finset.sum_eq_zero fun u _ => ?_
        have hnot : x ∉ cssCosetGen D u := by
          rintro ⟨g, hg0, hxg⟩
          apply hx
          rw [spanG_eq_sup]
          exact Submodule.mem_sup.mpr ⟨rVecGen D u, (mem_spanG1_iff D _).mpr ⟨u, fun _ => rfl⟩,
            g, hg0, hxg⟩
        simp [cssCodewordGen, Set.indicator_of_notMem hnot]
    · rw [Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      exact hcw_mem u
  · rw [Fintype.linearIndependent_iff]
    intro c hc u₀
    have hv := congrFun hc (rVecGen D u₀)
    rw [Finset.sum_apply, Finset.sum_eq_single u₀] at hv
    · simpa [cssCodewordGen, Set.indicator_of_mem (hr_mem u₀)] using hv
    · intro u _ hu
      simp [cssCodewordGen,
        Set.indicator_of_notMem (fun hc' => hu (cssCosetGen_unique D hc' (hr_mem u₀)))]
    · intro h; exact absurd (Finset.mem_univ u₀) h

/-- **Encoded qudit count (arXiv:2408.07764v2, §3.2, pp. 25–26, c004)** for ALL `q = 2^s`:
`CSS(X, 𝒢₀; Z, 𝒢^⊥)` has complex dimension `(2^s)^k`, encoding exactly `k` logical
qudits of dimension `q = 2^s`. -/
theorem css_encodes_k_general {s m n k : ℕ} (hs : 0 < s) (D : TriorthogonalMatrix s m n k) :
    Module.finrank ℂ (cssCodespaceGen D) = (2 ^ s) ^ k := by
  have hsp := cssCodespaceGen_eq_span_and_indep D
  rw [hsp.1, finrank_span_eq_card hsp.2, Fintype.card_pi, Finset.prod_const,
    card_GF2 s hs, Finset.card_univ, Fintype.card_fin]

/-- **Lemma 3.2.2 (arXiv:2408.07764v2, pp. 27–28, Eqs. (164)–(175), c008)** for ALL `s ≥ 1`:
1. On every encoded computational basis state `|ū⟩`, `(U_1^{(7)})^{⊗n} |ū⟩ = exp(iπ tr(∑_a u_a^7)) |ū⟩`.
2. Consequently, on EVERY code state `ψ = ∑_u c_u |ū⟩ ∈ CSS(X, 𝒢₀; Z, 𝒢^⊥)`,
   `(U_1^{(7)})^{⊗n}` acts identically to the encoded transversal gate `(U_1^{(7)})^{⊗k}`. -/
theorem lemma_3_2_2_general {s m n k : ℕ} (D : TriorthogonalMatrix s m n k) :
    (∀ u : Fin k → GF2 s,
      qU1SeventhTensor s n *ᵥ cssCodewordGen D u =
        Complex.exp (Complex.I * Real.pi * ((gf2Trace s (∑ a, u a ^ 7)).val : ℝ)) •
          cssCodewordGen D u) ∧
    (∀ c : (Fin k → GF2 s) → ℂ,
      qU1SeventhTensor s n *ᵥ (∑ u, c u • cssCodewordGen D u) =
        ∑ u, (c u * (∏ a : Fin k,
          Complex.exp (Complex.I * Real.pi * ((gf2Trace s (u a ^ 7)).val : ℝ)))) •
            cssCodewordGen D u) := by
  have hexp_prod : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → GF2 s),
      (∏ j : ι, Complex.exp (Complex.I * Real.pi * ((gf2Trace s (f j)).val : ℝ))) =
        Complex.exp (Complex.I * Real.pi * ((gf2Trace s (∑ j, f j)).val : ℝ)) := by
    intro ι _ _ f
    simp_rw [expIpi_eq_qPhaseGen]
    unfold gf2Trace
    rw [map_sum (Algebra.trace (ZMod 2) (GF2 s))]
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp [qPhaseGen_zero]
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, qPhaseGen_add, ih]
  have hbasis : ∀ u : Fin k → GF2 s,
      qU1SeventhTensor s n *ᵥ cssCodewordGen D u =
        Complex.exp (Complex.I * Real.pi * ((gf2Trace s (∑ a, u a ^ 7)).val : ℝ)) •
          cssCodewordGen D u := by
    intro u
    ext x
    rw [qU1SeventhTensor, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ cssCosetGen D u
    · obtain ⟨g, hg0, hxg⟩ := hx
      obtain ⟨d, hd⟩ := (mem_spanG0_iff D g).mp hg0
      -- Express `x i = ∑_{t : Fin m} v_t * G_{t, i}` with `v_t = u_t` for `t < k`.
      let v : Fin m → GF2 s := fun t =>
        if ht : (t : ℕ) < k then u ⟨(t : ℕ), ht⟩
        else d ⟨(t : ℕ) - k, by have := t.isLt; omega⟩
      have hx_lin : ∀ i, x i = ∑ t : Fin m, v t * D.G t i := by
        intro i
        have h1 : x i = (∑ a : Fin k, u a * D.G (Fin.castLE D.hk a) i) +
            ∑ a' : Fin (m - k), d a' * g0Row D a' i := by
          have hxi := congrFun hxg.symm i
          dsimp only at hxi
          rw [hxi, hd i]
        rw [h1]
        -- Split `Fin m` via `Fin.cast (k + (m - k) = m)` and `finSumFinEquiv`.
        let e : Fin k ⊕ Fin (m - k) ≃ Fin m :=
          finSumFinEquiv.trans (finCongr (by have := D.hk; omega))
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => ?_
          have hval : (e (Sum.inl a) : ℕ) = (a : ℕ) := by
            simp [e, finSumFinEquiv_apply_left]
          have hlt : (e (Sum.inl a) : ℕ) < k := by rw [hval]; exact a.isLt
          have hveq : v (e (Sum.inl a)) = u a := by
            simp only [v, hlt, ↓reduceDIte]
            exact congrArg u (Fin.ext hval)
          have hg : D.G (e (Sum.inl a)) i = D.G (Fin.castLE D.hk a) i :=
            congrArg (fun r => D.G r i) (Fin.ext hval)
          rw [hveq, hg]
        · refine Finset.sum_congr rfl fun a' _ => ?_
          have hval : (e (Sum.inr a') : ℕ) = k + (a' : ℕ) := by
            simp [e, finSumFinEquiv_apply_right]
          have hnot : ¬ (e (Sum.inr a') : ℕ) < k := by rw [hval]; omega
          have hveq : v (e (Sum.inr a')) = d a' := by
            simp only [v, hnot, ↓reduceDIte]
            exact congrArg d (Fin.ext (show (e (Sum.inr a') : ℕ) - k = (a' : ℕ) by rw [hval]; omega))
          have hg : D.G (e (Sum.inr a')) i = g0Row D a' i := rfl
          rw [hveq, hg]
      -- Compute `∑_i (x i)^7 = ∑_a (u a)^7` via `sum_pow_seven_triple_char2` and `D.triTriple`.
      have hsum7 : ∑ i : Fin n, x i ^ 7 = ∑ a : Fin k, u a ^ 7 := by
        have hstep : ∀ i : Fin n, x i ^ 7 =
            ∑ t₁ : Fin m, ∑ t₂ : Fin m, ∑ t₃ : Fin m,
              (v t₁ ^ 4 * v t₂ ^ 2 * v t₃) * (D.G t₁ i ^ 4 * D.G t₂ i ^ 2 * D.G t₃ i) := by
          intro i
          rw [hx_lin i, sum_pow_seven_triple_char2]
          refine Finset.sum_congr rfl fun t₁ _ =>
            Finset.sum_congr rfl fun t₂ _ =>
              Finset.sum_congr rfl fun t₃ _ => by ring
        rw [Finset.sum_congr rfl fun i _ => hstep i]
        rw [Finset.sum_comm]
        have hswap : ∀ t₁ : Fin m,
            (∑ i : Fin n, ∑ t₂ : Fin m, ∑ t₃ : Fin m,
              (v t₁ ^ 4 * v t₂ ^ 2 * v t₃) * (D.G t₁ i ^ 4 * D.G t₂ i ^ 2 * D.G t₃ i)) =
            ∑ t₂ : Fin m, ∑ t₃ : Fin m,
              (v t₁ ^ 4 * v t₂ ^ 2 * v t₃) * ∑ i : Fin n, D.G t₁ i ^ 4 * D.G t₂ i ^ 2 * D.G t₃ i := by
          intro t₁
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t₃ _ => ?_
          rw [← Finset.mul_sum]
        rw [Finset.sum_congr rfl fun t₁ _ => hswap t₁]
        have htri_apply : (∑ t₁ : Fin m, ∑ t₂ : Fin m, ∑ t₃ : Fin m,
              (v t₁ ^ 4 * v t₂ ^ 2 * v t₃) * ∑ i : Fin n, D.G t₁ i ^ 4 * D.G t₂ i ^ 2 * D.G t₃ i) =
            ∑ t₁ : Fin m, ∑ t₂ : Fin m, ∑ t₃ : Fin m,
              (v t₁ ^ 4 * v t₂ ^ 2 * v t₃) *
                if (t₁ : ℕ) = (t₂ : ℕ) ∧ (t₂ : ℕ) = (t₃ : ℕ) ∧ (t₁ : ℕ) < k then 1 else 0 :=
          Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ =>
            Finset.sum_congr rfl fun t₃ _ => by rw [D.triTriple]
        rw [htri_apply]
        have hcollapse :
            (∑ t₁ : Fin m, ∑ t₂ : Fin m, ∑ t₃ : Fin m,
              (v t₁ ^ 4 * v t₂ ^ 2 * v t₃) *
                if (t₁ : ℕ) = (t₂ : ℕ) ∧ (t₂ : ℕ) = (t₃ : ℕ) ∧ (t₁ : ℕ) < k then 1 else 0) =
            ∑ t₁ : Fin m, if (t₁ : ℕ) < k then v t₁ ^ 7 else 0 := by
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          by_cases ht : (t₁ : ℕ) < k
          · simp only [ht, ↓reduceIte]
            rw [Finset.sum_eq_single t₁]
            · rw [Finset.sum_eq_single t₁]
              · simp only [and_self, ↓reduceIte]; ring
              · intro t₃ _ h3
                have hne : (t₁ : ℕ) ≠ (t₃ : ℕ) := fun h => h3 (Fin.val_inj.mp h.symm)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro t₂ _ h2
              refine Finset.sum_eq_zero fun t₃ _ => ?_
              have hne : (t₁ : ℕ) ≠ (t₂ : ℕ) := fun h => h2 (Fin.val_inj.mp h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [ht, ↓reduceIte]
            refine Finset.sum_eq_zero fun t₂ _ => Finset.sum_eq_zero fun t₃ _ => ?_
            simp
        rw [hcollapse]
        let e : Fin k ⊕ Fin (m - k) ≃ Fin m :=
          finSumFinEquiv.trans (finCongr (by have := D.hk; omega))
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
        have hright : ∑ a' : Fin (m - k),
            (if (e (Sum.inr a') : ℕ) < k then v (e (Sum.inr a')) ^ 7 else 0) = 0 := by
          refine Finset.sum_eq_zero fun a' _ => ?_
          have hval : (e (Sum.inr a') : ℕ) = k + (a' : ℕ) := by
            simp [e, finSumFinEquiv_apply_right]
          have hnot : ¬ (e (Sum.inr a') : ℕ) < k := by rw [hval]; omega
          simp [hnot]
        rw [hright, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hval : (e (Sum.inl a) : ℕ) = (a : ℕ) := by simp [e, finSumFinEquiv_apply_left]
        have hlt : (e (Sum.inl a) : ℕ) < k := by rw [hval]; exact a.isLt
        have hveq : v (e (Sum.inl a)) = u a := by
          simp only [v, hlt, ↓reduceDIte]
          exact congrArg u (Fin.ext hval)
        simp [hlt, hveq]
      rw [hexp_prod (fun j => x j ^ 7), hsum7]
    · unfold cssCodewordGen
      rw [Set.indicator_of_notMem hx, mul_zero, mul_zero]
  refine ⟨hbasis, fun c => ?_⟩
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.mulVec_smul, hbasis u, smul_smul, hexp_prod (fun a => u a ^ 7), mul_comm]

/-! ## Section 5.2 Puncturing to Triorthogonal Matrix (c009) over ALL `𝔽_{2^s}` -/

/-- Standard-form generator matrix `G̃ = [[I_k, G₁], [0, G₀]]` over `𝔽_{2^s}`. -/
def stdGenMatrix {s k m' n : ℕ} (G₁ : Matrix (Fin k) (Fin n) (GF2 s))
    (G₀ : Matrix (Fin m') (Fin n) (GF2 s)) :
    Matrix (Fin k ⊕ Fin m') (Fin k ⊕ Fin n) (GF2 s) :=
  Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) (GF2 s)) G₁ 0 G₀

/-- Punctured matrix `G = [[G₁], [G₀]]` over `𝔽_{2^s}`. -/
def puncturedMatrix {s k m' n : ℕ} (G₁ : Matrix (Fin k) (Fin n) (GF2 s))
    (G₀ : Matrix (Fin m') (Fin n) (GF2 s)) :
    Matrix (Fin (k + m')) (Fin n) (GF2 s) :=
  (stdGenMatrix G₁ G₀).submatrix finSumFinEquiv.symm Sum.inr

/-- **Section 5.2 Puncturing (arXiv:2408.07764v2, pp. 42–43, Eqs. (257)–(260), c009)**
for ALL `q = 2^s`: puncturing a standard-form generator `G̃ = [[I_k, G₁], [0, G₀]]`
whose rowspace is sevenfold-orthogonal and `w^5`-pair-orthogonal yields a
`TriorthogonalMatrix` with `σ_i = w_{k+i}^5` and `τ_a = w_a^5`. -/
noncomputable def puncture_triorthogonal_general {s k m' n : ℕ}
    (G₁ : Matrix (Fin k) (Fin n) (GF2 s)) (G₀ : Matrix (Fin m') (Fin n) (GF2 s))
    (w : Fin k ⊕ Fin n → GF2 s) (hw : ∀ j, w j ≠ 0)
    (h7 : ∀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ : Fin k ⊕ Fin n → GF2 s,
      y₁ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) → y₂ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
      y₃ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) → y₄ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
      y₅ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) → y₆ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
      y₇ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
        ∑ i, y₁ i * y₂ i * y₃ i * y₄ i * y₅ i * y₆ i * y₇ i = 0)
    (h5 : ∀ y₁ y₂ : Fin k ⊕ Fin n → GF2 s,
      y₁ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) → y₂ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
        ∑ i, (w i) ^ 5 * y₁ i * y₂ i = 0) :
    TriorthogonalMatrix s (k + m') n k where
  hk := Nat.le_add_right k m'
  G := puncturedMatrix G₁ G₀
  σ := fun i => (w (Sum.inr i)) ^ 5
  τ := fun a => (w (Sum.inl a)) ^ 5
  hσ := fun i => pow_ne_zero 5 (hw (Sum.inr i))
  hτ := fun a => pow_ne_zero 5 (hw (Sum.inl a))
  triTriple := by
    intro a b c
    have hrow : ∀ t, stdGenMatrix G₁ G₀ t ∈ rowSpaceGen (stdGenMatrix G₁ G₀) :=
      fun t => Submodule.subset_span ⟨t, rfl⟩
    let t₁ := finSumFinEquiv.symm a
    let t₂ := finSumFinEquiv.symm b
    let t₃ := finSumFinEquiv.symm c
    have hfull := h7 (stdGenMatrix G₁ G₀ t₁) (stdGenMatrix G₁ G₀ t₁)
      (stdGenMatrix G₁ G₀ t₁) (stdGenMatrix G₁ G₀ t₁) (stdGenMatrix G₁ G₀ t₂)
      (stdGenMatrix G₁ G₀ t₂) (stdGenMatrix G₁ G₀ t₃)
      (hrow t₁) (hrow t₁) (hrow t₁) (hrow t₁) (hrow t₂) (hrow t₂) (hrow t₃)
    rw [Fintype.sum_sum_type] at hfull
    have hpow : ∀ x, stdGenMatrix G₁ G₀ t₁ x * stdGenMatrix G₁ G₀ t₁ x *
        stdGenMatrix G₁ G₀ t₁ x * stdGenMatrix G₁ G₀ t₁ x * stdGenMatrix G₁ G₀ t₂ x *
        stdGenMatrix G₁ G₀ t₂ x * stdGenMatrix G₁ G₀ t₃ x =
        stdGenMatrix G₁ G₀ t₁ x ^ 4 * stdGenMatrix G₁ G₀ t₂ x ^ 2 * stdGenMatrix G₁ G₀ t₃ x :=
      fun _ => by ring
    simp_rw [hpow] at hfull
    have hsplit : (∑ i : Fin n, puncturedMatrix G₁ G₀ a i ^ 4 * puncturedMatrix G₁ G₀ b i ^ 2 *
        puncturedMatrix G₁ G₀ c i) =
      ∑ j : Fin k, stdGenMatrix G₁ G₀ t₁ (Sum.inl j) ^ 4 *
        stdGenMatrix G₁ G₀ t₂ (Sum.inl j) ^ 2 * stdGenMatrix G₁ G₀ t₃ (Sum.inl j) := by
      change (∑ i : Fin n, stdGenMatrix G₁ G₀ t₁ (Sum.inr i) ^ 4 *
        stdGenMatrix G₁ G₀ t₂ (Sum.inr i) ^ 2 * stdGenMatrix G₁ G₀ t₃ (Sum.inr i)) = _
      have h2 : (2 : GF2 s) = 0 := CharTwo.two_eq_zero
      linear_combination hfull - h2 * (∑ j : Fin k, stdGenMatrix G₁ G₀ t₁ (Sum.inl j) ^ 4 *
        stdGenMatrix G₁ G₀ t₂ (Sum.inl j) ^ 2 * stdGenMatrix G₁ G₀ t₃ (Sum.inl j))
    rw [hsplit]
    rcases hsa : finSumFinEquiv.symm a with α | α'
    · rcases hsb : finSumFinEquiv.symm b with β | β'
      · rcases hsc : finSumFinEquiv.symm c with γ | γ'
        · have hva : (a : ℕ) = (α : ℕ) := by
            have := finSumFinEquiv.apply_symm_apply a; rw [hsa] at this
            rw [← this, finSumFinEquiv_apply_left, Fin.val_castAdd]
          have hvb : (b : ℕ) = (β : ℕ) := by
            have := finSumFinEquiv.apply_symm_apply b; rw [hsb] at this
            rw [← this, finSumFinEquiv_apply_left, Fin.val_castAdd]
          have hvc : (c : ℕ) = (γ : ℕ) := by
            have := finSumFinEquiv.apply_symm_apply c; rw [hsc] at this
            rw [← this, finSumFinEquiv_apply_left, Fin.val_castAdd]
          dsimp only [t₁, t₂, t₃]
          rw [hsa, hsb, hsc, hva, hvb, hvc]
          simp only [stdGenMatrix, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Fin.val_inj]
          by_cases h1 : α = β
          · by_cases h2 : β = γ
            · subst h1; subst h2
              have hcond : α = α ∧ α = α ∧ (α : ℕ) < k := ⟨rfl, rfl, α.isLt⟩
              simp only [hcond]
              rw [Finset.sum_eq_single α]
              · simp
              · intro j _ hj; simp [Ne.symm hj]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have hcond : ¬ (α = β ∧ β = γ ∧ (α : ℕ) < k) := fun hc => h2 hc.2.1
              simp only [hcond, ↓reduceIte]
              refine Finset.sum_eq_zero fun j _ => ?_
              by_cases hj : β = j
              · subst hj; simp [Ne.symm h2]
              · simp [hj]
          · have hcond : ¬ (α = β ∧ β = γ ∧ (α : ℕ) < k) := fun hc => h1 hc.1
            simp only [hcond, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hj : α = j
            · subst hj; simp [Ne.symm h1]
            · simp [hj]
        · have hge : k ≤ (c : ℕ) := by
            have := finSumFinEquiv.apply_symm_apply c; rw [hsc] at this
            rw [← this, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
          dsimp only [t₁, t₂, t₃]; rw [hsc]
          have hcond : ¬ ((a : ℕ) = (b : ℕ) ∧ (b : ℕ) = (c : ℕ) ∧ (a : ℕ) < k) := fun hc => by omega
          simp [stdGenMatrix, hcond]
      · have hge : k ≤ (b : ℕ) := by
          have := finSumFinEquiv.apply_symm_apply b; rw [hsb] at this
          rw [← this, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
        dsimp only [t₁, t₂, t₃]; rw [hsb]
        have hcond : ¬ ((a : ℕ) = (b : ℕ) ∧ (b : ℕ) = (c : ℕ) ∧ (a : ℕ) < k) := fun hc => by omega
        simp [stdGenMatrix, hcond]
    · have hge : k ≤ (a : ℕ) := by
        have := finSumFinEquiv.apply_symm_apply a; rw [hsa] at this
        rw [← this, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
      dsimp only [t₁, t₂, t₃]; rw [hsa]
      have hcond : ¬ ((a : ℕ) = (b : ℕ) ∧ (b : ℕ) = (c : ℕ) ∧ (a : ℕ) < k) := fun hc => by omega
      simp [stdGenMatrix, hcond]
  triPair := by
    intro a b
    have hrow : ∀ t, stdGenMatrix G₁ G₀ t ∈ rowSpaceGen (stdGenMatrix G₁ G₀) :=
      fun t => Submodule.subset_span ⟨t, rfl⟩
    let t₁ := finSumFinEquiv.symm a
    let t₂ := finSumFinEquiv.symm b
    have hfull := h5 (stdGenMatrix G₁ G₀ t₁) (stdGenMatrix G₁ G₀ t₂) (hrow t₁) (hrow t₂)
    rw [Fintype.sum_sum_type] at hfull
    have hsplit : (∑ i : Fin n, (w (Sum.inr i)) ^ 5 * puncturedMatrix G₁ G₀ a i *
        puncturedMatrix G₁ G₀ b i) =
      ∑ j : Fin k, (w (Sum.inl j)) ^ 5 * stdGenMatrix G₁ G₀ t₁ (Sum.inl j) *
        stdGenMatrix G₁ G₀ t₂ (Sum.inl j) := by
      change (∑ i : Fin n, (w (Sum.inr i)) ^ 5 * stdGenMatrix G₁ G₀ t₁ (Sum.inr i) *
        stdGenMatrix G₁ G₀ t₂ (Sum.inr i)) = _
      have h2 : (2 : GF2 s) = 0 := CharTwo.two_eq_zero
      linear_combination hfull - h2 * (∑ j : Fin k, (w (Sum.inl j)) ^ 5 *
        stdGenMatrix G₁ G₀ t₁ (Sum.inl j) * stdGenMatrix G₁ G₀ t₂ (Sum.inl j))
    rw [hsplit]
    rcases hsa : finSumFinEquiv.symm a with α | α'
    · rcases hsb : finSumFinEquiv.symm b with β | β'
      · have hva : (a : ℕ) = (α : ℕ) := by
          have := finSumFinEquiv.apply_symm_apply a; rw [hsa] at this
          rw [← this, finSumFinEquiv_apply_left, Fin.val_castAdd]
        have hvb : (b : ℕ) = (β : ℕ) := by
          have := finSumFinEquiv.apply_symm_apply b; rw [hsb] at this
          rw [← this, finSumFinEquiv_apply_left, Fin.val_castAdd]
        dsimp only [t₁, t₂]; rw [hsa, hsb]
        simp only [stdGenMatrix, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
        by_cases h : α = β
        · subst h
          have hab : (a : ℕ) = (b : ℕ) := by rw [hva, hvb]
          have hlt : (a : ℕ) < k := by rw [hva]; exact α.isLt
          have hcond : (a : ℕ) = (b : ℕ) ∧ (a : ℕ) < k := ⟨hab, hlt⟩
          rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.sum_eq_single α]
          · have hfin : (⟨(a : ℕ), hlt⟩ : Fin k) = α := Fin.ext hva
            simp [hfin]
          · intro j _ hj; simp [Ne.symm hj]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · have hcond : ¬ ((a : ℕ) = (b : ℕ) ∧ (a : ℕ) < k) :=
            fun hc => h (Fin.ext (by have := hc.1; omega))
          simp only [hcond, ↓reduceDIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : α = j
          · subst hj; simp [Ne.symm h]
          · simp [hj]
      · have hge : k ≤ (b : ℕ) := by
          have := finSumFinEquiv.apply_symm_apply b; rw [hsb] at this
          rw [← this, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
        dsimp only [t₁, t₂]; rw [hsb]
        have hcond : ¬ ((a : ℕ) = (b : ℕ) ∧ (a : ℕ) < k) := fun hc => by omega
        simp [stdGenMatrix, hcond]
    · have hge : k ≤ (a : ℕ) := by
        have := finSumFinEquiv.apply_symm_apply a; rw [hsa] at this
        rw [← this, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
      dsimp only [t₁, t₂]; rw [hsa]
      have hcond : ¬ ((a : ℕ) = (b : ℕ) ∧ (a : ℕ) < k) := fun hc => by omega
      simp [stdGenMatrix, hcond]

/-- **Section 5.2 Puncturing Theorem (arXiv:2408.07764v2, pp. 42–43, Eqs. (259)–(260), c009)**:
Explicit theorem-form statement of triorthogonality after puncturing: for ANY `q = 2^s`,
setting `σ_i = w_{k+i}^5 ≠ 0` and `τ_a = w_a^5 ≠ 0`, the punctured matrix `G = puncturedMatrix G₁ G₀`
satisfies Eqs. (259) and (260) and yields a valid `TriorthogonalMatrix`. -/
theorem puncture_triorthogonal_eq_259_260 {s k m' n : ℕ}
    (G₁ : Matrix (Fin k) (Fin n) (GF2 s)) (G₀ : Matrix (Fin m') (Fin n) (GF2 s))
    (w : Fin k ⊕ Fin n → GF2 s) (hw : ∀ j, w j ≠ 0)
    (h7 : ∀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ : Fin k ⊕ Fin n → GF2 s,
      y₁ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) → y₂ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
      y₃ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) → y₄ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
      y₅ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) → y₆ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
      y₇ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
        ∑ i, y₁ i * y₂ i * y₃ i * y₄ i * y₅ i * y₆ i * y₇ i = 0)
    (h5 : ∀ y₁ y₂ : Fin k ⊕ Fin n → GF2 s,
      y₁ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) → y₂ ∈ rowSpaceGen (stdGenMatrix G₁ G₀) →
        ∑ i, (w i) ^ 5 * y₁ i * y₂ i = 0) :
    let D := puncture_triorthogonal_general G₁ G₀ w hw h7 h5
    (∀ i : Fin n, D.σ i ≠ 0) ∧
    (∀ a : Fin k, D.τ a ≠ 0) ∧
    (∀ a b c : Fin (k + m'),
      ∑ i : Fin n, (D.G a i) ^ 4 * (D.G b i) ^ 2 * D.G c i =
        if (a : ℕ) = (b : ℕ) ∧ (b : ℕ) = (c : ℕ) ∧ (a : ℕ) < k then 1 else 0) ∧
    (∀ a b : Fin (k + m'),
      ∑ i : Fin n, D.σ i * D.G a i * D.G b i =
        if h : (a : ℕ) = (b : ℕ) ∧ (a : ℕ) < k then D.τ ⟨(a : ℕ), h.2⟩ else 0) := by
  let D := puncture_triorthogonal_general G₁ G₀ w hw h7 h5
  exact ⟨D.hσ, D.hτ, D.triTriple, D.triPair⟩

end Qatlib.Papers.MagicDistill24.Complete
