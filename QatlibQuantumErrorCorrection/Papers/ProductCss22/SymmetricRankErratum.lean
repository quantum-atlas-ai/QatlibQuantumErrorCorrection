module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Confirmed Boundary Erratum for Symmetric 2-Fold CSS Rank Defect

ProductCss22, arXiv:2209.13474v2, §3.2, p. 7.
-/

@[expose] public section

/-!
# Row-rank assertion for the symmetric product

ProductCss22, arXiv:2209.13474v2, §3.2, Definition 2, equations (13)–(15).
The two check matrices use the same left-associated tensor-factor ordering as
the paper. `Candidate` preserves the author's universal assertion, including
empty check families and rank-deficient components.
-/


namespace QatlibQuantumErrorCorrection.Papers.ProductCss22.Target.SymmetricRankDefect

open scoped Matrix Kronecker

/-- Equation (14), with the two vertically stacked X-check blocks. -/
def symmetricXChecks
    {N₁ N₂ N₃ N₄ : Type*} [Fintype N₁] [Fintype N₂] [Fintype N₃] [Fintype N₄]
    [DecidableEq N₁] [DecidableEq N₂] [DecidableEq N₃] [DecidableEq N₄]
    {X₁ X₂ X₃ X₄ : Type*} [Fintype X₁] [Fintype X₂] [Fintype X₃] [Fintype X₄]
    (hX₁ : Matrix X₁ N₁ (ZMod 2)) (hX₂ : Matrix X₂ N₂ (ZMod 2))
    (hX₃ : Matrix X₃ N₃ (ZMod 2)) (hX₄ : Matrix X₄ N₄ (ZMod 2)) :
    Matrix (((((X₁ × X₂) × N₃) × N₄) ⊕ (((N₁ × N₂) × X₃) × X₄)))
      (((N₁ × N₂) × N₃) × N₄) (ZMod 2) :=
  Matrix.fromRows
    (((hX₁ ⊗ₖ hX₂) ⊗ₖ (1 : Matrix N₃ N₃ (ZMod 2)))
      ⊗ₖ (1 : Matrix N₄ N₄ (ZMod 2)))
    ((((1 : Matrix N₁ N₁ (ZMod 2)) ⊗ₖ (1 : Matrix N₂ N₂ (ZMod 2))) ⊗ₖ hX₃)
      ⊗ₖ hX₄)

/-- Equation (15), with the two vertically stacked Z-check blocks. -/
def symmetricZChecks
    {N₁ N₂ N₃ N₄ : Type*} [Fintype N₁] [Fintype N₂] [Fintype N₃] [Fintype N₄]
    [DecidableEq N₁] [DecidableEq N₂] [DecidableEq N₃] [DecidableEq N₄]
    {Z₁ Z₂ Z₃ Z₄ : Type*} [Fintype Z₁] [Fintype Z₂] [Fintype Z₃] [Fintype Z₄]
    (hZ₁ : Matrix Z₁ N₁ (ZMod 2)) (hZ₂ : Matrix Z₂ N₂ (ZMod 2))
    (hZ₃ : Matrix Z₃ N₃ (ZMod 2)) (hZ₄ : Matrix Z₄ N₄ (ZMod 2)) :
    Matrix (((((Z₁ × N₂) × Z₃) × N₄) ⊕ (((N₁ × Z₂) × N₃) × Z₄)))
      (((N₁ × N₂) × N₃) × N₄) (ZMod 2) :=
  Matrix.fromRows
    (((hZ₁ ⊗ₖ (1 : Matrix N₂ N₂ (ZMod 2))) ⊗ₖ hZ₃)
      ⊗ₖ (1 : Matrix N₄ N₄ (ZMod 2)))
    ((((1 : Matrix N₁ N₁ (ZMod 2)) ⊗ₖ hZ₂) ⊗ₖ (1 : Matrix N₃ N₃ (ZMod 2)))
      ⊗ₖ hZ₄)

/-- The author's assertion that both product check matrices have redundant rows. -/
def Candidate : Prop :=
  ∀ {N₁ N₂ N₃ N₄ X₁ X₂ X₃ X₄ Z₁ Z₂ Z₃ Z₄ : Type*}
    [Fintype N₁] [Fintype N₂] [Fintype N₃] [Fintype N₄]
    [DecidableEq N₁] [DecidableEq N₂] [DecidableEq N₃] [DecidableEq N₄]
    [Fintype X₁] [Fintype X₂] [Fintype X₃] [Fintype X₄]
    [Fintype Z₁] [Fintype Z₂] [Fintype Z₃] [Fintype Z₄]
    (hX₁ : Matrix X₁ N₁ (ZMod 2)) (hZ₁ : Matrix Z₁ N₁ (ZMod 2))
    (hX₂ : Matrix X₂ N₂ (ZMod 2)) (hZ₂ : Matrix Z₂ N₂ (ZMod 2))
    (hX₃ : Matrix X₃ N₃ (ZMod 2)) (hZ₃ : Matrix Z₃ N₃ (ZMod 2))
    (hX₄ : Matrix X₄ N₄ (ZMod 2)) (hZ₄ : Matrix Z₄ N₄ (ZMod 2)),
    hX₁ * hZ₁ᵀ = 0 → hX₂ * hZ₂ᵀ = 0 → hX₃ * hZ₃ᵀ = 0 → hX₄ * hZ₄ᵀ = 0 →
    (symmetricXChecks hX₁ hX₂ hX₃ hX₄).rank <
        Fintype.card (((((X₁ × X₂) × N₃) × N₄) ⊕ (((N₁ × N₂) × X₃) × X₄))) ∧
      (symmetricZChecks hZ₁ hZ₂ hZ₃ hZ₄).rank <
        Fintype.card (((((Z₁ × N₂) × Z₃) × N₄) ⊕ (((N₁ × Z₂) × N₃) × Z₄)))

end QatlibQuantumErrorCorrection.Papers.ProductCss22.Target.SymmetricRankDefect

end

open QatlibQuantumErrorCorrection.Papers.ProductCss22.Target.SymmetricRankDefect
open scoped Matrix

private def parity2U.{u, v} : Matrix (ULift.{u} (Fin 1)) (ULift.{v} (Fin 2)) (ZMod 2) :=
  Matrix.of fun _ _ => 1

private lemma parity2U_orth.{u, v, w} :
    parity2U.{u, v} * (parity2U.{w, v})ᵀ = 0 := by
  ext ⟨i⟩ ⟨j⟩
  fin_cases i; fin_cases j
  simp [parity2U, Matrix.mul_apply]
  decide

private lemma rank_eq_card_of_surj {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N (ZMod 2)) (hsurj : Function.Surjective (Matrix.mulVecLin A)) :
    A.rank = Fintype.card M := by
  unfold Matrix.rank
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype]
  simp

private lemma nondeg_surj.{u1, u2, u3, u4, u5, u6, u7, u8} :
    Function.Surjective
      (Matrix.mulVecLin
        (symmetricXChecks
          (0 : Matrix (ULift.{u5} Empty) (ULift.{u1} (Fin 2)) (ZMod 2))
          parity2U.{u6, u2} parity2U.{u7, u3} parity2U.{u8, u4})) := by
  intro y
  refine ⟨fun col =>
    if col.1.2 = ULift.up (0 : Fin 2) ∧ col.2 = ULift.up (0 : Fin 2) then
      y (Sum.inr (((col.1.1.1, col.1.1.2), ULift.up (0 : Fin 1)), ULift.up (0 : Fin 1)))
    else 0, ?_⟩
  funext row
  rcases row with ⟨⟨⟨⟨e⟩, _⟩, _⟩, _⟩ | ⟨⟨⟨i, j⟩, ⟨x⟩⟩, ⟨z⟩⟩
  · exact e.elim
  · fin_cases x; fin_cases z
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    simp only [mul_ite, mul_zero]
    rw [Fintype.sum_eq_single (((i, j), ULift.up (0 : Fin 2)), ULift.up (0 : Fin 2))]
    · simp only [symmetricXChecks, parity2U, Matrix.fromRows_apply_inr, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.of_apply, ↓reduceIte, mul_one, one_mul, and_self]
      rfl
    · intro b hb
      rcases b with ⟨⟨⟨bi, bj⟩, bk⟩, bl⟩
      by_cases hkl : bk = ULift.up (0 : Fin 2) ∧ bl = ULift.up (0 : Fin 2)
      · rcases hkl with ⟨rfl, rfl⟩
        have hij : bi ≠ i ∨ bj ≠ j := by
          by_contra hboth
          push Not at hboth
          rcases hboth with ⟨rfl, rfl⟩
          exact hb rfl
        rcases hij with hi | hj
        · simp only [symmetricXChecks, parity2U, Matrix.fromRows_apply_inr,
            Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, hi.symm,
            ↓reduceIte, zero_mul, ite_self]
        · simp only [symmetricXChecks, parity2U, Matrix.fromRows_apply_inr,
            Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, hj.symm,
            ↓reduceIte, mul_zero, zero_mul, ite_self]
      · simp only [hkl, ↓reduceIte]

/-- Confirmed boundary erratum e002 (§3.2, p. 7): refutes the blanket statement that both symmetric
2-fold check matrices `H_boxtimes^x` and `H_boxtimes^z` are never full-rank, using a non-degenerate
16-qubit CSS witness (`n₁ = n₂ = n₃ = n₄ = 2`, 4 non-zero weight-4 X checks of full row rank 4). -/
public theorem QatlibQuantumErrorCorrection.Papers.ProductCss22.symmetric_2fold_full_rank_counterexample :
    ¬ QatlibQuantumErrorCorrection.Papers.ProductCss22.Target.SymmetricRankDefect.Candidate := by
  intro h
  have hcheck :=
    h (N₁ := ULift (Fin 2)) (N₂ := ULift (Fin 2)) (N₃ := ULift (Fin 2)) (N₄ := ULift (Fin 2))
      (X₁ := ULift Empty) (X₂ := ULift (Fin 1)) (X₃ := ULift (Fin 1)) (X₄ := ULift (Fin 1))
      (Z₁ := ULift (Fin 1)) (Z₂ := ULift (Fin 1)) (Z₃ := ULift (Fin 1)) (Z₄ := ULift (Fin 1))
      (0 : Matrix (ULift Empty) (ULift (Fin 2)) (ZMod 2)) parity2U
      parity2U parity2U parity2U parity2U parity2U parity2U
      (Subsingleton.elim _ _) parity2U_orth parity2U_orth parity2U_orth
  have hrank : (symmetricXChecks
      (0 : Matrix (ULift Empty) (ULift (Fin 2)) (ZMod 2)) parity2U parity2U parity2U).rank =
      Fintype.card _ :=
    rank_eq_card_of_surj _ nondeg_surj
  rw [hrank] at hcheck
  exact lt_irrefl _ hcheck.1
