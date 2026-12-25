module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Mul
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Asymmetric CSS Extension and Appendix A.3 Audit for Ostrev et al. (2024)

ProductCss22, arXiv:2209.13474v2, §3.1 and Appendix A.3 (p. 18).
-/

section C002

@[expose] public section

/-!
# Asymmetric 2-fold product of CSS codes

ProductCss22, arXiv:2209.13474v2, §3.1, Definition 1, equations (10)–(12) on page 6 and the
paragraph that opens page 7.

A CSS code is given exactly as in the paper: binary check matrices `hx` and `hz` with
`hx * hzᵀ = 0` (equation (10)). The asymmetric product takes the vertical stack of
`hx₁ ⊗ I` over `I ⊗ hx₂` as X checks (equation (11)) and `hz₁ ⊗ hz₂` as Z checks
(equation (12)). The paper states the commutativity of these matrices, meta-checks on the
product side and none beyond the component ones on the tensor side, and that the two
construction methods may be reversed.

All index types range over arbitrary finite types, so empty check sets, no qubits and
linearly dependent rows are included.
-/


namespace QatlibQuantumErrorCorrection.Papers.ProductCss22.Target.AsymmetricConstruction

open scoped Matrix Kronecker

variable {I J X Y Z W : Type*}

/-- Equation (11): X checks of the asymmetric product, indexed by `(X × J) ⊕ (I × Y)`. -/
def xChecks [DecidableEq I] [DecidableEq J] (hx₁ : Matrix X I (ZMod 2))
    (hx₂ : Matrix Y J (ZMod 2)) : Matrix ((X × J) ⊕ (I × Y)) (I × J) (ZMod 2) :=
  Matrix.fromRows (hx₁ ⊗ₖ (1 : Matrix J J (ZMod 2))) ((1 : Matrix I I (ZMod 2)) ⊗ₖ hx₂)

/-- Equation (12): Z checks of the asymmetric product, indexed by `Z × W`. -/
def zChecks (hz₁ : Matrix Z I (ZMod 2)) (hz₂ : Matrix W J (ZMod 2)) :
    Matrix (Z × W) (I × J) (ZMod 2) :=
  hz₁ ⊗ₖ hz₂

/-- Product-structure meta-checks of the X side: one consistency relation per pair of
component X checks. Row `(a, b)` pairs row `a` of `hx₁` with row `b` of `hx₂`. -/
def crossings [DecidableEq X] [DecidableEq Y] (hx₁ : Matrix X I (ZMod 2))
    (hx₂ : Matrix Y J (ZMod 2)) : Matrix (X × Y) ((X × J) ⊕ (I × Y)) (ZMod 2) :=
  Matrix.fromCols ((1 : Matrix X X (ZMod 2)) ⊗ₖ hx₂) (hx₁ ⊗ₖ (1 : Matrix Y Y (ZMod 2)))

/-- Page 7, reversed roles: the X side now uses the tensor product construction. -/
def xChecksReversed (hx₁ : Matrix X I (ZMod 2)) (hx₂ : Matrix Y J (ZMod 2)) :
    Matrix (X × Y) (I × J) (ZMod 2) :=
  hx₁ ⊗ₖ hx₂

/-- Page 7, reversed roles: the Z side now uses the product construction. -/
def zChecksReversed [DecidableEq I] [DecidableEq J] (hz₁ : Matrix Z I (ZMod 2))
    (hz₂ : Matrix W J (ZMod 2)) : Matrix ((Z × J) ⊕ (I × W)) (I × J) (ZMod 2) :=
  Matrix.fromRows (hz₁ ⊗ₖ (1 : Matrix J J (ZMod 2))) ((1 : Matrix I I (ZMod 2)) ⊗ₖ hz₂)

/-- Claim c002, §3.1 Definition 1 and the page 7 paragraph: for two CSS codes the asymmetric
product commutes, the product side carries the crossing meta-checks, the tensor side has no
redundancy beyond `(m₁ - r₁) m₂ + r₁ (m₂ - r₂)` inherited from the components, and the
construction commutes with the X and Z roles reversed. -/
def Candidate : Prop :=
  ∀ (I J X Y Z W : Type*) [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype W] [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
    (hx₁ : Matrix X I (ZMod 2)) (hz₁ : Matrix Z I (ZMod 2))
    (hx₂ : Matrix Y J (ZMod 2)) (hz₂ : Matrix W J (ZMod 2)),
    hx₁ * (hz₁)ᵀ = 0 → hx₂ * (hz₂)ᵀ = 0 →
      xChecks hx₁ hx₂ * (zChecks hz₁ hz₂)ᵀ = 0 ∧
      crossings hx₁ hx₂ * xChecks hx₁ hx₂ = 0 ∧
      Fintype.card (Z × W) - (zChecks hz₁ hz₂).rank =
        (Fintype.card Z - hz₁.rank) * Fintype.card W + hz₁.rank * (Fintype.card W - hz₂.rank) ∧
      xChecksReversed hx₁ hx₂ * (zChecksReversed hz₁ hz₂)ᵀ = 0

end QatlibQuantumErrorCorrection.Papers.ProductCss22.Target.AsymmetricConstruction

end

/-!
# Proof of claim c002 for ProductCss22

The four conjuncts of `Candidate` are proved directly from the frozen definitions `xChecks`,
`zChecks`, `crossings`, `xChecksReversed` and `zChecksReversed` using the block-matrix and
Kronecker-product lemmas of Mathlib. The crossing meta-checks hold because each relation is the
sum of the same tensor product twice, and `ZMod 2` has characteristic two.

The only external input is the rank of a Kronecker product over a field. Mathlib has no such
lemma, so `rank_kronecker` derives it: a basis of the column space gives a full column rank
factor `A' = A * U` with `A = A' * G`; the Kronecker product of two matrices with injective
`mulVec` has injective `mulVec`, hence rank equal to the size of its column index type; and the
two factorisations give the two inequalities.

The frozen target computes `Matrix.rank` on `ZMod 2` through `CommRing.toCommSemiring
(ZMod.commRing 2)`, whereas a `[Field R]` statement bakes in the `Semifield` path. The wrapper
`rank_kronecker_commRing` therefore states the result with the `CommSemiring` of the field taken
through its `CommRing`, which for `ZMod p` is definitionally the native instance; this is the
path rewritten in the main theorem.
-/


open scoped Matrix Kronecker

namespace QatlibQuantumErrorCorrection.Papers.ProductCss22.C002.Proof

variable {R l m n p : Type*}

theorem kroneckerTransp [Mul R] (A : Matrix l m R) (B : Matrix n p R) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
  ext i j
  rfl

theorem mulVec_kronecker_apply [CommSemiring R] [Fintype m] [Fintype p] (A : Matrix l m R)
    (B : Matrix n p R) (w : m × p → R) (x : l) (y : n) :
    ((A ⊗ₖ B) *ᵥ w) (x, y) = ∑ i, ∑ k, A x i * (B y k * w (i, k)) := by
  rw [Matrix.mulVec_apply_eq_sum, ← Finset.univ_product_univ]
  simp only [Finset.sum_product, Matrix.kronecker_apply]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => mul_assoc (A x i) (B y k) (w (i, k))

theorem mulVec_injective_kronecker [CommSemiring R] [Fintype m] [Fintype p] (A : Matrix l m R)
    (B : Matrix n p R) (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec) :
    Function.Injective (A ⊗ₖ B).mulVec := by
  have hsum : ∀ (w : m × p → R) (x : l) (y : n),
      ((A ⊗ₖ B) *ᵥ w) (x, y) = (A *ᵥ (fun i => (B *ᵥ (fun k => w (i, k))) y)) x := by
    intro w x y
    rw [mulVec_kronecker_apply]
    simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  intro w w' hw
  have h1 : ∀ (y : n) (i : m),
      (B *ᵥ (fun k => w (i, k))) y = (B *ᵥ (fun k => w' (i, k))) y := by
    intro y i
    have key : (fun i => (B *ᵥ (fun k => w (i, k))) y) =
        (fun i => (B *ᵥ (fun k => w' (i, k))) y) := by
      apply hA
      funext x
      rw [← hsum w x y, ← hsum w' x y]
      exact congrFun hw (x, y)
    exact congrFun key i
  have h2 : ∀ i : m, (fun k => w (i, k)) = (fun k => w' (i, k)) := fun i =>
    hB (funext fun y => h1 y i)
  funext ij
  cases ij with
  | mk i k => exact congrFun (h2 i) k

theorem rank_kronecker_of_injective [Field R] [Fintype m] [Fintype p] (A : Matrix l m R)
    (B : Matrix n p R) (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec) :
    (A ⊗ₖ B).rank = Fintype.card m * Fintype.card p := by
  show Module.finrank R (LinearMap.range (A ⊗ₖ B).mulVecLin) = _
  rw [LinearMap.finrank_range_of_inj (mulVec_injective_kronecker A B hA hB),
    Module.finrank_eq_card_basis (Pi.basisFun R (m × p)), Fintype.card_prod]

theorem exists_full_rank_factor [Field R] [Fintype m] (A : Matrix l m R) :
    ∃ (A' : Matrix l (Fin A.rank) R) (U : Matrix m (Fin A.rank) R) (G : Matrix (Fin A.rank) m R),
      A * U = A' ∧ A' * G = A ∧ Function.Injective A'.mulVec := by
  classical
  obtain ⟨a⟩ : Nonempty (Module.Basis (Fin A.rank) R (LinearMap.range A.mulVecLin)) :=
    ⟨Module.finBasisOfFinrankEq R _ rfl⟩
  choose u hu using fun i => (LinearMap.mem_range).1 (Submodule.coe_mem (a i))
  have hmem : ∀ j : m, A.col j ∈ LinearMap.range A.mulVecLin := by
    intro j
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  refine ⟨Matrix.of fun x i => (a i : l → R) x, Matrix.of fun x i => u i x,
    Matrix.of fun i j => a.repr ⟨A.col j, hmem j⟩ i, ?_, ?_, ?_⟩
  · ext x i
    have h : ∑ x', A x x' * u i x' = (a i : l → R) x := congrFun (hu i) x
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [← h]
  · ext x j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have h0 : ((∑ i, a.repr ⟨A.col j, hmem j⟩ i • a i :
        LinearMap.range A.mulVecLin) : l → R) x = A.col j x :=
      congrFun (congrArg (fun v : LinearMap.range A.mulVecLin => (v : l → R))
        (a.sum_repr ⟨A.col j, hmem j⟩)) x
    rw [Submodule.coe_sum, Finset.sum_apply] at h0
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h0
    exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h0
  · rw [Matrix.mulVec_injective_iff, Fintype.linearIndependent_iffₛ]
    intro f g heq i
    have h0 : ∑ j, f j • a j - ∑ j, g j • a j = 0 := by
      refine Submodule.coe_eq_zero.1 ?_
      rw [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      exact sub_eq_zero.2 heq
    exact (Fintype.linearIndependent_iffₛ.1 a.linearIndependent) f g (sub_eq_zero.1 h0) i

theorem rank_kronecker [Field R] [Fintype m] [Fintype p] (A : Matrix l m R) (B : Matrix n p R) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  obtain ⟨A', U, G, hAU, hGA, hinjA⟩ := exists_full_rank_factor A
  obtain ⟨B', V, H, hBV, hHB, hinjB⟩ := exists_full_rank_factor B
  have hrk : (A' ⊗ₖ B').rank = A.rank * B.rank := by
    rw [rank_kronecker_of_injective A' B' hinjA hinjB, Fintype.card_fin, Fintype.card_fin]
  have key_lo : (A * U) ⊗ₖ (B * V) = A' ⊗ₖ B' := by rw [hAU, hBV]
  have key_hi : (A' * G) ⊗ₖ (B' * H) = A ⊗ₖ B := by rw [hGA, hHB]
  have hlo : A.rank * B.rank ≤ (A ⊗ₖ B).rank := by
    rw [← hrk]
    calc (A' ⊗ₖ B').rank = ((A * U) ⊗ₖ (B * V)).rank := by rw [key_lo]
      _ ≤ (A ⊗ₖ B).rank := by
          rw [Matrix.mul_kronecker_mul]
          exact Matrix.rank_mul_le_left (A ⊗ₖ B) (U ⊗ₖ V)
  have hhi : (A ⊗ₖ B).rank ≤ A.rank * B.rank := by
    rw [← hrk]
    calc (A ⊗ₖ B).rank = ((A' * G) ⊗ₖ (B' * H)).rank := by rw [key_hi]
      _ ≤ (A' ⊗ₖ B').rank := by
          rw [Matrix.mul_kronecker_mul]
          exact Matrix.rank_mul_le_left (A' ⊗ₖ B') (G ⊗ₖ H)
  exact le_antisymm hhi hlo

/-- The same statement with the `CommSemiring` of the field taken through its `CommRing`,
which is the instance path that `ZMod p` uses natively. -/
theorem rank_kronecker_commRing [Field R] [Fintype m] [Fintype p] (A : Matrix l m R)
    (B : Matrix n p R) :
    @Matrix.rank (l × n) (m × p) R _ (@CommRing.toCommSemiring R (@Field.toCommRing R inferInstance))
        (A ⊗ₖ B) =
      @Matrix.rank l m R _ (@CommRing.toCommSemiring R (@Field.toCommRing R inferInstance)) A *
        @Matrix.rank n p R _ (@CommRing.toCommSemiring R (@Field.toCommRing R inferInstance)) B :=
  rank_kronecker A B

end QatlibQuantumErrorCorrection.Papers.ProductCss22.C002.Proof

open QatlibQuantumErrorCorrection.Papers.ProductCss22.C002.Proof in
/-- §3.1 Definition 1 & p. 7: proves commutativity, crossing meta-checks, tensor-side Z redundancy (m₁−r₁)m₂ + r₁(m₂−r₂), and reversed-role commutativity for arbitrary binary CSS pairs. -/
public theorem QatlibQuantumErrorCorrection.Papers.ProductCss22.asymmetric_product_complete_properties :
    QatlibQuantumErrorCorrection.Papers.ProductCss22.Target.AsymmetricConstruction.Candidate := by
  intro I J X Y Z W _ _ _ _ _ _ _ _ _ _ hx₁ hz₁ hx₂ hz₂ h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Matrix.fromRows (hx₁ ⊗ₖ (1 : Matrix J J (ZMod 2)))
      ((1 : Matrix I I (ZMod 2)) ⊗ₖ hx₂) * (hz₁ ⊗ₖ hz₂)ᵀ = 0
    rw [kroneckerTransp, Matrix.fromRows_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, h1, h2, Matrix.zero_kronecker, Matrix.kronecker_zero,
      Matrix.fromRows_zero]
  · show Matrix.fromCols ((1 : Matrix X X (ZMod 2)) ⊗ₖ hx₂)
      (hx₁ ⊗ₖ (1 : Matrix Y Y (ZMod 2))) *
      Matrix.fromRows (hx₁ ⊗ₖ (1 : Matrix J J (ZMod 2)))
        ((1 : Matrix I I (ZMod 2)) ⊗ₖ hx₂) = 0
    rw [Matrix.fromCols_mul_fromRows, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    show _ + _ = (0 : ZMod 2)
    exact CharTwo.add_self_eq_zero _
  · show Fintype.card (Z × W) - (hz₁ ⊗ₖ hz₂).rank =
      (Fintype.card Z - hz₁.rank) * Fintype.card W + hz₁.rank * (Fintype.card W - hz₂.rank)
    rw [Fintype.card_prod, rank_kronecker_commRing, Nat.sub_mul, Nat.mul_sub,
      ← Nat.add_sub_assoc (Nat.mul_le_mul_left _ (Matrix.rank_le_card_height hz₂)),
      Nat.sub_add_cancel (Nat.mul_le_mul_right _ (Matrix.rank_le_card_height hz₁))]
  · show (hx₁ ⊗ₖ hx₂) *
      (Matrix.fromRows (hz₁ ⊗ₖ (1 : Matrix J J (ZMod 2)))
        ((1 : Matrix I I (ZMod 2)) ⊗ₖ hz₂))ᵀ = 0
    rw [Matrix.transpose_fromRows, kroneckerTransp, kroneckerTransp, Matrix.mul_fromCols,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h1, h2, Matrix.zero_kronecker,
      Matrix.kronecker_zero, Matrix.fromCols_zero]

end C002

section E001

@[expose] public section

/-!
# Appendix A.3 Shor distance notation audit

ProductCss22, arXiv:2209.13474v2, equations (41)–(43).
The fixed Shor matrices and their asymmetric product are written over `ZMod 2`.
The candidate keeps the section's Z inequality, the literal X inequality printed
after equation (43), and the displayed Z witness as separate conjuncts.
-/


namespace QatlibQuantumErrorCorrection.Papers.ProductCss22.A3ShorDistanceNotation

open scoped Matrix Kronecker

/-- Equation (41), the two X-check rows of the nine-qubit Shor code. -/
def shorX : Matrix (Fin 2) (Fin 9) (ZMod 2) :=
  Matrix.of fun i j =>
    (![![1, 1, 1, 1, 1, 1, 0, 0, 0],
       ![0, 0, 0, 1, 1, 1, 1, 1, 1]] : Fin 2 → Fin 9 → ZMod 2) i j

/-- Equation (41), the six Z-check rows of the nine-qubit Shor code. -/
def shorZ : Matrix (Fin 6) (Fin 9) (ZMod 2) :=
  Matrix.of fun i j =>
    (![![1, 1, 0, 0, 0, 0, 0, 0, 0],
       ![0, 1, 1, 0, 0, 0, 0, 0, 0],
       ![0, 0, 0, 1, 1, 0, 0, 0, 0],
       ![0, 0, 0, 0, 1, 1, 0, 0, 0],
       ![0, 0, 0, 0, 0, 0, 1, 1, 0],
       ![0, 0, 0, 0, 0, 0, 0, 1, 1]] : Fin 6 → Fin 9 → ZMod 2) i j

/-- Equation (42), the stacked X checks of the Shor product. -/
def productX :
    Matrix ((Fin 2 × Fin 9) ⊕ (Fin 9 × Fin 2)) (Fin 9 × Fin 9) (ZMod 2) :=
  Matrix.fromRows
    (shorX ⊗ₖ (1 : Matrix (Fin 9) (Fin 9) (ZMod 2)))
    ((1 : Matrix (Fin 9) (Fin 9) (ZMod 2)) ⊗ₖ shorX)

/-- Equation (42), the tensor-product Z checks of the Shor product. -/
def productZ : Matrix (Fin 6 × Fin 6) (Fin 9 × Fin 9) (ZMod 2) :=
  shorZ ⊗ₖ shorZ

/-- Minimum logical weight in one CSS sector, using the paper's extended infimum. -/
noncomputable def sectorDistance {I X Z : Type*} [Fintype I] [Fintype X] [Fintype Z]
    [DecidableEq I] (H : Matrix X I (ZMod 2)) (L : Matrix Z I (ZMod 2)) : ℕ∞ :=
  sInf {w : ℕ∞ | ∃ v : I → ZMod 2, H *ᵥ v = 0 ∧
    v ∉ LinearMap.range (Matrix.mulVecLin Lᵀ) ∧ (hammingNorm v : ℕ∞) = w}

/-- Equation (8): X errors are tested by Z checks and modulo X-check row space. -/
noncomputable def logicalXDistance {I X Z : Type*} [Fintype I] [Fintype X] [Fintype Z]
    [DecidableEq I] (hx : Matrix X I (ZMod 2)) (hz : Matrix Z I (ZMod 2)) : ℕ∞ :=
  sectorDistance hz hx

/-- Equation (9): Z errors are tested by X checks and modulo Z-check row space. -/
noncomputable def logicalZDistance {I X Z : Type*} [Fintype I] [Fintype X] [Fintype Z]
    [DecidableEq I] (hx : Matrix X I (ZMod 2)) (hz : Matrix Z I (ZMod 2)) : ℕ∞ :=
  sectorDistance hx hz

/-- The vector `e_i` in one nine-qubit factor. -/
def coordinateVector (i : Fin 9) : Fin 9 → ZMod 2 :=
  Pi.single i 1

/-- Coordinates of a tensor-product vector on the nine-by-nine array. -/
def tensorVector (a b : Fin 9 → ZMod 2) : Fin 9 × Fin 9 → ZMod 2 :=
  fun p => a p.1 * b p.2

/-- Equation (43): `(e₁ + e₂) ⊗ (e₁ + e₄ + e₇)`, with one-based source indices. -/
def witnessZ : Fin 9 × Fin 9 → ZMod 2 :=
  tensorVector (coordinateVector 0 + coordinateVector 1)
    (coordinateVector 0 + coordinateVector 3 + coordinateVector 6)

/-- The vector `u = e₁ ⊗ ∑ᵢ eᵢ` used to certify a non-stabilizer. -/
def witnessU : Fin 9 × Fin 9 → ZMod 2 :=
  tensorVector (coordinateVector 0) (fun _ => 1)

/--
The Z inequality named by the section, the literal X inequality printed after
equation (43), and the displayed Z witness. Both component codes are the same
Shor code, so each right-hand product has two identical factors.
-/
def Candidate : Prop :=
  (logicalXDistance productX productZ ≤ 6 ∧ (6 : ℕ∞) < 9 ∧
    (9 : ℕ∞) = logicalXDistance shorX shorZ * logicalXDistance shorX shorZ) ∧
  (logicalZDistance productX productZ ≤ 6 ∧ (6 : ℕ∞) < 9 ∧
    (9 : ℕ∞) = logicalZDistance shorX shorZ * logicalZDistance shorX shorZ) ∧
  hammingNorm witnessZ = 6 ∧
  productX *ᵥ witnessZ = 0 ∧
  productZ *ᵥ witnessU = 0 ∧
  dotProduct witnessU witnessZ = 1 ∧
  witnessZ ∉ LinearMap.range (Matrix.mulVecLin productZᵀ)

end QatlibQuantumErrorCorrection.Papers.ProductCss22.A3ShorDistanceNotation

end

set_option maxRecDepth 10000

open scoped Matrix Kronecker

namespace QatlibQuantumErrorCorrection.Papers.ProductCss22.A3ShorDistanceNotation

/-- The support `e₁ + e₂ + e₃` in the first three-qubit block. -/
def proofBlock0 : Fin 9 → ZMod 2 :=
  coordinateVector 0 + coordinateVector 1 + coordinateVector 2

/-- The weight-three logical Z representative `e₁ + e₄ + e₇`. -/
def proofLogicalZ : Fin 9 → ZMod 2 :=
  coordinateVector 0 + coordinateVector 3 + coordinateVector 6

/-- A two-coordinate vector used in the weight-six product witness. -/
def proofPair : Fin 9 → ZMod 2 :=
  coordinateVector 0 + coordinateVector 1

/-- A weight-six vector in the first logical sector. -/
def witnessX : Fin 9 × Fin 9 → ZMod 2 :=
  tensorVector proofBlock0 proofPair

/-- A centralizer vector certifying that `witnessX` is outside the X rowspace. -/
def certificateX : Fin 9 × Fin 9 → ZMod 2 :=
  tensorVector proofLogicalZ proofLogicalZ

theorem not_mem_range_of_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n (ZMod 2)) (v c : n → ZMod 2)
    (hM : M *ᵥ c = 0) (hd : c ⬝ᵥ v = 1) :
    v ∉ LinearMap.range (Matrix.mulVecLin Mᵀ) := by
  intro hv
  rw [LinearMap.mem_range] at hv
  obtain ⟨w, rfl⟩ := hv
  have hd' := hd
  simp only [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    hM] at hd'
  simp [dotProduct] at hd'

theorem sectorDistance_le_of_witness {I X Z : Type*} [Fintype I] [Fintype X] [Fintype Z]
    [DecidableEq I] (H : Matrix X I (ZMod 2)) (L : Matrix Z I (ZMod 2))
    (v : I → ZMod 2) (hH : H *ᵥ v = 0)
    (hL : v ∉ LinearMap.range (Matrix.mulVecLin Lᵀ)) (hw : hammingNorm v = 6) :
    sectorDistance H L ≤ 6 := by
  unfold sectorDistance
  refine sInf_le ⟨v, hH, hL, ?_⟩
  exact_mod_cast hw

theorem shorZ_low_weight (v : Fin 9 → ZMod 2) :
    shorZ *ᵥ v = 0 → v = 0 ∨ 3 ≤ hammingNorm v := by
  decide +revert

theorem shorX_low_weight (v : Fin 9 → ZMod 2) :
    shorX *ᵥ v = 0 ∧ hammingNorm v ≤ 2 →
      ∃ c : Fin 6 → ZMod 2, shorZᵀ *ᵥ c = v := by
  decide +revert

theorem shorZ_mulVec_block0 : shorZ *ᵥ proofBlock0 = 0 := by
  decide

theorem shorX_mulVec_logicalZ : shorX *ᵥ proofLogicalZ = 0 := by
  decide

theorem dotProduct_logicalZ_block0 : proofLogicalZ ⬝ᵥ proofBlock0 = 1 := by
  decide

theorem dotProduct_block0_logicalZ : proofBlock0 ⬝ᵥ proofLogicalZ = 1 := by
  decide

theorem hammingNorm_block0 : hammingNorm proofBlock0 = 3 := by
  decide

theorem hammingNorm_logicalZ : hammingNorm proofLogicalZ = 3 := by
  decide

theorem logicalXDistance_shor : logicalXDistance shorX shorZ = 3 := by
  unfold logicalXDistance sectorDistance
  have hnot : proofBlock0 ∉ LinearMap.range (Matrix.mulVecLin shorXᵀ) :=
    not_mem_range_of_dotProduct shorX proofBlock0 proofLogicalZ
      shorX_mulVec_logicalZ dotProduct_logicalZ_block0
  refine le_antisymm (sInf_le ⟨proofBlock0, shorZ_mulVec_block0, hnot, ?_⟩) ?_
  · exact_mod_cast hammingNorm_block0
  · apply le_sInf
    rintro w ⟨v, hZ, hnot, hw⟩
    rcases shorZ_low_weight v hZ with hv | hv
    · exfalso
      apply hnot
      rw [hv]
      exact LinearMap.mem_range.mpr ⟨0, by simp⟩
    · rw [← hw]
      exact_mod_cast hv

theorem logicalZDistance_shor : logicalZDistance shorX shorZ = 3 := by
  unfold logicalZDistance sectorDistance
  have hnot : proofLogicalZ ∉ LinearMap.range (Matrix.mulVecLin shorZᵀ) :=
    not_mem_range_of_dotProduct shorZ proofLogicalZ proofBlock0
      shorZ_mulVec_block0 dotProduct_block0_logicalZ
  refine le_antisymm (sInf_le ⟨proofLogicalZ, shorX_mulVec_logicalZ, hnot, ?_⟩) ?_
  · exact_mod_cast hammingNorm_logicalZ
  · apply le_sInf
    rintro w ⟨v, hX, hnot, hw⟩
    by_contra hn
    have hn' : (hammingNorm v : ℕ∞) < 3 := by
      rw [hw]
      exact lt_of_not_ge hn
    have hnNat : hammingNorm v ≤ 2 := by
      have hn3 : hammingNorm v < 3 := by
        exact_mod_cast hn'
      omega
    obtain ⟨c, hv⟩ := shorX_low_weight v ⟨hX, hnNat⟩
    apply hnot
    rw [← hv]
    exact LinearMap.mem_range.mpr ⟨c, rfl⟩

theorem productZ_mulVec_witnessX : productZ *ᵥ witnessX = 0 := by
  decide

theorem productX_mulVec_certificateX : productX *ᵥ certificateX = 0 := by
  decide

theorem dotProduct_certificateX_witnessX : certificateX ⬝ᵥ witnessX = 1 := by
  decide

theorem hammingNorm_witnessX : hammingNorm witnessX = 6 := by
  decide

theorem productX_mulVec_witnessZ : productX *ᵥ witnessZ = 0 := by
  decide

theorem productZ_mulVec_witnessU : productZ *ᵥ witnessU = 0 := by
  decide

theorem dotProduct_witnessU_witnessZ : witnessU ⬝ᵥ witnessZ = 1 := by
  decide

theorem hammingNorm_witnessZ : hammingNorm witnessZ = 6 := by
  decide

end QatlibQuantumErrorCorrection.Papers.ProductCss22.A3ShorDistanceNotation

open QatlibQuantumErrorCorrection.Papers.ProductCss22.A3ShorDistanceNotation in
/-- Confirmed typo audit e001 (Appendix A.3, p. 18, Eqs. (41)–(43)): proves the weight-6 Pauli-Z logical error witness v^z certifies d_⋉^z ≤ 6 < 9 = (d^z)² (while the printed line after Eq. (43) writes d_⋉^x ≤ 6 < 9 = d₁^x d₂^x, which also holds numerically since d_⋉^x ≤ 3). -/
public theorem QatlibQuantumErrorCorrection.Papers.ProductCss22.a3_shor_distance_notation_audit :
    QatlibQuantumErrorCorrection.Papers.ProductCss22.A3ShorDistanceNotation.Candidate := by
  refine ⟨⟨?_, by norm_num, ?_⟩, ⟨?_, by norm_num, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact sectorDistance_le_of_witness productZ productX witnessX
      productZ_mulVec_witnessX
      (not_mem_range_of_dotProduct productX witnessX certificateX
        productX_mulVec_certificateX dotProduct_certificateX_witnessX)
      hammingNorm_witnessX
  · norm_num [logicalXDistance_shor, logicalZDistance_shor]
  · exact sectorDistance_le_of_witness productX productZ witnessZ
      productX_mulVec_witnessZ
      (not_mem_range_of_dotProduct productZ witnessZ witnessU
        productZ_mulVec_witnessU dotProduct_witnessU_witnessZ)
      hammingNorm_witnessZ
  · norm_num [logicalXDistance_shor, logicalZDistance_shor]
  · exact hammingNorm_witnessZ
  · exact productX_mulVec_witnessZ
  · exact productZ_mulVec_witnessU
  · exact dotProduct_witnessU_witnessZ
  · exact not_mem_range_of_dotProduct productZ witnessZ witnessU
      productZ_mulVec_witnessU dotProduct_witnessU_witnessZ

end E001
