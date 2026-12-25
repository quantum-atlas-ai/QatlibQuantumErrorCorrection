module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliAlgebra.CliffordStabilizerCoreDefs
public import Qatlib.Concepts.Information.Instruments.AdaptiveCP.BranchTrace.QuantumChannel
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.MixedFidelityDefs
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws

/-!
# Confirmed Boundary Errata for Cleve (1996)

Richard Cleve, *Quantum Stabilizer Codes and Classical Linear Codes*, arXiv:quant-ph/9612048v1, §1, p. 3, Theorems 1 and 2.
-/

section E001

@[expose] public section

namespace StabClassic96

abbrev PauliVec (n : ℕ) :=
  Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec n ×
    Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec n

structure StabCode (n k : ℕ) where
  gen : Fin (n - k) → PauliVec n
  comm : ∀ i j, Qatlib.Concepts.PauliClifford.PauliAlgebra.symplecticForm (gen i) (gen j) = 0
  indep : LinearIndependent (ZMod 2) gen

def sympWt {n : ℕ} (v : PauliVec n) : ℕ :=
  (Finset.univ.filter fun i => v.1 i ≠ 0 ∨ v.2 i ≠ 0).card

def syndrome {n k : ℕ} (Q : StabCode n k) (v : PauliVec n) : Fin (n - k) → ZMod 2 :=
  fun i => Qatlib.Concepts.PauliClifford.PauliAlgebra.symplecticForm (Q.gen i) v

def sympSpan {n k : ℕ} (Q : StabCode n k) : Submodule (ZMod 2) (PauliVec n) :=
  Submodule.span (ZMod 2) (Set.range Q.gen)

def StabCorrectsT {n k : ℕ} (Q : StabCode n k) (t : ℕ) : Prop :=
  ∀ v : PauliVec n, sympWt v ≤ 2 * t →
    (∀ i, syndrome Q v i = 0) → v ∈ sympSpan Q

def ClassicalCorrectsT {N : ℕ} (C : Submodule (ZMod 2) (Fin N → ZMod 2)) (t : ℕ) : Prop :=
  ∀ v ∈ C, hammingNorm v ≠ 0 → 2 * t + 1 ≤ hammingNorm v

def Candidate : Prop :=
  ∀ n k t : ℕ, k ≤ n →
    (∃ Q : StabCode n k, StabCorrectsT Q t) →
    ∃ C : Submodule (ZMod 2) (Fin (n - 1) → ZMod 2),
      Module.finrank (ZMod 2) C = k ∧ ClassicalCorrectsT C t

end StabClassic96

end

/-!
# Refutation of `StabClassic96.Candidate`

The candidate asserts that for all `n k t` with `k ≤ n`, any stabilizer code
`Q : StabCode n k` with `StabCorrectsT Q t` yields a classical binary code
`C ≤ Fin (n-1) → ZMod 2` with `finrank C = k` and `ClassicalCorrectsT C t`.

For `t = 0` the hypothesis `StabCorrectsT Q 0` is satisfied by the code with no
generators (`k = n`): the only Pauli of symplectic weight at most zero is `0`,
which lies in every span. The conclusion then asks for a subspace of dimension
`n` inside `Fin (n-1) → ZMod 2`, a space of dimension `n - 1`. The witness
`(n, k, t) = (1, 1, 0)` refutes the candidate.
-/

/-- The stabilizer code with no generators on `n` qubits: all `n` qubits are logical. -/
def trivialCode (n : ℕ) : StabClassic96.StabCode n n where
  gen i := Fin.elim0 (Fin.cast (Nat.sub_self n) i)
  comm i := Fin.elim0 (Fin.cast (Nat.sub_self n) i)
  indep := linearIndependent_iff'.2 fun _ _ _ i _ => Fin.elim0 (Fin.cast (Nat.sub_self n) i)

/-- With `t = 0` the code with no generators satisfies `StabCorrectsT`: the only vector of
symplectic weight at most `2 * 0 = 0` is the zero Pauli, which lies in every span. -/
theorem trivialCode_corrects (n : ℕ) : StabClassic96.StabCorrectsT (trivialCode n) 0 := by
  intro v hv _
  have h0 : StabClassic96.sympWt v ≤ 0 := by simpa using hv
  have hv' : ∀ i : Fin n, v.1 i = 0 ∧ v.2 i = 0 := by
    intro i
    have h :=
      Finset.card_filter_eq_zero_iff.1 (Nat.le_zero.1 h0) i (Finset.mem_univ i)
    simp at h
    exact h
  have hv0 : v = 0 := Prod.ext (funext fun i => (hv' i).1) (funext fun i => (hv' i).2)
  rw [hv0]
  exact Submodule.zero_mem _

/-- Confirmed boundary erratum e001 (§1, p. 3, Theorem 1): without the side condition k < n, a 0-error-correcting ((1, 1)) stabilizer code exists while no (0, 1) classical binary linear code exists. -/
public theorem QatlibQuantumErrorCorrection.Papers.StabClassic96.thm1_missing_k_lt_n_counterexample : ¬ StabClassic96.Candidate := by
  intro h
  obtain ⟨C, hrank, -⟩ := h 1 1 0 (le_refl 1) ⟨trivialCode 1, trivialCode_corrects 1⟩
  have h1 := Submodule.finrank_mono (s := C) (t := ⊤) le_top
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  omega

end E001

section E002

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open scoped BigOperators

namespace StabClassic96.Theorem2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A binary symplectic label `(a|b)` for one stabilizer generator. -/
abbrev PauliLabel (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- The modulo-two dot product from equation (1). -/
def mod2Dot (n : ℕ) (a b : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i, a i * b i

/-- The symplectic form whose vanishing expresses commutativity. -/
def mod2Symp (n : ℕ) (v w : PauliLabel n) : ZMod 2 :=
  mod2Dot n v.1 w.2 + mod2Dot n w.1 v.2

/-- Independent, pairwise commuting, plus-one stabilizer generators. -/
structure StabCode (n k : ℕ) where
  gen : Fin (n - k) → PauliLabel n
  comm : ∀ i j, mod2Symp n (gen i) (gen j) = 0
  indep : LinearIndependent (ZMod 2) gen

/-- The computational-basis bits indexed by a `Fin (2^n)` register index. -/
def computationalBits (n : ℕ) : Fin (2 ^ n) → Fin n → Fin 2 :=
  finFunctionFinEquiv.symm

/-- The elementary Pauli matrices in the order `I, X, Y, Z`. -/
def localPauli (u : Fin 4) (a b : Fin 2) : ℂ :=
  if u = 0 then
    if a = b then 1 else 0
  else if u = 1 then
    if a = b then 0 else 1
  else if u = 2 then
    if a = b then 0 else Complex.I * (-1) ^ (b : ℕ)
  else
    if a = b then (-1) ^ (b : ℕ) else 0

/-- A tensor product of local Pauli matrices, with one factor per qubit. -/
def pauliString (n : ℕ) (x : Fin n → Fin 4) : Operator (2 ^ n) :=
  Matrix.of fun r c =>
    ∏ i, localPauli (x i) (computationalBits n r i) (computationalBits n c i)

/-- The local matrix encoded by the binary stabilizer label `(a|b)`. -/
def stabilizerLocal (a b : ZMod 2) (r c : Fin 2) : ℂ :=
  if a = 0 ∧ b = 0 then
    if r = c then 1 else 0
  else if a = 1 ∧ b = 0 then
    if r = c then 0 else 1
  else if a = 1 ∧ b = 1 then
    if r = c then 0 else Complex.I * (-1) ^ (c : ℕ)
  else
    if r = c then (-1) ^ (c : ℕ) else 0

/-- The plus-one Pauli operator given by stabilizer generator `i`. -/
def stabilizerGenerator (n k : ℕ) (Q : StabCode n k) (i : Fin (n - k)) :
    Operator (2 ^ n) :=
  Matrix.of fun r c =>
    ∏ j, stabilizerLocal ((Q.gen i).1 j) ((Q.gen i).2 j)
      (computationalBits n r j) (computationalBits n c j)

/-- The product probability of an independent Pauli error string. -/
noncomputable def depolWeight (n : ℕ) (δ : ℝ) (x : Fin n → Fin 4) : ℝ :=
  ∏ i, if x i = 0 then 1 - δ else δ / 3

/-- The independent depolarizing channel as a Pauli Kraus mixture. -/
noncomputable def depolOutput (n : ℕ) (δ : ℝ) (ρ : Operator (2 ^ n)) :
    Operator (2 ^ n) :=
  ∑ x : Fin n → Fin 4,
    (depolWeight n δ x) •
      (pauliString n x * ρ * (pauliString n x)ᴴ)

/-- The vectors fixed by every plus-one stabilizer generator. -/
def StabilizerFixed (n k : ℕ) (Q : StabCode n k) (v : QState (Fin (2 ^ n))) : Prop :=
  ∀ i, (stabilizerGenerator n k Q i).mulVec v = v

/-- An isometric encoding whose range is exactly the stabilizer fixed space. -/
def IsStabilizerEncoding (n k : ℕ) (Q : StabCode n k)
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ k)) ℂ) : Prop :=
  E.Isometry ∧
    ∀ v : QState (Fin (2 ^ n)),
      StabilizerFixed n k Q v ↔
        ∃ ψ : QState (Fin (2 ^ k)), E.mulVec ψ = v

/-- The product probability of an independent binary error string. -/
def bscWeight (n : ℕ) (δ : ℝ) (e : Fin n → ZMod 2) : ℝ :=
  ∏ i, if e i = 0 then 1 - δ else δ

/-- Theorem 2, including its literal `k = n` and zero-noise boundaries. -/
def Candidate : Prop :=
  ∀ (n k : ℕ), k ≤ n → ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ δ ∈ Set.Icc (0 : ℝ) 1,
    (∃ Q : StabCode n k,
      ∃ E : Matrix (Fin (2 ^ n)) (Fin (2 ^ k)) ℂ,
        ∃ R : QuantumChannel (2 ^ n) (2 ^ k),
          IsStabilizerEncoding n k Q E ∧
            ∀ ψ : QState (Fin (2 ^ k)), Normalized ψ →
              1 - ε ≤
                (Froot (outerProduct ψ)
                  (R.map (depolOutput n δ (outerProduct (E.mulVec ψ))))) ^ 2) →
    ∃ C : Submodule (ZMod 2) (Fin (n - 1) → ZMod 2),
      Module.finrank (ZMod 2) C = k ∧
      ∃ enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (n - 1) → ZMod 2),
        Set.range enc = ↑C ∧
        ∃ decode : (Fin (n - 1) → ZMod 2) → (Fin k → ZMod 2),
          ∀ x : Fin k → ZMod 2,
            1 - ε ≤
              ∑ e : Fin (n - 1) → ZMod 2,
                bscWeight (n - 1) δ e *
                  (if decode (enc x + e) = x then (1 : ℝ) else 0)

end StabClassic96.Theorem2

end

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MixedFidelity.FidelityMetric

local instance isEmptyFinOneSubOne : IsEmpty (Fin (1 - 1)) := by
  constructor
  intro i
  have hi : (1 : ℕ) - 1 = 0 := by decide
  rw [hi] at i
  exact Fin.elim0 i

/-- Confirmed boundary erratum e002 (§1, p. 3, Theorem 2): without the side condition k < n, a (1, 0)-error-correcting ((1, 1)) stabilizer code exists while no (0, 1) classical binary linear code exists. -/
public theorem QatlibQuantumErrorCorrection.Papers.StabClassic96.thm2_missing_k_lt_n_counterexample : ¬ StabClassic96.Theorem2.Candidate := by
  intro h
  let Q : StabClassic96.Theorem2.StabCode 1 1 :=
    { gen := fun i => Fin.elim0 i
      comm := fun i => Fin.elim0 i
      indep := linearIndependent_empty_type }
  let E : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := 1
  let R : QuantumChannel (2 ^ 1) (2 ^ 1) :=
    Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel.id (2 ^ 1)
  have hE : E.Isometry := by
    unfold Matrix.Isometry
    simp [E]
  have henc : StabClassic96.Theorem2.IsStabilizerEncoding 1 1 Q E := by
    refine ⟨hE, ?_⟩
    intro v
    constructor
    · intro _
      exact ⟨v, by simp [E]⟩
    · intro _
      exact fun i => Fin.elim0 i
  have hf : ∀ ψ : QState (Fin (2 ^ 1)), Normalized ψ →
      1 - (1 : ℝ) ≤
        (Froot (outerProduct ψ)
          (R.map (StabClassic96.Theorem2.depolOutput 1 0 (outerProduct (E.mulVec ψ))))) ^ 2 := by
    intro ψ _
    simpa using sq_nonneg (Froot (outerProduct ψ)
      (R.map (StabClassic96.Theorem2.depolOutput 1 0 (outerProduct (E.mulVec ψ)))))
  have hp := h 1 1 le_rfl 1 (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩)
    0 (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) ⟨Q, E, R, henc, hf⟩
  rcases hp with ⟨C, hC, _enc, _hrange, _decode, _hsucc⟩
  have hzero : Module.finrank (ZMod 2) (Fin 0 → ZMod 2) = 0 := by
    rw [Module.finrank_pi]
    simp
  have hle := Submodule.finrank_le C
  rw [hzero, hC] at hle
  omega

end E002
