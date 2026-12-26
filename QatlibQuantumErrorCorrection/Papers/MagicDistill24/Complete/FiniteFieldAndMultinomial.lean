/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# FiniteFieldAndMultinomial — General `𝔽_{2^s}` trace, seventh roots, and Lemma A.0.1

Formalizes the finite-field foundations of Wills–Hsieh–Yamasaki,
*Constant-Overhead Magic State Distillation*, arXiv:2408.07764v2:

* **Proposition 2.1.1 (p. 9, Eqs. (15)–(16))** for all `q = 2^s` (`s ≥ 1`):
  `𝔽₂`-linearity of the field trace `tr : 𝔽_q → 𝔽₂`, equal-half fibers
  (`|{γ | tr(γ) = 0}| = |{γ | tr(γ) = 1}| = q / 2`), and Frobenius invariance
  `tr(γ²) = tr(γ)`.
* **Claim 5.1.3 field core (p. 40, Eq. (242))** for all `s ≥ 1` with `3 ∤ s`:
  `gcd(2^s - 1, 7) = 1`, so `g ↦ g^7` is a group automorphism of `𝔽_q*` and every
  nonzero element of `𝔽_q` admits a unique nonzero seventh root.
* **Lemma A.0.1 (pp. 53–54, Eq. (307))** for every commutative ring of
  characteristic 2 (and hence every `𝔽_{2^s}`):
  `(∑ a, y a)^7 = ∑ a, (y a)^7 + ∑_{a ≠ b} ((y a)^6 y b + (y a)^5 (y b)^2 + (y a)^4 (y b)^3)
    + ∑_{a,b,c pairwise distinct} (y a)^4 (y b)^2 (y c)`.
-/

namespace Qatlib.Papers.MagicDistill24.Complete

open scoped BigOperators

/-- The finite field `𝔽_{2^s}` realized as `GaloisField 2 s`. -/
abbrev GF2 (s : ℕ) := GaloisField 2 s

noncomputable instance (s : ℕ) : Fintype (GF2 s) := Fintype.ofFinite (GF2 s)

noncomputable instance (s : ℕ) : DecidableEq (GF2 s) := Classical.decEq _

/-- Cardinality `|𝔽_{2^s}| = 2^s` for every `s ≥ 1`. -/
theorem card_GF2 (s : ℕ) (hs : 0 < s) : Fintype.card (GF2 s) = 2 ^ s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Fintype.card_eq_nat_card]
  exact GaloisField.card (p := 2) (n := s) (Nat.ne_of_gt hs)

/-- The field trace `tr : 𝔽_{2^s} → 𝔽₂`. -/
noncomputable def gf2Trace (s : ℕ) : GF2 s → ZMod 2 :=
  Algebra.trace (ZMod 2) (GF2 s)

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have hlt : b.val < 2 := b.isLt
  have h : b.val = 0 ∨ b.val = 1 := by omega
  rcases h with h | h
  · left
    exact ZMod.val_injective 2 (by rw [ZMod.val_zero]; exact h)
  · right
    exact ZMod.val_injective 2 (by rw [ZMod.val_one]; exact h)

/-- Characteristic-2 identity `x + x = 0` in `GF2 s`. -/
theorem gf2_add_self {s : ℕ} (x : GF2 s) : x + x = 0 := by
  have h2 : (2 : GF2 s) = 0 := CharTwo.two_eq_zero
  linear_combination h2 * x

/-- Characteristic-2 subtraction equals addition in `GF2 s`. -/
theorem gf2_sub_eq_add {s : ℕ} (x y : GF2 s) : x - y = x + y := by
  have h2 : (2 : GF2 s) = 0 := CharTwo.two_eq_zero
  linear_combination -h2 * y

/-- Characteristic-2 Frobenius `x^(2^s) = x` on `GF2 s` for `s ≥ 1`. -/
theorem gf2_pow_card {s : ℕ} (hs : 0 < s) (x : GF2 s) : x ^ (2 ^ s) = x := by
  have h := FiniteField.pow_card (K := GF2 s) x
  rwa [card_GF2 s hs] at h

/-- Nondegeneracy of the trace pairing `(x, y) ↦ tr(x * y)` on `GF2 s`. -/
theorem gf2Trace_pair_nondegenerate {s : ℕ} (x : GF2 s)
    (hx : ∀ y : GF2 s, gf2Trace s (x * y) = 0) : x = 0 :=
  (traceForm_nondegenerate (ZMod 2) (GF2 s)).1 x (fun y => hx y)

/-- Frobenius invariance `tr(γ²) = tr(γ)` on `GF2 s`. -/
theorem gf2Trace_sq {s : ℕ} (γ : GF2 s) : gf2Trace s (γ ^ 2) = gf2Trace s γ := by
  simpa only [gf2Trace, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
    using Algebra.trace_eq_of_algEquiv
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GF2 s)) γ

/-- Surjectivity of `tr : 𝔽_{2^s} → 𝔽₂`. -/
theorem gf2Trace_surjective (s : ℕ) : Function.Surjective (gf2Trace s) := by
  have hnonzero : ∃ x : GF2 s, gf2Trace s x ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (gf2Trace_pair_nondegenerate 1 (by simpa using h))
  obtain ⟨x, hx⟩ := hnonzero
  have hx1 : gf2Trace s x = 1 := (zmod2_eq_zero_or_one _).resolve_left hx
  intro b
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · exact ⟨0, map_zero (Algebra.trace (ZMod 2) (GF2 s))⟩
  · exact ⟨x, hx1⟩

/-- Half of `𝔽_{2^s}` has trace `0` and the other half has trace `1`. -/
theorem gf2Trace_fibers_half (s : ℕ) (hs : 0 < s) :
    (Finset.univ.filter fun γ : GF2 s => gf2Trace s γ = 0).card = 2 ^ s / 2 ∧
    (Finset.univ.filter fun γ : GF2 s => gf2Trace s γ = 1).card = 2 ^ s / 2 := by
  classical
  let tr := (Algebra.trace (ZMod 2) (GF2 s)).toAddMonoidHom
  have hcard := AddSubgroup.card_ker_mul_card_of_surjective (f := tr) (gf2Trace_surjective s)
  have hker : Nat.card tr.ker =
      (Finset.univ.filter fun γ : GF2 s => gf2Trace s γ = 0).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [hker, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, card_GF2 s hs] at hcard
  have h0 : (Finset.univ.filter fun γ : GF2 s => gf2Trace s γ = 0).card = 2 ^ s / 2 := by
    omega
  have hsplit :
      (Finset.univ.filter fun γ : GF2 s => gf2Trace s γ = 0).card +
      (Finset.univ.filter fun γ : GF2 s => gf2Trace s γ = 1).card = 2 ^ s := by
    have hdisj : Disjoint
        (Finset.univ.filter fun γ : GF2 s => gf2Trace s γ = 0)
        (Finset.univ.filter fun γ : GF2 s => gf2Trace s γ = 1) := by
      rw [Finset.disjoint_filter]
      intro γ _ h0' h1'
      rw [h0'] at h1'
      exact zero_ne_one h1'
    have hunion :
        (Finset.univ.filter fun γ : GF2 s => gf2Trace s γ = 0) ∪
        (Finset.univ.filter fun γ : GF2 s => gf2Trace s γ = 1) = Finset.univ := by
      ext γ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact zmod2_eq_zero_or_one (gf2Trace s γ)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_GF2 s hs]
  have heven : 2 ∣ 2 ^ s := dvd_pow_self 2 (Nat.ne_of_gt hs)
  refine ⟨h0, ?_⟩
  omega

/-- **Proposition 2.1.1 (arXiv:2408.07764v2, p. 9, Eqs. (15)–(16))** for every
prime-power field `𝔽_{2^s}` (`s ≥ 1`): `𝔽₂`-linearity of `tr`, exact half-and-half
trace fibers (`0` and `1`), and Frobenius invariance `tr(γ²) = tr(γ)`. -/
theorem proposition_2_1_1_general (s : ℕ) (hs : 0 < s) :
    (∀ (a : ZMod 2) (γ : GF2 s),
      gf2Trace s (algebraMap (ZMod 2) (GF2 s) a * γ) = a * gf2Trace s γ) ∧
    (∀ γ₁ γ₂ : GF2 s, gf2Trace s (γ₁ + γ₂) = gf2Trace s γ₁ + gf2Trace s γ₂) ∧
    ((Finset.univ.filter fun γ : GF2 s => gf2Trace s γ = 0).card = 2 ^ s / 2 ∧
     (Finset.univ.filter fun γ : GF2 s => gf2Trace s γ = 1).card = 2 ^ s / 2) ∧
    (∀ γ : GF2 s, gf2Trace s (γ ^ 2) = gf2Trace s γ) := by
  refine ⟨?_, ?_, gf2Trace_fibers_half s hs, gf2Trace_sq⟩
  · intro a γ
    rw [← Algebra.smul_def]
    exact (map_smul (Algebra.trace (ZMod 2) (GF2 s)) a γ).trans (smul_eq_mul a _)
  · exact fun γ₁ γ₂ => map_add (Algebra.trace (ZMod 2) (GF2 s)) γ₁ γ₂

/-! ## Seventh-root automorphism for all `s ≢ 0 (mod 3)` (Claim 5.1.3 field core) -/

/-- `2^s - 1` is coprime to `7` whenever `3 ∤ s`. -/
theorem coprime_two_pow_sub_one_seven {s : ℕ} (hs : ¬ 3 ∣ s) :
    Nat.Coprime (2 ^ s - 1) 7 := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 7)]
  intro hdvd
  have hmod : (2 ^ s) % 7 = 1 := by
    have hge : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega
  have hpow3 : ∀ k : ℕ, (2 ^ (3 * k)) % 7 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
      norm_num
  have hdecomp : s = 3 * (s / 3) + s % 3 := (Nat.div_add_mod s 3).symm
  have hrem : s % 3 = 1 ∨ s % 3 = 2 := by
    have hlt : s % 3 < 3 := Nat.mod_lt s (by norm_num)
    have hne0 : s % 3 ≠ 0 := fun h0 => hs (Nat.dvd_of_mod_eq_zero h0)
    omega
  rw [hdecomp, pow_add, Nat.mul_mod, hpow3] at hmod
  rcases hrem with hr | hr <;> rw [hr] at hmod <;> norm_num at hmod

/-- **Claim 5.1.3 field core (p. 40, Eq. (242))**: for every `s ≥ 1` with
`s ≢ 0 (mod 3)`, `g ↦ g^7` is a group automorphism of `(𝔽_{2^s})*`, and every
nonzero `ω ∈ 𝔽_{2^s}` has a unique nonzero seventh root `w` (`w^7 = ω`). -/
theorem seventh_power_bijective_of_not_dvd_three {s : ℕ} (hs : 0 < s) (h3 : ¬ 3 ∣ s) :
    Function.Bijective (fun g : (GF2 s)ˣ => g ^ 7) ∧
    ∀ ω : GF2 s, ω ≠ 0 → ∃! w : GF2 s, w ≠ 0 ∧ w ^ 7 = ω := by
  have hcard : Nat.card (GF2 s)ˣ = 2 ^ s - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, card_GF2 s hs]
  have hcop : (Nat.card (GF2 s)ˣ).Coprime 7 := by
    rw [hcard]
    exact coprime_two_pow_sub_one_seven h3
  have hbij : Function.Bijective (fun g : (GF2 s)ˣ => g ^ 7) :=
    Nat.Coprime.pow_left_bijective (n := 7) hcop
  refine ⟨hbij, fun ω hω => ?_⟩
  obtain ⟨g, hg⟩ := hbij.surjective (Units.mk0 ω hω)
  have hg' : g ^ 7 = Units.mk0 ω hω := hg
  have hg_val : (g : GF2 s) ^ 7 = ω := by
    have hval : ((g ^ 7 : (GF2 s)ˣ) : GF2 s) = ω := by rw [hg', Units.val_mk0]
    rwa [Units.val_pow_eq_pow_val] at hval
  refine ⟨(g : GF2 s), ⟨Units.ne_zero g, hg_val⟩, ?_⟩
  rintro w ⟨hw0, hw7⟩
  have hu : (Units.mk0 w hw0) ^ 7 = g ^ 7 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_mk0, hw7, hg_val]
  have heq := hbij.injective hu
  simpa using congrArg Units.val heq

/-! ## Lemma A.0.1: Multinomial seventh-power expansion in characteristic 2 -/

section CharTwoMultinomial

variable {R : Type*} [CommRing R] [CharP R 2]

private theorem char2_two (R : Type*) [CommRing R] [CharP R 2] : (2 : R) = 0 :=
  CharP.cast_eq_zero R 2

private theorem char2_add_sq (x y : R) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination char2_two R * x * y

private theorem char2_add_cube (x y : R) :
    (x + y) ^ 3 = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by
  linear_combination char2_two R * (x ^ 2 * y + x * y ^ 2)

private theorem char2_add_pow4 (x y : R) : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  rw [show (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 by ring, char2_add_sq, char2_add_sq]
  ring

private theorem char2_add_pow5 (x y : R) :
    (x + y) ^ 5 = x ^ 5 + x ^ 4 * y + x * y ^ 4 + y ^ 5 := by
  rw [show (x + y) ^ 5 = (x + y) ^ 4 * (x + y) by ring, char2_add_pow4]
  ring

private theorem char2_add_pow7 (x y : R) :
    (x + y) ^ 7 = x ^ 7 + x ^ 6 * y + x ^ 5 * y ^ 2 + x ^ 4 * y ^ 3 +
      x ^ 3 * y ^ 4 + x ^ 2 * y ^ 5 + x * y ^ 6 + y ^ 7 := by
  rw [show (x + y) ^ 7 = (x + y) ^ 4 * ((x + y) ^ 2 * (x + y)) by ring,
    char2_add_pow4, char2_add_sq]
  ring

/-- Appendix A, Eq. (308): `(∑_{a ∈ S} y a)^2 = ∑_{a ∈ S} (y a)^2` in char 2. -/
theorem sum_pow_two_char2 {ι : Type*} (S : Finset ι) (y : ι → R) :
    (∑ a ∈ S, y a) ^ 2 = ∑ a ∈ S, y a ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, char2_add_sq, ih]

/-- Appendix A, Eq. (313): `(∑_{a ∈ S} y a)^4 = ∑_{a ∈ S} (y a)^4` in char 2. -/
theorem sum_pow_four_char2 {ι : Type*} (S : Finset ι) (y : ι → R) :
    (∑ a ∈ S, y a) ^ 4 = ∑ a ∈ S, y a ^ 4 := by
  rw [show (∑ a ∈ S, y a) ^ 4 = ((∑ a ∈ S, y a) ^ 2) ^ 2 by ring,
    sum_pow_two_char2, sum_pow_two_char2]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Factorized characteristic-2 seventh power:
`(∑ y a)^7 = ∑ a, ∑ b, ∑ c, (y a)^4 * (y b)^2 * (y c)`. -/
theorem sum_pow_seven_triple_char2 {ι : Type*} (S : Finset ι) (y : ι → R) :
    (∑ a ∈ S, y a) ^ 7 = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, y a ^ 4 * y b ^ 2 * y c := by
  calc (∑ a ∈ S, y a) ^ 7
      = (∑ a ∈ S, y a ^ 4) * (∑ b ∈ S, y b ^ 2) * (∑ c ∈ S, y c) := by
        rw [show (∑ a ∈ S, y a) ^ 7 = (∑ a ∈ S, y a) ^ 4 * (∑ a ∈ S, y a) ^ 2 * (∑ a ∈ S, y a) by ring,
          sum_pow_four_char2, sum_pow_two_char2]
    _ = (∑ a ∈ S, ∑ b ∈ S, y a ^ 4 * y b ^ 2) * (∑ c ∈ S, y c) := by
        congr 1
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, y a ^ 4 * y b ^ 2 * y c := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _

/-- **Lemma A.0.1 (arXiv:2408.07764v2, pp. 53–54, Eq. (307))**: for any finite
index set `S` and elements `y_a` in a commutative ring of characteristic 2
(in particular `𝔽_{2^s}`),
`(∑_a y_a)^7 = ∑_a y_a^7 + ∑_{a ≠ b} (y_a^6 y_b + y_a^5 y_b^2 + y_a^4 y_b^3)
  + ∑_{a,b,c pairwise distinct} y_a^4 y_b^2 y_c`. -/
theorem lemma_A_0_1_multinomial_seventh {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (y : ι → R) :
    (∑ a ∈ S, y a) ^ 7 =
      (∑ a ∈ S, y a ^ 7) +
      (∑ a ∈ S, ∑ b ∈ S.erase a,
        (y a ^ 6 * y b + y a ^ 5 * y b ^ 2 + y a ^ 4 * y b ^ 3)) +
      (∑ a ∈ S, ∑ b ∈ S.erase a, ∑ c ∈ (S.erase a).erase b,
        y a ^ 4 * y b ^ 2 * y c) := by
  rw [sum_pow_seven_triple_char2]
  -- Split each inner sum `(b, c)` into `a=b=c`, the three two-index cases, and pairwise distinct.
  have hinner : ∀ a ∈ S,
      (∑ b ∈ S, ∑ c ∈ S, y a ^ 4 * y b ^ 2 * y c) =
      y a ^ 7 +
      (∑ b ∈ S.erase a, (y a ^ 6 * y b + y a ^ 5 * y b ^ 2 + y a ^ 4 * y b ^ 3)) +
      (∑ b ∈ S.erase a, ∑ c ∈ (S.erase a).erase b, y a ^ 4 * y b ^ 2 * y c) := by
    intro a ha
    have hsplit_b : ∀ f : ι → R, (∑ b ∈ S, f b) = f a + ∑ b ∈ S.erase a, f b :=
      fun f => (Finset.add_sum_erase S f ha).symm
    rw [hsplit_b (fun b => ∑ c ∈ S, y a ^ 4 * y b ^ 2 * y c)]
    rw [hsplit_b (fun c => y a ^ 4 * y a ^ 2 * y c)]
    have hba : ∀ b ∈ S.erase a,
        (∑ c ∈ S, y a ^ 4 * y b ^ 2 * y c) =
          y a ^ 4 * y b ^ 2 * y a +
          y a ^ 4 * y b ^ 2 * y b +
          ∑ c ∈ (S.erase a).erase b, y a ^ 4 * y b ^ 2 * y c := by
      intro b hb
      rw [hsplit_b (fun c => y a ^ 4 * y b ^ 2 * y c)]
      have hba_mem : b ∈ S.erase a := hb
      rw [(Finset.add_sum_erase (S.erase a) (fun c => y a ^ 4 * y b ^ 2 * y c) hba_mem).symm]
      ring
    rw [Finset.sum_congr rfl hba]
    simp only [Finset.sum_add_distrib]
    have hpow7 : y a ^ 4 * y a ^ 2 * y a = y a ^ 7 := by ring
    have h1 : (∑ b ∈ S.erase a, y a ^ 4 * y a ^ 2 * y b) =
        ∑ b ∈ S.erase a, y a ^ 6 * y b :=
      Finset.sum_congr rfl fun b _ => by ring
    have h2 : (∑ b ∈ S.erase a, y a ^ 4 * y b ^ 2 * y a) =
        ∑ b ∈ S.erase a, y a ^ 5 * y b ^ 2 :=
      Finset.sum_congr rfl fun b _ => by ring
    have h3 : (∑ b ∈ S.erase a, y a ^ 4 * y b ^ 2 * y b) =
        ∑ b ∈ S.erase a, y a ^ 4 * y b ^ 3 :=
      Finset.sum_congr rfl fun b _ => by ring
    rw [hpow7, h1, h2, h3]
    ring
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_add_distrib]

/-- Specialization of Lemma A.0.1 to `Fin m → GF2 s` for any `s ≥ 1`. -/
theorem lemma_A_0_1_gf2 (s m : ℕ) (y : Fin m → GF2 s) :
    (∑ a : Fin m, y a) ^ 7 =
      (∑ a : Fin m, y a ^ 7) +
      (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
        (y a ^ 6 * y b + y a ^ 5 * y b ^ 2 + y a ^ 4 * y b ^ 3)) +
      (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase b,
        y a ^ 4 * y b ^ 2 * y c) :=
  lemma_A_0_1_multinomial_seventh Finset.univ y

end CharTwoMultinomial

end Qatlib.Papers.MagicDistill24.Complete
