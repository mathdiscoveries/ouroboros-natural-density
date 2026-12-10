/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalExpectation
public import OuroborosNaturalDensity.Stage2AntiConc

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 2 Lemma 2.1: Block-Product Anti-Concentration

Pure-kernel Lean 4 formalization of Lemma 2.1 of `classical-stages-1-2-fourier.md`:
for every `d : ℕ` and every target product `D : ℕ`,
`clBlockProb d (fun ws => clBlockProd ws = D) ≤ 1 / Real.sqrt (2 * d + 1)`
(and hence `≤ 1 / Real.sqrt (d + 1)`), using the exact bijection between `Fin d → ClBlock`
and `Fin (2 * d) → Bool` together with `OuroborosNaturalDensity.binom_div_two_pow_le_inv_sqrt`.
-/

/-- Exact bijection between `d` length-2 blocks and `2 * d` binary bits. -/
def clBlockBitsEquiv (d : ℕ) : (Fin d → ClBlock) ≃ (Fin (2 * d) → Bool) where
  toFun ws k := ws ⟨k.1 / 2, by omega⟩ ⟨k.1 % 2, by omega⟩
  invFun bits i j := bits ⟨2 * i.1 + j.1, by omega⟩
  left_inv ws := by
    funext i j
    have hdiv : (2 * i.1 + j.1) / 2 = i.1 := by omega
    have hmod : (2 * i.1 + j.1) % 2 = j.1 := by omega
    simp [hdiv, hmod]
  right_inv bits := by
    funext k
    have hrec : 2 * (k.1 / 2) + k.1 % 2 = k.1 := by omega
    simp [hrec]

/-- Count of `true` bits in a length-`n` binary word. -/
def bitWordOnes {n : ℕ} (bits : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => bits k = true)).card

/-- Exact correspondence between `clBlockTotalOnes` and `bitWordOnes`. -/
lemma clBlockTotalOnes_eq_bitWordOnes (d : ℕ) (ws : Fin d → ClBlock) :
    clBlockTotalOnes ws = bitWordOnes (clBlockBitsEquiv d ws) := by
  unfold clBlockTotalOnes bitWordOnes clBlockOnes
  have hbij :
      (Finset.univ.filter (fun k : Fin (2 * d) => clBlockBitsEquiv d ws k = true)).card =
        ∑ i : Fin d, ((if ws i 0 then 1 else 0) + (if ws i 1 then 1 else 0)) := by
    let e : Fin (2 * d) ≃ Fin d × Fin 2 :=
      { toFun := fun k => (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
        invFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
        left_inv := fun k => by ext; dsimp; omega
        right_inv := fun ⟨i, j⟩ => by ext <;> dsimp <;> omega }
    have hcard :
        (Finset.univ.filter (fun k : Fin (2 * d) => clBlockBitsEquiv d ws k = true)).card =
          (Finset.univ.filter (fun p : Fin d × Fin 2 => ws p.1 p.2 = true)).card := by
      refine Finset.card_bij (fun k _ => e k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa [e, clBlockBitsEquiv] using hk
      · intro k₁ _ k₂ _ h
        exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have h1 : (2 * p.1.1 + p.2.1) / 2 = p.1.1 := by have := p.2.2; omega
        have h2 : (2 * p.1.1 + p.2.1) % 2 = p.2.1 := by have := p.2.2; omega
        simpa [clBlockBitsEquiv, e, h1, h2] using hp
    rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fin.sum_univ_two]
  exact hbij.symm

/-- Exact count of binary words of length `n` with exactly `s` `true` bits is `Nat.choose n s`. -/
lemma card_bitWordOnes_eq (n s : ℕ) :
    (Finset.univ.filter (fun bits : Fin n → Bool => bitWordOnes bits = s)).card =
      Nat.choose n s := by
  let S : Finset (Finset (Fin n)) := Finset.powersetCard s (Finset.univ : Finset (Fin n))
  have hS : S.card = Nat.choose n s := by
    simp [S]
  rw [← hS]
  refine Finset.card_bij
    (fun bits _ => Finset.univ.filter (fun k : Fin n => bits k = true)) ?_ ?_ ?_
  · intro bits hbits
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbits
    simp only [S, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact hbits
  · intro b₁ _ b₂ _ h
    funext k
    have hk : k ∈ Finset.univ.filter (fun j : Fin n => b₁ j = true) ↔
        k ∈ Finset.univ.filter (fun j : Fin n => b₂ j = true) := by rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    cases h1 : b₁ k <;> cases h2 : b₂ k <;> simp_all
  · intro A hA
    simp only [S, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
    refine ⟨fun k => decide (k ∈ A), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold bitWordOnes
      have hfil : Finset.univ.filter (fun k : Fin n => decide (k ∈ A) = true) = A := by
        ext k; simp
      rw [hfil, hA]
    · ext k; simp

/-- **Lemma 2.1 (Exact binomial block-product anti-concentration):**
    For all `d D : ℕ`, `Pr(∏_{j < d} A_j = D) ≤ 1 / √(2 * d + 1)`. -/
theorem cl_block_prod_anti_conc (d D : ℕ) :
    clBlockProb d (fun ws => clBlockProd ws = D) ≤ 1 / Real.sqrt (2 * (d : ℝ) + 1) := by
  by_cases hpow : ∃ s : ℕ, D = 3 ^ s
  · rcases hpow with ⟨s, rfl⟩
    have hprob :
        clBlockProb d (fun ws => clBlockProd ws = 3 ^ s) =
          ((Finset.univ.filter (fun ws : Fin d → ClBlock => clBlockTotalOnes ws = s)).card : ℝ) /
            (4 : ℝ) ^ d := by
      unfold clBlockProb clBlockExpect
      have hsum :
          (∑ ws : Fin d → ClBlock, if clBlockProd ws = 3 ^ s then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun ws : Fin d → ClBlock => clBlockTotalOnes ws = s)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl (fun ws _ => ?_)
        rw [clBlockProd_eq_pow_three]
        have hinj : (3 ^ clBlockTotalOnes ws = 3 ^ s) ↔ (clBlockTotalOnes ws = s) :=
          Nat.pow_right_injective (by norm_num : 2 ≤ 3) |>.eq_iff
        by_cases h : clBlockTotalOnes ws = s
        · simp [hinj, h]
        · simp [hinj, h]
      rw [hsum, one_div, inv_mul_eq_div]
    have hcard_eq :
        (Finset.univ.filter (fun ws : Fin d → ClBlock => clBlockTotalOnes ws = s)).card =
          Nat.choose (2 * d) s := by
      rw [← card_bitWordOnes_eq (2 * d) s]
      refine Finset.card_bij (fun ws _ => clBlockBitsEquiv d ws) ?_ ?_ ?_
      · intro ws hws
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hws ⊢
        rw [← clBlockTotalOnes_eq_bitWordOnes]
        exact hws
      · intro w₁ _ w₂ _ h
        exact (clBlockBitsEquiv d).injective h
      · intro bits hbits
        refine ⟨(clBlockBitsEquiv d).symm bits, ?_, (clBlockBitsEquiv d).apply_symm_apply bits⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbits ⊢
        rw [clBlockTotalOnes_eq_bitWordOnes, (clBlockBitsEquiv d).apply_symm_apply]
        exact hbits
    rw [hprob, hcard_eq]
    have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ (2 * d) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
    rw [h4]
    have hbd := binom_div_two_pow_le_inv_sqrt (2 * d) s
    simpa [Nat.cast_mul] using hbd
  · have hzero : clBlockProb d (fun ws => clBlockProd ws = D) = 0 := by
      unfold clBlockProb clBlockExpect
      have hsum : (∑ ws : Fin d → ClBlock, if clBlockProd ws = D then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun ws _ => ?_)
        have hne : clBlockProd ws ≠ D := by
          intro heq
          apply hpow
          exact ⟨clBlockTotalOnes ws, by rw [← heq, clBlockProd_eq_pow_three]⟩
        simp [hne]
      rw [hsum, mul_zero]
    rw [hzero]
    positivity

/-- Convenient weaker form `Pr(∏_{j < d} A_j = D) ≤ 1 / √(d + 1)`. -/
theorem cl_block_prod_anti_conc_simple (d D : ℕ) :
    clBlockProb d (fun ws => clBlockProd ws = D) ≤ 1 / Real.sqrt ((d : ℝ) + 1) := by
  have h1 := cl_block_prod_anti_conc d D
  have hle : (d : ℝ) + 1 ≤ 2 * (d : ℝ) + 1 := by linarith
  have hsq : Real.sqrt ((d : ℝ) + 1) ≤ Real.sqrt (2 * (d : ℝ) + 1) := Real.sqrt_le_sqrt hle
  have hpos : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  exact le_trans h1 (one_div_le_one_div_of_le hpos hsq)

end ClassicalNaturalDensity
