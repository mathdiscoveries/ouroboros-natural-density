/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Tactic

@[expose] public section

namespace OuroborosNaturalDensity

/-- Decimal Stage 3 modulus-cut (3.2) valuation ceilings (`check.py` lines 233–253):
    `r_3 = 4/15 + 1/1000 = 803/3000`, `r_5 = 1/6 + 1/1000 = 503/3000`,
    `r_7 = 1/30 + 1/1000 = 103/3000`. -/
def decCutE3 (k : ℕ) : ℕ := (803 * k + 2999) / 3000
def decCutE5 (k : ℕ) : ℕ := (503 * k + 2999) / 3000
def decCutE7 (k : ℕ) : ℕ := (103 * k + 2999) / 3000

/-- Decimal Stage 3 modulus-cut (3.2) successor length
    `k_next = ceil(log₂(3^e3 * 5^e5 * 7^e7)) = Nat.log2 (3^e3 * 5^e5 * 7^e7 - 1) + 1`. -/
def decCutNext (k : ℕ) : ℕ :=
  Nat.log2 (3 ^ decCutE3 k * 5 ^ decCutE5 k * 7 ^ decCutE7 k - 1) + 1

/-- Finite-range decimal Stage 3 modulus-cut census (`check.py` lines 241–253):
    `decCutNext 61 ≥ 61` (exact equality `61`) and `decCutNext k < k` for every `62 ≤ k ≤ 85`
    (`List.range' 62 24`). Pure kernel `decide`. -/
theorem dec_cut_census_max_61 :
    decCutNext 61 ≥ 61 ∧ ∀ k ∈ List.range' 62 24, decCutNext k < k := by
  decide

/-- Auxiliary finite check covering `86 ≤ k ≤ 88` to connect `dec_cut_census_max_61`
    cleanly to the `a = 100` integer power bound valid for all `k ≥ 89`. -/
lemma dec_cut_86_88 :
    decCutNext 86 < 86 ∧ decCutNext 87 < 87 ∧ decCutNext 88 < 88 := by
  decide

/-- Universal decimal Stage 3 modulus-cut (3.2) contraction:
    `decCutNext k < k` for EVERY `k ≥ 62` in pure `ℕ` (combining the finite census on
    `62 ≤ k ≤ 88` with exact 100th-power integer inequalities `3^100 < 2^159`, `5^100 < 2^233`,
    and `7^100 < 2^281` for all `k ≥ 89`). Parallels `ClassicalStage12.cl_cut_contraction_all_ge_13`. -/
theorem dec_cut_contraction_all_ge_62 (k : ℕ) (hk : 62 ≤ k) :
    decCutNext k < k := by
  by_cases hlt86 : k < 86
  · have hmem : k ∈ List.range' 62 24 := by
      rw [List.mem_range']
      exact ⟨k - 62, by omega, by omega⟩
    exact dec_cut_census_max_61.2 k hmem
  · by_cases hlt89 : k < 89
    · have hcases : k = 86 ∨ k = 87 ∨ k = 88 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact dec_cut_86_88.1
      · exact dec_cut_86_88.2.1
      · exact dec_cut_86_88.2.2
    · have hk89 : 89 ≤ k := by omega
      set e3 := decCutE3 k
      set e5 := decCutE5 k
      set e7 := decCutE7 k
      have he3_pos : 1 ≤ e3 := by dsimp [e3, decCutE3]; omega
      have he5_pos : 1 ≤ e5 := by dsimp [e5, decCutE5]; omega
      have he7_pos : 1 ≤ e7 := by dsimp [e7, decCutE7]; omega
      have h3_100 : 3 ^ 100 < 2 ^ 159 := by decide
      have h5_100 : 5 ^ 100 < 2 ^ 233 := by decide
      have h7_100 : 7 ^ 100 < 2 ^ 281 := by
        rw [show (281 : ℕ) = 200 + 81 by decide, pow_add]; decide
      have h3_pow : (3 ^ e3) ^ 100 < 2 ^ (159 * e3) := by
        calc
          (3 ^ e3) ^ 100 = (3 ^ 100) ^ e3 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (2 ^ 159) ^ e3 := Nat.pow_lt_pow_left h3_100 (by omega)
          _ = 2 ^ (159 * e3) := by rw [← pow_mul]
      have h5_pow : (5 ^ e5) ^ 100 < 2 ^ (233 * e5) := by
        calc
          (5 ^ e5) ^ 100 = (5 ^ 100) ^ e5 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (2 ^ 233) ^ e5 := Nat.pow_lt_pow_left h5_100 (by omega)
          _ = 2 ^ (233 * e5) := by rw [← pow_mul]
      have h7_pow : (7 ^ e7) ^ 100 < 2 ^ (281 * e7) := by
        calc
          (7 ^ e7) ^ 100 = (7 ^ 100) ^ e7 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (2 ^ 281) ^ e7 := Nat.pow_lt_pow_left h7_100 (by omega)
          _ = 2 ^ (281 * e7) := by rw [← pow_mul]
      have hexp : 159 * e3 + 233 * e5 + 281 * e7 < 100 * (k - 1) := by
        have h1 : 3000 * e3 ≤ 803 * k + 2999 := by dsimp [e3, decCutE3]; omega
        have h2 : 3000 * e5 ≤ 503 * k + 2999 := by dsimp [e5, decCutE5]; omega
        have h3 : 3000 * e7 ≤ 103 * k + 2999 := by dsimp [e7, decCutE7]; omega
        omega
      have hprod100 :
          (3 ^ e3 * 5 ^ e5 * 7 ^ e7) ^ 100 < (2 ^ (k - 1)) ^ 100 := by
        calc
          (3 ^ e3 * 5 ^ e5 * 7 ^ e7) ^ 100
              = (3 ^ e3) ^ 100 * (5 ^ e5) ^ 100 * (7 ^ e7) ^ 100 := by
                rw [mul_pow, mul_pow]
          _ < 2 ^ (159 * e3) * 2 ^ (233 * e5) * 2 ^ (281 * e7) := by
                have h12 : (3 ^ e3) ^ 100 * (5 ^ e5) ^ 100 <
                    2 ^ (159 * e3) * 2 ^ (233 * e5) :=
                  Nat.mul_lt_mul_of_lt_of_lt h3_pow h5_pow
                exact Nat.mul_lt_mul_of_lt_of_lt h12 h7_pow
          _ = 2 ^ (159 * e3 + 233 * e5 + 281 * e7) := by
                rw [← pow_add, ← pow_add]
          _ < 2 ^ (100 * (k - 1)) :=
                Nat.pow_lt_pow_right (by omega : 1 < 2) hexp
          _ = (2 ^ (k - 1)) ^ 100 := by rw [mul_comm, pow_mul]
      have hq_lt : 3 ^ e3 * 5 ^ e5 * 7 ^ e7 < 2 ^ (k - 1) :=
        lt_of_pow_lt_pow_left₀ 100 (Nat.zero_le _) hprod100
      have hq_ge : 3 ≤ 3 ^ e3 * 5 ^ e5 * 7 ^ e7 := by
        have h3g : 3 ≤ 3 ^ e3 := by
          calc 3 = 3 ^ 1 := rfl
            _ ≤ 3 ^ e3 := Nat.pow_le_pow_right (by omega) he3_pos
        have h5g : 1 ≤ 5 ^ e5 := Nat.one_le_pow _ _ (by omega)
        have h7g : 1 ≤ 7 ^ e7 := Nat.one_le_pow _ _ (by omega)
        have h35 : 3 ≤ 3 ^ e3 * 5 ^ e5 := by nlinarith
        nlinarith
      have hsub_ne : 3 ^ e3 * 5 ^ e5 * 7 ^ e7 - 1 ≠ 0 := by omega
      have hlog : Nat.log2 (3 ^ e3 * 5 ^ e5 * 7 ^ e7 - 1) < k - 1 :=
        (Nat.log2_lt hsub_ne).mpr (by omega)
      unfold decCutNext
      change Nat.log2 (3 ^ e3 * 5 ^ e5 * 7 ^ e7 - 1) + 1 < k
      omega

end OuroborosNaturalDensity
