/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace OuroborosNaturalDensity

/-- The classical Collatz shortcut map `T_cl`: `n / 2` if even, `(3 * n + 1) / 2` if odd. -/
def Tcl (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

lemma two_mul_Tcl_even (n : ℕ) (h : n % 2 = 0) : 2 * Tcl n = n := by
  simp [Tcl, h]
  omega

lemma two_mul_Tcl_odd (n : ℕ) (h : n % 2 = 1) : 2 * Tcl n = 3 * n + 1 := by
  simp [Tcl, h]
  omega

/-- Affine coefficients `(A, B)` of a classical parity word `w` (newest-first),
    satisfying `2^|w| * Tcl^[|w|] n = A * n + B`. -/
def clWordAff : List Bool → ℕ × ℕ
  | [] => (1, 0)
  | b :: w =>
    let (A, B) := clWordAff w
    if b then (3 * A, 3 * B + 2 ^ w.length) else (A, B)

/-- Classical forward parity word of length `k` (stored newest-first). -/
def clParityWord (n : ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 => (Tcl^[k] n % 2 == 1) :: clParityWord n k

lemma clParityWord_length (n k : ℕ) : (clParityWord n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [clParityWord, ih]

lemma clWordAff_A_odd (w : List Bool) : Odd (clWordAff w).1 := by
  induction w with
  | nil => exact ⟨0, rfl⟩
  | cons b w ih =>
    cases b <;> simp only [clWordAff]
    · exact ih
    · exact (by decide : Odd 3).mul ih

lemma clWordAff_A_pos (w : List Bool) : 0 < (clWordAff w).1 := by
  rcases clWordAff_A_odd w with ⟨k, hk⟩
  omega

/-- Universal classical Lemma 1.1(1) bound: `B_k ≤ A_k * (2^k - 1)` for all words. -/
theorem clWordAff_B_le (w : List Bool) :
    (clWordAff w).2 ≤ (clWordAff w).1 * (2 ^ w.length - 1) := by
  induction w with
  | nil => simp [clWordAff]
  | cons b w ih =>
    set res := clWordAff w
    have hA : 1 ≤ res.1 := clWordAff_A_pos w
    have h2 : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ (by omega)
    cases b
    · simp only [clWordAff, Bool.false_eq_true, ↓reduceIte, List.length_cons, pow_succ]
      have hpow : 2 ^ w.length - 1 ≤ 2 ^ w.length * 2 - 1 := by omega
      exact le_trans ih (Nat.mul_le_mul_left _ hpow)
    · simp only [clWordAff, ↓reduceIte, List.length_cons, pow_succ]
      have hmul : 3 * res.2 ≤ 3 * (res.1 * (2 ^ w.length - 1)) :=
        Nat.mul_le_mul_left _ ih
      have h1 : 2 ^ w.length ≤ 3 * res.1 * 2 ^ w.length := by
        have h3a : 1 ≤ 3 * res.1 := by omega
        exact Nat.le_mul_of_pos_left _ h3a
      have hstep :
          3 * (res.1 * (2 ^ w.length - 1)) + 3 * res.1 * 2 ^ w.length =
          3 * res.1 * (2 ^ w.length * 2 - 1) := by
        zify [h2, (by omega : 1 ≤ 2 ^ w.length * 2)]
        ring
      dsimp only [res] at hmul h1 hstep
      exact le_trans (Nat.add_le_add hmul h1) (le_of_eq hstep)

/-- Exact affine formula for `Tcl^[k] n` for all `k` and `n`. -/
theorem clWordAff_correct (n k : ℕ) :
    let res := clWordAff (clParityWord n k)
    2 ^ k * Tcl^[k] n = res.1 * n + res.2 := by
  induction k with
  | zero => simp [clParityWord, clWordAff]
  | succ k ih =>
    have hlen : (clParityWord n k).length = k := clParityWord_length n k
    set res := clWordAff (clParityWord n k)
    have hiter : Tcl^[k + 1] n = Tcl (Tcl^[k] n) := Function.iterate_succ_apply' Tcl k n
    by_cases hpar : Tcl^[k] n % 2 = 0
    · have hb : (Tcl^[k] n % 2 == 1) = false := by simp [hpar]
      simp only [clParityWord, hb, clWordAff, Bool.false_eq_true, ↓reduceIte, hiter]
      rw [pow_succ, mul_assoc, two_mul_Tcl_even _ hpar, ih]
    · have hpar1 : Tcl^[k] n % 2 = 1 := by omega
      have hb : (Tcl^[k] n % 2 == 1) = true := by simp [hpar1]
      simp only [clParityWord, hb, clWordAff, ↓reduceIte, hiter, hlen]
      rw [pow_succ, mul_assoc, two_mul_Tcl_odd _ hpar1]
      calc
        2 ^ k * (3 * Tcl^[k] n + 1)
            = 3 * (2 ^ k * Tcl^[k] n) + 2 ^ k := by ring
        _ = 3 * (res.1 * n + res.2) + 2 ^ k := by rw [ih]
        _ = 3 * res.1 * n + (3 * res.2 + 2 ^ k) := by ring

/-- Shifting `n` by `2^k` preserves `clParityWord n k`. -/
theorem clParityWord_add_two_pow (n k m : ℕ) :
    clParityWord (n + 2 ^ k * m) k = clParityWord n k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    have hstep : n + 2 ^ (k + 1) * m = n + 2 ^ k * (2 * m) := by ring
    have ih' : clParityWord (n + 2 ^ (k + 1) * m) k = clParityWord n k := by
      rw [hstep]
      exact ih (2 * m)
    have hc1 := clWordAff_correct n k
    have hc2 := clWordAff_correct (n + 2 ^ (k + 1) * m) k
    simp only [ih'] at hc2
    set res := clWordAff (clParityWord n k)
    have hdiff : 2 ^ k * Tcl^[k] (n + 2 ^ (k + 1) * m) =
        2 ^ k * (Tcl^[k] n + res.1 * (2 * m)) := by
      calc
        2 ^ k * Tcl^[k] (n + 2 ^ (k + 1) * m)
            = res.1 * (n + 2 ^ (k + 1) * m) + res.2 := hc2
        _ = (res.1 * n + res.2) + res.1 * (2 ^ (k + 1) * m) := by ring
        _ = 2 ^ k * Tcl^[k] n + 2 ^ k * (res.1 * (2 * m)) := by rw [← hc1]; ring
        _ = 2 ^ k * (Tcl^[k] n + res.1 * (2 * m)) := by ring
    have htk : Tcl^[k] (n + 2 ^ (k + 1) * m) = Tcl^[k] n + res.1 * (2 * m) :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity)) hdiff
    have hpar : Tcl^[k] (n + 2 ^ (k + 1) * m) % 2 = Tcl^[k] n % 2 := by
      rw [htk]
      have : Tcl^[k] n + res.1 * (2 * m) = Tcl^[k] n + 2 * (res.1 * m) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    simp [clParityWord, ih', hpar]

/-- Universal classical Stage 3 word uniqueness: for ANY `k`, two actual words of length `k`
    with the same `(A, B)` must be identical. -/
theorem clWord_unique_of_A_B (n₁ n₂ k : ℕ)
    (hA : (clWordAff (clParityWord n₁ k)).1 = (clWordAff (clParityWord n₂ k)).1)
    (hB : (clWordAff (clParityWord n₁ k)).2 = (clWordAff (clParityWord n₂ k)).2) :
    clParityWord n₁ k = clParityWord n₂ k := by
  have hc1 := clWordAff_correct n₁ k
  have hc2 := clWordAff_correct n₂ k
  set A := (clWordAff (clParityWord n₁ k)).1
  set B := (clWordAff (clParityWord n₁ k)).2
  have h1 : 2 ^ k * Tcl^[k] n₁ = A * n₁ + B := hc1
  have h2 : 2 ^ k * Tcl^[k] n₂ = A * n₂ + B := by rw [hA, hB]; exact hc2
  have hcop2 : Nat.Coprime A (2 ^ k) :=
    (Nat.coprime_two_right.mpr (clWordAff_A_odd _)).pow_right k
  have hmod2 : n₁ ≡ n₂ [MOD 2 ^ k] := by
    have hmul : A * n₁ ≡ A * n₂ [MOD 2 ^ k] := by
      have h1' : (A * n₁ + B) % 2 ^ k = 0 := by rw [← h1]; simp
      have h2' : (A * n₂ + B) % 2 ^ k = 0 := by rw [← h2]; simp
      exact Nat.ModEq.add_right_cancel' B (by rw [Nat.ModEq, h1', h2'])
    exact Nat.ModEq.cancel_left_of_coprime hcop2.symm hmul
  set M := 2 ^ k
  have hq1 : n₁ = n₁ % M + M * (n₁ / M) := (Nat.mod_add_div n₁ M).symm
  have hq2 : n₂ = n₂ % M + M * (n₂ / M) := (Nat.mod_add_div n₂ M).symm
  have hp1 : clParityWord n₁ k = clParityWord (n₁ % M) k := by
    conv_lhs => rw [hq1]
    exact clParityWord_add_two_pow (n₁ % M) k (n₁ / M)
  have hp2 : clParityWord n₂ k = clParityWord (n₂ % M) k := by
    conv_lhs => rw [hq2]
    exact clParityWord_add_two_pow (n₂ % M) k (n₂ / M)
  rw [hp1, hp2, hmod2]

/-- Surjectivity of `clParityWord n k` onto `{0,1}^k`:
    every combinatorial binary word `w` is realized by an actual trajectory `n : ℕ`
    with `clParityWord n w.length = w`. -/
theorem clParityWord_surj (w : List Bool) :
    ∃ n : ℕ, clParityWord n w.length = w := by
  induction w with
  | nil => exact ⟨0, rfl⟩
  | cons b w ih =>
    obtain ⟨n, hw⟩ := ih
    by_cases hpar : (Tcl^[w.length] n % 2 == 1) = b
    · exact ⟨n, by simp [clParityWord, hw, hpar]⟩
    · set n' := n + 2 ^ w.length
      have hn'w : clParityWord n' w.length = w := by
        have h := clParityWord_add_two_pow n w.length 1
        simpa [n', hw] using h
      have hc1 := clWordAff_correct n w.length
      have hc2 := clWordAff_correct n' w.length
      simp only [hw] at hc1
      simp only [hn'w] at hc2
      set res := clWordAff w
      have hdiff : 2 ^ w.length * Tcl^[w.length] n' =
          2 ^ w.length * (Tcl^[w.length] n + res.1) := by
        calc
          2 ^ w.length * Tcl^[w.length] n'
              = res.1 * (n + 2 ^ w.length) + res.2 := hc2
          _ = (res.1 * n + res.2) + 2 ^ w.length * res.1 := by ring
          _ = 2 ^ w.length * Tcl^[w.length] n + 2 ^ w.length * res.1 := by rw [← hc1]
          _ = 2 ^ w.length * (Tcl^[w.length] n + res.1) := by ring
      have htk : Tcl^[w.length] n' = Tcl^[w.length] n + res.1 :=
        Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity)) hdiff
      rcases clWordAff_A_odd w with ⟨a, ha⟩
      have hodd : res.1 = 2 * a + 1 := ha
      have hflip : (Tcl^[w.length] n' % 2 == 1) = b := by
        rw [htk, hodd]
        cases b <;> simp only [beq_iff_eq, beq_eq_false_iff_ne] at hpar ⊢ <;> omega
      exact ⟨n', by simp [clParityWord, hn'w, hflip]⟩

/-- Arbitrary-word classical Stage 3 uniqueness: for ANY two combinatorial words
    `w₁, w₂ : List Bool` of equal length, equal affine coefficients `(A, B)` force `w₁ = w₂`. -/
theorem clWordAff_unique_of_A_B (w₁ w₂ : List Bool)
    (hlen : w₁.length = w₂.length)
    (hA : (clWordAff w₁).1 = (clWordAff w₂).1)
    (hB : (clWordAff w₁).2 = (clWordAff w₂).2) :
    w₁ = w₂ := by
  obtain ⟨n₁, hw₁⟩ := clParityWord_surj w₁
  obtain ⟨n₂, hw₂⟩ := clParityWord_surj w₂
  rw [← hlen] at hw₂
  have heq := clWord_unique_of_A_B n₁ n₂ w₁.length
    (by simp only [hw₁, hw₂]; exact hA)
    (by simp only [hw₁, hw₂]; exact hB)
  rw [← hw₁, ← hw₂]
  exact heq

/-- Forward evaluation of a classical parity word stored oldest-first. -/
def clWordAffFwd (w : List Bool) : ℕ × ℕ :=
  clWordAff w.reverse

/-- Classical Stage 1 integer squared moment certificate (`t = 1/2`, `lambda = 966/1000`),
    lifted to `Real.sqrt` in `cl_stage1_moment_cert_real`. -/
theorem cl_stage1_moment_cert :
    2 * 707107 ^ 2 ≥ (10 ^ 6) ^ 2 ∧
    2 * 1224745 ^ 2 ≥ 3 * (10 ^ 6) ^ 2 ∧
    (707107 + 1224745) * 1000 ≤ 2 * 966 * 10 ^ 6 := by
  norm_num

/-- Real-valued classical Stage 1 moment contraction (`t = 1/2`, `lambda = 966/1000`):
    `1 / √2 ≤ 707107 / 10^6`, `√(3/2) ≤ 1224745 / 10^6`, and `(1 / √2 + √(3/2)) / 2 ≤ 966 / 1000`. -/
theorem cl_stage1_moment_cert_real :
    1 / Real.sqrt 2 ≤ (707107 : ℝ) / 10 ^ 6 ∧
    Real.sqrt (3 / 2) ≤ (1224745 : ℝ) / 10 ^ 6 ∧
    (1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2 ≤ 966 / 1000 := by
  have h1 : 1 / Real.sqrt 2 ≤ (707107 : ℝ) / 10 ^ 6 := by
    have hsq : Real.sqrt (1 / 2) ≤ (707107 : ℝ) / 10 ^ 6 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      norm_num
    have heq : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    rwa [heq]
  have h2 : Real.sqrt (3 / 2) ≤ (1224745 : ℝ) / 10 ^ 6 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    norm_num
  exact ⟨h1, h2, by linarith only [h1, h2]⟩

/-- Classical Stage 2 length-2 loop pairs: `01` vs `10` (common `A = 3`, `Delta = 1`)
    and `00` vs `01` (ratio `3`). -/
theorem cl_stage2_loop_pairs :
    clWordAffFwd [false, true] = (3, 2) ∧
    clWordAffFwd [true, false] = (3, 1) ∧
    clWordAffFwd [false, false] = (1, 0) := by
  decide

/-- Classical Stage 4 integer squared narrow-shell occupation certificate
    (`2 * 966^2 < (41 * 34)^2`, lifted to `Real.sqrt` in `cl_stage4_C1_lt_42_real`). -/
theorem cl_stage4_C1_lt_42 : 2 * 966 ^ 2 < (41 * 34) ^ 2 := by
  norm_num

/-- Real-valued classical Stage 4 narrow-shell occupation bound:
    `C_1 = 1 + √2 * (966 / 34) < 42`. -/
theorem cl_stage4_C1_lt_42_real :
    1 + Real.sqrt 2 * (966 / 34 : ℝ) < 42 := by
  have hsq : Real.sqrt 2 < 41 * 34 / 966 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith only [hsq]

/-- Classical Proposition 2.1 exponent bookkeeping (`D_err = 3, P = 8, b = 10, t = 1/2`). -/
theorem cl_prop21_exponents :
    (8 : ℕ) ≥ 2 * 3 ∧ 2 * 10 ≥ 8 + 1 + 2 * 3 := by
  norm_num

/-- Classical modulus-cut (3.2) successor length `k_next = ceil(log₂(3^e3))` where
    `e3 = ceil(501 * k / 1000) = (501 * k + 999) / 1000`. -/
def clCutNext (k : ℕ) : ℕ :=
  Nat.log2 (3 ^ ((501 * k + 999) / 1000) - 1) + 1

/-- Finite-range census check: `k_next ≥ k` at `k = 12` and `k_next < k` for `13 ≤ k ≤ 19`.
    (Extended universally to all `k ≥ 13` in `cl_cut_contraction_all_ge_13`.) -/
theorem cl_cut_census_max_12 :
    clCutNext 12 ≥ 12 ∧ ∀ k ∈ List.range' 13 7, clCutNext k < k := by
  decide

/-- Universal classical modulus-cut (3.2) contraction: `clCutNext k < k` for EVERY `k ≥ 13`
    (proved in pure `ℕ` from `3^100 < 2^159`, closing the full classical cut census alongside
    `cl_cut_census_max_12`; see `Stage3Census.lean` for the decimal `k = 61` / `k ≥ 62` counterpart). -/
theorem cl_cut_contraction_all_ge_13 (k : ℕ) (hk : 13 ≤ k) :
    clCutNext k < k := by
  set e := (501 * k + 999) / 1000
  have he_pos : 1 ≤ e := by omega
  have h3_100 : 3 ^ 100 < 2 ^ 159 := by decide
  have hexp : 159 * e < 100 * (k - 1) := by omega
  have hpow100 : (3 ^ e) ^ 100 < (2 ^ (k - 1)) ^ 100 := by
    calc
      (3 ^ e) ^ 100 = (3 ^ 100) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ 159) ^ e := Nat.pow_lt_pow_left h3_100 (by omega)
      _ = 2 ^ (159 * e) := by rw [← pow_mul]
      _ < 2 ^ (100 * (k - 1)) := Nat.pow_lt_pow_right (by omega : 1 < 2) hexp
      _ = (2 ^ (k - 1)) ^ 100 := by rw [mul_comm, pow_mul]
  have h3e_lt : 3 ^ e < 2 ^ (k - 1) := lt_of_pow_lt_pow_left₀ 100 (Nat.zero_le _) hpow100
  have h3e_ge3 : 3 ≤ 3 ^ e := by
    calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) he_pos
  have hsub_ne : 3 ^ e - 1 ≠ 0 := by omega
  have hlog : Nat.log2 (3 ^ e - 1) < k - 1 := (Nat.log2_lt hsub_ne).mpr (by omega)
  unfold clCutNext
  change Nat.log2 (3 ^ e - 1) + 1 < k
  omega

end OuroborosNaturalDensity
