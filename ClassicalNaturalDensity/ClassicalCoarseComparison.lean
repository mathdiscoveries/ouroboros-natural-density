/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalIteratedCut

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 3 Section 3A: Coarse Occupation & Frozen-`R` Comparison

Pure-kernel Lean 4 formalization (standard Lean axioms only) of Section 3 (first half) of
`classical-stages-3-4-transport-density.md`:
1. Elementary drift & log bounds (`clMu = (1/2) log(4/3)`, `1/8 ≤ clMu ≤ 1/6`, `log 2 ≤ 7/10`).
2. Exact binomial variance `E[(s_j - j/2)^2] = j/4` and Chebyshev concentration for `S_j - μ j`,
   yielding the `O(L⁻¹/³)` wide-window convergence to `(1 / μ) * M_R` without needing Hoeffding.
3. Finite first-visit strong-Markov occupation bound `cl_narrow_band_sum_le_42` (`≤ 42`) for any
   fixed-width `log 2` interval, using `ClassicalTransport.cl_barrier_tail_le` and
   `ClassicalLadder.cl_narrow_occupation_sum_lt_42`.
4. Frozen-`R` factorization of `projMod (3^a_*)` of `clIdealTotalMeas` and combination with
   `cl_prop21_iterated_cut` to obtain the full `Fin (3^K)` wide-vs-wide and narrow-vs-wide
   ideal-measure bounds uniformly in `u ∈ [1/2, 1]`.
-/

/-! ## 1. Scale Parameters & Elementary Log Bounds -/

/-- Step horizon `K(x) = ⌊(log x) / 4⌋`. -/
noncomputable def clK (x : ℝ) : ℕ := Nat.floor (Real.log x / 4)

/-- Frozen newest-edge count `R(x) = ⌊(log x) / 1000⌋`. -/
noncomputable def clR (x : ℝ) : ℕ := Nat.floor (Real.log x / 1000)

/-- Coarse `3`-adic exponent `a_*(x) = ⌊(log x) / 200000⌋` (so `4 * a_* ≤ R` for large `x`). -/
noncomputable def clAStar (x : ℝ) : ℕ := Nat.floor (Real.log x / 200000)

/-- Reverse-walk mean log-gain per step `μ = (1/2) log(4/3)`. -/
noncomputable def clMu : ℝ := (1 / 2 : ℝ) * Real.log (4 / 3)

lemma clMu_ge_one_eighth : (1 / 8 : ℝ) ≤ clMu := by
  unfold clMu
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  have hinv : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  linarith

lemma clMu_le_one_sixth : clMu ≤ (1 / 6 : ℝ) := by
  unfold clMu
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  linarith

lemma log_two_le_seven_tenths : Real.log 2 ≤ (7 / 10 : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  simp [Finset.sum_range_succ, Nat.factorial] at hexp
  have h2 : (2 : ℝ) ≤ Real.exp (7 / 10) := by linarith
  have := Real.log_le_log (by norm_num) h2
  rwa [Real.log_exp] at this

lemma log_three_le_six_fifths : Real.log 3 ≤ (6 / 5 : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) 4
  simp [Finset.sum_range_succ, Nat.factorial] at hexp
  have h3 : (3 : ℝ) ≤ Real.exp (6 / 5) := by linarith
  have := Real.log_le_log (by norm_num) h3
  rwa [Real.log_exp] at this

lemma log_three_pos : (0 : ℝ) < Real.log 3 :=
  Real.log_pos (by norm_num)

lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

/-! ## 2. Exact Binomial Variance & Chebyshev Concentration -/

/-- Exact expectation `E[listOnes w] = j / 2`. -/
lemma cl_ones_expect_eq (j : ℕ) :
    clWordExpect j (fun w => (listOnes (List.ofFn w) : ℝ)) = (j : ℝ) / 2 := by
  induction j with
  | zero =>
    unfold clWordExpect; simp [listOnes]
  | succ j ih =>
    let e : (Fin (j + 1) → Bool) ≃ Bool × (Fin j → Bool) :=
      { toFun := fun w => (w 0, fun i => w i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨b, w⟩ => by ext <;> rfl }
    have hsplit :
        clWordExpect (j + 1) (fun w => (listOnes (List.ofFn w) : ℝ)) =
        (1 / 2 : ℝ) *
          (clWordExpect j (fun w => (listOnes (List.ofFn w) : ℝ) + 1) +
           clWordExpect j (fun w => (listOnes (List.ofFn w) : ℝ))) := by
      unfold clWordExpect
      rw [Fintype.sum_equiv e _
        (fun p => (listOnes (p.1 :: List.ofFn p.2) : ℝ))
        (fun w => by simp [e, List.ofFn_succ])]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
      have htrue : ∀ w : Fin j → Bool,
          (listOnes (true :: List.ofFn w) : ℝ) = (listOnes (List.ofFn w) : ℝ) + 1 := by
        intro w; unfold listOnes; simp [List.count_cons]
      have hfalse : ∀ w : Fin j → Bool,
          (listOnes (false :: List.ofFn w) : ℝ) = (listOnes (List.ofFn w) : ℝ) := by
        intro w; unfold listOnes; simp [List.count_cons]
      simp_rw [htrue, hfalse]
      ring
    rw [hsplit]
    have hadd : clWordExpect j (fun w => (listOnes (List.ofFn w) : ℝ) + 1) =
        clWordExpect j (fun w => (listOnes (List.ofFn w) : ℝ)) + 1 := by
      unfold clWordExpect
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_add]
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      push_cast; field_simp [h2j]
    rw [hadd, ih]
    push_cast; ring

/-- Exact binomial variance `E[(listOnes w - j/2)^2] = j / 4`. -/
theorem cl_ones_variance_eq (j : ℕ) :
    clWordExpect j (fun w => ((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) ^ 2) = (j : ℝ) / 4 := by
  induction j with
  | zero =>
    unfold clWordExpect; simp [listOnes]
  | succ j ih =>
    let e : (Fin (j + 1) → Bool) ≃ Bool × (Fin j → Bool) :=
      { toFun := fun w => (w 0, fun i => w i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨b, w⟩ => by ext <;> rfl }
    have hsplit :
        clWordExpect (j + 1) (fun w => ((listOnes (List.ofFn w) : ℝ) - ((j + 1 : ℕ) : ℝ) / 2) ^ 2) =
        (1 / 2 : ℝ) *
          (clWordExpect j (fun w => (((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) + 1 / 2) ^ 2) +
           clWordExpect j (fun w => (((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) - 1 / 2) ^ 2)) := by
      unfold clWordExpect
      rw [Fintype.sum_equiv e _
        (fun p => ((listOnes (p.1 :: List.ofFn p.2) : ℝ) - ((j + 1 : ℕ) : ℝ) / 2) ^ 2)
        (fun w => by simp [e, List.ofFn_succ])]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
      have htrue : ∀ w : Fin j → Bool,
          ((listOnes (true :: List.ofFn w) : ℝ) - ((j + 1 : ℕ) : ℝ) / 2) ^ 2 =
            (((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) + 1 / 2) ^ 2 := by
        intro w; unfold listOnes; simp [List.count_cons]; ring
      have hfalse : ∀ w : Fin j → Bool,
          ((listOnes (false :: List.ofFn w) : ℝ) - ((j + 1 : ℕ) : ℝ) / 2) ^ 2 =
            (((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) - 1 / 2) ^ 2 := by
        intro w; unfold listOnes; simp [List.count_cons]; ring
      simp_rw [htrue, hfalse]
      ring
    rw [hsplit]
    have hsum_sq :
        clWordExpect j (fun w => (((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) + 1 / 2) ^ 2) +
        clWordExpect j (fun w => (((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) - 1 / 2) ^ 2) =
        2 * clWordExpect j (fun w => ((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) ^ 2) + 1 / 2 := by
      unfold clWordExpect
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hpt : ∀ w : Fin j → Bool,
          (((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) + 1 / 2) ^ 2 +
          (((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) - 1 / 2) ^ 2 =
          2 * ((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) ^ 2 + 1 / 2 := fun _ => by ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_add]
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      push_cast; field_simp [h2j]
    rw [hsum_sq, ih]
    push_cast; ring

/-- Log-gain of a word `w` of length `j`: `S_j(w) = j * log 2 - listOnes(w) * log 3`. -/
noncomputable def clLogGain {j : ℕ} (w : Fin j → Bool) : ℝ :=
  (j : ℝ) * Real.log 2 - (listOnes (List.ofFn w) : ℝ) * Real.log 3

/-- Exact centered identity `S_j(w) - μ * j = (j/2 - s_j) * log 3`. -/
lemma clLogGain_sub_drift {j : ℕ} (w : Fin j → Bool) :
    clLogGain w - clMu * (j : ℝ) = ((j : ℝ) / 2 - (listOnes (List.ofFn w) : ℝ)) * Real.log 3 := by
  unfold clLogGain clMu
  have hlog : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hlog]; ring

/-- **Chebyshev concentration for `S_j(w) - μ j`:**
    for any `t > 0`, `Pr(|S_j(w) - μ j| ≥ t) ≤ j / t^2` (using `log 3 ≤ 6/5 < 2`). -/
theorem cl_logGain_chebyshev (j : ℕ) {t : ℝ} (ht : 0 < t) :
    clWordExpect j (fun w => if t ≤ |clLogGain w - clMu * (j : ℝ)| then (1 : ℝ) else 0) ≤
      (j : ℝ) / t ^ 2 := by
  have hpt : ∀ w : Fin j → Bool,
      (if t ≤ |clLogGain w - clMu * (j : ℝ)| then (1 : ℝ) else 0) ≤
        ((Real.log 3) ^ 2 / t ^ 2) * ((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) ^ 2 := by
    intro w
    split_ifs with h
    · rw [clLogGain_sub_drift w, abs_mul, abs_of_pos log_three_pos] at h
      have hsq : t ^ 2 ≤ ((j : ℝ) / 2 - (listOnes (List.ofFn w) : ℝ)) ^ 2 * (Real.log 3) ^ 2 := by
        have h1 := pow_le_pow_left₀ ht.le h 2
        rw [mul_pow, sq_abs] at h1
        exact h1
      have hsym : ((j : ℝ) / 2 - (listOnes (List.ofFn w) : ℝ)) ^ 2 =
          ((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) ^ 2 := by ring
      rw [hsym] at hsq
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ht), one_mul]
      linarith
    · positivity
  have hle :
      clWordExpect j (fun w => if t ≤ |clLogGain w - clMu * (j : ℝ)| then (1 : ℝ) else 0) ≤
        ((Real.log 3) ^ 2 / t ^ 2) * ((j : ℝ) / 4) := by
    calc
      clWordExpect j (fun w => if t ≤ |clLogGain w - clMu * (j : ℝ)| then (1 : ℝ) else 0)
          ≤ clWordExpect j (fun w => ((Real.log 3) ^ 2 / t ^ 2) *
              ((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) ^ 2) := by
            unfold clWordExpect
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hpt w)) (by positivity)
      _ = ((Real.log 3) ^ 2 / t ^ 2) *
            clWordExpect j (fun w => ((listOnes (List.ofFn w) : ℝ) - (j : ℝ) / 2) ^ 2) := by
            unfold clWordExpect; rw [← Finset.mul_sum]; ring
      _ = ((Real.log 3) ^ 2 / t ^ 2) * ((j : ℝ) / 4) := by rw [cl_ones_variance_eq j]
  have hlog3_sq : (Real.log 3) ^ 2 / 4 ≤ 1 := by
    have h1 := log_three_le_six_fifths
    have h2 := log_three_pos.le
    nlinarith
  have hfin : ((Real.log 3) ^ 2 / t ^ 2) * ((j : ℝ) / 4) =
      ((Real.log 3) ^ 2 / 4) * ((j : ℝ) / t ^ 2) := by ring
  rw [hfin] at hle
  calc
    _ ≤ ((Real.log 3) ^ 2 / 4) * ((j : ℝ) / t ^ 2) := hle
    _ ≤ 1 * ((j : ℝ) / t ^ 2) := mul_le_mul_of_nonneg_right hlog3_sq (by positivity)
    _ = (j : ℝ) / t ^ 2 := one_mul _

/-! ## 3. Finite First-Visit Strong-Markov Occupation Bound (`≤ 42`) -/

/-- **Narrow-shell occupation bound (Section 3):**
    For ANY horizon `M : ℕ` and ANY real shift `A : ℝ`, the expected number of visits
    `j ∈ {0, ..., M}` of the reverse log-gain walk `S_j` to `[A, A + log 2]` is at most `42`! -/
theorem cl_narrow_band_sum_le_42 (M : ℕ) (A : ℝ) :
    ∑ j ∈ Finset.range (M + 1),
      clWordExpect j (fun w =>
        if A ≤ clLogGain w ∧ clLogGain w ≤ A + Real.log 2 then (1 : ℝ) else 0) ≤ 42 := by
  classical
  -- Lift every `j ≤ M` to the single finite probability space `w : Fin M → Bool` via `w_pref j w`:
  let pref : ∀ j ≤ M, (Fin M → Bool) → (Fin j → Bool) :=
    fun j hj w i => w ⟨i.1, lt_of_lt_of_le i.2 hj⟩
  have hlift : ∀ (j : ℕ) (hjM : j ≤ M),
      clWordExpect j (fun u => if A ≤ clLogGain u ∧ clLogGain u ≤ A + Real.log 2 then (1 : ℝ) else 0) =
      clWordExpect M (fun w =>
        if A ≤ clLogGain (pref j hjM w) ∧ clLogGain (pref j hjM w) ≤ A + Real.log 2
        then (1 : ℝ) else 0) := by
    intro j hjM
    have hsplit : M = j + (M - j) := (Nat.add_sub_of_le hjM).symm
    let e : (Fin M → Bool) ≃ (Fin j → Bool) × (Fin (M - j) → Bool) :=
      { toFun := fun w => (pref j hjM w, fun i => w ⟨j + i.1, by omega⟩)
        invFun := fun p t => if ht : t.1 < j then p.1 ⟨t.1, ht⟩ else p.2 ⟨t.1 - j, by omega⟩
        left_inv := fun w => by
          funext t; by_cases ht : t.1 < j <;> simp [pref, ht]
          congr 1; ext; dsimp; omega
        right_inv := fun ⟨u, v⟩ => by
          ext i
          · simp [pref, i.2]
          · have : ¬ (j + i.1 < j) := by omega
            simp [this] }
    unfold clWordExpect
    rw [Fintype.sum_equiv e
      (fun w => if A ≤ clLogGain (pref j hjM w) ∧ clLogGain (pref j hjM w) ≤ A + Real.log 2 then (1 : ℝ) else 0)
      (fun p => if A ≤ clLogGain p.1 ∧ clLogGain p.1 ≤ A + Real.log 2 then (1 : ℝ) else 0)
      (fun _ => rfl), Fintype.sum_prod_type]
    dsimp only
    have hinner : ∀ x : Fin j → Bool,
        (∑ _y : Fin (M - j) → Bool, if A ≤ clLogGain x ∧ clLogGain x ≤ A + Real.log 2 then (1 : ℝ) else 0) =
        ((2 ^ (M - j) : ℕ) : ℝ) * (if A ≤ clLogGain x ∧ clLogGain x ≤ A + Real.log 2 then (1 : ℝ) else 0) := by
      intro x
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner]
    rw [← Finset.mul_sum, hsplit, pow_add]
    push_cast
    have h2 : (2 : ℝ) ^ (M - j) ≠ 0 := by positivity
    field_simp [h2]
    rw [Nat.add_sub_cancel_left]
  -- Define `inBand w j` (for `j ≤ M`) and `isFirstVisit w t` (`inBand w t` and no earlier `s < t`):
  let S_at : (Fin M → Bool) → ℕ → ℝ := fun w j =>
    (j : ℝ) * Real.log 2 - (listOnes ((List.ofFn w).take j) : ℝ) * Real.log 3
  have hS_at_pref : ∀ (j : ℕ) (hj : j ≤ M) (w : Fin M → Bool),
      clLogGain (pref j hj w) = S_at w j := by
    intro j hj w
    unfold clLogGain S_at
    congr 2
    have htake : (List.ofFn w).take j = List.ofFn (pref j hj w) := by
      apply List.ext_get (by simp [hj])
      intro i h1 h2; simp [pref]
    rw [htake]
  let inBand : (Fin M → Bool) → ℕ → Prop := fun w j =>
    A ≤ S_at w j ∧ S_at w j ≤ A + Real.log 2
  let firstV : (Fin M → Bool) → ℕ → Prop := fun w t =>
    inBand w t ∧ ∀ s < t, ¬ inBand w s
  -- Every `(w, j)` with `inBand w j` has a unique `t ≤ j` with `firstV w t`:
  have hdecomp : ∀ w : Fin M → Bool,
      (∑ j ∈ Finset.range (M + 1), if inBand w j then (1 : ℝ) else 0) =
      ∑ t ∈ Finset.range (M + 1),
        if firstV w t then
          ∑ d ∈ Finset.range (M + 1 - t), if inBand w (t + d) then (1 : ℝ) else 0
        else 0 := by
    intro w
    by_cases hex : ∃ j ∈ Finset.range (M + 1), inBand w j
    · set t₀ := Nat.find hex
      have ht₀_spec := Nat.find_spec hex
      have ht₀_mem : t₀ ∈ Finset.range (M + 1) := ht₀_spec.1
      have ht₀_first : firstV w t₀ := by
        refine ⟨ht₀_spec.2, fun s hs => ?_⟩
        have hlt : s < M + 1 := lt_trans hs (Finset.mem_range.mp ht₀_mem)
        intro hbad
        exact Nat.find_min hex hs ⟨Finset.mem_range.mpr hlt, hbad⟩
      have huniq : ∀ t ∈ Finset.range (M + 1), firstV w t → t = t₀ := by
        intro t _ ht
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ht₀_first.2 t hlt ht.1
        · exact ht.2 t₀ hgt ht₀_first.1
      have hRHS_single :
          (∑ t ∈ Finset.range (M + 1),
            if firstV w t then
              ∑ d ∈ Finset.range (M + 1 - t), if inBand w (t + d) then (1 : ℝ) else 0
            else 0) =
          ∑ d ∈ Finset.range (M + 1 - t₀), if inBand w (t₀ + d) then (1 : ℝ) else 0 := by
        rw [Finset.sum_eq_single t₀
          (fun t ht hne => by
            have hnf : ¬ firstV w t := fun h => hne (huniq t ht h)
            simp [hnf])
          (fun h => absurd ht₀_mem h)]
        simp only [ht₀_first, ↓reduceIte]
      rw [hRHS_single]
      -- Split `range (M + 1)` into `j < t₀` (all 0) and `j = t₀ + d` (`d < M + 1 - t₀`)!
      have hshift :
          ∑ j ∈ Finset.range (M + 1), (if inBand w j then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.Ico t₀ (M + 1), (if inBand w j then (1 : ℝ) else 0) := by
        symm
        apply Finset.sum_subset (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
        intro j hj hnot
        have hlt : j < t₀ := by
          have hj' := Finset.mem_range.mp hj
          simp only [Finset.mem_Ico, not_and, not_lt] at hnot
          omega
        simp [ht₀_first.2 j hlt]
      rw [hshift]
      refine Finset.sum_bij (fun j _ => j - t₀) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Ico.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ h₁ j₂ h₂ heq
        have h1' := Finset.mem_Ico.mp h₁
        have h2' := Finset.mem_Ico.mp h₂
        omega
      · intro d hd
        have hd' := Finset.mem_range.mp hd
        refine ⟨t₀ + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Nat.add_sub_of_le (Finset.mem_Ico.mp hj).1]
    · push_neg at hex
      have hLHS : ∑ j ∈ Finset.range (M + 1), (if inBand w j then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun j hj => by simp [hex j hj])
      have hRHS : ∑ t ∈ Finset.range (M + 1),
          (if firstV w t then ∑ d ∈ Finset.range (M + 1 - t), if inBand w (t + d) then (1 : ℝ) else 0 else 0) = 0 :=
        Finset.sum_eq_zero (fun t ht => by
          have : ¬ firstV w t := fun h => hex t ht h.1
          simp [this])
      rw [hLHS, hRHS]
  -- Now bound `clWordExpect M (fun w => if firstV w t ∧ inBand w (t + d) then 1 else 0)` by
  -- `clWordExpect M (fun w => if firstV w t then 1 else 0) * (if d = 0 then 1 else √2 * (966/1000)^d)`!
  have hindep : ∀ t ∈ Finset.range (M + 1), ∀ d ∈ Finset.range (M + 1 - t),
      clWordExpect M (fun w => if firstV w t ∧ inBand w (t + d) then (1 : ℝ) else 0) ≤
        clWordExpect M (fun w => if firstV w t then (1 : ℝ) else 0) *
          (if d = 0 then (1 : ℝ) else Real.sqrt 2 * (966 / 1000 : ℝ) ^ d) := by
    intro t ht d hd
    have htM : t ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have htdM : t + d ≤ M := by
      have := Finset.mem_range.mp hd; omega
    by_cases hd0 : d = 0
    · subst hd0
      simp only [add_zero, ↓reduceIte, mul_one]
      unfold clWordExpect
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => ?_)) (by positivity)
      by_cases h : firstV w t
      · simp [h, h.1]
      · simp [h]
    · simp only [hd0, ↓reduceIte]
      -- On `firstV w t ∧ inBand w (t + d)`, the increment `S_{t+d}(w) - S_t(w) ≤ log 2`,
      -- i.e. `2^d ≤ 2 * 3^{listOnes (suffix d)}`, where `firstV w t` depends ONLY on `w[0..t-1]`
      -- and the suffix depends ONLY on `w[t..t+d-1]`!
      let e3 : (Fin M → Bool) ≃ (Fin t → Bool) × (Fin d → Bool) × (Fin (M - (t + d)) → Bool) :=
        { toFun := fun w =>
            (fun i => w ⟨i.1, by omega⟩,
             fun i => w ⟨t + i.1, by omega⟩,
             fun i => w ⟨t + d + i.1, by omega⟩)
          invFun := fun p i =>
            if h1 : i.1 < t then p.1 ⟨i.1, h1⟩
            else if h2 : i.1 < t + d then p.2.1 ⟨i.1 - t, by omega⟩
            else p.2.2 ⟨i.1 - (t + d), by omega⟩
          left_inv := fun w => by
            funext i
            by_cases h1 : i.1 < t
            · simp [h1]
            · by_cases h2 : i.1 < t + d
              · simp [h1, h2]; congr 1; ext; dsimp; omega
              · simp [h1, h2]; congr 1; ext; dsimp; omega
          right_inv := fun ⟨u, v, z⟩ => by
            ext i
            · simp [i.2]
            · have h1 : ¬ (t + i.1 < t) := by omega
              have h2 : t + i.1 < t + d := by omega
              simp [h1, h2]
            · have h1 : ¬ (t + d + i.1 < t) := by omega
              have h2 : ¬ (t + d + i.1 < t + d) := by omega
              simp [h1, h2] }
      -- Show `listOnes ((List.ofFn w).take (t + d)) = listOnes ((List.ofFn w).take t) + listOnes (List.ofFn (e3 w).2.1)`:
      have htake_split : ∀ w : Fin M → Bool,
          (List.ofFn w).take (t + d) =
            (List.ofFn w).take t ++ List.ofFn (e3 w).2.1 := by
        intro w
        apply List.ext_get (by simp [htdM, htM])
        intro i h1 h2
        simp only [List.get_eq_getElem, List.getElem_take, List.getElem_ofFn,
          List.getElem_append, List.length_take, List.length_ofFn, min_eq_left htM]
        split_ifs with hi
        · rfl
        · dsimp [e3]; congr 1; ext; dsimp; omega
      have hfirst_dep : ∀ w : Fin M → Bool,
          firstV w t ↔ firstV (e3.symm ((e3 w).1, fun _ => false, fun _ => false)) t := by
        intro w
        have htake_eq : ∀ s ≤ t, (List.ofFn w).take s =
            (List.ofFn (e3.symm ((e3 w).1, fun _ => false, fun _ => false))).take s := by
          intro s hs
          apply List.ext_get (by simp [le_trans hs htM])
          intro i h1 h2
          simp only [List.get_eq_getElem, List.getElem_take, List.getElem_ofFn]
          have hi : i < t := by simp [le_trans hs htM] at h1; omega
          simp [e3, hi]
        have hS_eq : ∀ s ≤ t, S_at w s = S_at (e3.symm ((e3 w).1, fun _ => false, fun _ => false)) s := by
          intro s hs; unfold S_at; rw [htake_eq s hs]
        unfold firstV inBand
        rw [hS_eq t le_rfl]
        refine and_congr Iff.rfl (forall_congr' (fun s => forall_congr' (fun hs => ?_)))
        rw [hS_eq s (le_of_lt hs)]
      have hinc : ∀ w : Fin M → Bool,
          firstV w t → inBand w (t + d) →
          2 ^ d ≤ 2 * (clWordAff (List.ofFn (e3 w).2.1)).1 := by
        intro w hft htd
        have hdiff : S_at w (t + d) - S_at w t ≤ Real.log 2 := by
          linarith [hft.1.1, htd.2]
        have hones : listOnes ((List.ofFn w).take (t + d)) =
            listOnes ((List.ofFn w).take t) + listOnes (List.ofFn (e3 w).2.1) := by
          rw [htake_split w]; unfold listOnes; exact List.count_append
        have hS_diff : S_at w (t + d) - S_at w t =
            (d : ℝ) * Real.log 2 - (listOnes (List.ofFn (e3 w).2.1) : ℝ) * Real.log 3 := by
          unfold S_at; rw [hones]; push_cast; ring
        rw [hS_diff] at hdiff
        have hlog_le : Real.log ((2 : ℝ) ^ d) ≤ Real.log (2 * (3 : ℝ) ^ listOnes (List.ofFn (e3 w).2.1)) := by
          rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          linarith
        have hreal : (2 : ℝ) ^ d ≤ 2 * (3 : ℝ) ^ listOnes (List.ofFn (e3 w).2.1) :=
          (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
        rw [clWordAff_A_eq_pow_three]
        exact_mod_cast hreal
      -- Factor the product over `(u, v, z) : Fin t × Fin d × Fin (M - (t + d))`:
      let P_t : (Fin t → Bool) → Prop := fun u =>
        firstV (e3.symm (u, fun _ => false, fun _ => false)) t
      have hpt_le : ∀ w : Fin M → Bool,
          (if firstV w t ∧ inBand w (t + d) then (1 : ℝ) else 0) ≤
            (if P_t (e3 w).1 then (1 : ℝ) else 0) *
            (if 2 ^ d ≤ 2 * (clWordAff (List.ofFn (e3 w).2.1)).1 then (1 : ℝ) else 0) := by
        intro w
        by_cases h1 : firstV w t ∧ inBand w (t + d)
        · have hPt : P_t (e3 w).1 := (hfirst_dep w).mp h1.1
          have h2d := hinc w h1.1 h1.2
          simp [h1, hPt, h2d]
        · simp only [h1, ↓reduceIte]; positivity
      have hprod_eq :
          clWordExpect M (fun w =>
            (if P_t (e3 w).1 then (1 : ℝ) else 0) *
            (if 2 ^ d ≤ 2 * (clWordAff (List.ofFn (e3 w).2.1)).1 then (1 : ℝ) else 0)) =
          clWordExpect t (fun u => if P_t u then (1 : ℝ) else 0) *
          clWordExpect d (fun v => if 2 ^ d ≤ 2 * (clWordAff (List.ofFn v)).1 then (1 : ℝ) else 0) := by
        unfold clWordExpect
        rw [Fintype.sum_equiv e3 _
          (fun p => (if P_t p.1 then (1 : ℝ) else 0) *
            (if 2 ^ d ≤ 2 * (clWordAff (List.ofFn p.2.1)).1 then (1 : ℝ) else 0))
          (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        dsimp only
        have hsum_yz : ∀ u : Fin t → Bool,
            (∑ p : (Fin d → Bool) × (Fin (M - (t + d)) → Bool),
              (if P_t u then (1 : ℝ) else 0) *
              (if 2 ^ d ≤ 2 * (clWordAff (List.ofFn p.1)).1 then (1 : ℝ) else 0)) =
            (if P_t u then (1 : ℝ) else 0) * ((2 ^ (M - (t + d)) : ℕ) : ℝ) *
              ∑ v : Fin d → Bool, if 2 ^ d ≤ 2 * (clWordAff (List.ofFn v)).1 then (1 : ℝ) else 0 := by
          intro u
          rw [Fintype.sum_prod_type]
          dsimp only
          have hcz : ∀ v : Fin d → Bool,
              (∑ _z : Fin (M - (t + d)) → Bool,
                (if P_t u then (1 : ℝ) else 0) *
                (if 2 ^ d ≤ 2 * (clWordAff (List.ofFn v)).1 then (1 : ℝ) else 0)) =
              ((2 ^ (M - (t + d)) : ℕ) : ℝ) *
                ((if P_t u then (1 : ℝ) else 0) *
                (if 2 ^ d ≤ 2 * (clWordAff (List.ofFn v)).1 then (1 : ℝ) else 0)) := by
            intro v
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul]
          simp_rw [hcz, ← Finset.mul_sum]
          ring
        simp_rw [hsum_yz, ← Finset.sum_mul]
        have hM_eq : M = t + d + (M - (t + d)) := (Nat.add_sub_of_le htdM).symm
        have h2M : (2 : ℝ) ^ M = (2 : ℝ) ^ t * (2 : ℝ) ^ d * (2 : ℝ) ^ (M - (t + d)) := by
          conv_lhs => rw [hM_eq]
          rw [pow_add, pow_add]
        rw [h2M]
        push_cast
        have h2r : (2 : ℝ) ^ (M - (t + d)) ≠ 0 := by positivity
        field_simp [h2r]
      have hPt_eq :
          clWordExpect t (fun u => if P_t u then (1 : ℝ) else 0) =
          clWordExpect M (fun w => if firstV w t then (1 : ℝ) else 0) := by
        unfold clWordExpect
        symm
        rw [Fintype.sum_equiv e3
          (fun w => if firstV w t then (1 : ℝ) else 0)
          (fun p => if P_t p.1 then (1 : ℝ) else 0)
          (fun w => by simp [P_t, hfirst_dep w])]
        rw [Fintype.sum_prod_type]
        dsimp only
        have hsum_yz : ∀ u : Fin t → Bool,
            (∑ _p : (Fin d → Bool) × (Fin (M - (t + d)) → Bool), if P_t u then (1 : ℝ) else 0) =
            ((2 ^ d * 2 ^ (M - (t + d)) : ℕ) : ℝ) * (if P_t u then (1 : ℝ) else 0) := by
          intro u
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        simp_rw [hsum_yz, ← Finset.mul_sum]
        have hM_eq : M = t + d + (M - (t + d)) := (Nat.add_sub_of_le htdM).symm
        have h2M : (2 : ℝ) ^ M = (2 : ℝ) ^ t * (2 : ℝ) ^ d * (2 : ℝ) ^ (M - (t + d)) := by
          conv_lhs => rw [hM_eq]
          rw [pow_add, pow_add]
        rw [h2M]
        push_cast
        have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
        have h2r : (2 : ℝ) ^ (M - (t + d)) ≠ 0 := by positivity
        field_simp [h2d, h2r]
      have hPt_nn : 0 ≤ clWordExpect M (fun w => if firstV w t then (1 : ℝ) else 0) := by
        unfold clWordExpect
        exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
      calc
        clWordExpect M (fun w => if firstV w t ∧ inBand w (t + d) then (1 : ℝ) else 0)
            ≤ clWordExpect M (fun w =>
                (if P_t (e3 w).1 then (1 : ℝ) else 0) *
                (if 2 ^ d ≤ 2 * (clWordAff (List.ofFn (e3 w).2.1)).1 then (1 : ℝ) else 0)) := by
              unfold clWordExpect
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hpt_le w)) (by positivity)
        _ = clWordExpect M (fun w => if firstV w t then (1 : ℝ) else 0) *
              clWordExpect d (fun v => if 2 ^ d ≤ 2 * (clWordAff (List.ofFn v)).1 then (1 : ℝ) else 0) := by
              rw [hprod_eq, hPt_eq]
        _ ≤ clWordExpect M (fun w => if firstV w t then (1 : ℝ) else 0) *
              (Real.sqrt 2 * (966 / 1000 : ℝ) ^ d) :=
              mul_le_mul_of_nonneg_left (cl_barrier_tail_le d) hPt_nn
  -- Sum over `d` (bounded by `42` via `cl_narrow_occupation_sum_lt_42`) and over `t` (disjoint first visits, sum `≤ 1`):
  have hsum_d : ∀ t : ℕ,
      ∑ d ∈ Finset.range (M + 1 - t), (if d = 0 then (1 : ℝ) else Real.sqrt 2 * (966 / 1000 : ℝ) ^ d) ≤ 42 := by
    intro t
    by_cases h0 : M + 1 - t = 0
    · simp [h0]
    · have hpos : 0 < M + 1 - t := Nat.pos_of_ne_zero h0
      have hsplit0 : Finset.range (M + 1 - t) = insert 0 ((Finset.range (M + 1 - t)).erase 0) :=
        (Finset.insert_erase (Finset.mem_range.mpr hpos)).symm
      rw [hsplit0, Finset.sum_insert (Finset.notMem_erase _ _)]
      simp only [↓reduceIte]
      have hset : (Finset.range (M + 1 - t)).erase 0 = Finset.Icc 1 (M - t) := by
        ext d; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hset]
      have hcongr :
          ∑ d ∈ Finset.Icc 1 (M - t), (if d = 0 then (1 : ℝ) else Real.sqrt 2 * (966 / 1000 : ℝ) ^ d) =
          ∑ r ∈ Finset.Icc 1 (M - t), Real.sqrt 2 * (966 / 1000 : ℝ) ^ r :=
        Finset.sum_congr rfl (fun d hd => by
          have hne : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
          simp [hne])
      rw [hcongr]
      exact le_of_lt (cl_narrow_occupation_sum_lt_42 (M - t))
  have hsum_first_le_one :
      ∑ t ∈ Finset.range (M + 1), clWordExpect M (fun w => if firstV w t then (1 : ℝ) else 0) ≤ 1 := by
    unfold clWordExpect
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hpt1 : ∀ w : Fin M → Bool,
        (∑ t ∈ Finset.range (M + 1), if firstV w t then (1 : ℝ) else 0) ≤ 1 := by
      intro w
      by_cases hex : ∃ t ∈ Finset.range (M + 1), firstV w t
      · rcases hex with ⟨t₀, ht₀, hft₀⟩
        rw [Finset.sum_eq_single t₀
          (fun t _ hne => by
            have hnf : ¬ firstV w t := by
              intro hft
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hft₀.2 t hlt hft.1
              · exact hft.2 t₀ hgt hft₀.1
            simp [hnf])
          (fun h => absurd ht₀ h)]
        simp [hft₀]
      · push_neg at hex
        rw [Finset.sum_eq_zero (fun t ht => by simp [hex t ht])]
        norm_num
    calc
      (1 / (2 : ℝ) ^ M) * ∑ w : Fin M → Bool, (∑ t ∈ Finset.range (M + 1), if firstV w t then (1 : ℝ) else 0)
          ≤ (1 / (2 : ℝ) ^ M) * ∑ _w : Fin M → Bool, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hpt1 w)) (by positivity)
      _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
            push_cast
            have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
            field_simp [h2M]
  -- Assemble the full chain!
  have hrewrite :
      (∑ j ∈ Finset.range (M + 1),
        clWordExpect j (fun u => if A ≤ clLogGain u ∧ clLogGain u ≤ A + Real.log 2 then (1 : ℝ) else 0)) =
      ∑ t ∈ Finset.range (M + 1), ∑ d ∈ Finset.range (M + 1 - t),
        clWordExpect M (fun w => if firstV w t ∧ inBand w (t + d) then (1 : ℝ) else 0) := by
    have h1 :
        (∑ j ∈ Finset.range (M + 1),
          clWordExpect j (fun u => if A ≤ clLogGain u ∧ clLogGain u ≤ A + Real.log 2 then (1 : ℝ) else 0)) =
        clWordExpect M (fun w => ∑ j ∈ Finset.range (M + 1), if inBand w j then (1 : ℝ) else 0) := by
      have hcongr :
          ∑ j ∈ Finset.range (M + 1),
            clWordExpect j (fun u => if A ≤ clLogGain u ∧ clLogGain u ≤ A + Real.log 2 then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.range (M + 1),
            clWordExpect M (fun w => if inBand w j then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hlift j hjM]
        unfold clWordExpect
        congr 1
        refine Finset.sum_congr rfl (fun w _ => ?_)
        simp [inBand, hS_at_pref j hjM w]
      rw [hcongr]
      unfold clWordExpect
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [h1]
    simp_rw [hdecomp]
    unfold clWordExpect
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have hinner : ∀ w : Fin M → Bool,
        (if firstV w t then ∑ d ∈ Finset.range (M + 1 - t), if inBand w (t + d) then (1 : ℝ) else 0 else 0) =
        ∑ d ∈ Finset.range (M + 1 - t), if firstV w t ∧ inBand w (t + d) then (1 : ℝ) else 0 := by
      intro w
      by_cases h : firstV w t
      · simp [h]
      · simp [h]
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.mul_sum]
  have hfirst_nn : ∀ t : ℕ, 0 ≤ clWordExpect M (fun w => if firstV w t then (1 : ℝ) else 0) := by
    intro t; unfold clWordExpect
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  rw [hrewrite]
  calc
    ∑ t ∈ Finset.range (M + 1), ∑ d ∈ Finset.range (M + 1 - t),
        clWordExpect M (fun w => if firstV w t ∧ inBand w (t + d) then (1 : ℝ) else 0)
        ≤ ∑ t ∈ Finset.range (M + 1), ∑ d ∈ Finset.range (M + 1 - t),
            clWordExpect M (fun w => if firstV w t then (1 : ℝ) else 0) *
              (if d = 0 then (1 : ℝ) else Real.sqrt 2 * (966 / 1000 : ℝ) ^ d) :=
          Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun d hd => hindep t ht d hd))
    _ = ∑ t ∈ Finset.range (M + 1),
          clWordExpect M (fun w => if firstV w t then (1 : ℝ) else 0) *
            ∑ d ∈ Finset.range (M + 1 - t),
              (if d = 0 then (1 : ℝ) else Real.sqrt 2 * (966 / 1000 : ℝ) ^ d) :=
          Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
    _ ≤ ∑ t ∈ Finset.range (M + 1),
          clWordExpect M (fun w => if firstV w t then (1 : ℝ) else 0) * 42 :=
          Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hsum_d t) (hfirst_nn t))
    _ = (∑ t ∈ Finset.range (M + 1), clWordExpect M (fun w => if firstV w t then (1 : ℝ) else 0)) * 42 :=
          (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * 42 := mul_le_mul_of_nonneg_right hsum_first_le_one (by norm_num)
    _ = 42 := one_mul _

end ClassicalNaturalDensity
