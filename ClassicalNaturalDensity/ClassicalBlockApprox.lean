/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalBlockBridge

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 3 Section 3B (Part 3): Uniform `Q`-Block Approximation

Pure-kernel Lean 4 formalization (standard Lean axioms only) proving the exact-to-ideal uniform
`Q`-block approximation theorem `cl_exact_firstPassage_approx_ideal`:
for `x ≥ exp (10^9)`, any source `Ioc a b ⊆ [⌊x^α⌋, ⌊x^(α^3)⌋]` with `2 * a ≤ b`, and ANY
integer subset `B : Finset ℕ`, `harmFirstPassageProb ⌊x⌋ (Ioc a b) B` agrees with the `Q`-block
sum of `clIdealTotalMeas` up to `C_blk * x^(-1/250)`.
-/

/-! ## 1. Counting Residue Solutions in an Interval & Slope Sum Identity -/

/-- In any interval `(y_lo, y_lo + len]`, the number of `y` solving `2^k * y ≡ B [ZMOD M]`
    (for odd `M ≥ 1`) is at most `len / M + 1`. -/
lemma card_filter_twoPow_mul_modEq_le (y_lo len k M : ℕ) (B : ℤ) (hM_odd : Odd M) :
    ((Finset.Ioc y_lo (y_lo + len)).filter
      (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ B [ZMOD (M : ℤ)])).card ≤
      len / M + 1 := by
  have hM_pos : 0 < M := Odd.pos hM_odd
  have hcop : Nat.Coprime (2 ^ k) M := (Nat.coprime_two_left.mpr hM_odd).pow_left k
  let S := (Finset.Ioc y_lo (y_lo + len)).filter
    (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ B [ZMOD (M : ℤ)])
  let f : ℕ → ℕ := fun y => (y - (y_lo + 1)) / M
  have hmaps : ∀ y ∈ S, f y ∈ Finset.range (len / M + 1) := by
    intro y hy
    have hy' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro y₁ h1 y₂ h2 hfeq
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    have hm1 := Finset.mem_Ioc.mp h1'.1
    have hm2 := Finset.mem_Ioc.mp h2'.1
    have hcong : ((2 ^ k : ℤ) * (y₁ : ℤ)) ≡ ((2 ^ k : ℤ) * (y₂ : ℤ)) [ZMOD (M : ℤ)] :=
      h1'.2.trans h2'.2.symm
    have hcongN : 2 ^ k * y₁ ≡ 2 ^ k * y₂ [MOD M] := by exact_mod_cast hcong
    have hy_mod : y₁ ≡ y₂ [MOD M] := Nat.ModEq.cancel_left_of_coprime hcop.symm hcongN
    have hsub_mod : y₁ - (y_lo + 1) ≡ y₂ - (y_lo + 1) [MOD M] := by
      have h1_eq : y₁ - (y_lo + 1) + (y_lo + 1) = y₁ := Nat.sub_add_cancel (by omega)
      have h2_eq : y₂ - (y_lo + 1) + (y_lo + 1) = y₂ := Nat.sub_add_cancel (by omega)
      exact Nat.ModEq.add_right_cancel' (y_lo + 1) (by rw [h1_eq, h2_eq]; exact hy_mod)
    have hdm1 := Nat.div_add_mod (y₁ - (y_lo + 1)) M
    have hdm2 := Nat.div_add_mod (y₂ - (y_lo + 1)) M
    have hdiv : (y₁ - (y_lo + 1)) / M = (y₂ - (y_lo + 1)) / M := hfeq
    have hmod : (y₁ - (y_lo + 1)) % M = (y₂ - (y_lo + 1)) % M := hsub_mod
    have hsub_eq : y₁ - (y_lo + 1) = y₂ - (y_lo + 1) := by
      rw [← hdm1, ← hdm2, hdiv, hmod]
    omega
  calc
    S.card ≤ (Finset.range (len / M + 1)).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = len / M + 1 := Finset.card_range _

/-- Exact slope sum over all length-`k` binary words: `∑ w, (3^{s_k} / 2^k) = 2^k`. -/
lemma sum_word_slope_eq_two_pow (k : ℕ) :
    ∑ w : Fin k → Bool, ((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ k = (2 : ℝ) ^ k := by
  have hprod : ∀ w : Fin k → Bool,
      ((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ k =
        ∏ i : Fin k, (if w i then (3 / 2 : ℝ) else 1 / 2) := by
    intro w
    rw [clWordAff_A_eq_pow_three]
    induction k with
    | zero => simp [listOnes]
    | succ k ih =>
      rw [List.ofFn_succ, Fin.prod_univ_succ]
      have hih := ih (fun i => w i.succ)
      cases hw0 : w 0
      · simp only [listOnes, List.count_cons, show (false == true) = false by rfl,
          Bool.false_eq_true, ↓reduceIte, add_zero] at hih ⊢
        push_cast at hih ⊢; rw [pow_succ', ← hih]; ring
      · simp only [listOnes, List.count_cons, beq_self_eq_true, ↓reduceIte] at hih ⊢
        push_cast at hih ⊢; rw [pow_succ, pow_succ, ← hih]; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => if b then (3 / 2 : ℝ) else 1 / 2)]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Power growth bounds for `x ≥ exp (10^9)`: `2^K ≤ x^(1/4)`, `3^K ≤ x^(3/10)`, `K ≤ L/4`. -/
lemma cl_scale_pow_bounds {x : ℝ} (hx : Real.exp (10 ^ 9) ≤ x) :
    (2 : ℝ) ^ clK x ≤ x ^ (1 / 4 : ℝ) ∧
    (3 : ℝ) ^ clK x ≤ x ^ (3 / 10 : ℝ) ∧
    (clK x : ℝ) ≤ Real.log x / 4 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : (10 ^ 9 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  have hK_le : (clK x : ℝ) ≤ Real.log x / 4 := Nat.floor_le (by linarith)
  refine ⟨?_, ?_, hK_le⟩
  · rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ clK x),
      Real.rpow_def_of_pos hx_pos, Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hlog2 := log_two_le_seven_tenths
    nlinarith [log_two_pos]
  · rw [← Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ clK x),
      Real.rpow_def_of_pos hx_pos, Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hlog3 := log_three_le_six_fifths
    nlinarith [log_three_pos]

/-! ## 2. Uniform `Q`-Block Approximation Theorem -/

set_option maxHeartbeats 3200000 in
/-- **Main Section 3B Theorem (`cl_exact_firstPassage_approx_ideal`):**
    For all `x ≥ exp (10^9)`, any source interval `Ioc a b` with `⌊x^α⌋ ≤ a`, `2 * a ≤ b`,
    `b ≤ ⌊x^(α^3)⌋`, and ANY target subset `B : Finset ℕ`, `harmFirstPassageProb ⌊x⌋ (Ioc a b) B`
    agrees with the uniform `Q = 3^K`-block sum of `clIdealTotalMeas` up to `20 * x^(-1/250)`. -/
theorem cl_exact_firstPassage_approx_ideal :
    ∀ (x : ℝ), Real.exp (10 ^ 9) ≤ x →
      ∀ (a b : ℕ), Nat.floor (x ^ clAlpha) ≤ a → 2 * a ≤ b → b ≤ Nat.floor (x ^ (clAlpha ^ 3)) →
        ∀ (B : Finset ℕ),
          let K := clK x
          let Q := 3 ^ K
          let y₀ := Nat.floor x / 2
          let M_blk := (Nat.floor x - y₀) / Q
          |harmFirstPassageProb (Nat.floor x) (Finset.Ioc a b) B -
            ∑ m ∈ Finset.range M_blk,
              (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
                ∑ r : Fin Q,
                  if (y₀ + m * Q + 1 + r.1) ∈ B then
                    ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x)
                      (a : ℝ) (b : ℝ) (harmZ (Finset.Ioc a b))
                      (modFin (by positivity : 0 < Q) ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ)))
                  else 0| ≤
            20 * x ^ (-(1 / 250 : ℝ)) := by
  classical
  intro x hx a b ha_lo hab hb_hi B K Q y₀ M_blk
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : (10 ^ 9 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  have hx_ge : Real.exp 100 ≤ x := le_trans (Real.exp_le_exp.mpr (by norm_num)) hx
  have hx_big : (10 ^ 9 : ℝ) ≤ x := by linarith [Real.add_one_le_exp (10 ^ 9 : ℝ)]
  obtain ⟨h2K_le, h3K_le, hK_le⟩ := cl_scale_pow_bounds hx
  set x_nat : ℕ := Nat.floor x
  set Z : ℝ := harmZ (Finset.Ioc a b)
  have hQ_pos : 0 < Q := by positivity
  have hQ_R : (Q : ℝ) ≤ x ^ (3 / 10 : ℝ) := by simpa [Q] using h3K_le
  have hK_ge1 : 1 ≤ K := by
    have h1 : Real.log x / 4 - 1 < (K : ℝ) := by
      have h := Nat.lt_floor_add_one (Real.log x / 4)
      change Real.log x / 4 < (K : ℝ) + 1 at h
      linarith
    have h2 : (1 : ℝ) < (K : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast h2)
  have hx_nat_ge : x / 2 ≤ (x_nat : ℝ) := by
    have := Nat.lt_floor_add_one x; linarith
  have hx_nat_le : (x_nat : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hy₀_ge : x / 5 ≤ (y₀ : ℝ) := by
    have h1 : x_nat ≤ 2 * y₀ + 1 := by omega
    have h1R : (x_nat : ℝ) ≤ 2 * (y₀ : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hy₀_pos : 1 ≤ y₀ := by
    have : (1 : ℝ) < (y₀ : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast this)
  have hxa : x_nat < a := by
    have hpow : 2 * x ≤ x ^ clAlpha := by
      have h1 : (2 : ℝ) ≤ x ^ (clAlpha - 1) := by
        rw [Real.rpow_def_of_pos hx_pos]
        have h2 : (2 : ℝ) ≤ Real.log x * (clAlpha - 1) + 1 := by unfold clAlpha; linarith
        exact le_trans h2 (Real.add_one_le_exp _)
      have hsp : x ^ clAlpha = x * x ^ (clAlpha - 1) := by
        conv_lhs => rw [show clAlpha = 1 + (clAlpha - 1) by ring]
        rw [Real.rpow_add hx_pos, Real.rpow_one]
      rw [hsp]; nlinarith
    have hfl : x ^ clAlpha - 1 < (Nat.floor (x ^ clAlpha) : ℝ) := by
      have := Nat.lt_floor_add_one (x ^ clAlpha); linarith
    have hR : (x_nat : ℝ) < (a : ℝ) := by
      have : (Nat.floor (x ^ clAlpha) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_lo
      linarith
    exact_mod_cast hR
  have hZ_ge : (1 / 2 : ℝ) ≤ Z := by
    unfold Z harmZ
    have ha_pos : 0 < a := by omega
    have hsub : Finset.Ioc a (2 * a) ⊆ Finset.Ioc a b := Finset.Ioc_subset_Ioc_right hab
    have hterm : ∀ n ∈ Finset.Ioc a (2 * a), (1 : ℝ) / ((2 * a : ℕ) : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
      intro n hn
      have hn1 := (Finset.mem_Ioc.mp hn).1
      exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (Finset.mem_Ioc.mp hn).2)
    calc
      (1 / 2 : ℝ) = (a : ℝ) * ((1 : ℝ) / ((2 * a : ℕ) : ℝ)) := by
            push_cast; have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha_pos.ne'
            field_simp [haR]
      _ = ∑ _n ∈ Finset.Ioc a (2 * a), (1 : ℝ) / ((2 * a : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ioc, show 2 * a - a = a by omega, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Ioc a (2 * a), (1 : ℝ) / (n : ℝ) := Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hZ_pos : 0 < Z := by linarith
  -- Step 1: Truncate `harmFirstPassageProb` to `k ≤ K` (`clExactHit`) up to `10 * x^(-1/250)`!
  set S_exact : ℝ := (1 / Z) *
    ∑ n ∈ (Finset.Ioc a b).filter (fun n => ∃ y ∈ B, clExactHit x_nat K n y), (1 : ℝ) / (n : ℝ)
  have hstep1 : |harmFirstPassageProb x_nat (Finset.Ioc a b) B - S_exact| ≤ 10 * x ^ (-(1 / 250 : ℝ)) := by
    -- Every `n ∈ Ioc a b` with `∃ y ∈ B, clExactHit x_nat K n y` has `firstPassage Tcl x_nat n = some y` with `y ∈ B`!
    -- Conversely, any `n ∈ Ioc a b` with `firstPassage = some y`, `y ∈ B`, and NOT `clExactHit` must have
    -- `∀ k ≤ K, x_nat < Tcl^[k] n`!
    have hsub1 : (Finset.Ioc a b).filter (fun n => ∃ y ∈ B, clExactHit x_nat K n y) ⊆
        (Finset.Ioc a b).filter (fun n => ∃ y ∈ B, firstPassage Tcl x_nat n = some y) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, y, hyB, k, hk, hTk, hy_le, habove⟩
      refine Finset.mem_filter.mpr ⟨hnI, y, hyB, ?_⟩
      have hreach : reaches Tcl x_nat n := ⟨k, by rw [hTk]; exact hy_le⟩
      unfold firstPassage
      simp only [hreach, ↓reduceDIte]
      have hfind : Nat.find hreach = k := by
        apply le_antisymm
        · exact Nat.find_min' hreach (by rw [hTk]; exact hy_le)
        · by_contra hlt; push_neg at hlt
          have hspec := Nat.find_spec hreach
          have hgt := habove (Nat.find hreach) hlt
          omega
      rw [hfind, hTk]
    have hdiff_sub :
        ((Finset.Ioc a b).filter (fun n => ∃ y ∈ B, firstPassage Tcl x_nat n = some y)) \
        ((Finset.Ioc a b).filter (fun n => ∃ y ∈ B, clExactHit x_nat K n y)) ⊆
        (Finset.Ioc a b).filter (fun n => ∀ k ≤ K, x_nat < Tcl^[k] n) := by
      intro n hn
      rcases Finset.mem_sdiff.mp hn with ⟨h1, h2⟩
      rcases Finset.mem_filter.mp h1 with ⟨hnI, y, hyB, hfp⟩
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      unfold firstPassage at hfp
      by_cases hreach : reaches Tcl x_nat n
      · simp only [hreach, ↓reduceDIte, Option.some.injEq] at hfp
        set k₀ := Nat.find hreach
        have hk₀_gt_K : K < k₀ := by
          by_contra hle; push_neg at hle
          have hk₀_pos : 1 ≤ k₀ := by
            by_contra h0; push_neg at h0
            have hk0 : Nat.find hreach = 0 := by omega
            have hspec := Nat.find_spec hreach
            rw [hk0] at hspec; simp at hspec
            have hna : a < n := (Finset.mem_Ioc.mp hnI).1
            omega
          have hhit : clExactHit x_nat K n y :=
            ⟨k₀, Finset.mem_Icc.mpr ⟨hk₀_pos, hle⟩, hfp,
              by rw [← hfp]; exact Nat.find_spec hreach,
              fun j hj => by
                have := Nat.find_min hreach hj
                omega⟩
          exact h2 (Finset.mem_filter.mpr ⟨hnI, y, hyB, hhit⟩)
        intro k hk
        have := Nat.find_min hreach (lt_of_le_of_lt hk hk₀_gt_K)
        omega
      · simp [hreach] at hfp
    have hfp_eq : harmFirstPassageProb x_nat (Finset.Ioc a b) B =
        (1 / Z) * ∑ n ∈ (Finset.Ioc a b).filter (fun n => ∃ y ∈ B, firstPassage Tcl x_nat n = some y), (1 : ℝ) / (n : ℝ) := by
      unfold harmFirstPassageProb harmProb Z
      rw [one_div_mul_eq_div]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n
      simp only [Finset.mem_filter]
      cases firstPassage Tcl x_nat n <;> simp
    rw [hfp_eq]
    have hge : S_exact ≤ (1 / Z) * ∑ n ∈ (Finset.Ioc a b).filter (fun n => ∃ y ∈ B, firstPassage Tcl x_nat n = some y), (1 : ℝ) / (n : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)) (by positivity)
    rw [abs_of_nonneg (by linarith)]
    have hsdiff :
        (∑ n ∈ (Finset.Ioc a b).filter (fun n => ∃ y ∈ B, firstPassage Tcl x_nat n = some y), (1 : ℝ) / (n : ℝ)) -
        (∑ n ∈ (Finset.Ioc a b).filter (fun n => ∃ y ∈ B, clExactHit x_nat K n y), (1 : ℝ) / (n : ℝ)) =
        ∑ n ∈ ((Finset.Ioc a b).filter (fun n => ∃ y ∈ B, firstPassage Tcl x_nat n = some y)) \
              ((Finset.Ioc a b).filter (fun n => ∃ y ∈ B, clExactHit x_nat K n y)), (1 : ℝ) / (n : ℝ) :=
      (Finset.sum_sdiff_eq_sub hsub1).symm
    have hlate := cl_late_passage_tail x hx_ge a b ha_lo hab hb_hi
    have hlate_eq : harmProb (Finset.Ioc a b) (fun n => ∀ k ≤ K, x_nat < Tcl^[k] n) =
        (1 / Z) * ∑ n ∈ (Finset.Ioc a b).filter (fun n => ∀ k ≤ K, x_nat < Tcl^[k] n), (1 : ℝ) / (n : ℝ) := by
      unfold harmProb Z; rw [one_div_mul_eq_div]
      congr 1; refine Finset.sum_congr (by ext n; simp) (fun _ _ => rfl)
    rw [← mul_sub, hsdiff]
    refine le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hdiff_sub (fun _ _ _ => by positivity)) (by positivity)) ?_
    rw [← hlate_eq]
    exact hlate
  -- Step 2: Rewrite `S_exact` via `cl_exact_sum_eq_word_sum`, and replace `1 / clInvVal` by `1 / clIdealVal = (A_k / 2^k) / y`!
  set S_ideal_wt : ℝ := (1 / Z) *
    ∑ y ∈ B ∩ Finset.Ioc y₀ x_nat,
      ∑ k ∈ Finset.Icc 1 K,
        ∑ w : Fin k → Bool,
          if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (y : ℝ)) else 0
  have hstep2 : |S_exact - S_ideal_wt| ≤ 10 * (K : ℝ) / x := by
    have hsexact_rew : S_exact = (1 / Z) *
        ∑ y ∈ B ∩ Finset.Ioc y₀ x_nat,
          ∑ k ∈ Finset.Icc 1 K,
            ∑ w : Fin k → Bool,
              if clExactWord x_nat a b y w then 1 / clInvVal (y : ℝ) (List.ofFn w).reverse else 0 := by
      dsimp only [S_exact]
      congr 1
      simpa [y₀, x_nat] using cl_exact_sum_eq_word_sum x_nat K a b hxa B
    -- Pointwise bound: on `clExactWord`, `0 ≤ 1 / v_k - 1 / g_k ≤ (10 * K / x) * (1 / v_k)`!
    have hpt : ∀ y ∈ B ∩ Finset.Ioc y₀ x_nat, ∀ k ∈ Finset.Icc 1 K, ∀ w : Fin k → Bool,
        |(if clExactWord x_nat a b y w then 1 / clInvVal (y : ℝ) (List.ofFn w).reverse else 0) -
         (if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (y : ℝ)) else 0)| ≤
        (10 * (K : ℝ) / x) * (if clExactWord x_nat a b y w then 1 / clInvVal (y : ℝ) (List.ofFn w).reverse else 0) := by
      intro y hy k hk w
      by_cases hw : clExactWord x_nat a b y w
      · simp only [hw, ↓reduceIte]
        have hy_gt : y₀ < y := (Finset.mem_Ioc.mp (Finset.mem_inter.mp hy).2).1
        have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
        have hy_ge : x / 5 ≤ (y : ℝ) := le_trans hy₀_ge (by exact_mod_cast hy_gt.le)
        have hv_pos : 0 < clInvVal (y : ℝ) (List.ofFn w).reverse :=
          lt_of_le_of_lt (Nat.cast_nonneg a) hw.2.2.1
        have hg_eq : clIdealVal (y : ℝ) (List.ofFn w).reverse =
            (y : ℝ) * ((2 : ℝ) ^ k / ((clWordAff (List.ofFn w)).1 : ℝ)) := by
          rw [clIdealVal_eq_mul_pow, List.length_reverse, List.length_ofFn,
            clWordAff_A_eq_pow_three]
          have hrev : listOnes (List.ofFn w).reverse = listOnes (List.ofFn w) := by
            unfold listOnes; exact List.count_reverse
          rw [hrev]; push_cast; rfl
        have hinv_g : ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (y : ℝ)) =
            1 / clIdealVal (y : ℝ) (List.ofFn w).reverse := by
          rw [hg_eq]
          have hA_ne : ((clWordAff (List.ofFn w)).1 : ℝ) ≠ 0 := by exact_mod_cast (clWordAff_A_pos _).ne'
          field_simp [hA_ne, hy_pos.ne']
        rw [hinv_g]
        have hv_le_g : clInvVal (y : ℝ) (List.ofFn w).reverse ≤ clIdealVal (y : ℝ) (List.ofFn w).reverse :=
          clInvVal_le_clIdealVal _ _
        have hg_pos : 0 < clIdealVal (y : ℝ) (List.ofFn w).reverse := lt_of_lt_of_le hv_pos hv_le_g
        have hdiff_nn : 0 ≤ 1 / clInvVal (y : ℝ) (List.ofFn w).reverse - 1 / clIdealVal (y : ℝ) (List.ofFn w).reverse := by
          have := one_div_le_one_div_of_le hv_pos hv_le_g; linarith
        rw [abs_of_nonneg hdiff_nn]
        -- Use `clIdealVal_sub_clInvVal_le` with lower bound `M_lo = x / 5` on all suffixes of `(List.ofFn w).reverse`!
        have hsuf : ∀ s : List Bool, s <:+ (List.ofFn w).reverse → x / 5 ≤ clIdealVal (y : ℝ) s := by
          intro s hs
          rcases hs with ⟨t, ht⟩
          by_cases hs0 : s.length = 0
          · have hsnil : s = [] := List.eq_nil_of_length_eq_zero hs0
            rw [hsnil, clIdealVal]; exact hy_ge
          · have hs_le_k : s.length ≤ k := by
              have := congrArg List.length ht; simp at this; omega
            have hs_take : s = ((List.ofFn w).take s.length).reverse := by
              have hrev := congrArg List.reverse ht
              simp only [List.reverse_append, List.reverse_reverse] at hrev
              have := congrArg (List.take s.length) hrev
              rw [List.take_left' (by simp)] at this
              rw [← this, List.reverse_reverse]
            rw [hs_take]
            have hbar := hw.2.1 s.length (Finset.mem_Icc.mpr ⟨by omega, hs_le_k⟩)
            have hle := clInvVal_le_clIdealVal (y : ℝ) ((List.ofFn w).take s.length).reverse
            linarith
        have hsub_le := clIdealVal_sub_clInvVal_le hy_pos (by positivity : (0 : ℝ) < x / 5)
          (List.ofFn w).reverse (fun _ _ => hsuf _ (List.drop_suffix _ _))
        rw [List.length_reverse, List.length_ofFn] at hsub_le
        have hratio : clIdealVal (y : ℝ) (List.ofFn w).reverse - clInvVal (y : ℝ) (List.ofFn w).reverse ≤
            (10 * (K : ℝ) / x) * clIdealVal (y : ℝ) (List.ofFn w).reverse := by
          have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          have h1 : (k : ℝ) / (2 * (x / 5)) ≤ 10 * (K : ℝ) / x := by
            have hrew : (k : ℝ) / (2 * (x / 5)) = (5 / 2 : ℝ) * ((k : ℝ) / x) := by ring
            have h10 : 10 * (K : ℝ) / x = 10 * ((K : ℝ) / x) := by ring
            rw [hrew, h10]
            have h2 : (k : ℝ) / x ≤ (K : ℝ) / x := div_le_div_of_nonneg_right hkK hx_pos.le
            have h3 : (0 : ℝ) ≤ (K : ℝ) / x := by positivity
            linarith
          have hmul_le := mul_le_mul_of_nonneg_left h1 hg_pos.le
          linarith [hsub_le, hmul_le]
        have hdiv_eq : 1 / clInvVal (y : ℝ) (List.ofFn w).reverse - 1 / clIdealVal (y : ℝ) (List.ofFn w).reverse =
            (clIdealVal (y : ℝ) (List.ofFn w).reverse - clInvVal (y : ℝ) (List.ofFn w).reverse) /
              (clInvVal (y : ℝ) (List.ofFn w).reverse * clIdealVal (y : ℝ) (List.ofFn w).reverse) := by
          field_simp [hv_pos.ne', hg_pos.ne']
        rw [hdiv_eq, div_le_iff₀ (mul_pos hv_pos hg_pos)]
        have hmul : (10 * (K : ℝ) / x) * (1 / clInvVal (y : ℝ) (List.ofFn w).reverse) *
            (clInvVal (y : ℝ) (List.ofFn w).reverse * clIdealVal (y : ℝ) (List.ofFn w).reverse) =
            (10 * (K : ℝ) / x) * clIdealVal (y : ℝ) (List.ofFn w).reverse := by
          field_simp [hv_pos.ne']
        linarith
      · simp [hw]
    -- Sum `hpt` over `(y, k, w)` and use `S_exact ≤ 1`!
    have hS_exact_le1 : S_exact ≤ 1 := by
      dsimp only [S_exact]
      rw [one_div_mul_eq_div, div_le_one hZ_pos]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    rw [hsexact_rew]
    dsimp only [S_ideal_wt]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Z),
      ← Finset.sum_sub_distrib]
    have hsum_le :
        |∑ y ∈ B ∩ Finset.Ioc y₀ x_nat,
          ((∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool,
              if clExactWord x_nat a b y w then 1 / clInvVal (y : ℝ) (List.ofFn w).reverse else 0) -
           (∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool,
              if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (y : ℝ)) else 0))| ≤
        (10 * (K : ℝ) / x) *
          ∑ y ∈ B ∩ Finset.Ioc y₀ x_nat, ∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool,
            if clExactWord x_nat a b y w then 1 / clInvVal (y : ℝ) (List.ofFn w).reverse else 0 := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun y hy => ?_)
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k hk => ?_)
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun w _ => hpt y hy k hk w)
    have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / Z)
    have h2 : (1 / Z) * ((10 * (K : ℝ) / x) *
        ∑ y ∈ B ∩ Finset.Ioc y₀ x_nat, ∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool,
          if clExactWord x_nat a b y w then 1 / clInvVal (y : ℝ) (List.ofFn w).reverse else 0) =
        (10 * (K : ℝ) / x) * S_exact := by rw [hsexact_rew]; ring
    have h3 : (10 * (K : ℝ) / x) * S_exact ≤ 10 * (K : ℝ) / x := by
      nlinarith [hS_exact_le1, show (0 : ℝ) ≤ 10 * (K : ℝ) / x by positivity]
    linarith
  -- Step 3: Rewrite the target `Q`-block sum using `cl_Q_mul_clIdealStepMeas_eq`!
  -- Define `blkBase y := y₀ + ((y - (y₀ + 1)) / Q) * Q` for `y ∈ Finset.Ioc y₀ (y₀ + M_blk * Q)`:
  set y_top : ℕ := y₀ + M_blk * Q
  have hy_top_le : y_top ≤ x_nat := by
    have h1 : M_blk * Q ≤ x_nat - y₀ := Nat.div_mul_le_self (x_nat - y₀) Q
    omega
  have hx_sub_top : x_nat - y_top < Q := by
    have h1 : (x_nat - y₀) = M_blk * Q + (x_nat - y₀) % Q := by
      rw [mul_comm]; exact (Nat.div_add_mod (x_nat - y₀) Q).symm
    have h2 : (x_nat - y₀) % Q < Q := Nat.mod_lt _ hQ_pos
    omega
  -- Target RHS equals `(1 / Z) * ∑ y ∈ B ∩ Ioc y₀ y_top, ∑ k ∈ Icc 1 K, ∑ w, if ideal(blkBase y) ∧ cong(y) then (A_k / 2^k) / blkBase y else 0`!
  let blkBase : ℕ → ℕ := fun y => y₀ + ((y - (y₀ + 1)) / Q) * Q
  set S_target : ℝ :=
    ∑ m ∈ Finset.range M_blk,
      (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
        ∑ r : Fin Q,
          if (y₀ + m * Q + 1 + r.1) ∈ B then
            ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x)
              (a : ℝ) (b : ℝ) Z
              (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ)))
          else 0
  have htarget_eq :
      S_target = (1 / Z) *
        ∑ y ∈ B ∩ Finset.Ioc y₀ y_top,
          ∑ k ∈ Finset.Icc 1 K,
            ∑ w : Fin k → Bool,
              if clIdealBarrier ((blkBase y : ℝ) / x) k w ∧
                 clIdealBand x ((blkBase y : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
                 ((2 ^ k : ℤ) * (y : ℤ)) ≡ ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)]
              then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0 := by
    -- Bijection `(m, r) ∈ Finset.range M_blk ×ˢ Finset.univ ↔ y = y₀ + m * Q + 1 + r.1 ∈ Finset.Ioc y₀ y_top`!
    dsimp only [S_target]
    have hexpand : ∀ (m : ℕ) (r : Fin Q),
        (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
          (if (y₀ + m * Q + 1 + r.1) ∈ B then
            ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x)
              (a : ℝ) (b : ℝ) Z
              (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ)))
          else 0) =
        (1 / Z) * (if (y₀ + m * Q + 1 + r.1) ∈ B then
          ∑ k ∈ Finset.Icc 1 K,
            ∑ w : Fin k → Bool,
              if clIdealBarrier (((y₀ + m * Q : ℕ) : ℝ) / x) k w ∧
                 clIdealBand x (((y₀ + m * Q : ℕ) : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
                 ((2 ^ k : ℤ) * ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ)) ≡
                   ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)]
              then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * ((y₀ + m * Q : ℕ) : ℝ)) else 0
        else 0) := by
      intro m r
      by_cases hyB : y₀ + m * Q + 1 + r.1 ∈ B
      · simp only [hyB, ↓reduceIte]
        unfold clIdealTotalMeas
        have hQ_pull : (Q : ℝ) * ((1 / Z) * ∑ n ∈ Finset.Icc 1 K,
              clIdealStepMeas n K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a : ℝ) (b : ℝ) n n
                (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) =
            (1 / Z) * ∑ n ∈ Finset.Icc 1 K,
              ((Q : ℝ) * clIdealStepMeas n K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a : ℝ) (b : ℝ) n n
                (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) := by
          rw [mul_left_comm, Finset.mul_sum]
        rw [hQ_pull]
        have hstep_eq : ∀ n ∈ Finset.Icc 1 K,
            (Q : ℝ) * clIdealStepMeas n K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a : ℝ) (b : ℝ) n n
              (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ)) =
            ∑ w : Fin n → Bool,
              if clIdealBarrier (((y₀ + m * Q : ℕ) : ℝ) / x) n w ∧
                 clIdealBand x (((y₀ + m * Q : ℕ) : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
                 ((2 ^ n : ℤ) * ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ)) ≡
                   ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)]
              then ((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ n else 0 := by
          intro n hn
          simpa [Q] using cl_Q_mul_clIdealStepMeas_eq n K (Finset.mem_Icc.mp hn).2 x
            (((y₀ + m * Q : ℕ) : ℝ) / x) (a : ℝ) (b : ℝ) (y₀ + m * Q + 1 + r.1)
        rw [Finset.sum_congr rfl hstep_eq, mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        split_ifs <;> ring
      · simp [hyB]
    simp_rw [Finset.mul_sum, hexpand, ← Finset.mul_sum]
    congr 1
    -- Collapse `∑ m ∈ range M_blk, ∑ r : Fin Q` to `∑ y ∈ Finset.Ioc y₀ y_top`!
    rw [← Finset.sum_product']
    have hbij :
        ∑ p ∈ Finset.range M_blk ×ˢ (Finset.univ : Finset (Fin Q)),
          (if (y₀ + p.1 * Q + 1 + p.2.1) ∈ B then
            ∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool,
              if clIdealBarrier (((y₀ + p.1 * Q : ℕ) : ℝ) / x) k w ∧
                 clIdealBand x (((y₀ + p.1 * Q : ℕ) : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
                 ((2 ^ k : ℤ) * ((y₀ + p.1 * Q + 1 + p.2.1 : ℕ) : ℤ)) ≡
                   ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)]
              then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * ((y₀ + p.1 * Q : ℕ) : ℝ)) else 0
          else 0) =
        ∑ y ∈ Finset.Ioc y₀ y_top,
          if y ∈ B then
            ∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool,
              if clIdealBarrier ((blkBase y : ℝ) / x) k w ∧
                 clIdealBand x ((blkBase y : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
                 ((2 ^ k : ℤ) * (y : ℤ)) ≡ ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)]
              then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0
          else 0 := by
      refine Finset.sum_bij (fun p _ => y₀ + p.1 * Q + 1 + p.2.1) ?_ ?_ ?_ ?_
      · intro p hp
        have hm := Finset.mem_range.mp (Finset.mem_product.mp hp).1
        have hr := p.2.2
        refine Finset.mem_Ioc.mpr ⟨by omega, ?_⟩
        dsimp only [y_top]; nlinarith
      · intro p₁ h1 p₂ h2 heq
        have hr1 := p₁.2.2; have hr2 := p₂.2.2
        have hsub : p₁.1 * Q + p₁.2.1 = p₂.1 * Q + p₂.2.1 := by omega
        have hdiv : p₁.1 = p₂.1 := by
          have d1 : (p₁.1 * Q + p₁.2.1) / Q = p₁.1 := by
            rw [mul_comm, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hr1, add_zero]
          have d2 : (p₂.1 * Q + p₂.2.1) / Q = p₂.1 := by
            rw [mul_comm, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hr2, add_zero]
          rw [← d1, hsub, d2]
        have hrem : p₁.2.1 = p₂.2.1 := by nlinarith
        exact Prod.ext hdiv (Fin.ext hrem)
      · intro y hy
        have hy' := Finset.mem_Ioc.mp hy
        set m := (y - (y₀ + 1)) / Q
        set r := (y - (y₀ + 1)) % Q
        have hm : m < M_blk := (Nat.div_lt_iff_lt_mul hQ_pos).mpr (by dsimp only [y_top] at hy'; omega)
        have hdm := Nat.div_add_mod (y - (y₀ + 1)) Q
        have hsub : y₀ + 1 + (y - (y₀ + 1)) = y := Nat.add_sub_of_le (by omega)
        refine ⟨(m, ⟨r, Nat.mod_lt _ hQ_pos⟩), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm, Finset.mem_univ _⟩, ?_⟩
        dsimp only [m, r]; nlinarith
      · intro p _
        have hb : blkBase (y₀ + p.1 * Q + 1 + p.2.1) = y₀ + p.1 * Q := by
          dsimp only [blkBase]
          have hsub : y₀ + p.1 * Q + 1 + p.2.1 - (y₀ + 1) = p.1 * Q + p.2.1 := by omega
          rw [hsub, mul_comm p.1 Q, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt p.2.2, add_zero, mul_comm]
        rw [hb]
    rw [hbij, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext y; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
  -- Step 4: Bound `|S_ideal_wt - S_target| ≤ 8 * x^(-1/250)` via 3 clean sub-bounds:
  -- Intermediate sum `S_mid` on `B ∩ Ioc y₀ y_top` with exact predicate `clExactWord` and weight `1 / blkBase y`:
  set S_trunc_y : ℝ := (1 / Z) *
    ∑ y ∈ B ∩ Finset.Ioc y₀ y_top,
      ∑ k ∈ Finset.Icc 1 K,
        ∑ w : Fin k → Bool,
          if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (y : ℝ)) else 0
  set S_freeze_wt : ℝ := (1 / Z) *
    ∑ y ∈ B ∩ Finset.Ioc y₀ y_top,
      ∑ k ∈ Finset.Icc 1 K,
        ∑ w : Fin k → Bool,
          if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0
  have hsum_2K : ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ K := by
    have h1 : ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k ≤ ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
        (fun _ _ _ => by positivity)
    have hgeom : ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (K + 1) - 1 := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
    rw [hgeom, pow_succ] at h1; linarith
  have hinvZ : 1 / Z ≤ 2 := by rw [div_le_iff₀ hZ_pos]; linarith
  -- (4a) Leftover tail `y ∈ Ioc y_top x_nat` (card `< Q`): `|S_ideal_wt - S_trunc_y| ≤ 20 * Q * 2^K / x`:
  have hstep4a : |S_ideal_wt - S_trunc_y| ≤ 20 * (Q : ℝ) * (2 : ℝ) ^ K / x := by
    have hsub : B ∩ Finset.Ioc y₀ y_top ⊆ B ∩ Finset.Ioc y₀ x_nat :=
      Finset.inter_subset_inter_left (Finset.Ioc_subset_Ioc_right hy_top_le)
    have hsdiff_sub : (B ∩ Finset.Ioc y₀ x_nat) \ (B ∩ Finset.Ioc y₀ y_top) ⊆ Finset.Ioc y_top x_nat := by
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨h1, h2⟩
      have h1' := Finset.mem_Ioc.mp (Finset.mem_inter.mp h1).2
      have h1B := (Finset.mem_inter.mp h1).1
      refine Finset.mem_Ioc.mpr ⟨?_, h1'.2⟩
      by_contra hle; push_neg at hle
      exact h2 (Finset.mem_inter.mpr ⟨h1B, Finset.mem_Ioc.mpr ⟨h1'.1, hle⟩⟩)
    dsimp only [S_ideal_wt, S_trunc_y]
    rw [← mul_sub, ← Finset.sum_sdiff_eq_sub hsub, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))))]
    have hterm_y : ∀ y ∈ (B ∩ Finset.Ioc y₀ x_nat) \ (B ∩ Finset.Ioc y₀ y_top),
        (∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool,
          if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (y : ℝ)) else 0) ≤
        10 * (2 : ℝ) ^ K / x := by
      intro y hy
      have hy_gt : y₀ < y := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hy).1).2).1
      have hy_ge : x / 5 ≤ (y : ℝ) := le_trans hy₀_ge (by exact_mod_cast hy_gt.le)
      have h1 : ∀ k ∈ Finset.Icc 1 K,
          (∑ w : Fin k → Bool,
            if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (y : ℝ)) else 0) ≤
          (5 / x) * (2 : ℝ) ^ k := by
        intro k _
        calc
          _ ≤ ∑ w : Fin k → Bool, ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (y : ℝ)) :=
                Finset.sum_le_sum (fun w _ => by split_ifs <;> first | exact le_rfl | positivity)
          _ = (1 / (y : ℝ)) * ∑ w : Fin k → Bool, ((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ k := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun w _ => by ring)
          _ = (1 / (y : ℝ)) * (2 : ℝ) ^ k := by rw [sum_word_slope_eq_two_pow]
          _ ≤ (5 / x) * (2 : ℝ) ^ k := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                rw [div_le_div_iff₀ (by linarith) hx_pos]; linarith
      calc
        _ ≤ ∑ k ∈ Finset.Icc 1 K, (5 / x) * (2 : ℝ) ^ k := Finset.sum_le_sum h1
        _ = (5 / x) * ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ (5 / x) * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hsum_2K (by positivity)
        _ = 10 * (2 : ℝ) ^ K / x := by ring
    have hcard : (((B ∩ Finset.Ioc y₀ x_nat) \ (B ∩ Finset.Ioc y₀ y_top)).card : ℝ) ≤ (Q : ℝ) := by
      have h1 : ((B ∩ Finset.Ioc y₀ x_nat) \ (B ∩ Finset.Ioc y₀ y_top)).card ≤ (Finset.Ioc y_top x_nat).card :=
        Finset.card_le_card hsdiff_sub
      rw [Nat.card_Ioc] at h1
      exact_mod_cast le_trans h1 hx_sub_top.le
    calc
      (1 / Z) * ∑ y ∈ (B ∩ Finset.Ioc y₀ x_nat) \ (B ∩ Finset.Ioc y₀ y_top), _
          ≤ (1 / Z) * ∑ _y ∈ (B ∩ Finset.Ioc y₀ x_nat) \ (B ∩ Finset.Ioc y₀ y_top), (10 * (2 : ℝ) ^ K / x) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_y) (by positivity)
      _ = (1 / Z) * ((((B ∩ Finset.Ioc y₀ x_nat) \ (B ∩ Finset.Ioc y₀ y_top)).card : ℝ) * (10 * (2 : ℝ) ^ K / x)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((Q : ℝ) * (10 * (2 : ℝ) ^ K / x)) :=
            mul_le_mul hinvZ (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity) (by norm_num)
      _ = 20 * (Q : ℝ) * (2 : ℝ) ^ K / x := by ring
  -- (4b) Freezing `1 / y` to `1 / blkBase y` on `B ∩ Ioc y₀ y_top`: `|S_trunc_y - S_freeze_wt| ≤ 100 * Q * 2^K / x`:
  have hstep4b : |S_trunc_y - S_freeze_wt| ≤ 100 * (Q : ℝ) * (2 : ℝ) ^ K / x := by
    have hblk_bounds : ∀ y ∈ Finset.Ioc y₀ y_top, y₀ ≤ blkBase y ∧ blkBase y < y ∧ y ≤ blkBase y + Q := by
      intro y hy
      have hy' := Finset.mem_Ioc.mp hy
      have hdm := Nat.div_add_mod (y - (y₀ + 1)) Q
      rw [mul_comm Q] at hdm
      have hrem : (y - (y₀ + 1)) % Q < Q := Nat.mod_lt _ hQ_pos
      have hsub : y₀ + 1 + (y - (y₀ + 1)) = y := Nat.add_sub_of_le (by omega)
      dsimp only [blkBase]
      omega
    dsimp only [S_trunc_y, S_freeze_wt]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Z), ← Finset.sum_sub_distrib]
    have hterm_y : ∀ y ∈ B ∩ Finset.Ioc y₀ y_top,
        |(∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool,
            if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (y : ℝ)) else 0) -
         (∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool,
            if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0)| ≤
        50 * (Q : ℝ) * (2 : ℝ) ^ K / x ^ 2 := by
      intro y hy
      obtain ⟨hb_ge, hb_lt, hb_hi⟩ := hblk_bounds y (Finset.mem_inter.mp hy).2
      have hb_ge_x : x / 5 ≤ (blkBase y : ℝ) := le_trans hy₀_ge (by exact_mod_cast hb_ge)
      have hy_ge_x : x / 5 ≤ (y : ℝ) := le_trans hb_ge_x (by exact_mod_cast hb_lt.le)
      have hdiff_inv : |1 / (y : ℝ) - 1 / (blkBase y : ℝ)| ≤ 25 * (Q : ℝ) / x ^ 2 := by
        have hy_ne : (y : ℝ) ≠ 0 := by linarith
        have hb_ne : (blkBase y : ℝ) ≠ 0 := by linarith
        have h1 : 1 / (y : ℝ) - 1 / (blkBase y : ℝ) = -(((y : ℝ) - (blkBase y : ℝ)) / ((y : ℝ) * (blkBase y : ℝ))) := by
          field_simp [hy_ne, hb_ne]; ring
        have hby_le : (blkBase y : ℝ) ≤ (y : ℝ) := by exact_mod_cast hb_lt.le
        rw [h1, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
        have hnum : (y : ℝ) - (blkBase y : ℝ) ≤ (Q : ℝ) := by
          have : (y : ℝ) ≤ (blkBase y : ℝ) + (Q : ℝ) := by exact_mod_cast hb_hi
          linarith
        have hden : x ^ 2 / 25 ≤ (y : ℝ) * (blkBase y : ℝ) := by nlinarith
        calc
          ((y : ℝ) - (blkBase y : ℝ)) / ((y : ℝ) * (blkBase y : ℝ))
              ≤ (Q : ℝ) / (x ^ 2 / 25) := div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 25 * (Q : ℝ) / x ^ 2 := by ring
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hk_bd : ∀ k ∈ Finset.Icc 1 K,
          |(∑ w : Fin k → Bool, if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (y : ℝ)) else 0) -
           (∑ w : Fin k → Bool, if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0)| ≤
          (25 * (Q : ℝ) / x ^ 2) * (2 : ℝ) ^ k := by
        intro k _
        rw [← Finset.sum_sub_distrib]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc
          _ ≤ ∑ w : Fin k → Bool, (25 * (Q : ℝ) / x ^ 2) * (((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ k) := by
                refine Finset.sum_le_sum (fun w _ => ?_)
                by_cases hw : clExactWord x_nat a b y w
                · simp only [hw, ↓reduceIte]
                  have hrew : ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (y : ℝ)) -
                      ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) =
                      (1 / (y : ℝ) - 1 / (blkBase y : ℝ)) * (((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ k) := by ring
                  rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ k)]
                  exact mul_le_mul_of_nonneg_right hdiff_inv (by positivity)
                · simp [hw]; positivity
          _ = (25 * (Q : ℝ) / x ^ 2) * (2 : ℝ) ^ k := by rw [← Finset.mul_sum, sum_word_slope_eq_two_pow]
      calc
        _ ≤ ∑ k ∈ Finset.Icc 1 K, (25 * (Q : ℝ) / x ^ 2) * (2 : ℝ) ^ k := Finset.sum_le_sum hk_bd
        _ = (25 * (Q : ℝ) / x ^ 2) * ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ (25 * (Q : ℝ) / x ^ 2) * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hsum_2K (by positivity)
        _ = 50 * (Q : ℝ) * (2 : ℝ) ^ K / x ^ 2 := by ring
    have hcard : ((B ∩ Finset.Ioc y₀ y_top).card : ℝ) ≤ x := by
      have h1 : (B ∩ Finset.Ioc y₀ y_top).card ≤ (Finset.Ioc y₀ y_top).card :=
        Finset.card_le_card Finset.inter_subset_right
      rw [Nat.card_Ioc] at h1
      have h2 : y_top - y₀ ≤ x_nat := by omega
      exact le_trans (by exact_mod_cast le_trans h1 h2) hx_nat_le
    calc
      (1 / Z) * |∑ y ∈ B ∩ Finset.Ioc y₀ y_top, _|
          ≤ (1 / Z) * ∑ y ∈ B ∩ Finset.Ioc y₀ y_top, (50 * (Q : ℝ) * (2 : ℝ) ^ K / x ^ 2) :=
            mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm_y)) (by positivity)
      _ = (1 / Z) * (((B ∩ Finset.Ioc y₀ y_top).card : ℝ) * (50 * (Q : ℝ) * (2 : ℝ) ^ K / x ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (x * (50 * (Q : ℝ) * (2 : ℝ) ^ K / x ^ 2)) :=
            mul_le_mul hinvZ (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity) (by norm_num)
      _ = 100 * (Q : ℝ) * (2 : ℝ) ^ K / x := by field_simp [hx_pos.ne']; ring
  -- (4c) Disagreement between `clExactWord x_nat a b y w` and `clIdealBarrier (blkBase y / x) ∧ clIdealBand (blkBase y / x)`:
  have hstep4c : |S_freeze_wt - S_target| ≤
      2 * (5 * ((K : ℝ) * ((K : ℝ) + 2) * (4 * (Q : ℝ)) + ((K : ℝ) + 2) * (2 * (2 : ℝ) ^ K)) / x) := by
    rw [htarget_eq]
    dsimp only [S_freeze_wt]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Z)]
    -- Swap sums so `k ∈ Icc 1 K` and `w : Fin k → Bool` are OUTER, and `y ∈ B ∩ Ioc y₀ y_top` is INNER!
    have hswap_sub :
        (∑ y ∈ B ∩ Finset.Ioc y₀ y_top, ∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool,
            if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0) -
        (∑ y ∈ B ∩ Finset.Ioc y₀ y_top, ∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool,
            if clIdealBarrier ((blkBase y : ℝ) / x) k w ∧
               clIdealBand x ((blkBase y : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
               ((2 ^ k : ℤ) * (y : ℤ)) ≡ ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)]
            then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0) =
        ∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool, ∑ y ∈ B ∩ Finset.Ioc y₀ y_top,
          ((if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0) -
           (if clIdealBarrier ((blkBase y : ℝ) / x) k w ∧
               clIdealBand x ((blkBase y : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
               ((2 ^ k : ℤ) * (y : ℤ)) ≡ ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)]
            then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0)) := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ y ∈ B ∩ Finset.Ioc y₀ y_top,
          (∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool,
              if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0) -
          (∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool,
              if clIdealBarrier ((blkBase y : ℝ) / x) k w ∧
                 clIdealBand x ((blkBase y : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
                 ((2 ^ k : ℤ) * (y : ℤ)) ≡ ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)]
              then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0) =
          ∑ k ∈ Finset.Icc 1 K, ∑ w : Fin k → Bool,
            ((if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0) -
             (if clIdealBarrier ((blkBase y : ℝ) / x) k w ∧
                 clIdealBand x ((blkBase y : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
                 ((2 ^ k : ℤ) * (y : ℤ)) ≡ ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)]
              then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0)) := by
        intro y _; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun k _ => (Finset.sum_sub_distrib _ _).symm)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    rw [hswap_sub]
    -- For each `(k, w)`, count the disagreeing `y ∈ Ioc y₀ y_top` with `2^k y ≡ B_k [ZMOD A_k]`:
    -- covered by `k + 2` intervals of length `≤ 4 * Q`!
    have hdis_kw : ∀ k ∈ Finset.Icc 1 K, ∀ w : Fin k → Bool,
        |∑ y ∈ B ∩ Finset.Ioc y₀ y_top,
          ((if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0) -
           (if clIdealBarrier ((blkBase y : ℝ) / x) k w ∧
               clIdealBand x ((blkBase y : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
               ((2 ^ k : ℤ) * (y : ℤ)) ≡ ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)]
            then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0))| ≤
        (5 / x) * (((k : ℝ) + 2) * (4 * (Q : ℝ) / (2 : ℝ) ^ k + ((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ k)) := by
      intro k hk w
      set A_k := (clWordAff (List.ofFn w)).1
      set B_k := (clWordAff (List.ofFn w)).2
      have hA_odd : Odd A_k := clWordAff_A_odd _
      have hA_pos : 0 < A_k := Odd.pos hA_odd
      set S_dis := (Finset.Ioc y₀ y_top).filter (fun y : ℕ =>
        ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)] ∧
        ¬ (clExactWord x_nat a b y w ↔
            (clIdealBarrier ((blkBase y : ℝ) / x) k w ∧
             clIdealBand x ((blkBase y : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
             ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)])))
      -- Cover `S_dis` by `k + 2` intervals of length `4 * Q`:
      let I_bar : ℕ → Finset ℕ := fun i =>
        let c := Nat.floor ((x_nat : ℝ) * (3 : ℝ) ^ listOnes ((List.ofFn w).take i) / (2 : ℝ) ^ i)
        Finset.Ioc (c - 1) (c - 1 + 4 * Q)
      let I_a : Finset ℕ :=
        let c := Nat.floor ((a : ℝ) * (3 : ℝ) ^ listOnes (List.ofFn w) / (2 : ℝ) ^ k)
        Finset.Ioc (c - 1) (c - 1 + 4 * Q)
      let I_b : Finset ℕ :=
        let c := Nat.floor ((b : ℝ) * (3 : ℝ) ^ listOnes (List.ofFn w) / (2 : ℝ) ^ k)
        Finset.Ioc (c - 1) (c - 1 + 4 * Q)
      have hcover : S_dis ⊆
          (((Finset.Icc 1 k).biUnion I_bar) ∪ (I_a ∪ I_b)).filter
            (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)]) := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyI, hcong, hneq⟩
        refine Finset.mem_filter.mpr ⟨?_, hcong⟩
        have hy' := Finset.mem_Ioc.mp hyI
        have hdm := Nat.div_add_mod (y - (y₀ + 1)) Q
        rw [mul_comm Q] at hdm
        have hrem : (y - (y₀ + 1)) % Q < Q := Nat.mod_lt _ hQ_pos
        have hsub : y₀ + 1 + (y - (y₀ + 1)) = y := Nat.add_sub_of_le (by omega)
        have hb_ge : y₀ ≤ blkBase y := by dsimp only [blkBase]; omega
        have hb_lt : blkBase y < y := by dsimp only [blkBase]; omega
        have hb_hi : y ≤ blkBase y + Q := by dsimp only [blkBase]; omega
        have hy_ge : x / 5 ≤ (y : ℝ) := le_trans hy₀_ge (by exact_mod_cast hy'.1.le)
        have hy_le : (y : ℝ) ≤ x := le_trans (by exact_mod_cast le_trans hy'.2 hy_top_le) hx_nat_le
        have hK_small : 40 * (K : ℝ) ≤ (Q : ℝ) := by
          have hK_ge10 : 10 ≤ K := by
            have h1 : Real.log x / 4 - 1 < (K : ℝ) := by
              have h := Nat.lt_floor_add_one (Real.log x / 4)
              change Real.log x / 4 < (K : ℝ) + 1 at h
              linarith
            have h2 : (10 : ℝ) < (K : ℝ) := by linarith
            exact le_of_lt (by exact_mod_cast h2)
          have h3K_ge_all : ∀ n : ℕ, 10 ≤ n → 40 * n ≤ 3 ^ n := by
            intro n hn
            induction n with
            | zero => omega
            | succ m ih =>
              by_cases hm : 10 ≤ m
              · have := ih hm; rw [pow_succ]; omega
              · have hm9 : m = 9 := by omega
                subst hm9; decide
          exact_mod_cast h3K_ge_all K hK_ge10
        -- Helper: exact-vs-ideal discrepancy at step `j ≤ k` when ideal barrier holds up to `j - 1`:
        have hdisc : ∀ j ≤ k,
            (∀ t ∈ Finset.Icc 1 (j - 1), (x_nat : ℝ) < clIdealVal (y : ℝ) ((List.ofFn w).take t).reverse) →
            clIdealVal (y : ℝ) ((List.ofFn w).take j).reverse -
              clInvVal (y : ℝ) ((List.ofFn w).take j).reverse ≤
            (10 * (K : ℝ) / x) * clIdealVal (y : ℝ) ((List.ofFn w).take j).reverse := by
          intro j hj hprev
          cases j with
          | zero => simp [clIdealVal, clInvVal]; positivity
          | succ j' =>
            -- Split `((List.ofFn w).take (j' + 1)).reverse = b :: ((List.ofFn w).take j').reverse`!
            have hj'_lt : j' < k := by omega
            have hrev_cons : ((List.ofFn w).take (j' + 1)).reverse =
                w ⟨j', hj'_lt⟩ :: ((List.ofFn w).take j').reverse := by
              have htake_succ : (List.ofFn w).take (j' + 1) =
                  (List.ofFn w).take j' ++ [w ⟨j', hj'_lt⟩] := by
                apply List.ext_get (by simp [hj, hj'_lt.le])
                intro t h1 h2
                simp only [List.get_eq_getElem, List.getElem_take, List.getElem_ofFn,
                  List.getElem_append, List.length_take, List.length_ofFn, min_eq_left hj'_lt.le]
                split_ifs with ht
                · rfl
                · have hteq : t = j' := by simp [hj] at h1; omega
                  subst hteq; simp
              rw [htake_succ, List.reverse_append]; rfl
            -- All suffixes of `((List.ofFn w).take j').reverse` have `clIdealVal ≥ x / 5`!
            have hsuf : ∀ s : List Bool, s <:+ ((List.ofFn w).take j').reverse → x / 5 ≤ clIdealVal (y : ℝ) s := by
              intro s hs
              rcases hs with ⟨t, ht⟩
              by_cases hs0 : s.length = 0
              · rw [List.eq_nil_of_length_eq_zero hs0, clIdealVal]; exact hy_ge
              · have hslen : s.length ≤ j' := by
                  have := congrArg List.length ht; simp [hj'_lt.le] at this; omega
                have hs_take : s = ((List.ofFn w).take s.length).reverse := by
                  have hrev := congrArg List.reverse ht
                  simp only [List.reverse_append, List.reverse_reverse] at hrev
                  have := congrArg (List.take s.length) hrev
                  rw [List.take_left' (by simp), List.take_take, min_eq_left hslen] at this
                  rw [← this, List.reverse_reverse]
                rw [hs_take]
                have := hprev s.length (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                linarith
            have hsub' := clIdealVal_sub_clInvVal_le (by linarith : (0 : ℝ) < (y : ℝ))
              (by positivity : (0 : ℝ) < x / 5) ((List.ofFn w).take j').reverse
              (fun _ _ => hsuf _ (List.drop_suffix _ _))
            have hlen' : (((List.ofFn w).take j').reverse).length = j' := by simp [hj'_lt.le]
            rw [hlen'] at hsub'
            have hg'_ge : x / 5 ≤ clIdealVal (y : ℝ) ((List.ofFn w).take j').reverse := hsuf _ (List.suffix_refl _)
            have hg'_pos : 0 < clIdealVal (y : ℝ) ((List.ofFn w).take j').reverse := by linarith
            rw [hrev_cons]
            have hstep_ratio :
                clIdealVal (y : ℝ) (w ⟨j', hj'_lt⟩ :: ((List.ofFn w).take j').reverse) -
                  clInvVal (y : ℝ) (w ⟨j', hj'_lt⟩ :: ((List.ofFn w).take j').reverse) ≤
                (((j' + 1 : ℕ) : ℝ) / (2 * (x / 5))) *
                  clIdealVal (y : ℝ) (w ⟨j', hj'_lt⟩ :: ((List.ofFn w).take j').reverse) := by
              cases w ⟨j', hj'_lt⟩
              · simp only [clIdealVal, clInvVal]
                have h1 : (j' : ℝ) / (2 * (x / 5)) ≤ ((j' + 1 : ℕ) : ℝ) / (2 * (x / 5)) := by
                  apply div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
                nlinarith [hsub', h1, hg'_pos]
              · simp only [clIdealVal, clInvVal]
                have hdiff_eq : (2 / 3 : ℝ) * clIdealVal (y : ℝ) ((List.ofFn w).take j').reverse -
                    (2 * clInvVal (y : ℝ) ((List.ofFn w).take j').reverse - 1) / 3 =
                    (2 / 3 : ℝ) * (clIdealVal (y : ℝ) ((List.ofFn w).take j').reverse -
                      clInvVal (y : ℝ) ((List.ofFn w).take j').reverse) + 1 / 3 := by ring
                rw [hdiff_eq]
                have h13 : (1 / 3 : ℝ) ≤ (1 / (2 * (x / 5))) * ((2 / 3 : ℝ) * clIdealVal (y : ℝ) ((List.ofFn w).take j').reverse) := by
                  have hrew : (1 / (2 * (x / 5))) * ((2 / 3 : ℝ) * clIdealVal (y : ℝ) ((List.ofFn w).take j').reverse) =
                      (1 / 3 : ℝ) * (clIdealVal (y : ℝ) ((List.ofFn w).take j').reverse / (x / 5)) := by ring
                  rw [hrew]
                  have hge1 : 1 ≤ clIdealVal (y : ℝ) ((List.ofFn w).take j').reverse / (x / 5) :=
                    (one_le_div (by positivity)).mpr hg'_ge
                  linarith
                have hcast : ((j' + 1 : ℕ) : ℝ) / (2 * (x / 5)) = (j' : ℝ) / (2 * (x / 5)) + 1 / (2 * (x / 5)) := by
                  push_cast; ring
                rw [hcast]
                nlinarith [hsub', h13]
            have hjK : ((j' + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans hj (Finset.mem_Icc.mp hk).2
            have h1 : ((j' + 1 : ℕ) : ℝ) / (2 * (x / 5)) ≤ 10 * (K : ℝ) / x := by
              have hrew : ((j' + 1 : ℕ) : ℝ) / (2 * (x / 5)) = (5 / 2 : ℝ) * (((j' + 1 : ℕ) : ℝ) / x) := by ring
              have h10 : 10 * (K : ℝ) / x = 10 * ((K : ℝ) / x) := by ring
              rw [hrew, h10]
              have := div_le_div_of_nonneg_right hjK hx_pos.le
              have : (0 : ℝ) ≤ (K : ℝ) / x := by positivity
              linarith
            exact le_trans hstep_ratio (mul_le_mul_of_nonneg_right h1 (clIdealVal_pos (by linarith) _).le)
        -- Case split on whether barrier disagrees at some `i ∈ Icc 1 k` or agrees for all `i ∈ Icc 1 k`:
        by_cases hbar_dis : ∃ i ∈ Finset.Icc 1 k,
            ¬ ((x_nat : ℝ) < clInvVal (y : ℝ) ((List.ofFn w).take i).reverse ↔
               (3 : ℝ) ^ listOnes ((List.ofFn w).take i) < ((blkBase y : ℝ) / x) * (2 : ℝ) ^ i)
        · -- Take the FIRST `i` where barrier disagrees!
          set i₀ := Nat.find hbar_dis
          have hi₀_spec := Nat.find_spec hbar_dis
          have hi₀_mem : i₀ ∈ Finset.Icc 1 k := hi₀_spec.1
          have hi₀_dis := hi₀_spec.2
          have hi₀_le : i₀ ≤ k := (Finset.mem_Icc.mp hi₀_mem).2
          have hi₀_ge1 : 1 ≤ i₀ := (Finset.mem_Icc.mp hi₀_mem).1
          -- Show `y ∈ I_bar i₀`!
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i₀, hi₀_mem, ?_⟩)
          -- Helper: `g_i(z) = z * 2^i / 3^{s_i}`:
          have hg_val : ∀ z : ℝ, clIdealVal z ((List.ofFn w).take i₀).reverse =
              z * ((2 : ℝ) ^ i₀ / (3 : ℝ) ^ listOnes ((List.ofFn w).take i₀)) := by
            intro z
            rw [clIdealVal_eq_mul_pow, List.length_reverse, List.length_take, List.length_ofFn, min_eq_left hi₀_le]
            have hrev : listOnes ((List.ofFn w).take i₀).reverse = listOnes ((List.ofFn w).take i₀) := by
              unfold listOnes; exact List.count_reverse
            rw [hrev]
          have hbar_ideal_iff :
              ((3 : ℝ) ^ listOnes ((List.ofFn w).take i₀) < ((blkBase y : ℝ) / x) * (2 : ℝ) ^ i₀) ↔
              x < clIdealVal (blkBase y : ℝ) ((List.ofFn w).take i₀).reverse := by
            rw [hg_val, div_mul_eq_mul_div, lt_div_iff₀ hx_pos, mul_div_assoc', lt_div_iff₀ (by positivity)]
            constructor <;> intro h <;> linarith
          rw [hbar_ideal_iff] at hi₀_dis
          set r_i : ℝ := (3 : ℝ) ^ listOnes ((List.ofFn w).take i₀) / (2 : ℝ) ^ i₀
          have hr_pos : 0 < r_i := by positivity
          have hg_y_eq : clIdealVal (y : ℝ) ((List.ofFn w).take i₀).reverse = (y : ℝ) / r_i := by
            rw [hg_val]; dsimp only [r_i]; field_simp
          have hg_b_eq : clIdealVal (blkBase y : ℝ) ((List.ofFn w).take i₀).reverse = (blkBase y : ℝ) / r_i := by
            rw [hg_val]; dsimp only [r_i]; field_simp
          -- In BOTH disagreement directions, `x_nat * r_i < y` and `y ≤ x_nat * r_i + 4 * Q`!
          have hy_lo_bd : (x_nat : ℝ) * r_i < (y : ℝ) := by
            by_cases h1 : (x_nat : ℝ) < clInvVal (y : ℝ) ((List.ofFn w).take i₀).reverse
            · have h2 := lt_of_lt_of_le h1 (clInvVal_le_clIdealVal _ _)
              rw [hg_y_eq, lt_div_iff₀ hr_pos] at h2; exact h2
            · have h2 : x < clIdealVal (blkBase y : ℝ) ((List.ofFn w).take i₀).reverse := by tauto
              have h3 : (x_nat : ℝ) < clIdealVal (y : ℝ) ((List.ofFn w).take i₀).reverse := by
                have hmono : clIdealVal (blkBase y : ℝ) ((List.ofFn w).take i₀).reverse ≤
                    clIdealVal (y : ℝ) ((List.ofFn w).take i₀).reverse := by
                  rw [hg_b_eq, hg_y_eq]
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hb_lt.le) hr_pos.le
                linarith
              rw [hg_y_eq, lt_div_iff₀ hr_pos] at h3; exact h3
          have hy_hi_bd : (y : ℝ) ≤ (x_nat : ℝ) * r_i + 3 * (Q : ℝ) := by
            by_cases h1 : (x_nat : ℝ) < clInvVal (y : ℝ) ((List.ofFn w).take i₀).reverse
            · -- Case 2: `g(blkBase y) ≤ x`, so `blkBase y ≤ x * r_i`, `y ≤ x * r_i + Q`!
              have h2 : clIdealVal (blkBase y : ℝ) ((List.ofFn w).take i₀).reverse ≤ x := by
                by_contra hgt; push_neg at hgt; exact hi₀_dis ⟨fun _ => hgt, fun _ => h1⟩
              rw [hg_b_eq, div_le_iff₀ hr_pos] at h2
              have hxnat_pos : (0 : ℝ) < (x_nat : ℝ) := by linarith only [hx_nat_ge, hx_pos]
              have hr_le2 : r_i ≤ 2 := by
                have := (lt_div_iff₀ hxnat_pos).mpr (by linarith only [hy_lo_bd] : r_i * (x_nat : ℝ) < (y : ℝ))
                have hdiv2 : (y : ℝ) / (x_nat : ℝ) ≤ 2 := by
                  rw [div_le_iff₀ hxnat_pos]; linarith only [hy_le, hx_nat_ge]
                linarith only [this, hdiv2]
              have hx_diff : x - (x_nat : ℝ) ≤ 1 := by have := Nat.lt_floor_add_one x; linarith
              have hy_b : (y : ℝ) ≤ (blkBase y : ℝ) + (Q : ℝ) := by exact_mod_cast hb_hi
              have hQ1 : (2 : ℝ) ≤ (Q : ℝ) := by
                have : 3 ≤ Q := le_trans (by norm_num : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) hK_ge1)
                exact_mod_cast (by omega : 2 ≤ Q)
              nlinarith
            · -- Case 1: `v(y) ≤ x_nat` and `x < g(blkBase y)`!
              have h2 : x < clIdealVal (blkBase y : ℝ) ((List.ofFn w).take i₀).reverse := by tauto
              have hprev : ∀ t ∈ Finset.Icc 1 (i₀ - 1),
                  (x_nat : ℝ) < clIdealVal (y : ℝ) ((List.ofFn w).take t).reverse := by
                intro t ht
                have ht_lt : t < i₀ := by have := (Finset.mem_Icc.mp ht).2; omega
                have hmin := Nat.find_min hbar_dis ht_lt
                -- Since `v_t(y)` and `g_t(blkBase y)` AGREE at `t < i₀`, if BOTH were false, then Wait:
                -- If both were false, then `clExactWord` and `clIdealBarrier` would BOTH be false!
                -- Wait: we only know `hneq : ¬(exact ↔ ideal)`! So AT LEAST ONE of `exact` or `ideal` is TRUE!
                -- And since `i₀` is the FIRST barrier disagreement, at every `t < i₀` BOTH `exact` and `ideal`
                -- MUST be TRUE (otherwise BOTH `exact` and `ideal` would be FALSE, contradicting `hneq`!)!
                have hagree : (x_nat : ℝ) < clInvVal (y : ℝ) ((List.ofFn w).take t).reverse ↔
                    (3 : ℝ) ^ listOnes ((List.ofFn w).take t) < ((blkBase y : ℝ) / x) * (2 : ℝ) ^ t := by
                  by_contra hbad
                  exact hmin ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by omega⟩, hbad⟩
                by_cases ht_ok : (x_nat : ℝ) < clInvVal (y : ℝ) ((List.ofFn w).take t).reverse
                · exact lt_of_lt_of_le ht_ok (clInvVal_le_clIdealVal _ _)
                · exfalso
                  have ht_bad_id : ¬ ((3 : ℝ) ^ listOnes ((List.ofFn w).take t) < ((blkBase y : ℝ) / x) * (2 : ℝ) ^ t) :=
                    mt hagree.mpr ht_ok
                  have hnot_ex : ¬ clExactWord x_nat a b y w := fun h =>
                    ht_ok (h.2.1 t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by omega⟩))
                  have hnot_id : ¬ (clIdealBarrier ((blkBase y : ℝ) / x) k w ∧
                      clIdealBand x ((blkBase y : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
                      ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)]) := fun h =>
                    ht_bad_id (h.1 t (Finset.mem_Icc.mp ht).1 (by rw [min_self]; omega))
                  exact hneq ⟨fun h => absurd h hnot_ex, fun h => absurd h hnot_id⟩
              have hd := hdisc i₀ hi₀_le hprev
              have h10K : 10 * (K : ℝ) / x ≤ 1 / 2 := by
                rw [div_le_iff₀ hx_pos]
                have hexp2 := Real.sum_le_exp_of_nonneg (by linarith only [hlogx] : (0 : ℝ) ≤ Real.log x) 3
                simp [Finset.sum_range_succ, Nat.factorial] at hexp2
                rw [Real.exp_log hx_pos] at hexp2
                have hsq : 10 * Real.log x ≤ (Real.log x) ^ 2 / 2 := by
                  have h1 : (20 : ℝ) * Real.log x ≤ Real.log x * Real.log x :=
                    mul_le_mul_of_nonneg_right (by linarith only [hlogx]) (by linarith only [hlogx])
                  linarith only [h1]
                linarith only [hexp2, hsq, hK_le, hlogx]
              have hv_le : clInvVal (y : ℝ) ((List.ofFn w).take i₀).reverse ≤ (x_nat : ℝ) := by
                push Not at h1; exact h1
              have hg_le_2x : clIdealVal (y : ℝ) ((List.ofFn w).take i₀).reverse ≤ 2 * x := by
                have hg_nn := (clIdealVal_pos (by linarith only [hy_ge, hx_pos] : (0 : ℝ) < (y : ℝ)) ((List.ofFn w).take i₀).reverse).le
                have hmul : (10 * (K : ℝ) / x) * clIdealVal (y : ℝ) ((List.ofFn w).take i₀).reverse ≤
                    (1 / 2 : ℝ) * clIdealVal (y : ℝ) ((List.ofFn w).take i₀).reverse :=
                  mul_le_mul_of_nonneg_right h10K hg_nn
                linarith only [hd, hv_le, hx_nat_le, hmul]
              have hg_le : clIdealVal (y : ℝ) ((List.ofFn w).take i₀).reverse ≤ (x_nat : ℝ) + 20 * (K : ℝ) := by
                have h1' : (10 * (K : ℝ) / x) * clIdealVal (y : ℝ) ((List.ofFn w).take i₀).reverse ≤ 20 * (K : ℝ) := by
                  have := mul_le_mul_of_nonneg_left hg_le_2x (by positivity : (0 : ℝ) ≤ 10 * (K : ℝ) / x)
                  have hcancel : (10 * (K : ℝ) / x) * (2 * x) = 20 * (K : ℝ) := by field_simp [hx_pos.ne']; ring
                  linarith only [this, hcancel]
                linarith only [hd, hv_le, h1']
              have hr_le1 : r_i ≤ 1 := by
                rw [hg_b_eq, lt_div_iff₀ hr_pos] at h2
                have hb_le_x : (blkBase y : ℝ) ≤ x := le_trans (by exact_mod_cast hb_lt.le) hy_le
                have hxr : x * r_i < x := lt_of_lt_of_le h2 hb_le_x
                nlinarith only [hxr, hx_pos]
              rw [hg_y_eq, div_le_iff₀ hr_pos] at hg_le
              have h20r : 20 * (K : ℝ) * r_i ≤ 20 * (K : ℝ) := by
                have := mul_le_mul_of_nonneg_left hr_le1 (by positivity : (0 : ℝ) ≤ 20 * (K : ℝ))
                linarith
              have h3Q : 20 * (K : ℝ) ≤ 3 * (Q : ℝ) := by linarith only [hK_small]
              linarith only [hg_le, h20r, h3Q]
          -- Conclude `y ∈ I_bar i₀`:
          dsimp only [I_bar]
          set c := Nat.floor ((x_nat : ℝ) * r_i)
          have hc_eq : Nat.floor ((x_nat : ℝ) * (3 : ℝ) ^ listOnes (List.take i₀ (List.ofFn w)) / (2 : ℝ) ^ i₀) = c := by
            dsimp only [c, r_i]; rw [mul_div_assoc]
          rw [hc_eq]
          have hc_le : (c : ℝ) ≤ (x_nat : ℝ) * r_i := Nat.floor_le (by positivity)
          have hc_gt : (x_nat : ℝ) * r_i - 1 < (c : ℝ) := by have := Nat.lt_floor_add_one ((x_nat : ℝ) * r_i); linarith
          refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
          · have hR : ((c - 1 : ℕ) : ℝ) < (y : ℝ) := by
              have : ((c - 1 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.sub_le c 1
              linarith
            exact_mod_cast hR
          · have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
            have hR : (y : ℝ) < ((c - 1 + 4 * Q + 1 : ℕ) : ℝ) := by
              have hsub : (c : ℝ) - 1 ≤ ((c - 1 : ℕ) : ℝ) := by
                by_cases hc1 : 1 ≤ c
                · rw [Nat.cast_sub hc1]; simp
                · have hc0 : c = 0 := by omega
                  rw [hc0]; simp
              push_cast; linarith
            have hlt : y < c - 1 + 4 * Q + 1 := by exact_mod_cast hR
            omega
        · -- Barrier agrees for ALL `i ∈ Icc 1 k`! So band MUST disagree at `a` or `b`!
          push_neg at hbar_dis
          -- Since `hneq` holds and `hcong` holds, barrier MUST be TRUE for all `i ∈ Icc 1 k`!
          have hbar_true : ∀ i ∈ Finset.Icc 1 k, (x_nat : ℝ) < clInvVal (y : ℝ) ((List.ofFn w).take i).reverse := by
            intro i hi
            by_contra hbad
            have hnot_ex : ¬ clExactWord x_nat a b y w := fun h => hbad (h.2.1 i hi)
            have hnot_id : ¬ (clIdealBarrier ((blkBase y : ℝ) / x) k w ∧
                clIdealBand x ((blkBase y : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
                ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)]) := fun h =>
              hbad ((hbar_dis i hi).mpr (h.1 i (Finset.mem_Icc.mp hi).1 (by rw [min_self]; exact (Finset.mem_Icc.mp hi).2)))
            exact hneq ⟨fun h => absurd h hnot_ex, fun h => absurd h hnot_id⟩
          have hprev_k : ∀ t ∈ Finset.Icc 1 (k - 1),
              (x_nat : ℝ) < clIdealVal (y : ℝ) ((List.ofFn w).take t).reverse := fun t ht =>
            lt_of_lt_of_le (hbar_true t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, le_trans (Finset.mem_Icc.mp ht).2 (Nat.sub_le k 1)⟩))
              (clInvVal_le_clIdealVal _ _)
          have hdk := hdisc k le_rfl hprev_k
          rw [show (List.ofFn w).take k = List.ofFn w by rw [List.take_of_length_le (by simp)]] at hdk
          set r_k : ℝ := (3 : ℝ) ^ listOnes (List.ofFn w) / (2 : ℝ) ^ k
          have hrk_pos : 0 < r_k := by positivity
          have hg_k_eq : ∀ z : ℝ, clIdealVal z (List.ofFn w).reverse = z / r_k := by
            intro z
            rw [clIdealVal_eq_mul_pow, List.length_reverse, List.length_ofFn]
            have hrev : listOnes (List.ofFn w).reverse = listOnes (List.ofFn w) := by
              unfold listOnes; exact List.count_reverse
            rw [hrev]; dsimp only [r_k]; field_simp
          have hband_ideal_iff :
              clIdealBand x ((blkBase y : ℝ) / x) (a : ℝ) (b : ℝ) w ↔
              ((a : ℝ) ≤ (blkBase y : ℝ) / r_k ∧ (blkBase y : ℝ) / r_k ≤ (b : ℝ)) := by
            unfold clIdealBand
            have hxu : x * ((blkBase y : ℝ) / x) = (blkBase y : ℝ) := mul_div_cancel₀ _ hx_pos.ne'
            rw [hxu]
            dsimp only [r_k]
            rw [div_div_eq_mul_div, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
          -- Therefore `((a : ℝ) < v_k(y) ∧ v_k(y) ≤ (b : ℝ))` and `((a : ℝ) ≤ blkBase y / r_k ∧ blkBase y / r_k ≤ (b : ℝ))` disagree!
          have hband_dis : ¬ (((a : ℝ) < clInvVal (y : ℝ) (List.ofFn w).reverse ∧
              clInvVal (y : ℝ) (List.ofFn w).reverse ≤ (b : ℝ)) ↔
              ((a : ℝ) ≤ (blkBase y : ℝ) / r_k ∧ (blkBase y : ℝ) / r_k ≤ (b : ℝ))) := by
            intro heqv
            apply hneq
            unfold clExactWord
            rw [hband_ideal_iff]
            have hbar_all : (∀ i ∈ Finset.Icc 1 k, (x_nat : ℝ) < clInvVal (y : ℝ) ((List.ofFn w).take i).reverse) ↔
                clIdealBarrier ((blkBase y : ℝ) / x) k w := by
              unfold clIdealBarrier; rw [min_self]
              constructor
              · intro h i hi1 hi2; exact (hbar_dis i (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)).mp (h i (Finset.mem_Icc.mpr ⟨hi1, hi2⟩))
              · intro h i hi; exact (hbar_dis i hi).mpr (h i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
            tauto
          -- Helper: if `v_k(y)` and `blkBase y / r_k` lie on opposite sides of `w₀ ∈ {a, b}`, then `y` is in `[⌊w₀ r_k⌋, ⌊w₀ r_k⌋ + 3 Q]`!
          have hside : ∀ w₀ : ℕ, (x_nat : ℝ) < (w₀ : ℝ) →
              (clInvVal (y : ℝ) (List.ofFn w).reverse ≤ (w₀ : ℝ) ∧ (w₀ : ℝ) ≤ (blkBase y : ℝ) / r_k) ∨
              ((w₀ : ℝ) ≤ clInvVal (y : ℝ) (List.ofFn w).reverse ∧ (blkBase y : ℝ) / r_k ≤ (w₀ : ℝ)) →
              y ∈ Finset.Ioc (Nat.floor ((w₀ : ℝ) * r_k) - 1) (Nat.floor ((w₀ : ℝ) * r_k) - 1 + 4 * Q) := by
            intro w₀ hw₀ hcases
            have hy_lo_w : (w₀ : ℝ) * r_k ≤ (y : ℝ) := by
              rcases hcases with ⟨_, h2⟩ | ⟨h1, _⟩
              · rw [le_div_iff₀ hrk_pos] at h2
                have : (blkBase y : ℝ) ≤ (y : ℝ) := by exact_mod_cast hb_lt.le
                linarith
              · have h2 := le_trans h1 (clInvVal_le_clIdealVal _ _)
                rw [hg_k_eq, le_div_iff₀ hrk_pos] at h2; exact h2
            have hy_hi_w : (y : ℝ) ≤ (w₀ : ℝ) * r_k + 3 * (Q : ℝ) := by
              rcases hcases with ⟨h1, h2⟩ | ⟨_, h2⟩
              · have h10K : 10 * (K : ℝ) / x ≤ 1 / 2 := by
                  rw [div_le_iff₀ hx_pos]
                  have hexp := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log x) 3
                  rw [Real.exp_log hx_pos] at hexp
                  simp [Finset.sum_range_succ, Nat.factorial] at hexp
                  nlinarith [hK_le, hlogx]
                have hg_nn := (clIdealVal_pos (by linarith : (0 : ℝ) < (y : ℝ)) (List.ofFn w).reverse).le
                have hg_le_2w : clIdealVal (y : ℝ) (List.ofFn w).reverse ≤ 2 * (w₀ : ℝ) := by nlinarith
                have hg_le : clIdealVal (y : ℝ) (List.ofFn w).reverse ≤ (w₀ : ℝ) + (20 * (K : ℝ) / x) * (w₀ : ℝ) := by
                  have hmul := mul_le_mul_of_nonneg_left hg_le_2w (by positivity : (0 : ℝ) ≤ 10 * (K : ℝ) / x)
                  have hrew : (10 * (K : ℝ) / x) * (2 * (w₀ : ℝ)) = (20 * (K : ℝ) / x) * (w₀ : ℝ) := by ring
                  linarith
                rw [hg_k_eq, div_le_iff₀ hrk_pos] at hg_le
                have hwr_le_x : (w₀ : ℝ) * r_k ≤ x := by
                  rw [le_div_iff₀ hrk_pos] at h2
                  have : (blkBase y : ℝ) ≤ x := le_trans (by exact_mod_cast hb_lt.le) hy_le
                  linarith
                have hterm : (20 * (K : ℝ) / x) * ((w₀ : ℝ) * r_k) ≤ 20 * (K : ℝ) := by
                  have := mul_le_mul_of_nonneg_left hwr_le_x (by positivity : (0 : ℝ) ≤ 20 * (K : ℝ) / x)
                  have hcancel : (20 * (K : ℝ) / x) * x = 20 * (K : ℝ) := by field_simp [hx_pos.ne']
                  linarith
                nlinarith [hK_small]
              · rw [div_le_iff₀ hrk_pos] at h2
                have hy_b : (y : ℝ) ≤ (blkBase y : ℝ) + (Q : ℝ) := by exact_mod_cast hb_hi
                linarith
            set c := Nat.floor ((w₀ : ℝ) * r_k)
            have hc_le : (c : ℝ) ≤ (w₀ : ℝ) * r_k := Nat.floor_le (by positivity)
            have hc_gt : (w₀ : ℝ) * r_k - 1 < (c : ℝ) := by have := Nat.lt_floor_add_one ((w₀ : ℝ) * r_k); linarith
            refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
            · have hR : ((c - 1 : ℕ) : ℝ) < (y : ℝ) := by
                by_cases hc1 : 1 ≤ c
                · rw [Nat.cast_sub hc1]; simp; linarith
                · have hc0 : c = 0 := by omega
                  rw [hc0]; simp; exact_mod_cast (by omega : 0 < y)
              exact_mod_cast hR
            · have hR : (y : ℝ) < ((c - 1 + 4 * Q + 1 : ℕ) : ℝ) := by
                have hsub : (c : ℝ) - 1 ≤ ((c - 1 : ℕ) : ℝ) := by
                  by_cases hc1 : 1 ≤ c
                  · rw [Nat.cast_sub hc1]; simp
                  · have hc0 : c = 0 := by omega
                    rw [hc0]; simp
                have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
                push_cast; linarith
              have hlt : y < c - 1 + 4 * Q + 1 := by exact_mod_cast hR
              omega
          refine Finset.mem_union_right _ ?_
          by_cases ha_dis : ¬ ((a : ℝ) < clInvVal (y : ℝ) (List.ofFn w).reverse ↔ (a : ℝ) ≤ (blkBase y : ℝ) / r_k)
          · refine Finset.mem_union_left _ ?_
            have hmem_a := hside a (by exact_mod_cast hxa) (by
              by_cases h1 : (a : ℝ) < clInvVal (y : ℝ) (List.ofFn w).reverse
              · right; exact ⟨h1.le, by by_contra hgt; push_neg at hgt; exact ha_dis ⟨fun _ => hgt.le, fun _ => h1⟩⟩
              · left; push_neg at h1; exact ⟨h1, by by_contra hlt; exact ha_dis ⟨fun h => absurd h (not_lt.mpr h1), fun h => absurd h hlt⟩⟩)
            dsimp only [I_a]; rwa [mul_div_assoc]
          · refine Finset.mem_union_right _ ?_
            push_neg at ha_dis
            have hb_dis : ¬ (clInvVal (y : ℝ) (List.ofFn w).reverse ≤ (b : ℝ) ↔ (blkBase y : ℝ) / r_k ≤ (b : ℝ)) := by
              intro hb_eq; exact hband_dis (and_congr ha_dis hb_eq)
            have hmem_b := hside b (by exact_mod_cast (by omega : x_nat < b)) (by
              by_cases h1 : clInvVal (y : ℝ) (List.ofFn w).reverse ≤ (b : ℝ)
              · left; exact ⟨h1, by by_contra hlt; push_neg at hlt; exact hb_dis ⟨fun _ => hlt.le, fun _ => h1⟩⟩
              · right; push_neg at h1; exact ⟨h1.le, by by_contra hgt; exact hb_dis ⟨fun h => absurd h (not_le.mpr h1), fun h => absurd h hgt⟩⟩)
            dsimp only [I_b]; rwa [mul_div_assoc]
      -- Bound `S_dis.card ≤ (k + 2) * (4 * Q / A_k + 1)` via `card_filter_twoPow_mul_modEq_le`!
      have hcard_dis : S_dis.card ≤ (k + 2) * (4 * Q / A_k + 1) := by
        have h1 := Finset.card_le_card hcover
        have hfilt_union :
            ((((Finset.Icc 1 k).biUnion I_bar) ∪ (I_a ∪ I_b)).filter
              (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)])).card ≤
            (((Finset.Icc 1 k).biUnion I_bar).filter
              (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)])).card +
            (I_a.filter (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)])).card +
            (I_b.filter (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)])).card := by
          rw [Finset.filter_union, Finset.filter_union]
          have := Finset.card_union_le
            (((Finset.Icc 1 k).biUnion I_bar).filter (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)]))
            ((I_a.filter (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)])) ∪
             (I_b.filter (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)])))
          have := Finset.card_union_le
            (I_a.filter (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)]))
            (I_b.filter (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)]))
          omega
        have hbi : (((Finset.Icc 1 k).biUnion I_bar).filter
              (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)])).card ≤
            k * (4 * Q / A_k + 1) := by
          rw [Finset.filter_biUnion]
          calc
            _ ≤ ∑ i ∈ Finset.Icc 1 k, ((I_bar i).filter
                  (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)])).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ Finset.Icc 1 k, (4 * Q / A_k + 1) :=
                Finset.sum_le_sum (fun i _ => card_filter_twoPow_mul_modEq_le _ (4 * Q) k A_k B_k hA_odd)
            _ = k * (4 * Q / A_k + 1) := by rw [Finset.sum_const, Nat.card_Icc]; simp
        have hIa : (I_a.filter (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)])).card ≤ 4 * Q / A_k + 1 :=
          card_filter_twoPow_mul_modEq_le _ (4 * Q) k A_k B_k hA_odd
        have hIb : (I_b.filter (fun y : ℕ => ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)])).card ≤ 4 * Q / A_k + 1 :=
          card_filter_twoPow_mul_modEq_le _ (4 * Q) k A_k B_k hA_odd
        nlinarith [h1, hfilt_union, hbi, hIa, hIb]
      -- Now bound the `y`-sum by `S_dis.card * ((5 / x) * (A_k / 2^k))`!
      have hterm_y : ∀ y ∈ B ∩ Finset.Ioc y₀ y_top,
          |(if clExactWord x_nat a b y w then (A_k : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0) -
           (if clIdealBarrier ((blkBase y : ℝ) / x) k w ∧
               clIdealBand x ((blkBase y : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
               ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)]
            then (A_k : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0)| ≤
          if y ∈ S_dis then (5 / x) * ((A_k : ℝ) / (2 : ℝ) ^ k) else 0 := by
        intro y hy
        have hyI := (Finset.mem_inter.mp hy).2
        have hb_ge : x / 5 ≤ (blkBase y : ℝ) := le_trans hy₀_ge (by exact_mod_cast (by dsimp only [blkBase]; omega : y₀ ≤ blkBase y))
        have hwt_le : (A_k : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) ≤ (5 / x) * ((A_k : ℝ) / (2 : ℝ) ^ k) := by
          have h1 : (A_k : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) = (1 / (blkBase y : ℝ)) * ((A_k : ℝ) / (2 : ℝ) ^ k) := by ring
          rw [h1]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_div_iff₀ (by linarith) hx_pos]; linarith
        by_cases hmem : y ∈ S_dis
        · simp only [hmem, ↓reduceIte]
          split_ifs
          · simp only [sub_self, abs_zero]; positivity
          · rw [sub_zero, abs_of_nonneg (by positivity)]; exact hwt_le
          · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]; exact hwt_le
          · simp only [sub_self, abs_zero]; positivity
        · simp only [hmem, ↓reduceIte]
          have hsame : clExactWord x_nat a b y w ↔
              (clIdealBarrier ((blkBase y : ℝ) / x) k w ∧
               clIdealBand x ((blkBase y : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
               ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)]) := by
            by_cases hc : ((2 ^ k : ℤ) * (y : ℤ)) ≡ (B_k : ℤ) [ZMOD (A_k : ℤ)]
            · by_contra hbad
              exact hmem (Finset.mem_filter.mpr ⟨hyI, hc, hbad⟩)
            · exact ⟨fun h => absurd h.1 hc, fun h => absurd h.2.2 hc⟩
          by_cases h1 : clExactWord x_nat a b y w
          · simp [h1, hsame.mp h1]
          · simp [h1, mt hsame.mpr h1]
      have hcard_mul : (S_dis.card : ℝ) * ((A_k : ℝ) / (2 : ℝ) ^ k) ≤
          ((k : ℝ) + 2) * (4 * (Q : ℝ) / (2 : ℝ) ^ k + (A_k : ℝ) / (2 : ℝ) ^ k) := by
        have hdiv_le : ((4 * Q / A_k : ℕ) : ℝ) * (A_k : ℝ) ≤ 4 * (Q : ℝ) := by
          have hN : (4 * Q / A_k) * A_k ≤ 4 * Q := Nat.div_mul_le_self (4 * Q) A_k
          exact_mod_cast hN
        have hcR : (S_dis.card : ℝ) ≤ ((k : ℝ) + 2) * (((4 * Q / A_k : ℕ) : ℝ) + 1) := by
          exact_mod_cast hcard_dis
        have h1 := mul_le_mul_of_nonneg_right hcR (by positivity : (0 : ℝ) ≤ (A_k : ℝ) / (2 : ℝ) ^ k)
        have h2 : ((k : ℝ) + 2) * (((4 * Q / A_k : ℕ) : ℝ) + 1) * ((A_k : ℝ) / (2 : ℝ) ^ k) =
            ((k : ℝ) + 2) * ((((4 * Q / A_k : ℕ) : ℝ) * (A_k : ℝ)) / (2 : ℝ) ^ k + (A_k : ℝ) / (2 : ℝ) ^ k) := by ring
        rw [h2] at h1
        refine le_trans h1 (mul_le_mul_of_nonneg_left (add_le_add
          (div_le_div_of_nonneg_right hdiv_le (by positivity)) le_rfl) (by positivity))
      calc
        |∑ y ∈ B ∩ Finset.Ioc y₀ y_top, _|
            ≤ ∑ y ∈ B ∩ Finset.Ioc y₀ y_top, (if y ∈ S_dis then (5 / x) * ((A_k : ℝ) / (2 : ℝ) ^ k) else 0) :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm_y)
        _ ≤ ∑ y ∈ Finset.Ioc y₀ y_top, (if y ∈ S_dis then (5 / x) * ((A_k : ℝ) / (2 : ℝ) ^ k) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => by split_ifs <;> positivity)
        _ = (S_dis.card : ℝ) * ((5 / x) * ((A_k : ℝ) / (2 : ℝ) ^ k)) := by
              rw [← Finset.sum_filter, show (Finset.Ioc y₀ y_top).filter (· ∈ S_dis) = S_dis by
                ext y; simp only [Finset.mem_filter, and_iff_right_iff_imp]; intro h; exact (Finset.mem_filter.mp h).1,
                Finset.sum_const, nsmul_eq_mul]
        _ = (5 / x) * ((S_dis.card : ℝ) * ((A_k : ℝ) / (2 : ℝ) ^ k)) := by ring
        _ ≤ (5 / x) * (((k : ℝ) + 2) * (4 * (Q : ℝ) / (2 : ℝ) ^ k + (A_k : ℝ) / (2 : ℝ) ^ k)) :=
              mul_le_mul_of_nonneg_left hcard_mul (by positivity)
    -- Sum `hdis_kw` over `w : Fin k → Bool` and `k ∈ Icc 1 K`:
    refine mul_le_mul hinvZ ?_ (abs_nonneg _) (by norm_num)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hk_sum : ∀ k ∈ Finset.Icc 1 K,
        |∑ w : Fin k → Bool, ∑ y ∈ B ∩ Finset.Ioc y₀ y_top,
          ((if clExactWord x_nat a b y w then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0) -
           (if clIdealBarrier ((blkBase y : ℝ) / x) k w ∧
               clIdealBand x ((blkBase y : ℝ) / x) (a : ℝ) (b : ℝ) w ∧
               ((2 ^ k : ℤ) * (y : ℤ)) ≡ ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)]
            then ((clWordAff (List.ofFn w)).1 : ℝ) / ((2 : ℝ) ^ k * (blkBase y : ℝ)) else 0))| ≤
        (5 / x) * (((K : ℝ) + 2) * (4 * (Q : ℝ) + (2 : ℝ) ^ k)) := by
      intro k hk
      have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc
        _ ≤ ∑ w : Fin k → Bool,
              (5 / x) * (((k : ℝ) + 2) * (4 * (Q : ℝ) / (2 : ℝ) ^ k + ((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ k)) :=
            Finset.sum_le_sum (fun w _ => hdis_kw k hk w)
        _ = (5 / x) * (((k : ℝ) + 2) *
              ((∑ _w : Fin k → Bool, 4 * (Q : ℝ) / (2 : ℝ) ^ k) +
               (∑ w : Fin k → Bool, ((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ k))) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
        _ = (5 / x) * (((k : ℝ) + 2) * (4 * (Q : ℝ) + (2 : ℝ) ^ k)) := by
            rw [sum_word_slope_eq_two_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h2k]
        _ ≤ (5 / x) * (((K : ℝ) + 2) * (4 * (Q : ℝ) + (2 : ℝ) ^ k)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (5 / x) * (((K : ℝ) + 2) * (4 * (Q : ℝ) + (2 : ℝ) ^ k)) :=
            Finset.sum_le_sum hk_sum
      _ = (5 / x) * (((K : ℝ) + 2) * ((K : ℝ) * (4 * (Q : ℝ)) + ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
              Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]
      _ ≤ (5 / x) * (((K : ℝ) + 2) * ((K : ℝ) * (4 * (Q : ℝ)) + 2 * (2 : ℝ) ^ K)) := by
            apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_2K) (by positivity)) (by positivity)
      _ = 5 * ((K : ℝ) * ((K : ℝ) + 2) * (4 * (Q : ℝ)) + ((K : ℝ) + 2) * (2 * (2 : ℝ) ^ K)) / x := by ring
  -- Step 5: Combine Steps 1, 2, 4a, 4b, 4c and dominate all `O(K^2 * 6^K / x)` terms by `10 * x^(-1/250)`!
  have hK_pow : (K : ℝ) ≤ x ^ (1 / 20 : ℝ) := by
    have h1 : Real.log x / 20 ≤ x ^ (1 / 20 : ℝ) := by
      rw [Real.rpow_def_of_pos hx_pos]
      linarith [Real.add_one_le_exp (Real.log x * (1 / 20 : ℝ))]
    -- Actually `(K : ℝ) ≤ Real.log x / 4 = 5 * (Real.log x / 20) ≤ 5 * x^(1/20)`!
    -- Even better: `(K : ℝ) ≤ Real.log x / 4 ≤ x^(1/10)` since `exp(L/10) ≥ 1 + L/10 + (L/10)^2/2 ≥ L`!
    rw [Real.rpow_def_of_pos hx_pos]
    have h2 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ Real.log x * (1 / 20 : ℝ)) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h2
    have hsq : Real.log x / 4 ≤ (Real.log x * (1 / 20 : ℝ)) ^ 2 / 2 := by nlinarith
    linarith
  have hK2_le : ((K : ℝ) + 2) ≤ 2 * x ^ (1 / 20 : ℝ) := by
    have h2 : (2 : ℝ) ≤ x ^ (1 / 20 : ℝ) := by
      rw [Real.rpow_def_of_pos hx_pos]
      linarith [Real.add_one_le_exp (Real.log x * (1 / 20 : ℝ))]
    linarith
  have h6K : (Q : ℝ) * (2 : ℝ) ^ K ≤ x ^ (11 / 20 : ℝ) := by
    have hmul := mul_le_mul hQ_R h2K_le (by positivity) (by positivity)
    rw [← Real.rpow_add hx_pos] at hmul
    norm_num at hmul
    exact hmul
  have hx_exp : x ^ (-(7 / 20 : ℝ)) ≤ (1 / 1000 : ℝ) * x ^ (-(1 / 250 : ℝ)) := by
    have hratio : (1000 : ℝ) ≤ x ^ (-(1 / 250 : ℝ) - -(7 / 20 : ℝ)) := by
      rw [Real.rpow_def_of_pos hx_pos]
      have : (1000 : ℝ) ≤ Real.log x * (-(1 / 250 : ℝ) - -(7 / 20 : ℝ)) + 1 := by linarith
      exact le_trans this (Real.add_one_le_exp _)
    have hsp : x ^ (-(1 / 250 : ℝ)) = x ^ (-(7 / 20 : ℝ)) * x ^ (-(1 / 250 : ℝ) - -(7 / 20 : ℝ)) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    rw [hsp]
    nlinarith [Real.rpow_pos_of_pos hx_pos (-(7 / 20 : ℝ))]
  have h10K : 10 * (K : ℝ) / x ≤ x ^ (-(1 / 250 : ℝ)) := by
    have h1 : (K : ℝ) / x ≤ x ^ (-(7 / 20 : ℝ)) := by
      calc (K : ℝ) / x ≤ x ^ (1 / 20 : ℝ) / x := div_le_div_of_nonneg_right hK_pow hx_pos.le
        _ = x ^ (1 / 20 - 1 : ℝ) := by
              conv_lhs => rhs; rw [← Real.rpow_one x]
              rw [← Real.rpow_sub hx_pos]
        _ ≤ x ^ (-(7 / 20 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hrew : 10 * (K : ℝ) / x = 10 * ((K : ℝ) / x) := by ring
    rw [hrew]; nlinarith [Real.rpow_pos_of_pos hx_pos (-(1 / 250 : ℝ))]
  have h120_6K : 120 * (Q : ℝ) * (2 : ℝ) ^ K / x ≤ x ^ (-(1 / 250 : ℝ)) := by
    have h1 : (Q : ℝ) * (2 : ℝ) ^ K / x ≤ x ^ (-(7 / 20 : ℝ)) := by
      calc (Q : ℝ) * (2 : ℝ) ^ K / x ≤ x ^ (11 / 20 : ℝ) / x := div_le_div_of_nonneg_right h6K hx_pos.le
        _ = x ^ (11 / 20 - 1 : ℝ) := by
              conv_lhs => rhs; rw [← Real.rpow_one x]
              rw [← Real.rpow_sub hx_pos]
        _ ≤ x ^ (-(7 / 20 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hrew : 120 * (Q : ℝ) * (2 : ℝ) ^ K / x = 120 * ((Q : ℝ) * (2 : ℝ) ^ K / x) := by ring
    rw [hrew]; nlinarith [Real.rpow_pos_of_pos hx_pos (-(1 / 250 : ℝ))]
  have h4c_bd : 2 * (5 * ((K : ℝ) * ((K : ℝ) + 2) * (4 * (Q : ℝ)) + ((K : ℝ) + 2) * (2 * (2 : ℝ) ^ K)) / x) ≤
      x ^ (-(1 / 250 : ℝ)) := by
    have hA : (K : ℝ) * ((K : ℝ) + 2) * (4 * (Q : ℝ)) ≤ 8 * x ^ (13 / 20 : ℝ) := by
      have h1 : (K : ℝ) * ((K : ℝ) + 2) ≤ 2 * x ^ (1 / 10 : ℝ) := by
        have hm := mul_le_mul hK_pow hK2_le (by positivity) (by positivity)
        have hadd : x ^ (1 / 20 : ℝ) * (2 * x ^ (1 / 20 : ℝ)) = 2 * x ^ (1 / 10 : ℝ) := by
          have : x ^ (1 / 20 : ℝ) * x ^ (1 / 20 : ℝ) = x ^ (1 / 10 : ℝ) := by
            rw [← Real.rpow_add hx_pos]; norm_num
          linarith
        linarith
      have h2 := mul_le_mul h1 hQ_R (by positivity) (by positivity)
      have hadd2 : 2 * x ^ (1 / 10 : ℝ) * x ^ (3 / 10 : ℝ) = 2 * x ^ (2 / 5 : ℝ) := by
        have : x ^ (1 / 10 : ℝ) * x ^ (3 / 10 : ℝ) = x ^ (2 / 5 : ℝ) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        linarith
      have hle2 : x ^ (2 / 5 : ℝ) ≤ x ^ (13 / 20 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have hB : ((K : ℝ) + 2) * (2 * (2 : ℝ) ^ K) ≤ 4 * x ^ (13 / 20 : ℝ) := by
      have h2 := mul_le_mul hK2_le h2K_le (by positivity) (by positivity)
      have hadd : 2 * x ^ (1 / 20 : ℝ) * x ^ (1 / 4 : ℝ) = 2 * x ^ (3 / 10 : ℝ) := by
        have : x ^ (1 / 20 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (3 / 10 : ℝ) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        linarith
      have hle2 : x ^ (3 / 10 : ℝ) ≤ x ^ (13 / 20 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have hsum : 2 * (5 * ((K : ℝ) * ((K : ℝ) + 2) * (4 * (Q : ℝ)) + ((K : ℝ) + 2) * (2 * (2 : ℝ) ^ K)) / x) ≤
        120 * (x ^ (13 / 20 : ℝ) / x) := by
      have hnum : (K : ℝ) * ((K : ℝ) + 2) * (4 * (Q : ℝ)) + ((K : ℝ) + 2) * (2 * (2 : ℝ) ^ K) ≤ 12 * x ^ (13 / 20 : ℝ) := by
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum hx_pos.le
      have hrew1 : 2 * (5 * ((K : ℝ) * ((K : ℝ) + 2) * (4 * (Q : ℝ)) + ((K : ℝ) + 2) * (2 * (2 : ℝ) ^ K)) / x) =
          10 * (((K : ℝ) * ((K : ℝ) + 2) * (4 * (Q : ℝ)) + ((K : ℝ) + 2) * (2 * (2 : ℝ) ^ K)) / x) := by ring
      have hrew2 : 12 * x ^ (13 / 20 : ℝ) / x = 12 * (x ^ (13 / 20 : ℝ) / x) := by ring
      linarith
    have hpow : x ^ (13 / 20 : ℝ) / x = x ^ (-(7 / 20 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_sub hx_pos]; norm_num
    rw [hpow] at hsum
    nlinarith [Real.rpow_pos_of_pos hx_pos (-(1 / 250 : ℝ))]
  -- Final triangle inequality!
  have htri : |harmFirstPassageProb x_nat (Finset.Ioc a b) B - S_target| ≤
      |harmFirstPassageProb x_nat (Finset.Ioc a b) B - S_exact| +
      |S_exact - S_ideal_wt| + |S_ideal_wt - S_trunc_y| +
      |S_trunc_y - S_freeze_wt| + |S_freeze_wt - S_target| := by
    have hsp : harmFirstPassageProb x_nat (Finset.Ioc a b) B - S_target =
        ((((harmFirstPassageProb x_nat (Finset.Ioc a b) B - S_exact) +
          (S_exact - S_ideal_wt)) + (S_ideal_wt - S_trunc_y)) +
          (S_trunc_y - S_freeze_wt)) + (S_freeze_wt - S_target) := by ring
    rw [hsp]
    exact le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _)
      (add_le_add (le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  have hpos := Real.rpow_pos_of_pos hx_pos (-(1 / 250 : ℝ))
  have h4ab : 20 * (Q : ℝ) * (2 : ℝ) ^ K / x + 100 * (Q : ℝ) * (2 : ℝ) ^ K / x =
      120 * (Q : ℝ) * (2 : ℝ) ^ K / x := by ring
  linarith [htri, hstep1, hstep2, hstep4a, hstep4b, hstep4c, h10K, h120_6K, h4c_bd, hpos, h4ab]

end ClassicalNaturalDensity
