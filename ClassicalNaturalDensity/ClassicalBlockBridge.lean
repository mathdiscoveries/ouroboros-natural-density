/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalExactPassage

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 3 Section 3B (Part 2): Uniform `Q`-Block Bridge

Pure-kernel Lean 4 formalization (standard Lean axioms only) of:
1. `cl_exact_sum_eq_word_sum`: exact bijection between first-passage orbits `n ∈ Ioc a b` landing
   in `B` within `1 ≤ k ≤ K` steps and `(y, k, w)` satisfying `clExactWord`.
2. `cl_late_passage_tail`: `harmProb (Ioc a b) (∀ k ≤ clK x, ⌊x⌋ < Tcl^[k] n) ≤ 10 * x^(-1/250)`.
3. `cl_exact_firstPassage_approx_ideal`: uniform `Q = 3^K` block approximation of
   `harmFirstPassageProb (Nat.floor x) (Finset.Ioc a b) B` by `clIdealTotalMeas` up to
   `C_blk * x^(-1/250)` uniformly in ALL subsets `B : Finset ℕ`!
-/

/-! ## 1. Exact First-Passage Bijection -/

/-- Exact first passage of `n` to `y` at threshold `x_nat` within `1 ≤ k ≤ K` steps. -/
def clExactHit (x_nat K n y : ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 1 K, Tcl^[k] n = y ∧ y ≤ x_nat ∧ ∀ j < k, x_nat < Tcl^[j] n

/-- Exact reverse-word admissibility at landing integer `y` for threshold `x_nat` and source `(a, b]`. -/
def clExactWord (x_nat a b y : ℕ) {k : ℕ} (w : Fin k → Bool) : Prop :=
  ((2 ^ k : ℤ) * (y : ℤ)) ≡ ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)] ∧
  (∀ i ∈ Finset.Icc 1 k, (x_nat : ℝ) < clInvVal (y : ℝ) ((List.ofFn w).take i).reverse) ∧
  (a : ℝ) < clInvVal (y : ℝ) (List.ofFn w).reverse ∧
  clInvVal (y : ℝ) (List.ofFn w).reverse ≤ (b : ℝ)

/-- Prefix inverse-affine identity: for `i ≤ k`,
    `clInvVal (Tcl^[k] n) ((clParityWord n k).take i).reverse = Tcl^[k - i] n`. -/
lemma clInvVal_take_clParityWord (n k i : ℕ) (hi : i ≤ k) :
    clInvVal ((Tcl^[k] n : ℕ) : ℝ) ((clParityWord n k).take i).reverse =
      ((Tcl^[k - i] n : ℕ) : ℝ) := by
  induction k generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp [clParityWord, clInvVal]
  | succ k ih =>
    cases i with
    | zero => simp [clInvVal]
    | succ i =>
      simp only [clParityWord, List.take_succ_cons, List.reverse_cons, clInvVal_append,
        Function.iterate_succ_apply', Nat.succ_sub_succ_eq_sub]
      have hstep : clInvVal ((Tcl (Tcl^[k] n) : ℕ) : ℝ) [Tcl^[k] n % 2 == 1] = ((Tcl^[k] n : ℕ) : ℝ) := by
        set m := Tcl^[k] n
        by_cases hodd : m % 2 = 1
        · have hbeq : (m % 2 == 1) = true := by simp [hodd]
          rw [hbeq]; simp only [clInvVal]
          have hT : Tcl m = (3 * m + 1) / 2 := by unfold Tcl; simp [hodd]
          have heven : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
          have hR : (2 : ℝ) * ((Tcl m : ℕ) : ℝ) = 3 * (m : ℝ) + 1 := by
            rw [hT]; exact_mod_cast heven
          linarith
        · have hev : m % 2 = 0 := by omega
          have hbeq : (m % 2 == 1) = false := by simp [hev]
          rw [hbeq]; simp only [clInvVal]
          have hT : Tcl m = m / 2 := by unfold Tcl; simp [hev]
          have heven : 2 * (m / 2) = m := by omega
          have hR : (2 : ℝ) * ((Tcl m : ℕ) : ℝ) = (m : ℝ) := by
            rw [hT]; exact_mod_cast heven
          linarith
      rw [hstep]
      exact ih i (by omega)

/-- Any first hit `y` from above `x_nat` lies in `(x_nat / 2, x_nat]`. -/
lemma clExactHit_y_mem (x_nat K n y : ℕ) (h : clExactHit x_nat K n y) :
    y ∈ Finset.Ioc (x_nat / 2) x_nat := by
  rcases h with ⟨k, hk, hTk, hy_le, habove⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  set v := Tcl^[k - 1] n
  have hv_gt : x_nat < v := habove (k - 1) (by omega)
  have hTv : Tcl v = y := by
    have : Tcl^[k] n = Tcl (Tcl^[k - 1] n) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, Function.iterate_succ_apply']
    rw [← this, hTk]
  by_cases hodd : v % 2 = 1
  · have hT : Tcl v = (3 * v + 1) / 2 := by unfold Tcl; simp [hodd]
    omega
  · have hev : v % 2 = 0 := by omega
    have hT : Tcl v = v / 2 := by unfold Tcl; simp [hev]
    exact Finset.mem_Ioc.mpr ⟨by omega, hy_le⟩

/-- **Exact first-passage bijection sum identity:**
    summing `1 / n` over `n ∈ Ioc a b` hitting `B` within `1..K` steps equals the exact
    sum over `y ∈ B ∩ Ioc (x_nat / 2) x_nat`, `k ∈ Icc 1 K`, and `w : Fin k → Bool` of
    `if clExactWord x_nat a b y w then 1 / clInvVal y w.reverse else 0`. -/
theorem cl_exact_sum_eq_word_sum (x_nat K a b : ℕ) (hxa : x_nat < a) (B : Finset ℕ) :
    letI := Classical.decPred (fun n : ℕ => ∃ y ∈ B, clExactHit x_nat K n y)
    letI := fun (y k : ℕ) => Classical.decPred (fun w : Fin k → Bool => clExactWord x_nat a b y w)
    ∑ n ∈ (Finset.Ioc a b).filter (fun n => ∃ y ∈ B, clExactHit x_nat K n y), (1 : ℝ) / (n : ℝ) =
    ∑ y ∈ B ∩ Finset.Ioc (x_nat / 2) x_nat,
      ∑ k ∈ Finset.Icc 1 K,
        ∑ w : Fin k → Bool,
          if clExactWord x_nat a b y w then 1 / clInvVal (y : ℝ) (List.ofFn w).reverse else 0 := by
  classical
  -- Express RHS as a sum over the finite sigma type `Σ y : ℕ, Σ k : ℕ, Fin k → Bool` restricted to a Finset!
  let S_lhs := (Finset.Ioc a b).filter (fun n => ∃ y ∈ B, clExactHit x_nat K n y)
  -- For each `n ∈ S_lhs`, there is a UNIQUE `(y, k, w)` with `y ∈ B ∩ Ioc (x_nat/2) x_nat`, `k ∈ Icc 1 K`,
  -- `clExactWord x_nat a b y w`, and `clInvVal y w.reverse = n`!
  -- Even simpler: prove for each fixed `n ∈ Ioc a b` that the triple sum restricted to `clInvVal = n` is
  -- `1 / n` if `∃ y ∈ B, clExactHit x_nat K n y` and `0` otherwise!
  have hword_nat : ∀ (y k : ℕ) (w : Fin k → Bool),
      clExactWord x_nat a b y w →
      ∃! n : ℕ, (n : ℝ) = clInvVal (y : ℝ) (List.ofFn w).reverse ∧
        n ∈ Finset.Ioc a b ∧ Tcl^[k] n = y ∧ clParityWord n k = List.ofFn w ∧
        (∀ j < k, x_nat < Tcl^[j] n) := by
    intro y k w hw
    rcases hw with ⟨hcong, hbar, ha_lt, hb_le⟩
    have hnn : 0 ≤ clInvVal (y : ℝ) (List.ofFn w).reverse := by
      have : (0 : ℝ) ≤ (a : ℝ) := by positivity
      linarith
    have hcong' : ((2 ^ (List.ofFn w).length : ℤ) * (y : ℤ)) ≡
        ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)] := by
      simpa [List.length_ofFn] using hcong
    obtain ⟨n, hnR, hTn, hpw⟩ := exists_nat_of_clInvVal y (List.ofFn w) hcong' hnn
    simp only [List.length_ofFn] at hTn hpw
    refine ⟨n, ⟨hnR, ?_, hTn, hpw, ?_⟩, ?_⟩
    · refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
      · have : (a : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast this
      · have : (n : ℝ) ≤ (b : ℝ) := by linarith
        exact_mod_cast this
    · intro j hj
      have hki : k - j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hgt := hbar (k - j) hki
      have hinv := clInvVal_take_clParityWord n k (k - j) (by omega)
      rw [hTn, hpw, show k - (k - j) = j by omega] at hinv
      rw [hinv] at hgt
      exact_mod_cast hgt
    · intro m hm
      have : (m : ℝ) = (n : ℝ) := hm.1.trans hnR.symm
      exact_mod_cast this
  -- Rewrite the RHS by grouping `(y, k, w)` according to its unique `n ∈ Finset.Ioc a b`!
  have hRHS_eq :
      ∑ y ∈ B ∩ Finset.Ioc (x_nat / 2) x_nat,
        ∑ k ∈ Finset.Icc 1 K,
          ∑ w : Fin k → Bool,
            (if clExactWord x_nat a b y w then 1 / clInvVal (y : ℝ) (List.ofFn w).reverse else 0) =
      ∑ n ∈ Finset.Ioc a b,
        ∑ y ∈ B ∩ Finset.Ioc (x_nat / 2) x_nat,
          ∑ k ∈ Finset.Icc 1 K,
            ∑ w : Fin k → Bool,
              if clExactWord x_nat a b y w ∧ clInvVal (y : ℝ) (List.ofFn w).reverse = (n : ℝ)
              then (1 : ℝ) / (n : ℝ) else 0 := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hw : clExactWord x_nat a b y w
    · obtain ⟨n₀, ⟨hn₀R, hn₀_mem, _, _, _⟩, _⟩ := hword_nat y k w hw
      rw [Finset.sum_eq_single n₀
        (fun n _ hne => by
          have hfalse : ¬ (clExactWord x_nat a b y w ∧ clInvVal (y : ℝ) (List.ofFn w).reverse = (n : ℝ)) := by
            rintro ⟨_, heq⟩
            have : (n₀ : ℝ) = (n : ℝ) := hn₀R.trans heq
            exact hne (Nat.cast_injective (R := ℝ) this).symm
          simp [hfalse])
        (fun h => absurd hn₀_mem h)]
      simp [hw, hn₀R]
    · simp [hw]
  rw [hRHS_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  by_cases hhit : ∃ y ∈ B, clExactHit x_nat K n y
  · simp only [hhit, ↓reduceIte]
    rcases hhit with ⟨y₀, hy₀B, k₀, hk₀, hTk₀, hy₀_le, habove₀⟩
    have hy₀_mem : y₀ ∈ B ∩ Finset.Ioc (x_nat / 2) x_nat :=
      Finset.mem_inter.mpr ⟨hy₀B, clExactHit_y_mem x_nat K n y₀ ⟨k₀, hk₀, hTk₀, hy₀_le, habove₀⟩⟩
    let w₀ : Fin k₀ → Bool := fun i => (clParityWord n k₀).get ⟨i.1, by rw [clParityWord_length]; exact i.2⟩
    have hofFn₀ : List.ofFn w₀ = clParityWord n k₀ := by
      apply List.ext_get (by simp [clParityWord_length])
      intro i h1 h2; simp [w₀]
    have hw₀ : clExactWord x_nat a b y₀ w₀ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hofFn₀]
        have hc := clWordAff_correct n k₀
        rw [hTk₀] at hc
        rw [Int.modEq_iff_dvd]
        refine ⟨-((n : ℤ)), ?_⟩
        have hcZ : (2 ^ k₀ : ℤ) * (y₀ : ℤ) =
            ((clWordAff (clParityWord n k₀)).1 : ℤ) * (n : ℤ) + ((clWordAff (clParityWord n k₀)).2 : ℤ) := by
          exact_mod_cast hc
        linarith
      · intro i hi
        rw [hofFn₀, ← hTk₀, clInvVal_take_clParityWord n k₀ i (Finset.mem_Icc.mp hi).2]
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hi2 : i ≤ k₀ := (Finset.mem_Icc.mp hi).2
        exact_mod_cast habove₀ (k₀ - i) (by omega)
      · rw [hofFn₀, ← hTk₀, clInvVal_clParityWord]
        exact_mod_cast (Finset.mem_Ioc.mp hn).1
      · rw [hofFn₀, ← hTk₀, clInvVal_clParityWord]
        exact_mod_cast (Finset.mem_Ioc.mp hn).2
    have hinv₀ : clInvVal (y₀ : ℝ) (List.ofFn w₀).reverse = (n : ℝ) := by
      rw [hofFn₀, ← hTk₀, clInvVal_clParityWord]
    -- Uniqueness: any `(y, k, w)` with `clExactWord` and `clInvVal = n` MUST equal `(y₀, k₀, w₀)`!
    have huniq : ∀ y ∈ B ∩ Finset.Ioc (x_nat / 2) x_nat, ∀ k ∈ Finset.Icc 1 K, ∀ w : Fin k → Bool,
        clExactWord x_nat a b y w → clInvVal (y : ℝ) (List.ofFn w).reverse = (n : ℝ) →
        y = y₀ ∧ k = k₀ := by
      intro y hy k hk w hw hinv
      obtain ⟨m, ⟨hmR, _, hTm, _, hhab⟩, _⟩ := hword_nat y k w hw
      have hmn : m = n := by exact_mod_cast (hmR.trans hinv)
      subst hmn
      have hy_le : y ≤ x_nat := (Finset.mem_Ioc.mp (Finset.mem_inter.mp hy).2).2
      have hkk₀ : k = k₀ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := habove₀ k hlt; omega
        · have := hhab k₀ hgt; omega
      subst hkk₀
      exact ⟨hTm.symm.trans hTk₀, rfl⟩
    rw [Finset.sum_eq_single y₀
      (fun y hy hne => Finset.sum_eq_zero (fun k hk => Finset.sum_eq_zero (fun w _ => by
        by_cases hc : clExactWord x_nat a b y w ∧ clInvVal (y : ℝ) (List.ofFn w).reverse = (n : ℝ)
        · exfalso; exact hne (huniq y hy k hk w hc.1 hc.2).1
        · simp [hc])))
      (fun h => absurd hy₀_mem h)]
    rw [Finset.sum_eq_single k₀
      (fun k hk hne => Finset.sum_eq_zero (fun w _ => by
        by_cases hc : clExactWord x_nat a b y₀ w ∧ clInvVal (y₀ : ℝ) (List.ofFn w).reverse = (n : ℝ)
        · exfalso; exact hne (huniq y₀ hy₀_mem k hk w hc.1 hc.2).2
        · simp [hc]))
      (fun h => absurd hk₀ h)]
    rw [Finset.sum_eq_single w₀
      (fun w _ hne => by
        by_cases hc : clExactWord x_nat a b y₀ w ∧ clInvVal (y₀ : ℝ) (List.ofFn w).reverse = (n : ℝ)
        · exfalso
          obtain ⟨m, ⟨hmR, _, _, hpw, _⟩, _⟩ := hword_nat y₀ k₀ w hc.1
          have hmn : m = n := by exact_mod_cast (hmR.trans hc.2)
          subst hmn
          have hlist : List.ofFn w = List.ofFn w₀ := hpw.symm.trans hofFn₀.symm
          exact hne (funext fun i => by
            have hget := congrArg (fun l : List Bool => l[i.1]?) hlist
            simp [List.getElem?_ofFn, i.2] at hget
            exact hget)
        · simp [hc])
      (fun h => absurd (Finset.mem_univ w₀) h)]
    simp [hw₀, hinv₀]
  · simp only [hhit, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero (fun y hy => Finset.sum_eq_zero (fun k hk => Finset.sum_eq_zero (fun w _ => ?_)))
    by_cases hc : clExactWord x_nat a b y w ∧ clInvVal (y : ℝ) (List.ofFn w).reverse = (n : ℝ)
    · exfalso
      obtain ⟨m, ⟨hmR, _, hTm, _, hhab⟩, _⟩ := hword_nat y k w hc.1
      have hmn : m = n := by exact_mod_cast (hmR.trans hc.2)
      subst hmn
      have hyB : y ∈ B := (Finset.mem_inter.mp hy).1
      have hy_le : y ≤ x_nat := (Finset.mem_Ioc.mp (Finset.mem_inter.mp hy).2).2
      exact hhit ⟨y, hyB, k, hk, hTm, hy_le, hhab⟩
    · simp [hc]

/-! ## 2. Late-Passage Tail (`∀ k ≤ K, ⌊x⌋ < Tcl^[k] n`) -/

/-- Any `n` staying strictly above `x_nat` for all `k ≤ K` satisfies `2^K * x_nat ≤ A_K * (n + 2^K)`. -/
lemma stay_above_implies_word_slope_ge (x_nat K n : ℕ) (hstay : ∀ k ≤ K, x_nat < Tcl^[k] n) :
    2 ^ K * x_nat ≤ (clWordAff (clParityWord n K)).1 * (n + 2 ^ K) := by
  have hK := hstay K le_rfl
  have hc := clWordAff_correct n K
  have hB := clWordAff_B_le (clParityWord n K)
  rw [clParityWord_length] at hB
  have h2K1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
  dsimp only at hc
  have hsub : (clWordAff (clParityWord n K)).1 * (2 ^ K - 1) ≤ (clWordAff (clParityWord n K)).1 * 2 ^ K :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith

/-- **Late-passage tail:** for `x ≥ exp 100` and `Ioc a b ⊆ [⌊x^α⌋, ⌊x^(α^3)⌋]` with `2 * a ≤ b`,
    the harmonic probability of staying above `⌊x⌋` for all `k ≤ clK x` is `≤ 10 * x^(-1/250)`. -/
theorem cl_late_passage_tail :
    ∀ (x : ℝ), Real.exp 100 ≤ x →
      ∀ (a b : ℕ), Nat.floor (x ^ clAlpha) ≤ a → 2 * a ≤ b → b ≤ Nat.floor (x ^ (clAlpha ^ 3)) →
        harmProb (Finset.Ioc a b) (fun n => ∀ k ≤ clK x, Nat.floor x < Tcl^[k] n) ≤
          10 * x ^ (-(1 / 250 : ℝ)) := by
  classical
  -- Exact same proof as `ClassicalCemetery.cl_cemetery_tail_interval`, replacing `firstPassage = none`
  -- with `∀ k ≤ K, Nat.floor x < Tcl^[k] n` via `stay_above_implies_word_slope_ge`!
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [← Real.log_inv]; norm_num
    linarith
  have h2pow_bound : ∀ x : ℝ, 4 ≤ x → (2 : ℝ) ^ clK x ≤ x ^ (1 / 4 : ℝ) := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have hK_le : (clK x : ℝ) ≤ Real.log x / 4 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) (by norm_num))
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ clK x),
      Real.rpow_def_of_pos hx_pos, Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    nlinarith [Real.log_pos (by linarith : (1 : ℝ) < x)]
  intro x hx a b ha_lo hab hb_hi
  have hx_ge4 : 4 ≤ x := le_trans (by linarith [Real.add_one_le_exp 100]) hx
  have hx_pos : 0 < x := by linarith
  have hlogx : 100 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 100) hx; rwa [Real.log_exp] at this
  set K : ℕ := clK x
  have hK_ge : Real.log x / 4 - 1 < (K : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.log x / 4)
    change Real.log x / 4 < (K : ℝ) + 1 at h
    linarith
  have h2K_le : (2 : ℝ) ^ K ≤ x ^ (1 / 4 : ℝ) := h2pow_bound x hx_ge4
  have hxα_ge4 : 4 ≤ x ^ clAlpha := by
    calc (4 : ℝ) ≤ x := hx_ge4
      _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ clAlpha := Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold clAlpha; norm_num)
  have ha_pos : 0 < a := by
    have h1 : 4 ≤ Nat.floor (x ^ clAlpha) := Nat.le_floor hxα_ge4
    omega
  have ha_ge : x ^ clAlpha / 2 ≤ (a : ℝ) := by
    have h1 : x ^ clAlpha - 1 < (Nat.floor (x ^ clAlpha) : ℝ) := by
      have := Nat.lt_floor_add_one (x ^ clAlpha); linarith
    have h2 : (Nat.floor (x ^ clAlpha) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_lo
    linarith
  have hZ_ge : (1 / 2 : ℝ) ≤ harmZ (Finset.Ioc a b) := by
    unfold harmZ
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
  have hZ_pos : 0 < harmZ (Finset.Ioc a b) := by linarith
  set E_late := (Finset.Ioc a b).filter (fun n => ∀ k ≤ K, Nat.floor x < Tcl^[k] n)
  set goodR : Finset (Fin (2 ^ K)) :=
    Finset.univ.filter (fun r : Fin (2 ^ K) =>
      2 ^ K * Nat.floor x ≤ (clWordAff (clParityWord r.1 K)).1 * (b + 2 ^ K))
  have hcover : E_late ⊆ goodR.biUnion (fun r => (Finset.Ioc a b).filter (fun n => n % 2 ^ K = r.1)) := by
    intro n hn
    simp only [E_late, Finset.mem_filter] at hn
    rw [Finset.mem_biUnion]
    refine ⟨⟨n % 2 ^ K, Nat.mod_lt n (by positivity)⟩, ?_, ?_⟩
    · simp only [goodR, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpw : clParityWord n K = clParityWord (n % 2 ^ K) K := by
        have hdm : n = n % 2 ^ K + 2 ^ K * (n / 2 ^ K) := (Nat.mod_add_div n (2 ^ K)).symm
        conv_lhs => rw [hdm]
        exact clParityWord_add_two_pow (n % 2 ^ K) K (n / 2 ^ K)
      have hslope := stay_above_implies_word_slope_ge (Nat.floor x) K n hn.2
      rw [hpw] at hslope
      have hnb : n ≤ b := (Finset.mem_Ioc.mp hn.1).2
      exact le_trans hslope (Nat.mul_le_mul_left _ (by omega))
    · simp [hn.1]
  have hsum_late :
      ∑ n ∈ E_late, (1 : ℝ) / (n : ℝ) ≤
        ∑ r ∈ goodR, ((1 / (2 : ℝ) ^ K) * harmZ (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ)) := by
    calc
      ∑ n ∈ E_late, (1 : ℝ) / (n : ℝ)
          ≤ ∑ n ∈ goodR.biUnion (fun r => (Finset.Ioc a b).filter (fun n => n % 2 ^ K = r.1)),
              (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
      _ ≤ ∑ r ∈ goodR, ∑ n ∈ (Finset.Ioc a b).filter (fun n => n % 2 ^ K = r.1), (1 : ℝ) / (n : ℝ) := by
            induction goodR using Finset.induction_on with
            | empty => simp
            | insert r s hrs ih =>
                rw [Finset.biUnion_insert, Finset.sum_insert hrs]
                have hunion := Finset.sum_union_inter
                  (s₁ := (Finset.Ioc a b).filter (fun n => n % 2 ^ K = r.1))
                  (s₂ := s.biUnion (fun r => (Finset.Ioc a b).filter (fun n => n % 2 ^ K = r.1)))
                  (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
                have hinter_nonneg : 0 ≤ ∑ n ∈ ((Finset.Ioc a b).filter (fun n => n % 2 ^ K = r.1)) ∩
                    (s.biUnion (fun r => (Finset.Ioc a b).filter (fun n => n % 2 ^ K = r.1))),
                    (1 : ℝ) / (n : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
                linarith
      _ ≤ ∑ r ∈ goodR, ((1 / (2 : ℝ) ^ K) * harmZ (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ)) :=
            Finset.sum_le_sum (fun r _ => by
              simpa [Nat.cast_pow, Nat.cast_ofNat] using harmSum_modEq_le a b (2 ^ K) r.1 ha_pos (by positivity))
  have hprob_le :
      harmProb (Finset.Ioc a b) (fun n => ∀ k ≤ K, Nat.floor x < Tcl^[k] n) ≤
        (goodR.card : ℝ) / (2 : ℝ) ^ K + (2 : ℝ) ^ K / ((a : ℝ) * harmZ (Finset.Ioc a b)) := by
    unfold harmProb
    have hcard_le : (goodR.card : ℝ) ≤ (2 : ℝ) ^ K := by
      have h1 : goodR.card ≤ Fintype.card (Fin (2 ^ K)) := Finset.card_le_univ _
      simpa using (Nat.cast_le (α := ℝ)).mpr h1
    have hsum_late' :
        ∑ n ∈ @Finset.filter ℕ (fun n => ∀ k ≤ K, Nat.floor x < Tcl^[k] n)
            (Classical.decPred _) (Finset.Ioc a b), (1 : ℝ) / (n : ℝ) ≤
          (goodR.card : ℝ) * ((1 / (2 : ℝ) ^ K) * harmZ (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ)) := by
      have heq_f :
          ∑ n ∈ @Finset.filter ℕ (fun n => ∀ k ≤ K, Nat.floor x < Tcl^[k] n)
              (Classical.decPred _) (Finset.Ioc a b), (1 : ℝ) / (n : ℝ) =
            ∑ n ∈ E_late, (1 : ℝ) / (n : ℝ) :=
        Finset.sum_congr (by ext n; simp [E_late]) (fun _ _ => rfl)
      rw [heq_f]
      calc
        ∑ n ∈ E_late, (1 : ℝ) / (n : ℝ)
            ≤ ∑ _r ∈ goodR, ((1 / (2 : ℝ) ^ K) * harmZ (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ)) := hsum_late
        _ = (goodR.card : ℝ) * ((1 / (2 : ℝ) ^ K) * harmZ (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (∑ n ∈ @Finset.filter ℕ (fun n => ∀ k ≤ K, Nat.floor x < Tcl^[k] n)
          (Classical.decPred _) (Finset.Ioc a b), (1 : ℝ) / (n : ℝ)) / harmZ (Finset.Ioc a b)
          ≤ ((goodR.card : ℝ) * ((1 / (2 : ℝ) ^ K) * harmZ (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ))) /
              harmZ (Finset.Ioc a b) := div_le_div_of_nonneg_right hsum_late' hZ_pos.le
      _ = (goodR.card : ℝ) / (2 : ℝ) ^ K + (goodR.card : ℝ) / ((a : ℝ) * harmZ (Finset.Ioc a b)) := by
            field_simp [hZ_pos.ne', (by positivity : (2 : ℝ) ^ K ≠ 0), (by exact_mod_cast ha_pos.ne' : (a : ℝ) ≠ 0)]
      _ ≤ (goodR.card : ℝ) / (2 : ℝ) ^ K + (2 : ℝ) ^ K / ((a : ℝ) * harmZ (Finset.Ioc a b)) := by gcongr
  -- Bound `(goodR.card : ℝ) / 2^K` via Markov + `cl_word_fractional_moment_le K`:
  have hpw_inj : Function.Injective (fun r : Fin (2 ^ K) => fun i : Fin K => (clParityWord r.1 K).get ⟨i.1, by rw [clParityWord_length]; exact i.2⟩) := by
    intro r₁ r₂ heq
    have hlist : clParityWord r₁.1 K = clParityWord r₂.1 K := by
      apply List.ext_get (by simp [clParityWord_length])
      intro i h1 h2; exact congrFun heq ⟨i, by rw [clParityWord_length] at h1; exact h1⟩
    have hc1 := clWordAff_correct r₁.1 K
    have hc2 := clWordAff_correct r₂.1 K
    rw [hlist] at hc1
    set A := (clWordAff (clParityWord r₂.1 K)).1
    set B := (clWordAff (clParityWord r₂.1 K)).2
    have hcop : Nat.Coprime A (2 ^ K) :=
      (Nat.coprime_two_right.mpr (clWordAff_A_odd _)).pow_right K
    have hmod : r₁.1 ≡ r₂.1 [MOD 2 ^ K] := by
      have h1 : (A * r₁.1 + B) % 2 ^ K = 0 := by rw [← hc1]; simp
      have h2 : (A * r₂.1 + B) % 2 ^ K = 0 := by rw [← hc2]; simp
      have hmul : A * r₁.1 ≡ A * r₂.1 [MOD 2 ^ K] :=
        Nat.ModEq.add_right_cancel' B (by rw [Nat.ModEq, h1, h2])
      exact Nat.ModEq.cancel_left_of_coprime hcop.symm hmul
    rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hmod
    exact Fin.ext hmod
  have hgood_bound : (goodR.card : ℝ) / (2 : ℝ) ^ K ≤
      2 * x ^ ((clAlpha ^ 3 - 1) / 2) * (966 / 1000 : ℝ) ^ K := by
    have hratio : ∀ r ∈ goodR,
        (1 / 2 : ℝ) * x ^ (-(clAlpha ^ 3 - 1) / 2) ≤
          Real.sqrt (((clWordAff (clParityWord r.1 K)).1 : ℝ) / (2 : ℝ) ^ K) := by
      intro r hr
      have hr' : 2 ^ K * Nat.floor x ≤ (clWordAff (clParityWord r.1 K)).1 * (b + 2 ^ K) :=
        (Finset.mem_filter.mp hr).2
      have hb_le : (b : ℝ) ≤ x ^ (clAlpha ^ 3) := le_trans (by exact_mod_cast hb_hi) (Nat.floor_le (by positivity))
      have h2K_le_x : (2 : ℝ) ^ K ≤ x ^ (clAlpha ^ 3) :=
        le_trans h2K_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold clAlpha; norm_num))
      have hfl_ge : x / 2 ≤ (Nat.floor x : ℝ) := by have := Nat.lt_floor_add_one x; linarith
      have hrR : (2 : ℝ) ^ K * (Nat.floor x : ℝ) ≤ ((clWordAff (clParityWord r.1 K)).1 : ℝ) * ((b : ℝ) + (2 : ℝ) ^ K) := by
        exact_mod_cast hr'
      have hdiv_ge : (1 / 4 : ℝ) * x ^ (1 - clAlpha ^ 3) ≤ ((clWordAff (clParityWord r.1 K)).1 : ℝ) / (2 : ℝ) ^ K := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (2 : ℝ) ^ K * (x / 2) ≤ ((clWordAff (clParityWord r.1 K)).1 : ℝ) * (2 * x ^ (clAlpha ^ 3)) := by
          have := mul_le_mul_of_nonneg_left hfl_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ K)
          have := mul_le_mul_of_nonneg_left (by linarith : (b : ℝ) + (2 : ℝ) ^ K ≤ 2 * x ^ (clAlpha ^ 3)) (by positivity : (0 : ℝ) ≤ ((clWordAff (clParityWord r.1 K)).1 : ℝ))
          linarith
        have hpow : x ^ (1 - clAlpha ^ 3) * x ^ (clAlpha ^ 3) = x := by
          rw [← Real.rpow_add hx_pos]; ring_nf; exact Real.rpow_one x
        nlinarith [Real.rpow_pos_of_pos hx_pos (clAlpha ^ 3)]
      have hsq := Real.sqrt_le_sqrt hdiv_ge
      have hsqrt_lhs : Real.sqrt ((1 / 4 : ℝ) * x ^ (1 - clAlpha ^ 3)) = (1 / 2 : ℝ) * x ^ (-(clAlpha ^ 3 - 1) / 2) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num,
          Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
        congr 2; ring
      rwa [hsqrt_lhs] at hsq
    have hsum_good :
        (goodR.card : ℝ) * ((1 / 2 : ℝ) * x ^ (-(clAlpha ^ 3 - 1) / 2)) ≤
          ∑ r ∈ goodR, Real.sqrt (((clWordAff (clParityWord r.1 K)).1 : ℝ) / (2 : ℝ) ^ K) := by
      calc
        (goodR.card : ℝ) * ((1 / 2 : ℝ) * x ^ (-(clAlpha ^ 3 - 1) / 2))
            = ∑ _r ∈ goodR, ((1 / 2 : ℝ) * x ^ (-(clAlpha ^ 3 - 1) / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ goodR, Real.sqrt (((clWordAff (clParityWord r.1 K)).1 : ℝ) / (2 : ℝ) ^ K) :=
              Finset.sum_le_sum hratio
    have hsum_le_all :
        (1 / (2 : ℝ) ^ K) * ∑ r ∈ goodR, Real.sqrt (((clWordAff (clParityWord r.1 K)).1 : ℝ) / (2 : ℝ) ^ K) ≤
          (966 / 1000 : ℝ) ^ K := by
      let φ : Fin (2 ^ K) → (Fin K → Bool) := fun r i => (clParityWord r.1 K).get ⟨i.1, by rw [clParityWord_length]; exact i.2⟩
      have hofFn : ∀ r : Fin (2 ^ K), List.ofFn (φ r) = clParityWord r.1 K := fun r =>
        List.ext_get (by simp [clParityWord_length]) (fun i h1 h2 => by simp [φ])
      have h1 : ∑ r ∈ goodR, Real.sqrt (((clWordAff (clParityWord r.1 K)).1 : ℝ) / (2 : ℝ) ^ K) ≤
          ∑ w : Fin K → Bool, Real.sqrt (((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ K) := by
        have hrew : ∑ r ∈ goodR, Real.sqrt (((clWordAff (clParityWord r.1 K)).1 : ℝ) / (2 : ℝ) ^ K) =
            ∑ w ∈ goodR.image φ, Real.sqrt (((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ K) := by
          rw [Finset.sum_image (fun a _ b _ hab => hpw_inj hab)]
          exact Finset.sum_congr rfl (fun r _ => by rw [hofFn r])
        rw [hrew]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Real.sqrt_nonneg _)
      exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) (cl_word_fractional_moment_le K)
    have hmul := mul_le_mul_of_nonneg_left hsum_good (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ K)
    have hcomb : ((goodR.card : ℝ) / (2 : ℝ) ^ K) * ((1 / 2 : ℝ) * x ^ (-(clAlpha ^ 3 - 1) / 2)) ≤ (966 / 1000 : ℝ) ^ K := by
      have heq : 1 / (2 : ℝ) ^ K * ((goodR.card : ℝ) * ((1 / 2 : ℝ) * x ^ (-(clAlpha ^ 3 - 1) / 2))) =
          ((goodR.card : ℝ) / (2 : ℝ) ^ K) * ((1 / 2 : ℝ) * x ^ (-(clAlpha ^ 3 - 1) / 2)) := by ring
      linarith
    have hinv : (2 * x ^ ((clAlpha ^ 3 - 1) / 2)) * ((1 / 2 : ℝ) * x ^ (-(clAlpha ^ 3 - 1) / 2)) = 1 := by
      have : x ^ ((clAlpha ^ 3 - 1) / 2) * x ^ (-(clAlpha ^ 3 - 1) / 2) = 1 := by
        rw [← Real.rpow_add hx_pos, show (clAlpha ^ 3 - 1) / 2 + -(clAlpha ^ 3 - 1) / 2 = 0 by ring, Real.rpow_zero]
      linarith
    have hpos_m : 0 ≤ 2 * x ^ ((clAlpha ^ 3 - 1) / 2) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hcomb hpos_m
    have hrew : 2 * x ^ ((clAlpha ^ 3 - 1) / 2) * ((goodR.card : ℝ) / (2 : ℝ) ^ K * ((1 / 2 : ℝ) * x ^ (-(clAlpha ^ 3 - 1) / 2))) =
        (goodR.card : ℝ) / (2 : ℝ) ^ K := by
      calc _ = (goodR.card : ℝ) / (2 : ℝ) ^ K * ((2 * x ^ ((clAlpha ^ 3 - 1) / 2)) * ((1 / 2 : ℝ) * x ^ (-(clAlpha ^ 3 - 1) / 2))) := by ring
        _ = (goodR.card : ℝ) / (2 : ℝ) ^ K * 1 := by rw [hinv]
        _ = (goodR.card : ℝ) / (2 : ℝ) ^ K := mul_one _
    linarith
  have hterm1 : 2 * x ^ ((clAlpha ^ 3 - 1) / 2) * (966 / 1000 : ℝ) ^ K ≤ 5 * x ^ (-(1 / 250 : ℝ)) := by
    have hlam_base : (966 / 1000 : ℝ) ≤ (2 : ℝ) ^ (-(49 / 1000 : ℝ)) := cl_lambda_le_two_rpow
    have hlamK : (966 / 1000 : ℝ) ^ K ≤ 2 * x ^ (-(6 / 1000 : ℝ)) := by
      have h1 : (966 / 1000 : ℝ) ^ K ≤ (2 : ℝ) ^ (-(49 / 1000 : ℝ) * (K : ℝ)) := by
        calc (966 / 1000 : ℝ) ^ K ≤ ((2 : ℝ) ^ (-(49 / 1000 : ℝ))) ^ K :=
              pow_le_pow_left₀ (by norm_num) hlam_base K
          _ = (2 : ℝ) ^ (-(49 / 1000 : ℝ) * (K : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h2 : (2 : ℝ) ^ (-(49 / 1000 : ℝ) * (K : ℝ)) ≤
          (2 : ℝ) ^ (49 / 1000 : ℝ) * x ^ (-(49 / 1000 : ℝ) * (Real.log 2 / 4)) := by
        calc (2 : ℝ) ^ (-(49 / 1000 : ℝ) * (K : ℝ))
            ≤ (2 : ℝ) ^ (-(49 / 1000 : ℝ) * (Real.log x / 4 - 1)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (2 : ℝ) ^ (49 / 1000 : ℝ) * (2 : ℝ) ^ (-(49 / 1000 : ℝ) * (Real.log x / 4)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ = (2 : ℝ) ^ (49 / 1000 : ℝ) * x ^ (-(49 / 1000 : ℝ) * (Real.log 2 / 4)) := by
              congr 1; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hx_pos]
              congr 1; ring
      have h2c : (2 : ℝ) ^ (49 / 1000 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (49 / 1000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hxpow : x ^ (-(49 / 1000 : ℝ) * (Real.log 2 / 4)) ≤ x ^ (-(6 / 1000 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      exact le_trans (le_trans h1 h2) (mul_le_mul h2c hxpow (by positivity) (by norm_num))
    calc
      2 * x ^ ((clAlpha ^ 3 - 1) / 2) * (966 / 1000 : ℝ) ^ K
          ≤ 2 * x ^ ((clAlpha ^ 3 - 1) / 2) * (2 * x ^ (-(6 / 1000 : ℝ))) :=
            mul_le_mul_of_nonneg_left hlamK (by positivity)
      _ = 4 * x ^ ((clAlpha ^ 3 - 1) / 2 + -(6 / 1000 : ℝ)) := by rw [Real.rpow_add hx_pos]; ring
      _ ≤ 4 * x ^ (-(1 / 250 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold clAlpha; norm_num)) (by norm_num)
      _ ≤ 5 * x ^ (-(1 / 250 : ℝ)) := by linarith [Real.rpow_pos_of_pos hx_pos (-(1 / 250 : ℝ))]
  have hterm2 : (2 : ℝ) ^ K / ((a : ℝ) * harmZ (Finset.Ioc a b)) ≤ 5 * x ^ (-(1 / 250 : ℝ)) := by
    have hden : x ^ clAlpha / 4 ≤ (a : ℝ) * harmZ (Finset.Ioc a b) := by nlinarith [ha_ge, hZ_ge]
    calc
      (2 : ℝ) ^ K / ((a : ℝ) * harmZ (Finset.Ioc a b))
          ≤ x ^ (1 / 4 : ℝ) / (x ^ clAlpha / 4) := div_le_div₀ (by positivity) h2K_le (by positivity) hden
      _ = 4 * x ^ ((1 / 4 : ℝ) - clAlpha) := by rw [Real.rpow_sub hx_pos]; ring
      _ ≤ 4 * x ^ (-(1 / 250 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold clAlpha; norm_num)) (by norm_num)
      _ ≤ 5 * x ^ (-(1 / 250 : ℝ)) := by linarith [Real.rpow_pos_of_pos hx_pos (-(1 / 250 : ℝ))]
  linarith [hprob_le, hgood_bound, hterm1, hterm2]

end ClassicalNaturalDensity
