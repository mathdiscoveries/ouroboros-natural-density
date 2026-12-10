/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosNaturalDensity.Stage1Expectation
public import OuroborosNaturalDensity.Stage2Loops
public import OuroborosNaturalDensity.Stage2AntiConc
public import OuroborosNaturalDensity.Stage2PhaseDynamics

@[expose] public section

namespace OuroborosNaturalDensity

/-!
# Stage 2 Section 3: Reversed Block Chain, Window Product Control, and Lemma 3.1

This module formalizes the finite reversed length-9 block chain, window product control,
deterministic multi-scale run-length pigeonhole, adapted stopping-time decomposition,
and **Lemma 3.1 (Many large phases per window)** of `stages-1-2-fourier.md` in
pure-kernel Lean 4 (standard Lean axioms only).
-/

/-! ## 1. Base-2 Logarithm Helpers and `wordAff` Smoothness / Product Bounds -/

/-- Base-2 logarithm `log₂ x := Real.log x / Real.log 2` using prebuilt `Log.Basic`. -/
noncomputable def log2R (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

lemma log2_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

lemma two_rpow_log2R {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2R x = x := by
  unfold log2R
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [mul_div_cancel₀ _ log2_pos.ne']
  exact Real.exp_log hx

lemma log2R_two_rpow (y : ℝ) : log2R ((2 : ℝ) ^ y) = y := by
  unfold log2R
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  exact mul_div_cancel_right₀ y log2_pos.ne'

lemma log2R_le_log2R {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2R x ≤ log2R y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log2_pos.le

lemma log2R_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2R (x * y) = log2R x + log2R y := by
  unfold log2R
  rw [Real.log_mul hx.ne' hy.ne', add_div]

lemma log2R_pow (x : ℝ) (n : ℕ) : log2R (x ^ n) = (n : ℝ) * log2R x := by
  unfold log2R
  rw [Real.log_pow, mul_div_assoc]

lemma oddDig_isSmooth357 (s : Fin 5) : IsSmooth357 (oddDig s) := by
  refine ⟨oddDig_pos s, ?_⟩
  intro p hp hdvd
  fin_cases s <;> dsimp [oddDig] at hdvd
  · have h := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hdvd
    right; left; exact h
  · exact False.elim (hp.not_dvd_one hdvd)
  · have h := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd
    right; right; exact h
  · have h := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd
    left; exact h
  · have h9 : p ∣ 3 ^ 2 := by simpa using hdvd
    have h := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h9)
    left; exact h

lemma oddDig_le_nine (s : Fin 5) : oddDig s ≤ 9 := by
  fin_cases s <;> decide

lemma isSmooth357_mul {a b : ℕ} (ha : IsSmooth357 a) (hb : IsSmooth357 b) :
    IsSmooth357 (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, ?_⟩
  intro p hp hdvd
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · exact ha.2 p hp h1
  · exact hb.2 p hp h2

/-- Every `wordAff` odd multiplier `A` is `{3, 5, 7}`-smooth. -/
theorem wordAff_A_isSmooth357 (s : Fin 5) (w : List Bool) :
    IsSmooth357 (wordAff s w).2.1 := by
  induction w with
  | nil =>
    refine ⟨by norm_num [wordAff], ?_⟩
    intro p hp hdvd
    exact False.elim (hp.not_dvd_one (by simpa [wordAff] using hdvd))
  | cons b w ih =>
    cases b
    · simpa [wordAff] using ih
    · simp only [wordAff, ↓reduceIte]
      exact isSmooth357_mul (oddDig_isSmooth357 _) ih

/-- Every `wordAff` odd multiplier `A` on a word of length `k` satisfies `A ≤ 9^k`. -/
theorem wordAff_A_le_nine_pow (s : Fin 5) (w : List Bool) :
    (wordAff s w).2.1 ≤ 9 ^ w.length := by
  induction w with
  | nil => simp [wordAff]
  | cons b w ih =>
    cases b
    · simp only [wordAff, Bool.false_eq_true, ↓reduceIte, List.length_cons, pow_succ]
      exact ih.trans (Nat.le_mul_of_pos_right _ (by omega))
    · simp only [wordAff, ↓reduceIte, List.length_cons, pow_succ]
      calc
        oddDig (wordAff s w).1 * (wordAff s w).2.1
            ≤ 9 * 9 ^ w.length := Nat.mul_le_mul (oddDig_le_nine _) ih
        _ = 9 ^ w.length * 9 := by ring

/-! ## 2. Finite Reversed Length-9 Block Chain & Exact Markov / Telescoping Bridges -/

/-- A `W`-block reversed trajectory: intermediate oldest states `Fin W → Fin 5` and
    length-9 blocks `Fin W → (Fin 9 → Bool)` ordered newest-first (block `0` is newest). -/
abbrev RevPath (W : ℕ) := (Fin W → Fin 5) × (Fin W → (Fin 9 → Bool))

/-- Sequence of `W + 1` charts along a `W`-block reversed trajectory starting from newest chart `u`:
    `revState u st 0 = u` and `revState u st (i + 1) = st i`. -/
def revState (u : Fin 5) {W : ℕ} (st : Fin W → Fin 5) (i : Fin (W + 1)) : Fin 5 :=
  if h : i.1 = 0 then u else st ⟨i.1 - 1, by omega⟩

/-- Final (oldest) chart reached after `W` reversed blocks from newest chart `u`. -/
def revEndState (W : ℕ) (u : Fin 5) (ω : RevPath W) : Fin 5 :=
  revState u ω.1 (Fin.last W)

/-- Block multiplier `A_i` of block `i` along a `W`-block reversed trajectory `ω`. -/
def revBlockA {W : ℕ} (ω : RevPath W) (i : Fin W) : ℕ :=
  (wordAff (ω.1 i) (List.ofFn (ω.2 i))).2.1

/-- Total odd product `∏_{i < W} A_i` along a `W`-block reversed trajectory `ω`. -/
def revBlockProd {W : ℕ} (ω : RevPath W) : ℕ :=
  ∏ i : Fin W, revBlockA ω i

/-- Prefix block multiplier sequence `i ↦ A_i` (padded with `1` for `i ≥ W`). -/
def revBlockAFn {W : ℕ} (ω : RevPath W) (i : ℕ) : ℕ :=
  if h : i < W then revBlockA ω ⟨i, h⟩ else 1

lemma revBlockA_odd {W : ℕ} (ω : RevPath W) (i : Fin W) : Odd (revBlockA ω i) :=
  wordAff_A_odd _ _

lemma revBlockA_isSmooth357 {W : ℕ} (ω : RevPath W) (i : Fin W) : IsSmooth357 (revBlockA ω i) :=
  wordAff_A_isSmooth357 _ _

lemma revBlockA_le {W : ℕ} (ω : RevPath W) (i : Fin W) : revBlockA ω i ≤ 9 ^ 9 := by
  unfold revBlockA
  simpa only [List.length_ofFn] using wordAff_A_le_nine_pow (ω.1 i) (List.ofFn (ω.2 i))

lemma revBlockProd_odd {W : ℕ} (ω : RevPath W) : Odd (revBlockProd ω) := by
  unfold revBlockProd
  have h : ∀ s : Finset (Fin W), Odd (∏ i ∈ s, revBlockA ω i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (revBlockA_odd ω a).mul ih
  exact h Finset.univ

lemma revBlockProd_isSmooth357 {W : ℕ} (ω : RevPath W) : IsSmooth357 (revBlockProd ω) := by
  unfold revBlockProd
  have h : ∀ s : Finset (Fin W), IsSmooth357 (∏ i ∈ s, revBlockA ω i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by norm_num, ?_⟩
      intro p hp hdvd
      exact False.elim (hp.not_dvd_one (by simpa using hdvd))
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact isSmooth357_mul (revBlockA_isSmooth357 ω a) ih
  exact h Finset.univ

lemma revBlockProd_le {W : ℕ} (ω : RevPath W) : revBlockProd ω ≤ 9 ^ (9 * W) := by
  unfold revBlockProd
  calc
    ∏ i : Fin W, revBlockA ω i ≤ ∏ _i : Fin W, 9 ^ 9 :=
      Finset.prod_le_prod (fun i _ => revBlockA_le ω i)
    _ = (9 ^ 9) ^ W := by simp
    _ = 9 ^ (9 * W) := by rw [← pow_mul]

/-- Single reversed length-9 block transition probability from newest chart `u_curr` to
    oldest chart `s_prev` via word `b`. -/
noncomputable def revBlockStepProb (u_curr s_prev : Fin 5) (b : Fin 9 → Bool) : ℝ :=
  if (wordAff s_prev (List.ofFn b)).1 = u_curr then
    ((1 : ℝ) / 512) * ((piNum s_prev : ℝ) / (piNum u_curr : ℝ))
  else 0

lemma revBlockStepProb_nonneg (u_curr s_prev : Fin 5) (b : Fin 9 → Bool) :
    0 ≤ revBlockStepProb u_curr s_prev b := by
  unfold revBlockStepProb
  split_ifs <;> positivity

lemma revBlockStepProb_sum_eq_one (u_curr : Fin 5) :
    ∑ s_prev : Fin 5, ∑ b : Fin 9 → Bool, revBlockStepProb u_curr s_prev b = 1 := by
  have h := revPath_prob_sum_eq_one 9 u_curr
  convert h using 1
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro b _
  unfold revBlockStepProb
  split_ifs <;> norm_num

/-- Exact probability of a `W`-block reversed trajectory `ω` starting from newest chart `u`. -/
noncomputable def revBlockPathProb (W : ℕ) (u : Fin 5) (ω : RevPath W) : ℝ :=
  ∏ i : Fin W, revBlockStepProb (revState u ω.1 i.castSucc) (ω.1 i) (ω.2 i)

lemma revBlockPathProb_nonneg (W : ℕ) (u : Fin 5) (ω : RevPath W) :
    0 ≤ revBlockPathProb W u ω :=
  Finset.prod_nonneg (fun _i _ => revBlockStepProb_nonneg _ _ _)

/-- Explicit equivalence splitting a `(t + r)`-block reversed path into its newest `t` blocks
    and older `r` blocks. -/
def revPathSplitEquiv (t r : ℕ) : RevPath (t + r) ≃ RevPath t × RevPath r where
  toFun ω :=
    ((fun i => ω.1 (Fin.castAdd r i), fun i => ω.2 (Fin.castAdd r i)),
     (fun j => ω.1 (Fin.natAdd t j), fun j => ω.2 (Fin.natAdd t j)))
  invFun p :=
    (Fin.addCases p.1.1 p.2.1, Fin.addCases p.1.2 p.2.2)
  left_inv ω := by
    apply Prod.ext
    · funext i
      refine Fin.addCases ?_ ?_ i
      · intro j; dsimp only; exact Fin.addCases_left j
      · intro j; dsimp only; exact Fin.addCases_right j
    · funext i
      refine Fin.addCases ?_ ?_ i
      · intro j; dsimp only; exact Fin.addCases_left j
      · intro j; dsimp only; exact Fin.addCases_right j
  right_inv p := by
    rcases p with ⟨⟨s1, b1⟩, ⟨s2, b2⟩⟩
    apply Prod.ext
    · apply Prod.ext
      · funext i; dsimp only; exact Fin.addCases_left i
      · funext i; dsimp only; exact Fin.addCases_left i
    · apply Prod.ext
      · funext j; dsimp only; exact Fin.addCases_right j
      · funext j; dsimp only; exact Fin.addCases_right j

lemma revState_split_left {t r : ℕ} (u : Fin 5) (ω₁ : RevPath t) (ω₂ : RevPath r) (i : Fin t) :
    revState u ((revPathSplitEquiv t r).symm (ω₁, ω₂)).1 (Fin.castAdd r i).castSucc =
      revState u ω₁.1 i.castSucc := by
  unfold revState
  by_cases hi : i.1 = 0
  · simp [hi]
  · simp only [Fin.val_castSucc, Fin.val_castAdd, hi, ↓reduceDIte, revPathSplitEquiv,
      Equiv.coe_fn_symm_mk]
    have hcast : (⟨i.1 - 1, by omega⟩ : Fin (t + r)) = Fin.castAdd r ⟨i.1 - 1, by omega⟩ := by
      ext; rfl
    rw [hcast]
    exact Fin.addCases_left _

lemma revState_split_right {t r : ℕ} (u : Fin 5) (ω₁ : RevPath t) (ω₂ : RevPath r) (j : Fin r) :
    revState u ((revPathSplitEquiv t r).symm (ω₁, ω₂)).1 (Fin.natAdd t j).castSucc =
      revState (revEndState t u ω₁) ω₂.1 j.castSucc := by
  unfold revEndState
  unfold revState
  by_cases hj : j.1 = 0
  · by_cases ht : t = 0
    · simp [hj, ht]
    · simp only [Fin.val_castSucc, Fin.val_natAdd, hj, Nat.add_zero, ht, ↓reduceDIte,
        Fin.val_last, revPathSplitEquiv, Equiv.coe_fn_symm_mk]
      have hcast : (⟨t - 1, by omega⟩ : Fin (t + r)) = Fin.castAdd r ⟨t - 1, by omega⟩ := by
        ext; rfl
      rw [hcast]
      exact Fin.addCases_left _
  · have hne : t + j.1 ≠ 0 := by omega
    simp only [Fin.val_castSucc, Fin.val_natAdd, hj, hne, ↓reduceDIte, revPathSplitEquiv,
      Equiv.coe_fn_symm_mk]
    have hnat : (⟨t + j.1 - 1, by omega⟩ : Fin (t + r)) = Fin.natAdd t ⟨j.1 - 1, by omega⟩ := by
      ext; dsimp [Fin.natAdd]; omega
    rw [hnat]
    exact Fin.addCases_right _

/-- **Exact Markov prefix-suffix factorization of `revBlockPathProb`:**
    splitting a `(t + r)`-block reversed trajectory yields the exact product of prefix
    probability and suffix probability from `revEndState t u ω₁`. -/
theorem revBlockPathProb_add (t r : ℕ) (u : Fin 5) (ω₁ : RevPath t) (ω₂ : RevPath r) :
    revBlockPathProb (t + r) u ((revPathSplitEquiv t r).symm (ω₁, ω₂)) =
      revBlockPathProb t u ω₁ * revBlockPathProb r (revEndState t u ω₁) ω₂ := by
  unfold revBlockPathProb
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [revState_split_left]
    simp only [revPathSplitEquiv, Equiv.coe_fn_symm_mk, Fin.addCases_left]
  · apply Finset.prod_congr rfl
    intro j _
    rw [revState_split_right]
    simp only [revPathSplitEquiv, Equiv.coe_fn_symm_mk, Fin.addCases_right]

lemma revBlockProd_add (t r : ℕ) (ω₁ : RevPath t) (ω₂ : RevPath r) :
    revBlockProd ((revPathSplitEquiv t r).symm (ω₁, ω₂)) =
      revBlockProd ω₁ * revBlockProd ω₂ := by
  unfold revBlockProd revBlockA
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp only [revPathSplitEquiv, Equiv.coe_fn_symm_mk, Fin.addCases_left]
  · apply Finset.prod_congr rfl
    intro j _
    simp only [revPathSplitEquiv, Equiv.coe_fn_symm_mk, Fin.addCases_right]

lemma revEndState_add (t r : ℕ) (u : Fin 5) (ω₁ : RevPath t) (ω₂ : RevPath r) :
    revEndState (t + r) u ((revPathSplitEquiv t r).symm (ω₁, ω₂)) =
      revEndState r (revEndState t u ω₁) ω₂ := by
  unfold revEndState revState
  by_cases hr : r = 0
  · subst hr
    by_cases ht : t = 0
    · simp [ht]
    · simp only [Nat.add_zero, Fin.val_last, ht, ↓reduceDIte, revPathSplitEquiv,
        Equiv.coe_fn_symm_mk]
      have hcast : (⟨t - 1, by omega⟩ : Fin (t + 0)) = Fin.castAdd 0 ⟨t - 1, by omega⟩ := by
        ext; rfl
      rw [hcast]
      exact Fin.addCases_left _
  · have hne : t + r ≠ 0 := by omega
    simp only [Fin.val_last, hr, hne, ↓reduceDIte, revPathSplitEquiv, Equiv.coe_fn_symm_mk]
    have hnat : (⟨t + r - 1, by omega⟩ : Fin (t + r)) = Fin.natAdd t ⟨r - 1, by omega⟩ := by
      ext; dsimp [Fin.natAdd]; omega
    rw [hnat]
    exact Fin.addCases_right _

/-- Concrete cast equivalence `RevPath m ≃ RevPath n` along `h : m = n` (avoiding `Equiv.cast`). -/
def revPathCast {m n : ℕ} (h : m = n) : RevPath m ≃ RevPath n where
  toFun ω := (fun i => ω.1 (Fin.cast h.symm i), fun i => ω.2 (Fin.cast h.symm i))
  invFun ω := (fun i => ω.1 (Fin.cast h i), fun i => ω.2 (Fin.cast h i))
  left_inv ω := by apply Prod.ext <;> (funext i; rfl)
  right_inv ω := by apply Prod.ext <;> (funext i; rfl)

lemma revBlockPathProb_cast {m n : ℕ} (h : m = n) (u : Fin 5) (ω : RevPath m) :
    revBlockPathProb n u (revPathCast h ω) = revBlockPathProb m u ω := by
  subst h; rfl

lemma revBlockAFn_cast {m n : ℕ} (h : m = n) (ω : RevPath m) (i : ℕ) :
    revBlockAFn (revPathCast h ω) i = revBlockAFn ω i := by
  subst h; rfl

lemma revBlockAFn_split_left {t r : ℕ} (ω₁ : RevPath t) (ω₂ : RevPath r) {i : ℕ} (hi : i < t) :
    revBlockAFn ((revPathSplitEquiv t r).symm (ω₁, ω₂)) i = revBlockAFn ω₁ i := by
  unfold revBlockAFn revBlockA
  have hi' : i < t + r := by omega
  simp only [hi, hi', ↓reduceDIte]
  have hcast : (⟨i, hi'⟩ : Fin (t + r)) = Fin.castAdd r ⟨i, hi⟩ := by ext; rfl
  change (wordAff (((revPathSplitEquiv t r).symm (ω₁, ω₂)).1 ⟨i, hi'⟩)
    (List.ofFn (((revPathSplitEquiv t r).symm (ω₁, ω₂)).2 ⟨i, hi'⟩))).2.1 = _
  rw [hcast]
  simp only [revPathSplitEquiv, Equiv.coe_fn_symm_mk, Fin.addCases_left]

lemma revBlockAFn_split_right {t r : ℕ} (ω₁ : RevPath t) (ω₂ : RevPath r) {k : ℕ} (hk : k < r) :
    revBlockAFn ((revPathSplitEquiv t r).symm (ω₁, ω₂)) (t + k) = revBlockAFn ω₂ k := by
  unfold revBlockAFn revBlockA
  have hk' : t + k < t + r := by omega
  simp only [hk, hk', ↓reduceDIte]
  have hnat : (⟨t + k, hk'⟩ : Fin (t + r)) = Fin.natAdd t ⟨k, hk⟩ := by ext; simp [Fin.natAdd]
  change (wordAff (((revPathSplitEquiv t r).symm (ω₁, ω₂)).1 ⟨t + k, hk'⟩)
    (List.ofFn (((revPathSplitEquiv t r).symm (ω₁, ω₂)).2 ⟨t + k, hk'⟩))).2.1 = _
  rw [hnat]
  simp only [revPathSplitEquiv, Equiv.coe_fn_symm_mk, Fin.addCases_right]

/-- Exact normalization: `∑ ω : RevPath W, revBlockPathProb W u ω = 1`. -/
theorem revBlockPathProb_sum_eq_one (W : ℕ) (u : Fin 5) :
    ∑ ω : RevPath W, revBlockPathProb W u ω = 1 := by
  induction W generalizing u with
  | zero =>
    simp [revBlockPathProb]
  | succ W ih =>
    rw [← Equiv.sum_comp (revPathSplitEquiv W 1).symm, Fintype.sum_prod_type]
    have hstep :
        (∑ ω₁ : RevPath W, ∑ ω₂ : RevPath 1,
          revBlockPathProb (W + 1) u ((revPathSplitEquiv W 1).symm (ω₁, ω₂))) =
        ∑ ω₁ : RevPath W, revBlockPathProb W u ω₁ := by
      apply Finset.sum_congr rfl
      intro ω₁ _
      have h1 : ∀ ω₂ : RevPath 1,
          revBlockPathProb (W + 1) u ((revPathSplitEquiv W 1).symm (ω₁, ω₂)) =
            revBlockPathProb W u ω₁ * revBlockPathProb 1 (revEndState W u ω₁) ω₂ :=
        fun ω₂ => revBlockPathProb_add W 1 u ω₁ ω₂
      simp_rw [h1]
      rw [← Finset.mul_sum]
      let e1 : (Fin 5 × (Fin 9 → Bool)) ≃ RevPath 1 :=
        { toFun := fun p => (fun _ => p.1, fun _ => p.2)
          invFun := fun ω => (ω.1 0, ω.2 0)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨s, b⟩ => by
            apply Prod.ext <;> (funext i; fin_cases i; rfl) }
      have hsum1 : ∑ ω₂ : RevPath 1, revBlockPathProb 1 (revEndState W u ω₁) ω₂ = 1 := by
        rw [← Equiv.sum_comp e1, Fintype.sum_prod_type]
        convert revBlockStepProb_sum_eq_one (revEndState W u ω₁) using 1
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro b _
        simp [revBlockPathProb, e1, revState]
      rw [hsum1, mul_one]
    rw [hstep, ih u]

/-- **Exact telescoping bridge between `revBlockPathProb W u` and raw `Fin (9 * W) → Bool`
    stationary reversed path sums (`Stage1Expectation` / `Stage2AntiConc` convention).** -/
theorem revBlockPathProb_sum_eq_raw (W : ℕ) (u : Fin 5) (f : Fin 5 → ℕ → ℝ) :
    ∑ ω : RevPath W, revBlockPathProb W u ω * f (revEndState W u ω) (revBlockProd ω) =
      ∑ s_old : Fin 5, ∑ w : Fin (9 * W) → Bool,
        if (wordAff s_old (List.ofFn w)).1 = u then
          ((1 : ℝ) / 2 ^ (9 * W)) * ((piNum s_old : ℝ) / (piNum u : ℝ)) *
            f s_old (wordAff s_old (List.ofFn w)).2.1
        else 0 := by
  induction W generalizing u f with
  | zero =>
    have hlhs :
        ∑ ω : RevPath 0, revBlockPathProb 0 u ω * f (revEndState 0 u ω) (revBlockProd ω) =
          f u 1 := by
      simp [revBlockPathProb, revEndState, revState, revBlockProd]
    rw [hlhs]
    have hpi_pos : (0 : ℝ) < (piNum u : ℝ) := by fin_cases u <;> norm_num [piNum]
    have hrhs :
        (∑ s_old : Fin 5, ∑ w : Fin (9 * 0) → Bool,
          if (wordAff s_old (List.ofFn w)).1 = u then
            ((1 : ℝ) / 2 ^ (9 * 0)) * ((piNum s_old : ℝ) / (piNum u : ℝ)) *
              f s_old (wordAff s_old (List.ofFn w)).2.1
          else 0) =
        ∑ s_old : Fin 5, if s_old = u then ((piNum s_old : ℝ) / (piNum u : ℝ)) * f s_old 1 else 0 := by
      apply Finset.sum_congr rfl
      intro s_old _
      simp [wordAff]
    rw [hrhs, Finset.sum_ite_eq' Finset.univ u]
    simp only [Finset.mem_univ, ↓reduceIte, div_self hpi_pos.ne', one_mul]
  | succ W ih =>
    -- Split `W + 1 = W + 1` via `revPathSplitEquiv W 1` (newest `W` blocks + oldest `1` block)
    rw [← Equiv.sum_comp (revPathSplitEquiv W 1).symm, Fintype.sum_prod_type]
    have hrew_lhs :
        (∑ ω₁ : RevPath W, ∑ ω₂ : RevPath 1,
          revBlockPathProb (W + 1) u ((revPathSplitEquiv W 1).symm (ω₁, ω₂)) *
            f (revEndState (W + 1) u ((revPathSplitEquiv W 1).symm (ω₁, ω₂)))
              (revBlockProd ((revPathSplitEquiv W 1).symm (ω₁, ω₂)))) =
        ∑ ω₁ : RevPath W, revBlockPathProb W u ω₁ *
          (∑ s_old : Fin 5, ∑ b : Fin 9 → Bool,
            revBlockStepProb (revEndState W u ω₁) s_old b *
              f s_old (revBlockProd ω₁ * (wordAff s_old (List.ofFn b)).2.1)) := by
      apply Finset.sum_congr rfl
      intro ω₁ _
      let e1 : (Fin 5 × (Fin 9 → Bool)) ≃ RevPath 1 :=
        { toFun := fun p => (fun _ => p.1, fun _ => p.2)
          invFun := fun ω => (ω.1 0, ω.2 0)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨s, b⟩ => by
            apply Prod.ext <;> (ext i; fin_cases i; rfl) }
      rw [← Equiv.sum_comp e1, Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s_old _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [revBlockPathProb_add, revEndState_add, revBlockProd_add]
      have h1 : revBlockPathProb 1 (revEndState W u ω₁) (e1 (s_old, b)) =
          revBlockStepProb (revEndState W u ω₁) s_old b := by
        simp [revBlockPathProb, e1, revState]
      have h2 : revEndState 1 (revEndState W u ω₁) (e1 (s_old, b)) = s_old := by
        simp [revEndState, e1, revState]
      have h3 : revBlockProd (e1 (s_old, b)) = (wordAff s_old (List.ofFn b)).2.1 := by
        simp [revBlockProd, revBlockA, e1]
      rw [h1, h2, h3]; ring
    rw [hrew_lhs, ih u (fun s_mid A_hi =>
      ∑ s_old : Fin 5, ∑ b : Fin 9 → Bool,
        revBlockStepProb s_mid s_old b *
          f s_old (A_hi * (wordAff s_old (List.ofFn b)).2.1))]
    -- Rewrite RHS by splitting `Fin (9 * (W + 1)) → Bool` via `blockSplitEquiv W`
    have hrhs_split :
        (∑ s_old : Fin 5, ∑ w : Fin (9 * (W + 1)) → Bool,
          if (wordAff s_old (List.ofFn w)).1 = u then
            ((1 : ℝ) / 2 ^ (9 * (W + 1))) * ((piNum s_old : ℝ) / (piNum u : ℝ)) *
              f s_old (wordAff s_old (List.ofFn w)).2.1
          else 0) =
        ∑ s_old : Fin 5, ∑ b : Fin 9 → Bool, ∑ w1 : Fin (9 * W) → Bool,
          if (wordAff (wordAff s_old (List.ofFn b)).1 (List.ofFn w1)).1 = u then
            ((1 : ℝ) / 2 ^ (9 * W)) * ((piNum (wordAff s_old (List.ofFn b)).1 : ℝ) / (piNum u : ℝ)) *
              (((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum (wordAff s_old (List.ofFn b)).1 : ℝ)) *
                f s_old ((wordAff (wordAff s_old (List.ofFn b)).1 (List.ofFn w1)).2.1 *
                  (wordAff s_old (List.ofFn b)).2.1))
          else 0 := by
      apply Finset.sum_congr rfl
      intro s_old _
      rw [← Equiv.sum_comp (blockSplitEquiv W), Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro w1 _
      have happ := wordAff_append s_old (List.ofFn w1) (List.ofFn b)
      rw [list_ofFn_blockSplit, happ.1, happ.2]
      have hpi_ne : (piNum (wordAff s_old (List.ofFn b)).1 : ℝ) ≠ 0 := by
        generalize (wordAff s_old (List.ofFn b)).1 = s'
        fin_cases s' <;> norm_num [piNum]
      split_ifs
      · have hpow : (2 : ℝ) ^ (9 * (W + 1)) = (2 : ℝ) ^ (9 * W) * 512 := by
          rw [Nat.mul_succ, pow_add]; norm_num
        rw [hpow]
        field_simp [hpi_ne]
      · rfl
    rw [hrhs_split]
    -- Reorder LHS sum to match RHS
    have hlhs_reord :
        (∑ s_mid : Fin 5, ∑ w1 : Fin (9 * W) → Bool,
          if (wordAff s_mid (List.ofFn w1)).1 = u then
            ((1 : ℝ) / 2 ^ (9 * W)) * ((piNum s_mid : ℝ) / (piNum u : ℝ)) *
              (∑ s_old : Fin 5, ∑ b : Fin 9 → Bool,
                revBlockStepProb s_mid s_old b *
                  f s_old ((wordAff s_mid (List.ofFn w1)).2.1 * (wordAff s_old (List.ofFn b)).2.1))
          else 0) =
        ∑ s_old : Fin 5, ∑ b : Fin 9 → Bool, ∑ w1 : Fin (9 * W) → Bool,
          ∑ s_mid : Fin 5,
            if s_mid = (wordAff s_old (List.ofFn b)).1 then
              if (wordAff s_mid (List.ofFn w1)).1 = u then
                ((1 : ℝ) / 2 ^ (9 * W)) * ((piNum s_mid : ℝ) / (piNum u : ℝ)) *
                  (((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum s_mid : ℝ)) *
                    f s_old ((wordAff s_mid (List.ofFn w1)).2.1 * (wordAff s_old (List.ofFn b)).2.1))
              else 0
            else 0 := by
      have hstep1 :
          (∑ s_mid : Fin 5, ∑ w1 : Fin (9 * W) → Bool,
            if (wordAff s_mid (List.ofFn w1)).1 = u then
              ((1 : ℝ) / 2 ^ (9 * W)) * ((piNum s_mid : ℝ) / (piNum u : ℝ)) *
                (∑ s_old : Fin 5, ∑ b : Fin 9 → Bool,
                  revBlockStepProb s_mid s_old b *
                    f s_old ((wordAff s_mid (List.ofFn w1)).2.1 * (wordAff s_old (List.ofFn b)).2.1))
            else 0) =
          ∑ s_mid : Fin 5, ∑ w1 : Fin (9 * W) → Bool, ∑ s_old : Fin 5, ∑ b : Fin 9 → Bool,
            if s_mid = (wordAff s_old (List.ofFn b)).1 then
              if (wordAff s_mid (List.ofFn w1)).1 = u then
                ((1 : ℝ) / 2 ^ (9 * W)) * ((piNum s_mid : ℝ) / (piNum u : ℝ)) *
                  (((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum s_mid : ℝ)) *
                    f s_old ((wordAff s_mid (List.ofFn w1)).2.1 * (wordAff s_old (List.ofFn b)).2.1))
              else 0
            else 0 := by
        apply Finset.sum_congr rfl; intro s_mid _
        apply Finset.sum_congr rfl; intro w1 _
        by_cases hu : (wordAff s_mid (List.ofFn w1)).1 = u
        · simp only [hu, ↓reduceIte, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s_old _
          apply Finset.sum_congr rfl; intro b _
          unfold revBlockStepProb
          by_cases heq : (wordAff s_old (List.ofFn b)).1 = s_mid
          · simp only [heq, ↓reduceIte]
          · have hne : s_mid ≠ (wordAff s_old (List.ofFn b)).1 := Ne.symm heq
            simp only [heq, hne, ↓reduceIte, zero_mul, mul_zero]
        · simp [hu]
      rw [hstep1]
      -- Permute the 4 finite sums `(s_mid, w1, s_old, b) -> (s_old, b, w1, s_mid)`
      trans (∑ s_mid : Fin 5, ∑ s_old : Fin 5, ∑ b : Fin 9 → Bool, ∑ w1 : Fin (9 * W) → Bool,
        if s_mid = (wordAff s_old (List.ofFn b)).1 then
          if (wordAff s_mid (List.ofFn w1)).1 = u then
            ((1 : ℝ) / 2 ^ (9 * W)) * ((piNum s_mid : ℝ) / (piNum u : ℝ)) *
              (((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum s_mid : ℝ)) *
                f s_old ((wordAff s_mid (List.ofFn w1)).2.1 * (wordAff s_old (List.ofFn b)).2.1))
          else 0
        else 0)
      · apply Finset.sum_congr rfl; intro s_mid _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s_old _
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s_old _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_comm]
    rw [hlhs_reord]
    apply Finset.sum_congr rfl; intro s_old _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro w1 _
    rw [Finset.sum_ite_eq' Finset.univ (wordAff s_old (List.ofFn b)).1]
    simp only [Finset.mem_univ, ↓reduceIte]

/-- **Block-chain Lemma 2.1 anti-concentration corollary:**
    For every `d : ℕ`, `u : Fin 5`, and `D : ℕ`,
    `Pr_rev(revBlockProd ω = D) ≤ 15645 / √(d + 1)`. -/
theorem revBlock_prod_atom_le (d : ℕ) (u : Fin 5) (D : ℕ) :
    (∑ ω : RevPath d, if revBlockProd ω = D then revBlockPathProb d u ω else 0) ≤
      15645 / Real.sqrt ((d : ℝ) + 1) := by
  have hbridge := revBlockPathProb_sum_eq_raw d u (fun _ A => if A = D then (1 : ℝ) else 0)
  have hlhs :
      (∑ ω : RevPath d, if revBlockProd ω = D then revBlockPathProb d u ω else 0) =
        ∑ ω : RevPath d, revBlockPathProb d u ω * (if revBlockProd ω = D then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
  have hrhs :
      (∑ s_old : Fin 5, ∑ w : Fin (9 * d) → Bool,
        if (wordAff s_old (List.ofFn w)).1 = u then
          ((1 : ℝ) / 2 ^ (9 * d)) * ((piNum s_old : ℝ) / (piNum u : ℝ)) *
            (if (wordAff s_old (List.ofFn w)).2.1 = D then (1 : ℝ) else 0)
        else 0) =
      revProdAtomProb (9 * d) u D := by
    unfold revProdAtomProb
    apply Finset.sum_congr rfl; intro s_old _
    apply Finset.sum_congr rfl; intro w _
    split_ifs <;> simp_all
  rw [hlhs, hbridge, hrhs]
  exact rev_block_prod_anti_conc d u D

/-- **Block-chain window product exceedance bound (from `rev_window_prod_exceed_le`):**
    For `9 * W ≤ 1.005 * M`, `Pr_rev(revBlockProd ω ≥ 2^(0.995 * M)) ≤ 18 * 2^(-0.0039 * M)`. -/
theorem revBlock_prod_exceed_le (W : ℕ) (u : Fin 5) (M : ℝ)
    (hW : ((9 * W : ℕ) : ℝ) ≤ (1005 / 1000 : ℝ) * M) :
    (∑ ω : RevPath W,
      if (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (revBlockProd ω : ℝ) then
        revBlockPathProb W u ω
      else 0) ≤
      18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * M) := by
  have hbridge := revBlockPathProb_sum_eq_raw W u
    (fun _ A => if (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (A : ℝ) then (1 : ℝ) else 0)
  have hlhs :
      (∑ ω : RevPath W,
        if (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (revBlockProd ω : ℝ) then
          revBlockPathProb W u ω
        else 0) =
      ∑ ω : RevPath W, revBlockPathProb W u ω *
        (if (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (revBlockProd ω : ℝ) then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
  rw [hlhs, hbridge]
  have hrhs :
      (∑ s_old : Fin 5, ∑ w : Fin (9 * W) → Bool,
        if (wordAff s_old (List.ofFn w)).1 = u then
          ((1 : ℝ) / 2 ^ (9 * W)) * ((piNum s_old : ℝ) / (piNum u : ℝ)) *
            (if (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ ((wordAff s_old (List.ofFn w)).2.1 : ℝ) then
              (1 : ℝ) else 0)
        else 0) =
      ∑ s_old : Fin 5, ∑ w : Fin (9 * W) → Bool,
        if (wordAff s_old (List.ofFn w)).1 = u ∧
            (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ ((wordAff s_old (List.ofFn w)).2.1 : ℝ) then
          ((1 : ℝ) / 2 ^ (9 * W)) * ((piNum s_old : ℝ) / (piNum u : ℝ))
        else 0 := by
    apply Finset.sum_congr rfl; intro s_old _
    apply Finset.sum_congr rfl; intro w _
    split_ifs <;> simp_all
  rw [hrhs]
  exact rev_window_prod_exceed_le (9 * W) u M hW

/-- **Block-chain slope-1 exceedance bound (from `Stage1Expectation.reversed_fractional_moment_le`):**
    For every `r : ℕ` and `u : Fin 5`,
    `Pr_rev(2^(9 * r) ≤ revBlockProd ω) ≤ 18 * (996423 / 1000000)^(9 * r)`. -/
theorem revBlock_slope_exceed_le (r : ℕ) (u : Fin 5) :
    (∑ ω : RevPath r, if 2 ^ (9 * r) ≤ revBlockProd ω then revBlockPathProb r u ω else 0) ≤
      18 * (996423 / 1000000 : ℝ) ^ (9 * r) := by
  have hbridge := revBlockPathProb_sum_eq_raw r u (fun _ A => if 2 ^ (9 * r) ≤ A then (1 : ℝ) else 0)
  have hlhs :
      (∑ ω : RevPath r, if 2 ^ (9 * r) ≤ revBlockProd ω then revBlockPathProb r u ω else 0) =
        ∑ ω : RevPath r, revBlockPathProb r u ω *
          (if 2 ^ (9 * r) ≤ revBlockProd ω then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
  rw [hlhs, hbridge]
  have hmarkov :
      (∑ s_old : Fin 5, ∑ w : Fin (9 * r) → Bool,
        if (wordAff s_old (List.ofFn w)).1 = u then
          ((1 : ℝ) / 2 ^ (9 * r)) * ((piNum s_old : ℝ) / (piNum u : ℝ)) *
            (if 2 ^ (9 * r) ≤ (wordAff s_old (List.ofFn w)).2.1 then (1 : ℝ) else 0)
        else 0) ≤
      revFractionalMoment (9 * r) u := by
    unfold revFractionalMoment
    apply Finset.sum_le_sum; intro s_old _
    apply Finset.sum_le_sum; intro w _
    split_ifs with hu hA
    · have hA_ge : (1 : ℝ) ≤ ((wordAff s_old (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ (9 * r) := by
        rw [one_le_div (by positivity)]
        exact_mod_cast hA
      have hrpow_ge : (1 : ℝ) ≤ (((wordAff s_old (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ (9 * r)) ^
          (11 / 100 : ℝ) :=
        Real.one_le_rpow hA_ge (by norm_num)
      exact mul_le_mul_of_nonneg_left hrpow_ge (by positivity)
    · rw [mul_zero]; positivity
    · exact le_rfl
  have hmom := reversed_fractional_moment_le (9 * r) u
  have hC18 : (15 : ℝ) * (1000000 / 837748 : ℝ) ≤ 18 := by norm_num
  exact hmarkov.trans (hmom.trans (mul_le_mul_of_nonneg_right hC18 (by positivity)))

/-! ## 3. Centered Phase Trajectory `phaseSeq`, Carry Dynamics, and Exit Classification -/

/-- Centered residue modulo `Q` in `[-(Q/2), Q/2)` (`2 * |centerMod Q x| < Q` for odd `Q`). -/
def centerMod (Q : ℕ) (x : ℤ) : ℤ :=
  let r := x % (Q : ℤ)
  if 2 * r < (Q : ℤ) then r else r - (Q : ℤ)

lemma centerMod_modEq (Q : ℕ) (x : ℤ) : centerMod Q x ≡ x [ZMOD (Q : ℤ)] := by
  unfold centerMod
  dsimp only
  split_ifs
  · exact Int.mod_modEq x (Q : ℤ)
  · have h1 : x % (Q : ℤ) - (Q : ℤ) ≡ x % (Q : ℤ) [ZMOD (Q : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨1, by ring⟩
    exact h1.trans (Int.mod_modEq x (Q : ℤ))

lemma two_mul_abs_centerMod_lt {Q : ℕ} (hQ : Odd Q) (x : ℤ) :
    2 * |centerMod Q x| < (Q : ℤ) := by
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := by rcases hQ with ⟨k, rfl⟩; omega
  have hr_nn : 0 ≤ x % (Q : ℤ) := Int.emod_nonneg x hQ_pos.ne'
  have hr_lt : x % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos x hQ_pos
  unfold centerMod
  dsimp only
  split_ifs with h
  · rw [abs_of_nonneg hr_nn]; exact h
  · rw [abs_of_neg (by omega)]
    rcases hQ with ⟨k, rfl⟩
    omega

lemma centerMod_eq_of_modEq {Q : ℕ} (hQ : Odd Q) {x y : ℤ}
    (hmod : y ≡ x [ZMOD (Q : ℤ)]) (hy : 2 * |y| < (Q : ℤ)) :
    y = centerMod Q x := by
  have hdiff : y ≡ centerMod Q x [ZMOD (Q : ℤ)] := hmod.trans (centerMod_modEq Q x).symm
  rcases Int.modEq_iff_dvd.mp hdiff.symm with ⟨k, hk⟩
  have hc := two_mul_abs_centerMod_lt hQ x
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := by rcases hQ with ⟨m, rfl⟩; omega
  have hk0 : k = 0 := by
    by_contra hkne
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
    have habs : (Q : ℤ) ≤ |y - centerMod Q x| := by
      rw [hk, abs_mul, abs_of_nonneg hQ_pos.le]
      exact le_mul_of_one_le_right hQ_pos.le h1
    have htri := abs_sub y (centerMod Q x)
    linarith
  rw [hk0, mul_zero] at hk
  linarith

lemma distToInt_div_eq_centerMod {Q : ℕ} (hQ : Odd Q) (x : ℤ) :
    distToInt ((x : ℝ) / (Q : ℝ)) = |(centerMod Q x : ℝ)| / (Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by rcases hQ with ⟨k, rfl⟩; positivity
  rcases Int.modEq_iff_dvd.mp (centerMod_modEq Q x) with ⟨k, hk⟩
  have hx : (x : ℝ) / (Q : ℝ) = (centerMod Q x : ℝ) / (Q : ℝ) + (k : ℝ) := by
    have h1 : (x : ℤ) = centerMod Q x + (Q : ℤ) * k := by linarith
    have h1R : (x : ℝ) = (centerMod Q x : ℝ) + (Q : ℝ) * (k : ℝ) := by exact_mod_cast h1
    rw [h1R, add_div, mul_div_cancel_left₀ _ hQ_pos.ne']
  rw [hx, distToInt_add_int]
  have hlt : |(centerMod Q x : ℝ) / (Q : ℝ)| < 1 / 2 := by
    rw [abs_div, abs_of_pos hQ_pos, div_lt_div_iff₀ hQ_pos (by norm_num)]
    have hZ := two_mul_abs_centerMod_lt hQ x
    have hR : 2 * |(centerMod Q x : ℝ)| < (Q : ℝ) := by
      have hcast : ((2 * |centerMod Q x| : ℤ) : ℝ) < ((Q : ℤ) : ℝ) := by exact_mod_cast hZ
      simpa [Int.cast_abs] using hcast
    linarith
  have hround0 : round ((centerMod Q x : ℝ) / (Q : ℝ)) = 0 := by
    have habs := abs_lt.mp hlt
    rw [round_eq_zero_iff]
    constructor <;> linarith
  unfold distToInt
  rw [hround0, Int.cast_zero, sub_zero, abs_div, abs_of_pos hQ_pos]

/-- Explicit Bézout modular inverse of `2^9` modulo any odd `Q : ℕ`. -/
def inv2Pow9 (Q : ℕ) : ℤ :=
  Nat.gcdA (2 ^ 9) Q

lemma two_pow_nine_mul_inv2Pow9_modEq {Q : ℕ} (hQ : Odd Q) :
    (2 ^ 9 : ℤ) * inv2Pow9 Q ≡ 1 [ZMOD (Q : ℤ)] := by
  have hcop : Nat.Coprime (2 ^ 9) Q :=
    (Nat.coprime_two_left.mpr hQ).pow_left 9
  have hbez := Nat.gcd_eq_gcd_ab (2 ^ 9) Q
  rw [hcop.gcd_eq_one] at hbez
  rw [Int.modEq_iff_dvd]
  refine ⟨Nat.gcdB (2 ^ 9) Q, ?_⟩
  unfold inv2Pow9
  have h512 : (2 ^ 9 : ℕ) = 512 := by decide
  rw [h512] at hbez ⊢
  push_cast at hbez ⊢
  linarith

/-- Exact centered phase sequence modulo `Q` generated by block multipliers `A : ℕ → ℕ`. -/
def phaseSeq (Q : ℕ) (inv2Q : ℤ) (a₀ : ℤ) (A : ℕ → ℕ) : ℕ → ℤ
  | 0 => centerMod Q a₀
  | i + 1 => centerMod Q (inv2Q * (A i : ℤ) * phaseSeq Q inv2Q a₀ A i)

/-- Large-phase predicate `|a| * E_INV ≥ Q` (`‖a / Q‖ ≥ 1 / E_INV`). -/
def isLargePhase (Q : ℕ) (a : ℤ) : Bool :=
  decide ((Q : ℤ) ≤ |a| * (E_INV : ℤ))

/-- Number of large phases among blocks `0, ..., W - 1`. -/
def largePhaseCount (W Q : ℕ) (inv2Q : ℤ) (a₀ : ℤ) (A : ℕ → ℕ) : ℕ :=
  ((Finset.range W).filter (fun i => isLargePhase Q (phaseSeq Q inv2Q a₀ A i) = true)).card

lemma phaseSeq_congr (Q : ℕ) (inv2Q : ℤ) (a₀ : ℤ) {A₁ A₂ : ℕ → ℕ} {k : ℕ}
    (h : ∀ i < k, A₁ i = A₂ i) :
    phaseSeq Q inv2Q a₀ A₁ k = phaseSeq Q inv2Q a₀ A₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [phaseSeq]
    rw [h k (Nat.lt_succ_self k), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

lemma centerMod_idem {Q : ℕ} (hQ : Odd Q) (x : ℤ) :
    centerMod Q (centerMod Q x) = centerMod Q x :=
  (centerMod_eq_of_modEq hQ (Int.ModEq.refl _) (two_mul_abs_centerMod_lt hQ x)).symm

lemma phaseSeq_shift {Q : ℕ} (hQ : Odd Q) (inv2Q : ℤ) (a₀ : ℤ) (A : ℕ → ℕ) (t r : ℕ) :
    phaseSeq Q inv2Q a₀ A (t + r) =
      phaseSeq Q inv2Q (phaseSeq Q inv2Q a₀ A t) (fun i => A (t + i)) r := by
  induction r with
  | zero =>
    simp only [Nat.add_zero, phaseSeq]
    cases t with
    | zero => exact (centerMod_idem hQ a₀).symm
    | succ t => exact (centerMod_idem hQ _).symm
  | succ r ih =>
    rw [Nat.add_succ]
    simp only [phaseSeq]
    rw [ih]

/-- Exact carry equation (2.1) satisfied by `phaseSeq` at every step `i`. -/
lemma phaseSeq_carry_step (Q : ℕ) (inv2Q : ℤ)
    (hinv : (2 ^ 9 : ℤ) * inv2Q ≡ 1 [ZMOD (Q : ℤ)])
    (a₀ : ℤ) (A : ℕ → ℕ) (i : ℕ) :
    ∃ j_i : ℤ,
      2 ^ 9 * phaseSeq Q inv2Q a₀ A (i + 1) =
        (A i : ℤ) * phaseSeq Q inv2Q a₀ A i + (Q : ℤ) * j_i := by
  have h1 : phaseSeq Q inv2Q a₀ A (i + 1) ≡
      inv2Q * (A i : ℤ) * phaseSeq Q inv2Q a₀ A i [ZMOD (Q : ℤ)] :=
    centerMod_modEq Q _
  have h2 : (2 ^ 9 : ℤ) * phaseSeq Q inv2Q a₀ A (i + 1) ≡
      (2 ^ 9 : ℤ) * (inv2Q * (A i : ℤ) * phaseSeq Q inv2Q a₀ A i) [ZMOD (Q : ℤ)] :=
    h1.mul_left _
  have h3 : (2 ^ 9 : ℤ) * (inv2Q * (A i : ℤ) * phaseSeq Q inv2Q a₀ A i) ≡
      (A i : ℤ) * phaseSeq Q inv2Q a₀ A i [ZMOD (Q : ℤ)] := by
    have hrew : (2 ^ 9 : ℤ) * (inv2Q * (A i : ℤ) * phaseSeq Q inv2Q a₀ A i) =
        ((2 ^ 9 : ℤ) * inv2Q) * ((A i : ℤ) * phaseSeq Q inv2Q a₀ A i) := by ring
    rw [hrew]
    simpa using hinv.mul_right ((A i : ℤ) * phaseSeq Q inv2Q a₀ A i)
  rcases Int.modEq_iff_dvd.mp (h2.trans h3).symm with ⟨j_i, hj⟩
  exact ⟨j_i, by linarith⟩

/-- Iterated modular relation `2^(9 * i) * a_i ≡ (∏_{k < i} A_k) * a₀ [ZMOD Q]`. -/
lemma phaseSeq_modEq_prod (Q : ℕ) (inv2Q : ℤ)
    (hinv : (2 ^ 9 : ℤ) * inv2Q ≡ 1 [ZMOD (Q : ℤ)])
    (a₀ : ℤ) (A : ℕ → ℕ) (i : ℕ) :
    (2 ^ (9 * i) : ℤ) * phaseSeq Q inv2Q a₀ A i ≡
      (∏ k ∈ Finset.range i, (A k : ℤ)) * a₀ [ZMOD (Q : ℤ)] := by
  induction i with
  | zero =>
    simpa [phaseSeq] using centerMod_modEq Q a₀
  | succ i ih =>
    rcases phaseSeq_carry_step Q inv2Q hinv a₀ A i with ⟨j_i, hj⟩
    have hstep : (2 ^ 9 : ℤ) * phaseSeq Q inv2Q a₀ A (i + 1) ≡
        (A i : ℤ) * phaseSeq Q inv2Q a₀ A i [ZMOD (Q : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-j_i, by linarith⟩
    have hmul := hstep.mul_left (2 ^ (9 * i) : ℤ)
    have hrew1 : (2 ^ (9 * i) : ℤ) * ((2 ^ 9 : ℤ) * phaseSeq Q inv2Q a₀ A (i + 1)) =
        (2 ^ (9 * (i + 1)) : ℤ) * phaseSeq Q inv2Q a₀ A (i + 1) := by
      rw [Nat.mul_succ, pow_add]; ring
    have hrew2 : (2 ^ (9 * i) : ℤ) * ((A i : ℤ) * phaseSeq Q inv2Q a₀ A i) =
        (A i : ℤ) * ((2 ^ (9 * i) : ℤ) * phaseSeq Q inv2Q a₀ A i) := by ring
    rw [hrew1, hrew2] at hmul
    have hprod := ih.mul_left (A i : ℤ)
    have hrew3 : (A i : ℤ) * ((∏ k ∈ Finset.range i, (A k : ℤ)) * a₀) =
        (∏ k ∈ Finset.range (i + 1), (A k : ℤ)) * a₀ := by
      rw [Finset.prod_range_succ]; ring
    rw [hrew3] at hprod
    exact hmul.trans hprod

/-- If `a₀` is coprime to odd `Q` and `0 < ∏_{k < i} A_k < Q`, then `phaseSeq ... i ≠ 0`. -/
theorem phaseSeq_ne_zero_of_prod_lt {Q : ℕ} (inv2Q : ℤ)
    (hinv : (2 ^ 9 : ℤ) * inv2Q ≡ 1 [ZMOD (Q : ℤ)])
    (a₀ : ℤ) (hcop : Nat.Coprime a₀.natAbs Q) (A : ℕ → ℕ) (i : ℕ)
    (hpos : 0 < ∏ k ∈ Finset.range i, A k)
    (hlt : (∏ k ∈ Finset.range i, A k) < Q) :
    phaseSeq Q inv2Q a₀ A i ≠ 0 := by
  intro hzero
  have hmod := phaseSeq_modEq_prod Q inv2Q hinv a₀ A i
  rw [hzero, mul_zero] at hmod
  have hdvdZ : (Q : ℤ) ∣ (∏ k ∈ Finset.range i, (A k : ℤ)) * a₀ := by
    rcases Int.modEq_iff_dvd.mp hmod with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  have hcast : (∏ k ∈ Finset.range i, (A k : ℤ)) = ((∏ k ∈ Finset.range i, A k : ℕ) : ℤ) := by
    simp
  rw [hcast] at hdvdZ
  have hdvdN : Q ∣ (∏ k ∈ Finset.range i, A k) * a₀.natAbs := by
    rcases hdvdZ with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have h := congrArg Int.natAbs hk
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
    exact h
  have hdvdP : Q ∣ ∏ k ∈ Finset.range i, A k := hcop.symm.dvd_of_dvd_mul_right hdvdN
  have hle := Nat.le_of_dvd hpos hdvdP
  omega

/-- Every small-phase run `[k, k + r]` with `a_k ≠ 0` satisfies `2^(9 * r) < Q`. -/
theorem small_run_two_pow_lt {Q : ℕ} (hQ : Odd Q) (inv2Q : ℤ)
    (hinv : (2 ^ 9 : ℤ) * inv2Q ≡ 1 [ZMOD (Q : ℤ)])
    (a₀ : ℤ) (A : ℕ → ℕ) (k r : ℕ)
    (hOdd : ∀ t < r, Odd (A (k + t)))
    (hAle : ∀ t < r, A (k + t) ≤ 9 ^ 9)
    (hsmall : ∀ t ≤ r, isLargePhase Q (phaseSeq Q inv2Q a₀ A (k + t)) = false)
    (hne : phaseSeq Q inv2Q a₀ A k ≠ 0) :
    2 ^ (9 * r) < Q := by
  have hstep : ∀ t < r,
      2 ^ 9 * phaseSeq Q inv2Q a₀ A (k + (t + 1)) =
        (A (k + t) : ℤ) * phaseSeq Q inv2Q a₀ A (k + t) := by
    intro t ht
    rcases phaseSeq_carry_step Q inv2Q hinv a₀ A (k + t) with ⟨j_t, hjt⟩
    have hs1 : |phaseSeq Q inv2Q a₀ A (k + t)| * (E_INV : ℤ) < (Q : ℤ) := by
      have h := hsmall t (Nat.le_of_lt ht)
      simp only [isLargePhase, decide_eq_false_iff_not, not_le] at h
      exact h
    have hs2 : |phaseSeq Q inv2Q a₀ A (k + (t + 1))| * (E_INV : ℤ) < (Q : ℤ) := by
      have h := hsmall (t + 1) ht
      simp only [isLargePhase, decide_eq_false_iff_not, not_le] at h
      exact h
    exact (small_run_zero_carry Q (A (k + t)) _ _ j_t (hAle t ht) hjt hs1 hs2).2
  have hdvd := (small_run_two_pow_dvd r (fun t => A (k + t))
    (fun t => phaseSeq Q inv2Q a₀ A (k + t)) hOdd hstep).2
  simp only [Nat.add_zero] at hdvd
  have hpos : 0 < (phaseSeq Q inv2Q a₀ A k).natAbs := Int.natAbs_pos.mpr hne
  have hdvdN : 2 ^ (9 * r) ∣ (phaseSeq Q inv2Q a₀ A k).natAbs := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q.natAbs, ?_⟩
    have h := congrArg Int.natAbs hq
    simpa [Int.natAbs_mul] using h
  have hle_abs : 2 ^ (9 * r) ≤ (phaseSeq Q inv2Q a₀ A k).natAbs := Nat.le_of_dvd hpos hdvdN
  have hcent : 2 * |phaseSeq Q inv2Q a₀ A k| < (Q : ℤ) := by
    cases k with
    | zero => exact two_mul_abs_centerMod_lt hQ _
    | succ k => exact two_mul_abs_centerMod_lt hQ _
  have hcentN : 2 * (phaseSeq Q inv2Q a₀ A k).natAbs < Q := by
    have h : ((2 * (phaseSeq Q inv2Q a₀ A k).natAbs : ℕ) : ℤ) < (Q : ℤ) := by
      simpa [Int.natCast_natAbs] using hcent
    exact_mod_cast h
  omega

/-- **Early real-slope exit:** If a small run starting at `τ` (`a_τ ≠ 0`) exits at `i₁ + 1`
    STRICTLY before its dyadic exit time (`i₁ - τ < v_2(a_τ) / 9`), then the odd product
    from `τ` through `i₁` strictly exceeds `2^(9 * (i₁ + 1 - τ))`. -/
theorem early_real_slope_exit {Q : ℕ} (hQ : Odd Q) (inv2Q : ℤ)
    (hinv : (2 ^ 9 : ℤ) * inv2Q ≡ 1 [ZMOD (Q : ℤ)])
    (a₀ : ℤ) (A : ℕ → ℕ) (tau i1 : ℕ)
    (hle : tau ≤ i1)
    (hOdd : ∀ t ≤ i1 - tau, Odd (A (tau + t)))
    (hAle : ∀ t ≤ i1 - tau, A (tau + t) ≤ 9 ^ 9)
    (hsmall : ∀ t ≤ i1 - tau, isLargePhase Q (phaseSeq Q inv2Q a₀ A (tau + t)) = false)
    (hbig : isLargePhase Q (phaseSeq Q inv2Q a₀ A (i1 + 1)) = true)
    (hne : phaseSeq Q inv2Q a₀ A tau ≠ 0)
    (hearly : i1 - tau < (phaseSeq Q inv2Q a₀ A tau).natAbs.factorization 2 / 9) :
    2 ^ (9 * (i1 + 1 - tau)) < ∏ t ∈ Finset.range (i1 + 1 - tau), A (tau + t) := by
  set r := i1 - tau
  -- First `r` steps inside `[tau, i1]` are carry-free
  have hstep_in : ∀ t < r,
      2 ^ 9 * phaseSeq Q inv2Q a₀ A (tau + (t + 1)) =
        (A (tau + t) : ℤ) * phaseSeq Q inv2Q a₀ A (tau + t) := by
    intro t ht
    rcases phaseSeq_carry_step Q inv2Q hinv a₀ A (tau + t) with ⟨j_t, hjt⟩
    have hs1 : |phaseSeq Q inv2Q a₀ A (tau + t)| * (E_INV : ℤ) < (Q : ℤ) := by
      have h := hsmall t (Nat.le_of_lt ht)
      simp only [isLargePhase, decide_eq_false_iff_not, not_le] at h; exact h
    have hs2 : |phaseSeq Q inv2Q a₀ A (tau + (t + 1))| * (E_INV : ℤ) < (Q : ℤ) := by
      have h := hsmall (t + 1) ht
      simp only [isLargePhase, decide_eq_false_iff_not, not_le] at h; exact h
    exact (small_run_zero_carry Q (A (tau + t)) _ _ j_t (hAle t (Nat.le_of_lt ht)) hjt hs1 hs2).2
  have hprod_r := (small_run_two_pow_dvd r (fun t => A (tau + t))
    (fun t => phaseSeq Q inv2Q a₀ A (tau + t))
    (fun t ht => hOdd t (Nat.le_of_lt ht)) hstep_in).1
  simp only [Nat.add_zero] at hprod_r
  -- Since `9 * (r + 1) ≤ v_2(a_tau)`, `2^9` divides `a_{tau + r} = a_{i1}`
  have hdvd_tau : (2 ^ (9 * (r + 1)) : ℤ) ∣ phaseSeq Q inv2Q a₀ A tau := by
    have hpow_le : 9 * (r + 1) ≤ (phaseSeq Q inv2Q a₀ A tau).natAbs.factorization 2 := by omega
    have h1 : 2 ^ (9 * (r + 1)) ∣ (phaseSeq Q inv2Q a₀ A tau).natAbs :=
      dvd_trans (Nat.pow_dvd_pow 2 hpow_le) (Nat.ordProj_dvd _ 2)
    rcases h1 with ⟨q, hq⟩
    have hdvd_abs : (2 ^ (9 * (r + 1)) : ℤ) ∣ |phaseSeq Q inv2Q a₀ A tau| := by
      refine ⟨q, ?_⟩
      have hcast : ((phaseSeq Q inv2Q a₀ A tau).natAbs : ℤ) = (2 ^ (9 * (r + 1)) : ℤ) * (q : ℤ) := by
        exact_mod_cast hq
      rwa [Int.natCast_natAbs] at hcast
    rcases abs_cases (phaseSeq Q inv2Q a₀ A tau) with ⟨h, _⟩ | ⟨h, _⟩
    · rwa [h] at hdvd_abs
    · rw [h] at hdvd_abs; exact dvd_neg.mp hdvd_abs
  have hdvd_i1 : (2 ^ 9 : ℤ) ∣ phaseSeq Q inv2Q a₀ A (tau + r) := by
    have h1 : (2 ^ (9 * (r + 1)) : ℤ) ∣
        (∏ t ∈ Finset.range r, (A (tau + t) : ℤ)) * phaseSeq Q inv2Q a₀ A tau :=
      dvd_mul_of_dvd_right hdvd_tau _
    rw [← hprod_r] at h1
    rcases h1 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmul : (2 ^ (9 * r) : ℤ) * phaseSeq Q inv2Q a₀ A (tau + r) =
        (2 ^ (9 * r) : ℤ) * ((2 ^ 9 : ℤ) * q) := by
      rw [hq, Nat.mul_succ, pow_add]; ring
    exact mul_left_cancel₀ (by positivity : (2 ^ (9 * r) : ℤ) ≠ 0) hmul
  -- Thus the exit step `i1 -> i1 + 1` is ALSO carry-free (`|A_{i1} * q| < Q/2`)
  rcases hdvd_i1 with ⟨q, hq⟩
  have hstep_exit :
      2 ^ 9 * phaseSeq Q inv2Q a₀ A (tau + r + 1) =
        (A (tau + r) : ℤ) * phaseSeq Q inv2Q a₀ A (tau + r) := by
    have hmod_q : (A (tau + r) : ℤ) * q ≡
        inv2Q * (A (tau + r) : ℤ) * phaseSeq Q inv2Q a₀ A (tau + r) [ZMOD (Q : ℤ)] := by
      rw [hq]
      have hrew : inv2Q * (A (tau + r) : ℤ) * (2 ^ 9 * q) =
          ((2 ^ 9 : ℤ) * inv2Q) * ((A (tau + r) : ℤ) * q) := by ring
      rw [hrew]
      simpa using (hinv.symm.mul_right ((A (tau + r) : ℤ) * q))
    have hsmall_i1 : |phaseSeq Q inv2Q a₀ A (tau + r)| * (E_INV : ℤ) < (Q : ℤ) := by
      have h := hsmall r le_rfl
      simp only [isLargePhase, decide_eq_false_iff_not, not_le] at h; exact h
    have hq_small : 2 * |(A (tau + r) : ℤ) * q| < (Q : ℤ) := by
      have hA_le : (A (tau + r) : ℤ) ≤ 9 ^ 9 := by exact_mod_cast hAle r le_rfl
      have hq_abs : 2 ^ 9 * |q| = |phaseSeq Q inv2Q a₀ A (tau + r)| := by
        rw [hq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2 ^ 9)]
      have h1 : |(A (tau + r) : ℤ) * q| ≤ 9 ^ 9 * |q| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul_of_nonneg_right hA_le (abs_nonneg q)
      have hE : (4 * 9 ^ 9 : ℤ) ≤ (E_INV : ℤ) := by norm_num [E_INV]
      nlinarith [abs_nonneg q]
    have heq_next : (A (tau + r) : ℤ) * q = phaseSeq Q inv2Q a₀ A (tau + r + 1) :=
      centerMod_eq_of_modEq hQ hmod_q hq_small
    rw [← heq_next, hq]; ring
  -- Combine all `r + 1` carry-free steps
  have hprod_all :
      2 ^ (9 * (r + 1)) * phaseSeq Q inv2Q a₀ A (tau + r + 1) =
        (∏ t ∈ Finset.range (r + 1), (A (tau + t) : ℤ)) * phaseSeq Q inv2Q a₀ A tau := by
    rw [Finset.prod_range_succ]
    calc
      2 ^ (9 * (r + 1)) * phaseSeq Q inv2Q a₀ A (tau + r + 1)
          = 2 ^ (9 * r) * (2 ^ 9 * phaseSeq Q inv2Q a₀ A (tau + r + 1)) := by
              rw [Nat.mul_succ, pow_add]; ring
      _ = 2 ^ (9 * r) * ((A (tau + r) : ℤ) * phaseSeq Q inv2Q a₀ A (tau + r)) := by
            rw [hstep_exit]
      _ = (A (tau + r) : ℤ) * (2 ^ (9 * r) * phaseSeq Q inv2Q a₀ A (tau + r)) := by ring
      _ = (A (tau + r) : ℤ) * ((∏ t ∈ Finset.range r, (A (tau + t) : ℤ)) *
            phaseSeq Q inv2Q a₀ A tau) := by rw [hprod_r]
      _ = (∏ t ∈ Finset.range r, (A (tau + t) : ℤ)) * (A (tau + r) : ℤ) *
            phaseSeq Q inv2Q a₀ A tau := by ring
  -- Compare `|a_{i1 + 1}| > |a_tau| > 0`
  have htau_small : |phaseSeq Q inv2Q a₀ A tau| * (E_INV : ℤ) < (Q : ℤ) := by
    have h := hsmall 0 (Nat.zero_le _)
    simp only [Nat.add_zero, isLargePhase, decide_eq_false_iff_not, not_le] at h; exact h
  have hnext_big : (Q : ℤ) ≤ |phaseSeq Q inv2Q a₀ A (tau + r + 1)| * (E_INV : ℤ) := by
    have hrew : tau + r + 1 = i1 + 1 := by omega
    rw [hrew]
    simpa [isLargePhase] using hbig
  have habs_lt : |phaseSeq Q inv2Q a₀ A tau| < |phaseSeq Q inv2Q a₀ A (tau + r + 1)| := by
    have hE_pos : (0 : ℤ) < (E_INV : ℤ) := by norm_num [E_INV]
    nlinarith
  have htau_pos : 0 < |phaseSeq Q inv2Q a₀ A tau| := abs_pos.mpr hne
  have hprod_cast :
      (∏ t ∈ Finset.range (r + 1), (A (tau + t) : ℤ)) =
        ((∏ t ∈ Finset.range (r + 1), A (tau + t) : ℕ) : ℤ) := by simp
  have habs_eq :
      (2 ^ (9 * (r + 1)) : ℤ) * |phaseSeq Q inv2Q a₀ A (tau + r + 1)| =
        ((∏ t ∈ Finset.range (r + 1), A (tau + t) : ℕ) : ℤ) * |phaseSeq Q inv2Q a₀ A tau| := by
    have h := congrArg abs hprod_all
    rw [hprod_cast, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (Int.natCast_nonneg _)] at h
    exact h
  have hlt_Z : (2 ^ (9 * (r + 1)) : ℤ) < ((∏ t ∈ Finset.range (r + 1), A (tau + t) : ℕ) : ℤ) := by
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) (9 * (r + 1))]
  have hrew : i1 + 1 - tau = r + 1 := by omega
  rw [hrew]
  exact_mod_cast hlt_Z

/-! ## 4. Deterministic Multi-Scale Run-Length Pigeonhole -/

/-- Start indices of maximal contiguous small-phase runs inside `[0, W)`. -/
def runStarts (isLarge : ℕ → Bool) (W : ℕ) : Finset ℕ :=
  (Finset.range W).filter (fun a => isLarge a = false ∧ (a = 0 ∨ isLarge (a - 1) = true))

/-- Auxiliary recursion computing the maximal small-phase run length starting at `a`
    with remaining budget `rem`. -/
def runLenAux (isLarge : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | a, rem + 1 => if isLarge a = false then 1 + runLenAux isLarge (a + 1) rem else 0

/-- Maximal contiguous small-phase run length starting at `a` inside `[0, W)`. -/
def runLen (isLarge : ℕ → Bool) (W a : ℕ) : ℕ :=
  runLenAux isLarge a (W - a)

lemma runLenAux_le (isLarge : ℕ → Bool) (a rem : ℕ) : runLenAux isLarge a rem ≤ rem := by
  induction rem generalizing a with
  | zero => simp [runLenAux]
  | succ rem ih =>
    simp only [runLenAux]
    split_ifs
    · have := ih (a + 1); omega
    · omega

lemma runLenAux_small (isLarge : ℕ → Bool) (a rem : ℕ) :
    ∀ k < runLenAux isLarge a rem, isLarge (a + k) = false := by
  induction rem generalizing a with
  | zero => simp [runLenAux]
  | succ rem ih =>
    intro k hk
    simp only [runLenAux] at hk
    split_ifs at hk with ha
    · cases k with
      | zero => simpa using ha
      | succ k =>
        have h1 := ih (a + 1) k (by omega)
        have hrew : a + 1 + k = a + (k + 1) := by omega
        rwa [hrew] at h1
    · omega

lemma runLenAux_end (isLarge : ℕ → Bool) (a rem : ℕ) :
    runLenAux isLarge a rem = rem ∨ isLarge (a + runLenAux isLarge a rem) = true := by
  induction rem generalizing a with
  | zero => left; rfl
  | succ rem ih =>
    simp only [runLenAux]
    split_ifs with ha
    · rcases ih (a + 1) with h1 | h2
      · left; omega
      · right
        have hrew : a + (1 + runLenAux isLarge (a + 1) rem) = a + 1 + runLenAux isLarge (a + 1) rem := by
          omega
        rwa [hrew]
    · right
      simpa using Bool.eq_true_of_not_eq_false ha

lemma runLen_add_le (isLarge : ℕ → Bool) (W a : ℕ) (ha : a ≤ W) :
    a + runLen isLarge W a ≤ W := by
  have := runLenAux_le isLarge a (W - a)
  unfold runLen; omega

lemma runLen_small (isLarge : ℕ → Bool) (W a : ℕ) :
    ∀ k < runLen isLarge W a, isLarge (a + k) = false :=
  runLenAux_small isLarge a (W - a)

lemma runLen_end (isLarge : ℕ → Bool) (W a : ℕ) (ha : a ≤ W) :
    a + runLen isLarge W a = W ∨ isLarge (a + runLen isLarge W a) = true := by
  rcases runLenAux_end isLarge a (W - a) with h1 | h2
  · left; unfold runLen; omega
  · right; exact h2

lemma runStarts_card_le (isLarge : ℕ → Bool) (W : ℕ) :
    (runStarts isLarge W).card ≤
      ((Finset.range W).filter (fun i => isLarge i = true)).card + 1 := by
  set L := (Finset.range W).filter (fun i => isLarge i = true)
  set R := runStarts isLarge W
  have hsub : (R.erase 0).image (fun a => a - 1) ⊆ L := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have haR := Finset.mem_filter.mp (Finset.mem_erase.mp ha).2
    have haW : a < W := Finset.mem_range.mp haR.1
    have hprev : isLarge (a - 1) = true := haR.2.2.resolve_left ha0
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprev⟩
  have hinj : Set.InjOn (fun a => a - 1) (R.erase 0 : Set ℕ) := by
    intro a ha b hb hab
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    dsimp only at hab
    omega
  have hcard_erase : (R.erase 0).card ≤ L.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  by_cases h0 : 0 ∈ R
  · have h := Finset.card_erase_add_one h0
    omega
  · rw [Finset.erase_eq_of_notMem h0] at hcard_erase
    omega

/-- Every small index `i < W` belongs to `[a, a + runLen a)` for a unique `a ∈ runStarts`. -/
lemma mem_run_of_small (isLarge : ℕ → Bool) (W i : ℕ) (hiW : i < W) (hsmall : isLarge i = false) :
    ∃ a ∈ runStarts isLarge W, a ≤ i ∧ i < a + runLen isLarge W a := by
  induction i with
  | zero =>
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiW, hsmall, Or.inl rfl⟩, le_rfl, ?_⟩
    have hpos : 0 < runLen isLarge W 0 := by
      unfold runLen
      have hW : W - 0 = (W - 1) + 1 := by omega
      rw [hW]; simp [runLenAux, hsmall]
    omega
  | succ i ih =>
    by_cases hprev : isLarge i = true
    · refine ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiW, hsmall,
          Or.inr (by simpa using hprev)⟩, le_rfl, ?_⟩
      have hpos : 0 < runLen isLarge W (i + 1) := by
        unfold runLen
        have hW : W - (i + 1) = (W - (i + 2)) + 1 := by omega
        rw [hW]; simp [runLenAux, hsmall]
      omega
    · have hprev_f : isLarge i = false := Bool.eq_false_iff.mpr hprev
      rcases ih (by omega) hprev_f with ⟨a, haR, hale, hilt⟩
      refine ⟨a, haR, by omega, ?_⟩
      by_contra hge
      have heq : a + runLen isLarge W a = i + 1 := by omega
      have haW : a ≤ W := (Finset.mem_range.mp (Finset.mem_filter.mp haR).1).le
      rcases runLen_end isLarge W a haW with hend | hbig
      · omega
      · rw [heq] at hbig
        simp [hsmall] at hbig

lemma runs_disjoint (isLarge : ℕ → Bool) (W : ℕ) {a b : ℕ}
    (ha : a ∈ runStarts isLarge W) (hb : b ∈ runStarts isLarge W) (hne : a ≠ b) :
    Disjoint (Finset.Ico a (a + runLen isLarge W a)) (Finset.Ico b (b + runLen isLarge W b)) := by
  rw [Finset.disjoint_left]
  intro k hka hkb
  simp only [Finset.mem_Ico] at hka hkb
  have hcase : ∀ {x y : ℕ}, x ∈ runStarts isLarge W → y ∈ runStarts isLarge W →
      x < y → k < x + runLen isLarge W x → y ≤ k → False := by
    intro x y _ hy hxy hkx hyk
    have hy_prev : isLarge (y - 1) = true :=
      (Finset.mem_filter.mp hy).2.2.resolve_left (by omega)
    have hsm := runLen_small isLarge W x (y - 1 - x) (by omega)
    have hrew : x + (y - 1 - x) = y - 1 := by omega
    rw [hrew] at hsm
    simp [hy_prev] at hsm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcase ha hb hlt hka.2 hkb.1
  · exact hcase hb ha hgt hkb.2 hka.1

lemma sum_runLen_add_large_eq (isLarge : ℕ → Bool) (W : ℕ) :
    (∑ a ∈ runStarts isLarge W, runLen isLarge W a) +
      ((Finset.range W).filter (fun i => isLarge i = true)).card = W := by
  set S_sm := (Finset.range W).filter (fun i => isLarge i = false)
  have hbiUnion : (runStarts isLarge W).biUnion (fun a => Finset.Ico a (a + runLen isLarge W a)) =
      S_sm := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_Ico, S_sm, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, hak, hka⟩
      have haW : a ≤ W := (Finset.mem_range.mp (Finset.mem_filter.mp ha).1).le
      have hle := runLen_add_le isLarge W a haW
      have hsm := runLen_small isLarge W a (k - a) (by omega)
      have hrew : a + (k - a) = k := by omega
      rw [hrew] at hsm
      exact ⟨by omega, hsm⟩
    · rintro ⟨hkW, hsm⟩
      exact mem_run_of_small isLarge W k hkW hsm
  have hcard_sm : S_sm.card = ∑ a ∈ runStarts isLarge W, runLen isLarge W a := by
    rw [← hbiUnion, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro a _
      simp
    · intro a ha b hb hne
      exact runs_disjoint isLarge W ha hb hne
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range W)
    (p := fun i => isLarge i = true)
  have hnot : (Finset.range W).filter (fun i => ¬ isLarge i = true) = S_sm := by
    ext i; simp [S_sm]
  rw [hnot, hcard_sm, Finset.card_range] at hpart
  omega

/-- **Deterministic multi-scale run-length pigeonhole (`stages-1-2-fourier.md`, Lemma 3.1):**
    Given at most `B` large indices in `[0, W)`, max small-run length `≤ L_max`, and `B + 2`
    disjoint scale intervals `[S j, H j)` (`H (j + 1) ≤ S j`, `L_max + (B + 1) * S 0 + B < W`),
    there exists a scale `j < B + 2`, a first long run `[a₁, i₁]` (`i₁ - a₁ + 1 ≥ H j`,
    `isLarge (i₁ + 1) = true`, and NO small run of length `S j` ends strictly before `a₁ + S j - 1`),
    and a second long run `[a₂, a₂ + H j - 1]` with `a₂ + H j ≤ W` and gap
    `1 ≤ a₂ - i₁ ≤ (B + 1) * S j + B + 1`. -/
theorem deterministic_two_long_runs (isLarge : ℕ → Bool) (W B L_max : ℕ) (S H : ℕ → ℕ)
    (hcount : ((Finset.range W).filter (fun i => isLarge i = true)).card ≤ B)
    (hdisj : ∀ j < B + 1, H (j + 1) ≤ S j)
    (hSH : ∀ j < B + 2, 1 ≤ S j ∧ S j < H j)
    (hLmax : ∀ a len, a + len ≤ W → (∀ k < len, isLarge (a + k) = false) → len ≤ L_max)
    (hW : L_max + (B + 1) * S 0 + B < W) :
    ∃ j < B + 2, ∃ a₁ i₁ a₂ : ℕ,
      a₁ + H j - 1 ≤ i₁ ∧ i₁ + 1 < a₂ ∧ a₂ + H j ≤ W ∧
      a₂ - i₁ ≤ (B + 1) * S j + B + 1 ∧
      (∀ k ≤ i₁ - a₁, isLarge (a₁ + k) = false) ∧
      isLarge (i₁ + 1) = true ∧
      (∀ t < a₁ + S j - 1, ¬ (S j - 1 ≤ t ∧ ∀ k < S j, isLarge (t - k) = false)) ∧
      (∀ k < H j, isLarge (a₂ + k) = false) := by
  set R := runStarts isLarge W
  set L := (Finset.range W).filter (fun i => isLarge i = true)
  have hL_card : L.card ≤ B := hcount
  have hR_card : R.card ≤ B + 1 := (runStarts_card_le isLarge W).trans (Nat.add_le_add_right hcount 1)
  -- Monotonicity of `S` and `H`: `j₁ < j₂ < B + 2 → H j₂ ≤ S j₁`
  have hmono_HS : ∀ j₁ j₂, j₁ < j₂ → j₂ < B + 2 → H j₂ ≤ S j₁ := by
    intro j₁ j₂ hlt h2
    induction j₂ with
    | zero => omega
    | succ j₂ ih =>
      by_cases heq : j₁ = j₂
      · subst heq; exact hdisj j₁ (by omega)
      · have h1 := hdisj j₂ (by omega)
        have h3 := (hSH j₂ (by omega)).2
        have h4 := ih (by omega) (by omega)
        omega
  have hS_le_S0 : ∀ j < B + 2, S j ≤ S 0 := by
    intro j hj
    cases j with
    | zero => exact le_rfl
    | succ j =>
      have h1 := (hSH (j + 1) hj).2
      have h2 := hmono_HS 0 (j + 1) (by omega) hj
      omega
  -- Pigeonhole: some `j < B + 2` has NO run `a ∈ R` with `S j ≤ runLen a < H j`
  have hex_j : ∃ j < B + 2, ∀ a ∈ R, runLen isLarge W a < S j ∨ H j ≤ runLen isLarge W a := by
    by_contra hall
    push Not at hall
    -- Every `j ∈ Finset.range (B + 2)` picks a distinct `a ∈ R`
    let pick : ℕ → ℕ := fun j =>
      if h : j < B + 2 then Classical.choose (hall j h) else 0
    have hpick_mem : ∀ j ∈ Finset.range (B + 2), pick j ∈ R := by
      intro j hj
      have hj' : j < B + 2 := Finset.mem_range.mp hj
      simp only [pick, hj', ↓reduceDIte]
      exact (Classical.choose_spec (hall j hj')).1
    have hpick_inj : Set.InjOn pick (Finset.range (B + 2) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hj₁' : j₁ < B + 2 := Finset.mem_range.mp hj₁
      have hj₂' : j₂ < B + 2 := Finset.mem_range.mp hj₂
      simp only [pick, hj₁', hj₂', ↓reduceDIte] at heq
      have hspec1 := (Classical.choose_spec (hall j₁ hj₁')).2
      have hspec2 := (Classical.choose_spec (hall j₂ hj₂')).2
      rw [heq] at hspec1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hmono_HS j₁ j₂ hlt hj₂'; omega
      · have := hmono_HS j₂ j₁ hgt hj₁'; omega
    have hcard_le : (Finset.range (B + 2)).card ≤ R.card := by
      rw [← Finset.card_image_of_injOn hpick_inj]
      exact Finset.card_le_card (Finset.image_subset_iff.mpr hpick_mem)
    rw [Finset.card_range] at hcard_le
    omega
  rcases hex_j with ⟨j, hj, hgap_j⟩
  -- Split `R` into long runs (`H j ≤ runLen a`) and short runs (`runLen a < S j`)
  set R_long := R.filter (fun a => H j ≤ runLen isLarge W a)
  set R_short := R.filter (fun a => ¬ H j ≤ runLen isLarge W a)
  have hsum_split :
      ∑ a ∈ R, runLen isLarge W a =
        (∑ a ∈ R_long, runLen isLarge W a) + ∑ a ∈ R_short, runLen isLarge W a :=
    (Finset.sum_filter_add_sum_filter_not R (fun a => H j ≤ runLen isLarge W a) _).symm
  have hshort_le : ∑ a ∈ R_short, runLen isLarge W a ≤ (B + 1) * S j := by
    calc
      ∑ a ∈ R_short, runLen isLarge W a ≤ ∑ _a ∈ R_short, S j := by
        apply Finset.sum_le_sum
        intro a ha
        have haR := (Finset.mem_filter.mp ha).1
        have hnotH := (Finset.mem_filter.mp ha).2
        rcases hgap_j a haR with hlt | hge
        · exact hlt.le
        · exact False.elim (hnotH hge)
      _ = R_short.card * S j := by simp
      _ ≤ (B + 1) * S j := Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hR_card)
  have hlong_each : ∀ a ∈ R_long, runLen isLarge W a ≤ L_max := by
    intro a ha
    have haR := (Finset.mem_filter.mp ha).1
    have haW : a ≤ W := (Finset.mem_range.mp (Finset.mem_filter.mp haR).1).le
    exact hLmax a (runLen isLarge W a) (runLen_add_le isLarge W a haW) (runLen_small isLarge W a)
  have hlong_ge2 : 2 ≤ R_long.card := by
    by_contra hlt2
    have hlong_sum : ∑ a ∈ R_long, runLen isLarge W a ≤ L_max := by
      calc
        ∑ a ∈ R_long, runLen isLarge W a ≤ ∑ _a ∈ R_long, L_max := Finset.sum_le_sum hlong_each
        _ = R_long.card * L_max := by simp
        _ ≤ 1 * L_max := Nat.mul_le_mul_right _ (by omega)
        _ = L_max := one_mul _
    have htot : (∑ a ∈ R, runLen isLarge W a) + L.card = W := sum_runLen_add_large_eq isLarge W
    have hSj0 := hS_le_S0 j hj
    have hmul_le : (B + 1) * S j ≤ (B + 1) * S 0 := Nat.mul_le_mul_left _ hSj0
    omega
  -- Pick the first two long runs `a₁ < a₂`
  have hne1 : R_long.Nonempty := Finset.card_pos.mp (by omega)
  set a₁ := R_long.min' hne1
  have ha₁_mem : a₁ ∈ R_long := Finset.min'_mem R_long hne1
  have hne2 : (R_long.erase a₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha₁_mem]; omega
  set a₂ := (R_long.erase a₁).min' hne2
  have ha₂_mem_er : a₂ ∈ R_long.erase a₁ := Finset.min'_mem _ hne2
  have ha₂_mem : a₂ ∈ R_long := (Finset.mem_erase.mp ha₂_mem_er).2
  have ha₁_lt_a₂ : a₁ < a₂ :=
    lt_of_le_of_ne (Finset.min'_le R_long a₂ ha₂_mem) (Ne.symm (Finset.mem_erase.mp ha₂_mem_er).1)
  have ha₁_R : a₁ ∈ R := (Finset.mem_filter.mp ha₁_mem).1
  have ha₂_R : a₂ ∈ R := (Finset.mem_filter.mp ha₂_mem).1
  have ha₁_H : H j ≤ runLen isLarge W a₁ := (Finset.mem_filter.mp ha₁_mem).2
  have ha₂_H : H j ≤ runLen isLarge W a₂ := (Finset.mem_filter.mp ha₂_mem).2
  have ha₁_W : a₁ < W := Finset.mem_range.mp (Finset.mem_filter.mp ha₁_R).1
  have ha₂_W : a₂ < W := Finset.mem_range.mp (Finset.mem_filter.mp ha₂_R).1
  set i₁ := a₁ + runLen isLarge W a₁ - 1
  have hSj_pos : 1 ≤ S j := (hSH j hj).1
  have hSj_lt_Hj : S j < H j := (hSH j hj).2
  -- `a₁ + runLen a₁ < a₂` because runs `a₁, a₂` are disjoint and `a₂ - 1` is large!
  have ha₁_end_lt_a₂ : a₁ + runLen isLarge W a₁ < a₂ := by
    have ha₂_prev : isLarge (a₂ - 1) = true :=
      (Finset.mem_filter.mp ha₂_R).2.2.resolve_left (by omega)
    by_contra hge
    have hsm := runLen_small isLarge W a₁ (a₂ - 1 - a₁) (by omega)
    have hrew : a₁ + (a₂ - 1 - a₁) = a₂ - 1 := by omega
    rw [hrew] at hsm
    simp [ha₂_prev] at hsm
  have hi₁_big : isLarge (i₁ + 1) = true := by
    have hrew : i₁ + 1 = a₁ + runLen isLarge W a₁ := by omega
    rw [hrew]
    rcases runLen_end isLarge W a₁ ha₁_W.le with hend | hbig
    · omega
    · exact hbig
  -- Gap bound: every `k ∈ Ico (i₁ + 1) a₂` is either in `L` or in a short run!
  have hgap_bound : a₂ - i₁ ≤ (B + 1) * S j + B + 1 := by
    have hsub : Finset.Ico (i₁ + 1) a₂ ⊆
        L ∪ R_short.biUnion (fun a => Finset.Ico a (a + runLen isLarge W a)) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      by_cases hlk : isLarge k = true
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlk⟩)
      · have hsmk : isLarge k = false := Bool.eq_false_iff.mpr hlk
        rcases mem_run_of_small isLarge W k (by omega) hsmk with ⟨a, haR, hak, hka⟩
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ?_, Finset.mem_Ico.mpr ⟨hak, hka⟩⟩)
        refine Finset.mem_filter.mpr ⟨haR, ?_⟩
        intro haH
        have ha_long : a ∈ R_long := Finset.mem_filter.mpr ⟨haR, haH⟩
        by_cases ha_eq : a = a₁
        · subst ha_eq; omega
        · have ha_ge_a₂ : a₂ ≤ a := Finset.min'_le _ a (Finset.mem_erase.mpr ⟨ha_eq, ha_long⟩)
          omega
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard_biU : (R_short.biUnion (fun a => Finset.Ico a (a + runLen isLarge W a))).card ≤
        ∑ a ∈ R_short, runLen isLarge W a := by
      calc
        (R_short.biUnion (fun a => Finset.Ico a (a + runLen isLarge W a))).card
            ≤ ∑ a ∈ R_short, (Finset.Ico a (a + runLen isLarge W a)).card := Finset.card_biUnion_le
        _ = ∑ a ∈ R_short, runLen isLarge W a := by
              apply Finset.sum_congr rfl; intro a _; simp
    rw [Nat.card_Ico] at hcard
    omega
  -- Minimality: no small run of length `S j` ends strictly before `a₁ + S j - 1`
  have hmin_tau : ∀ t < a₁ + S j - 1, ¬ (S j - 1 ≤ t ∧ ∀ k < S j, isLarge (t - k) = false) := by
    intro t ht ⟨htge, htsmall⟩
    have htW : t < W := by omega
    have hsm_t : isLarge t = false := by simpa using htsmall 0 (by omega)
    rcases mem_run_of_small isLarge W t htW hsm_t with ⟨a, haR, hat, hta⟩
    -- All of `[t - (S j - 1), t]` is small, so `a ≤ t - (S j - 1)`
    have ha_le : a ≤ t - (S j - 1) := by
      by_contra hgt
      have ha_prev : isLarge (a - 1) = true :=
        (Finset.mem_filter.mp haR).2.2.resolve_left (by omega)
      have hsm := htsmall (t - (a - 1)) (by omega)
      have hrew : t - (t - (a - 1)) = a - 1 := by omega
      rw [hrew] at hsm
      simp [ha_prev] at hsm
    -- Hence `runLen a ≥ S j`, so by `hgap_j`, `runLen a ≥ H j`, i.e., `a ∈ R_long`!
    have hlen_ge_S : S j ≤ runLen isLarge W a := by omega
    have hlen_ge_H : H j ≤ runLen isLarge W a := by
      rcases hgap_j a haR with hlt | hge
      · omega
      · exact hge
    have ha_long : a ∈ R_long := Finset.mem_filter.mpr ⟨haR, hlen_ge_H⟩
    have ha₁_le_a : a₁ ≤ a := Finset.min'_le R_long a ha_long
    omega
  refine ⟨j, hj, a₁, i₁, a₂, by omega, by omega,
    (by have := runLen_add_le isLarge W a₂ ha₂_W.le; omega), hgap_bound,
    ?_, hi₁_big, hmin_tau, ?_⟩
  · intro k hk; exact runLen_small isLarge W a₁ k (by omega)
  · intro k hk; exact runLen_small isLarge W a₂ k (by omega)

/-! ## 5. Adapted Stopping-Time Bounds & Lemma 3.1 (`rev_window_few_large_phases_tendsto_zero`) -/

/-- Online stopping time `τ`: earliest index `< t` where a contiguous small-phase run of
    length `S` ends with a nonzero phase `a_tau ≠ 0`. Depends ONLY on `A 0, ..., A (t - 1)`. -/
def firstSmallRunEnd (S Q : ℕ) (inv2Q : ℤ) (a₀ : ℤ) (A : ℕ → ℕ) : ℕ → Option ℕ
  | 0 => none
  | t + 1 =>
    match firstSmallRunEnd S Q inv2Q a₀ A t with
    | some tau => some tau
    | none =>
      if S - 1 ≤ t ∧
          (∀ k ∈ Finset.range S, isLargePhase Q (phaseSeq Q inv2Q a₀ A (t - k)) = false) ∧
          phaseSeq Q inv2Q a₀ A t ≠ 0 then
        some t
      else none

lemma firstSmallRunEnd_lt {S Q : ℕ} {inv2Q a₀ : ℤ} {A : ℕ → ℕ} {t tau : ℕ}
    (h : firstSmallRunEnd S Q inv2Q a₀ A t = some tau) : tau < t := by
  induction t with
  | zero => simp [firstSmallRunEnd] at h
  | succ t ih =>
    simp only [firstSmallRunEnd] at h
    cases hprev : firstSmallRunEnd S Q inv2Q a₀ A t with
    | some x =>
      rw [hprev] at h
      have heq : x = tau := Option.some.inj h
      subst heq
      exact Nat.lt_succ_of_lt (ih hprev)
    | none =>
      rw [hprev] at h
      split_ifs at h with hc
      have heq : t = tau := Option.some.inj h
      subst heq
      exact Nat.lt_succ_self t

lemma firstSmallRunEnd_mono {S Q : ℕ} {inv2Q a₀ : ℤ} {A : ℕ → ℕ} {t₁ t₂ tau : ℕ}
    (hle : t₁ ≤ t₂) (h : firstSmallRunEnd S Q inv2Q a₀ A t₁ = some tau) :
    firstSmallRunEnd S Q inv2Q a₀ A t₂ = some tau := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := by omega
    subst this; exact h
  | succ t₂ ih =>
    by_cases heq : t₁ = t₂ + 1
    · subst heq; exact h
    · have hprev := ih (by omega)
      simp only [firstSmallRunEnd, hprev]

lemma firstSmallRunEnd_congr {S Q : ℕ} {inv2Q a₀ : ℤ} {A₁ A₂ : ℕ → ℕ} {t : ℕ}
    (h : ∀ i < t, A₁ i = A₂ i) :
    firstSmallRunEnd S Q inv2Q a₀ A₁ t = firstSmallRunEnd S Q inv2Q a₀ A₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [firstSmallRunEnd]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    cases firstSmallRunEnd S Q inv2Q a₀ A₂ t with
    | some _ => rfl
    | none =>
      have hph : ∀ m ≤ t, phaseSeq Q inv2Q a₀ A₁ m = phaseSeq Q inv2Q a₀ A₂ m :=
        fun m hm => phaseSeq_congr Q inv2Q a₀ (fun i hi => h i (by omega))
      have hcond :
          (S - 1 ≤ t ∧
            (∀ k ∈ Finset.range S, isLargePhase Q (phaseSeq Q inv2Q a₀ A₁ (t - k)) = false) ∧
            phaseSeq Q inv2Q a₀ A₁ t ≠ 0) ↔
          (S - 1 ≤ t ∧
            (∀ k ∈ Finset.range S, isLargePhase Q (phaseSeq Q inv2Q a₀ A₂ (t - k)) = false) ∧
            phaseSeq Q inv2Q a₀ A₂ t ≠ 0) := by
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩
        · intro k hk; rw [← hph (t - k) (by omega)]; exact h2 k hk
        · rw [← hph t le_rfl]; exact h3
        · intro k hk; rw [hph (t - k) (by omega)]; exact h2 k hk
        · rw [hph t le_rfl]; exact h3
      simp only [hcond]

lemma firstSmallRunEnd_eq_some_of_first {S Q : ℕ} {inv2Q a₀ : ℤ} {A : ℕ → ℕ} {tau t : ℕ}
    (htau_lt : tau < t) (htau_ge : S - 1 ≤ tau)
    (hsm : ∀ k < S, isLargePhase Q (phaseSeq Q inv2Q a₀ A (tau - k)) = false)
    (hne : phaseSeq Q inv2Q a₀ A tau ≠ 0)
    (hmin : ∀ s < tau, ¬ (S - 1 ≤ s ∧ ∀ k < S, isLargePhase Q (phaseSeq Q inv2Q a₀ A (s - k)) = false)) :
    firstSmallRunEnd S Q inv2Q a₀ A t = some tau := by
  have hnone : ∀ m ≤ tau, firstSmallRunEnd S Q inv2Q a₀ A m = none := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [firstSmallRunEnd, ih (by omega)]
      split_ifs with hc
      · exfalso
        exact hmin m (by omega) ⟨hc.1, fun k hk => hc.2.1 k (Finset.mem_range.mpr hk)⟩
      · rfl
  have htau1 : firstSmallRunEnd S Q inv2Q a₀ A (tau + 1) = some tau := by
    simp only [firstSmallRunEnd, hnone tau le_rfl]
    have hc : S - 1 ≤ tau ∧
        (∀ k ∈ Finset.range S, isLargePhase Q (phaseSeq Q inv2Q a₀ A (tau - k)) = false) ∧
        phaseSeq Q inv2Q a₀ A tau ≠ 0 :=
      ⟨htau_ge, fun k hk => hsm k (Finset.mem_range.mp hk), hne⟩
    split_ifs
    rfl
  exact firstSmallRunEnd_mono htau_lt htau1

/-- Prefix-only predicate testing whether a length-`t` prefix `ω_pref` hits the reserved
    stopping time `T_res = tau + (v_2(a_tau) / 9 - d_res) = t`. -/
def isTresPrefix (S d_res Q : ℕ) (inv2Q : ℤ) (a₀ : ℤ) {t : ℕ} (ω : RevPath t) : Bool :=
  match firstSmallRunEnd S Q inv2Q a₀ (revBlockAFn ω) t with
  | none => false
  | some tau =>
    let v := (phaseSeq Q inv2Q a₀ (revBlockAFn ω) tau).natAbs.factorization 2 / 9
    decide (d_res < v ∧ tau + (v - d_res) = t)

/-- Take the length-`t` prefix of a `W`-block reversed path (`t ≤ W`). -/
def revPathTake {W : ℕ} (t : ℕ) (ht : t ≤ W) (ω : RevPath W) : RevPath t :=
  (fun i => ω.1 ⟨i.1, by omega⟩, fun i => ω.2 ⟨i.1, by omega⟩)

lemma revBlockAFn_take {W t : ℕ} (ht : t ≤ W) (ω : RevPath W) {i : ℕ} (hi : i < t) :
    revBlockAFn (revPathTake t ht ω) i = revBlockAFn ω i := by
  unfold revBlockAFn revPathTake revBlockA
  have hiW : i < W := by omega
  simp only [hi, hiW, ↓reduceDIte]

/-- Pairwise disjointness of `{T_res = t}` across `t < W`: at most ONE prefix length `t`
    satisfies `isTresPrefix` along any trajectory `ω`. -/
lemma isTresPrefix_unique {W S d_res Q : ℕ} {inv2Q a₀ : ℤ} (ω : RevPath W)
    {t₁ t₂ : ℕ} (h1W : t₁ ≤ W) (h2W : t₂ ≤ W)
    (h1 : isTresPrefix S d_res Q inv2Q a₀ (revPathTake t₁ h1W ω) = true)
    (h2 : isTresPrefix S d_res Q inv2Q a₀ (revPathTake t₂ h2W ω) = true) :
    t₁ = t₂ := by
  unfold isTresPrefix at h1 h2
  have hcg1 := firstSmallRunEnd_congr (S := S) (Q := Q) (inv2Q := inv2Q) (a₀ := a₀)
    (fun i hi => revBlockAFn_take h1W ω hi)
  have hcg2 := firstSmallRunEnd_congr (S := S) (Q := Q) (inv2Q := inv2Q) (a₀ := a₀)
    (fun i hi => revBlockAFn_take h2W ω hi)
  rw [hcg1] at h1
  rw [hcg2] at h2
  cases hf1 : firstSmallRunEnd S Q inv2Q a₀ (revBlockAFn ω) t₁ with
  | none => rw [hf1] at h1; simp at h1
  | some tau1 =>
    cases hf2 : firstSmallRunEnd S Q inv2Q a₀ (revBlockAFn ω) t₂ with
    | none => rw [hf2] at h2; simp at h2
    | some tau2 =>
      rw [hf1] at h1; rw [hf2] at h2
      have htau_eq : tau1 = tau2 := by
        rcases le_total t₁ t₂ with hle | hle
        · have h := (firstSmallRunEnd_mono hle hf1).symm.trans hf2
          exact Option.some.inj h
        · have h := (firstSmallRunEnd_mono hle hf2).symm.trans hf1
          exact (Option.some.inj h).symm
      subst htau_eq
      have hlt1 := firstSmallRunEnd_lt hf1
      have hlt2 := firstSmallRunEnd_lt hf2
      have hph1 := phaseSeq_congr Q inv2Q a₀ (k := tau1)
        (fun i hi => revBlockAFn_take h1W ω (by omega : i < t₁))
      have hph2 := phaseSeq_congr Q inv2Q a₀ (k := tau1)
        (fun i hi => revBlockAFn_take h2W ω (by omega : i < t₂))
      dsimp only at h1 h2
      rw [hph1] at h1
      rw [hph2] at h2
      simp only [decide_eq_true_eq] at h1 h2
      omega

lemma revPathTake_cast_split {t r W : ℕ} (h : t + r = W) (ω₁ : RevPath t) (ω₂ : RevPath r) :
    revPathTake t (by omega) (revPathCast h ((revPathSplitEquiv t r).symm (ω₁, ω₂))) = ω₁ := by
  subst h
  apply Prod.ext
  · funext i
    change Fin.addCases ω₁.1 ω₂.1 (Fin.castAdd r i) = ω₁.1 i
    exact Fin.addCases_left i
  · funext i
    change Fin.addCases ω₁.2 ω₂.2 (Fin.castAdd r i) = ω₁.2 i
    exact Fin.addCases_left i

/-- Disjointness mass bound: summing `revBlockPathProb t u ω_pref` over all `(t < W, ω_pref)`
    satisfying `isTresPrefix` is at most `1`. -/
theorem isTresPrefix_sum_prob_le_one (W S d_res Q : ℕ) (inv2Q a₀ : ℤ) (u : Fin 5) :
    ∑ t ∈ Finset.range W, ∑ ω_pref : RevPath t,
      (if isTresPrefix S d_res Q inv2Q a₀ ω_pref = true then
        revBlockPathProb t u ω_pref
      else 0) ≤ 1 := by
  have hexpand : ∀ t ∈ Finset.range W,
      (∑ ω_pref : RevPath t,
        if isTresPrefix S d_res Q inv2Q a₀ ω_pref = true then
          revBlockPathProb t u ω_pref
        else 0) =
      ∑ ω : RevPath W,
        if h : t ≤ W then
          if isTresPrefix S d_res Q inv2Q a₀ (revPathTake t h ω) = true then
            revBlockPathProb W u ω
          else 0
        else 0 := by
    intro t ht
    have htW : t ≤ W := (Finset.mem_range.mp ht).le
    have heqW : t + (W - t) = W := by omega
    have hsum_cast :
        (∑ ω : RevPath W,
          if h : t ≤ W then
            if isTresPrefix S d_res Q inv2Q a₀ (revPathTake t h ω) = true then
              revBlockPathProb W u ω
            else 0
          else 0) =
        ∑ ω₁ : RevPath t, ∑ ω₂ : RevPath (W - t),
          if isTresPrefix S d_res Q inv2Q a₀ ω₁ = true then
            revBlockPathProb t u ω₁ * revBlockPathProb (W - t) (revEndState t u ω₁) ω₂
          else 0 := by
      rw [← Equiv.sum_comp (revPathCast heqW), ← Equiv.sum_comp (revPathSplitEquiv t (W - t)).symm,
        Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro ω₁ _
      apply Finset.sum_congr rfl; intro ω₂ _
      simp only [htW, ↓reduceDIte]
      rw [revPathTake_cast_split heqW ω₁ ω₂, revBlockPathProb_cast heqW, revBlockPathProb_add]
    rw [hsum_cast]
    apply Finset.sum_congr rfl; intro ω₁ _
    split_ifs
    · rw [← Finset.mul_sum, revBlockPathProb_sum_eq_one, mul_one]
    · simp
  calc
    ∑ t ∈ Finset.range W, ∑ ω_pref : RevPath t,
        (if isTresPrefix S d_res Q inv2Q a₀ ω_pref = true then
          revBlockPathProb t u ω_pref
        else 0)
        = ∑ t ∈ Finset.range W, ∑ ω : RevPath W,
            if h : t ≤ W then
              if isTresPrefix S d_res Q inv2Q a₀ (revPathTake t h ω) = true then
                revBlockPathProb W u ω
              else 0
            else 0 := Finset.sum_congr rfl hexpand
    _ = ∑ ω : RevPath W, ∑ t ∈ Finset.range W,
          if h : t ≤ W then
            if isTresPrefix S d_res Q inv2Q a₀ (revPathTake t h ω) = true then
              revBlockPathProb W u ω
            else 0
          else 0 := Finset.sum_comm
    _ ≤ ∑ ω : RevPath W, revBlockPathProb W u ω := by
          apply Finset.sum_le_sum; intro ω _
          by_cases hex : ∃ t₀ ∈ Finset.range W,
              ∃ h₀ : t₀ ≤ W, isTresPrefix S d_res Q inv2Q a₀ (revPathTake t₀ h₀ ω) = true
          · rcases hex with ⟨t₀, ht₀, h₀, htr₀⟩
            have hsingle : ∀ t ∈ Finset.range W,
                (if h : t ≤ W then
                  if isTresPrefix S d_res Q inv2Q a₀ (revPathTake t h ω) = true then
                    revBlockPathProb W u ω
                  else 0
                else 0) = if t = t₀ then revBlockPathProb W u ω else 0 := by
              intro t ht
              have htW : t ≤ W := (Finset.mem_range.mp ht).le
              simp only [htW, ↓reduceDIte]
              by_cases heq : t = t₀
              · subst heq; simp [htr₀]
              · simp only [heq, ↓reduceIte]
                by_cases htr : isTresPrefix S d_res Q inv2Q a₀ (revPathTake t htW ω) = true
                · exact False.elim (heq (isTresPrefix_unique ω htW h₀ htr htr₀))
                · simp [htr]
            rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' (Finset.range W) t₀]
            simp [ht₀]
          · push Not at hex
            have hzero : ∀ t ∈ Finset.range W,
                (if h : t ≤ W then
                  if isTresPrefix S d_res Q inv2Q a₀ (revPathTake t h ω) = true then
                    revBlockPathProb W u ω
                  else 0
                else 0) = 0 := by
              intro t ht
              have htW : t ≤ W := (Finset.mem_range.mp ht).le
              have hnot := hex t ht htW
              simp [htW, hnot]
            rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
            exact revBlockPathProb_nonneg W u ω
    _ = 1 := revBlockPathProb_sum_eq_one W u

/-- Event that some segment `[t, t + r)` of length `r ≥ L_min` has odd product `≥ 2^(9 * r)`. -/
def realSlopeExitEv (W L_min : ℕ) (ω : RevPath W) : Prop :=
  ∃ t < W, ∃ r, L_min ≤ r ∧ t + r ≤ W ∧
    2 ^ (9 * r) ≤ ∏ k ∈ Finset.range r, revBlockAFn ω (t + k)

/-- Event that a path hits `isTresPrefix` at some `t < W` and satisfies the exact dyadic exit
    plus gap + second-long-run divisibility conditions within gap `1 ≤ g ≤ G`. -/
def dyadicExitEv (W S d_res H G Q : ℕ) (a₀ : ℤ) (ω : RevPath W) : Prop :=
  ∃ t < W, ∃ h : t ≤ W,
    isTresPrefix S d_res Q (inv2Pow9 Q) a₀ (revPathTake t h ω) = true ∧
    (∃ g, 1 ≤ g ∧ g ≤ G ∧ t + d_res + g ≤ W ∧
      (2 ^ (9 * d_res) : ℤ) ∣ phaseSeq Q (inv2Pow9 Q) a₀ (revBlockAFn ω) t ∧
      ¬ ((2 ^ 9 : ℤ) ∣ (phaseSeq Q (inv2Pow9 Q) a₀ (revBlockAFn ω) t / (2 ^ (9 * d_res) : ℤ))) ∧
      phaseSeq Q (inv2Pow9 Q) a₀ (revBlockAFn ω) (t + d_res) =
        (phaseSeq Q (inv2Pow9 Q) a₀ (revBlockAFn ω) t / (2 ^ (9 * d_res) : ℤ)) *
          ((∏ k ∈ Finset.range d_res, revBlockAFn ω (t + k) : ℕ) : ℤ) ∧
      (2 ^ (9 * (H - 1)) : ℤ) ∣ phaseSeq Q (inv2Pow9 Q) a₀ (revBlockAFn ω) (t + d_res + g))

open Classical in
/-- **Real-slope exit probability bound at a fixed scale:**
    For any `W, L_min : ℕ` (`1 ≤ L_min`) and `u : Fin 5`, the reversed probability of
    `realSlopeExitEv W L_min` is at most `W^2 * 18 * (996423 / 1000000)^(9 * L_min)`. -/
theorem real_slope_exit_scale_bound (W L_min : ℕ) (hL : 1 ≤ L_min) (u : Fin 5) :
    (∑ ω : RevPath W, if realSlopeExitEv W L_min ω then revBlockPathProb W u ω else 0) ≤
      (W : ℝ) ^ 2 * 18 * (996423 / 1000000 : ℝ) ^ (9 * L_min) := by
  have hpoint : ∀ ω : RevPath W,
      (if realSlopeExitEv W L_min ω then revBlockPathProb W u ω else 0) ≤
      ∑ t ∈ Finset.range W, ∑ r ∈ Finset.Icc L_min W,
        if t + r ≤ W ∧ 2 ^ (9 * r) ≤ ∏ k ∈ Finset.range r, revBlockAFn ω (t + k) then
          revBlockPathProb W u ω
        else 0 := by
    intro ω
    by_cases hex : realSlopeExitEv W L_min ω
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨t, ht, r, hrL, htr, hprod⟩
      have hterm :
          revBlockPathProb W u ω ≤
            ∑ r' ∈ Finset.Icc L_min W,
              if t + r' ≤ W ∧ 2 ^ (9 * r') ≤ ∏ k ∈ Finset.range r', revBlockAFn ω (t + k) then
                revBlockPathProb W u ω
              else 0 := by
        have hr_mem : r ∈ Finset.Icc L_min W := Finset.mem_Icc.mpr ⟨hrL, by omega⟩
        have hle := Finset.single_le_sum
          (f := fun r' => if t + r' ≤ W ∧
            2 ^ (9 * r') ≤ ∏ k ∈ Finset.range r', revBlockAFn ω (t + k) then
            revBlockPathProb W u ω else 0)
          (fun _ _ => by split_ifs <;> [exact revBlockPathProb_nonneg _ _ _; exact le_rfl]) hr_mem
        simpa [htr, hprod] using hle
      exact hterm.trans (Finset.single_le_sum
        (f := fun t' => ∑ r' ∈ Finset.Icc L_min W,
          if t' + r' ≤ W ∧ 2 ^ (9 * r') ≤ ∏ k ∈ Finset.range r', revBlockAFn ω (t' + k) then
            revBlockPathProb W u ω
          else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by
          split_ifs <;> [exact revBlockPathProb_nonneg _ _ _; exact le_rfl]))
        (Finset.mem_range.mpr ht))
    · simp only [hex, ↓reduceIte]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
        split_ifs <;> [exact revBlockPathProb_nonneg _ _ _; exact le_rfl]))
  have hswap :
      (∑ ω : RevPath W, ∑ t ∈ Finset.range W, ∑ r ∈ Finset.Icc L_min W,
        if t + r ≤ W ∧ 2 ^ (9 * r) ≤ ∏ k ∈ Finset.range r, revBlockAFn ω (t + k) then
          revBlockPathProb W u ω
        else 0) =
      ∑ t ∈ Finset.range W, ∑ r ∈ Finset.Icc L_min W, ∑ ω : RevPath W,
        if t + r ≤ W ∧ 2 ^ (9 * r) ≤ ∏ k ∈ Finset.range r, revBlockAFn ω (t + k) then
          revBlockPathProb W u ω
        else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    exact Finset.sum_comm
  have hsingle : ∀ t ∈ Finset.range W, ∀ r ∈ Finset.Icc L_min W,
      (∑ ω : RevPath W,
        if t + r ≤ W ∧ 2 ^ (9 * r) ≤ ∏ k ∈ Finset.range r, revBlockAFn ω (t + k) then
          revBlockPathProb W u ω
        else 0) ≤
      18 * (996423 / 1000000 : ℝ) ^ (9 * L_min) := by
    intro t _ r hr
    by_cases htr : t + r ≤ W
    · simp only [htr, true_and]
      have heqW : t + (r + (W - (t + r))) = W := by omega
      rw [← Equiv.sum_comp (revPathCast heqW),
        ← Equiv.sum_comp (revPathSplitEquiv t (r + (W - (t + r)))).symm,
        Fintype.sum_prod_type]
      have hterm_eq : ∀ ω₁ : RevPath t,
          (∑ ω₂₃ : RevPath (r + (W - (t + r))),
            if 2 ^ (9 * r) ≤ ∏ k ∈ Finset.range r,
                revBlockAFn (revPathCast heqW ((revPathSplitEquiv t (r + (W - (t + r)))).symm (ω₁, ω₂₃))) (t + k) then
              revBlockPathProb W u (revPathCast heqW ((revPathSplitEquiv t (r + (W - (t + r)))).symm (ω₁, ω₂₃)))
            else 0) =
          revBlockPathProb t u ω₁ *
            (∑ ω₂ : RevPath r,
              if 2 ^ (9 * r) ≤ revBlockProd ω₂ then
                revBlockPathProb r (revEndState t u ω₁) ω₂
              else 0) := by
        intro ω₁
        rw [← Equiv.sum_comp (revPathSplitEquiv r (W - (t + r))).symm, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ω₂ _
        have hmid_eq : ∀ ω₃ : RevPath (W - (t + r)),
            (∏ k ∈ Finset.range r,
              revBlockAFn (revPathCast heqW ((revPathSplitEquiv t (r + (W - (t + r)))).symm
                (ω₁, (revPathSplitEquiv r (W - (t + r))).symm (ω₂, ω₃)))) (t + k)) =
            revBlockProd ω₂ := by
          intro ω₃
          unfold revBlockProd
          rw [← Fin.prod_univ_eq_prod_range (fun k => revBlockAFn _ (t + k)) r]
          apply Finset.prod_congr rfl; intro k _
          rw [revBlockAFn_cast heqW, revBlockAFn_split_right _ _ (by omega),
            revBlockAFn_split_left _ _ k.isLt]
          simp [revBlockAFn, k.isLt]
        have hprob_eq : ∀ ω₃ : RevPath (W - (t + r)),
            revBlockPathProb W u (revPathCast heqW ((revPathSplitEquiv t (r + (W - (t + r)))).symm
              (ω₁, (revPathSplitEquiv r (W - (t + r))).symm (ω₂, ω₃)))) =
            revBlockPathProb t u ω₁ * revBlockPathProb r (revEndState t u ω₁) ω₂ *
              revBlockPathProb (W - (t + r)) (revEndState r (revEndState t u ω₁) ω₂) ω₃ := by
          intro ω₃
          rw [revBlockPathProb_cast heqW, revBlockPathProb_add, revBlockPathProb_add, mul_assoc]
        simp_rw [hmid_eq, hprob_eq]
        split_ifs
        · rw [← Finset.mul_sum, revBlockPathProb_sum_eq_one, mul_one]
        · simp
      simp_rw [hterm_eq]
      have hlam_mono : (996423 / 1000000 : ℝ) ^ (9 * r) ≤ (996423 / 1000000 : ℝ) ^ (9 * L_min) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.mul_le_mul_left 9 (Finset.mem_Icc.mp hr).1)
      calc
        ∑ ω₁ : RevPath t, revBlockPathProb t u ω₁ *
            (∑ ω₂ : RevPath r,
              if 2 ^ (9 * r) ≤ revBlockProd ω₂ then revBlockPathProb r (revEndState t u ω₁) ω₂ else 0)
            ≤ ∑ ω₁ : RevPath t, revBlockPathProb t u ω₁ *
                (18 * (996423 / 1000000 : ℝ) ^ (9 * L_min)) := by
              apply Finset.sum_le_sum; intro ω₁ _
              exact mul_le_mul_of_nonneg_left
                ((revBlock_slope_exceed_le r (revEndState t u ω₁)).trans
                  (mul_le_mul_of_nonneg_left hlam_mono (by norm_num)))
                (revBlockPathProb_nonneg t u ω₁)
        _ = (∑ ω₁ : RevPath t, revBlockPathProb t u ω₁) *
              (18 * (996423 / 1000000 : ℝ) ^ (9 * L_min)) := (Finset.sum_mul _ _ _).symm
        _ = 18 * (996423 / 1000000 : ℝ) ^ (9 * L_min) := by
              rw [revBlockPathProb_sum_eq_one, one_mul]
    · simp only [htr, false_and, ↓reduceIte, Finset.sum_const_zero]
      positivity
  calc
    (∑ ω : RevPath W, if realSlopeExitEv W L_min ω then revBlockPathProb W u ω else 0)
        ≤ ∑ t ∈ Finset.range W, ∑ r ∈ Finset.Icc L_min W, ∑ ω : RevPath W,
            if t + r ≤ W ∧ 2 ^ (9 * r) ≤ ∏ k ∈ Finset.range r, revBlockAFn ω (t + k) then
              revBlockPathProb W u ω
            else 0 := (Finset.sum_le_sum (fun ω _ => hpoint ω)).trans_eq hswap
    _ ≤ ∑ _t ∈ Finset.range W, ∑ _r ∈ Finset.Icc L_min W,
          (18 * (996423 / 1000000 : ℝ) ^ (9 * L_min)) :=
          Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun r hr => hsingle t ht r hr))
    _ = (W : ℝ) * (((Finset.Icc L_min W).card : ℝ) * (18 * (996423 / 1000000 : ℝ) ^ (9 * L_min))) := by
          simp
    _ ≤ (W : ℝ) * ((W : ℝ) * (18 * (996423 / 1000000 : ℝ) ^ (9 * L_min))) := by
          have hcard_le : ((Finset.Icc L_min W).card : ℝ) ≤ (W : ℝ) := by
            have hc : (Finset.Icc L_min W).card ≤ W := by rw [Nat.card_Icc]; omega
            exact_mod_cast hc
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard_le (by positivity)) (Nat.cast_nonneg W)
    _ = (W : ℝ) ^ 2 * 18 * (996423 / 1000000 : ℝ) ^ (9 * L_min) := by ring

open Classical in
/-- **Exact dyadic-exit probability bound at a fixed scale:**
    For fixed `W, S, d_res, H, G, Q` (`Odd Q`, `2 * 9^(9*(G + d_res)) < 2^(9*(H - 1))`),
    the reversed probability of `dyadicExitEv W S d_res H G Q a₀` is at most
    `G * 5 * (36 * G + 1)^3 * (15645 / √(d_res + 1))`. -/
theorem dyadic_exit_scale_bound (W S d_res H G Q : ℕ) (hQ : Odd Q) (a₀ : ℤ) (u : Fin 5)
    (hH_gap : 2 * 9 ^ (9 * (G + d_res)) < 2 ^ (9 * (H - 1))) :
    (∑ ω : RevPath W, if dyadicExitEv W S d_res H G Q a₀ ω then revBlockPathProb W u ω else 0) ≤
      (G : ℝ) * 5 * ((36 * (G : ℝ) + 1) ^ 3) * (15645 / Real.sqrt ((d_res : ℝ) + 1)) := by
  set inv2Q := inv2Pow9 Q
  have hinv := two_pow_nine_mul_inv2Pow9_modEq hQ
  have hQ_pos : 0 < Q := by rcases hQ with ⟨k, rfl⟩; omega
  have hfeas_card : ∀ (b : ℤ) (g : ℕ) (ω_gap : RevPath g),
      1 ≤ g → g ≤ G → ¬ ((2 ^ 9 : ℤ) ∣ b) →
      ((Finset.range (9 ^ (9 * d_res) + 1)).filter (fun D =>
        IsSmooth357 D ∧ Odd D ∧ 2 * |b * (D : ℤ)| < (Q : ℤ) ∧
        (2 ^ (9 * (H - 1)) : ℤ) ∣ phaseSeq Q inv2Q (b * (D : ℤ)) (revBlockAFn ω_gap) g)).card ≤
      (36 * g + 1) ^ 3 := by
    intro b g ω_gap hg1 hgG hb_ndvd
    set S_f := (Finset.range (9 ^ (9 * d_res) + 1)).filter (fun D =>
      IsSmooth357 D ∧ Odd D ∧ 2 * |b * (D : ℤ)| < (Q : ℤ) ∧
      (2 ^ (9 * (H - 1)) : ℤ) ∣ phaseSeq Q inv2Q (b * (D : ℤ)) (revBlockAFn ω_gap) g)
    by_cases hne : S_f.Nonempty
    · obtain ⟨D₀, hD₀_mem⟩ := hne
      have hD₀_spec := Finset.mem_filter.mp hD₀_mem
      have hD₀_le : D₀ ≤ 9 ^ (9 * d_res) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hD₀_spec.1)
      have hcarry : ∀ D ∈ S_f, ∃ J : ℤ,
          J ≠ 0 ∧ 2 * |J| ≤ (2 ^ (9 * g) + 9 ^ (9 * g) : ℤ) ∧
          2 ^ (9 * g) * phaseSeq Q inv2Q (b * (D : ℤ)) (revBlockAFn ω_gap) g =
            (∏ k ∈ Finset.range g, (revBlockAFn ω_gap k : ℤ)) * (b * (D : ℤ)) + (Q : ℤ) * J := by
        intro D hDmem
        have hDspec := Finset.mem_filter.mp hDmem
        have hstep_ex : ∀ k < g, ∃ j_k : ℤ,
            2 ^ 9 * phaseSeq Q inv2Q (b * (D : ℤ)) (revBlockAFn ω_gap) (k + 1) =
              (revBlockAFn ω_gap k : ℤ) * phaseSeq Q inv2Q (b * (D : ℤ)) (revBlockAFn ω_gap) k +
                (Q : ℤ) * j_k :=
          fun k _ => phaseSeq_carry_step Q inv2Q hinv (b * (D : ℤ)) (revBlockAFn ω_gap) k
        let jfn : ℕ → ℤ := fun k => if h : k < g then Classical.choose (hstep_ex k h) else 0
        have hjfn : ∀ k < g,
            2 ^ 9 * phaseSeq Q inv2Q (b * (D : ℤ)) (revBlockAFn ω_gap) (k + 1) =
              (revBlockAFn ω_gap k : ℤ) * phaseSeq Q inv2Q (b * (D : ℤ)) (revBlockAFn ω_gap) k +
                (Q : ℤ) * jfn k := by
          intro k hk; simp only [jfn, hk, ↓reduceDIte]; exact Classical.choose_spec (hstep_ex k hk)
        have hA_le : ∀ k < g, revBlockAFn ω_gap k ≤ 9 ^ 9 := by
          intro k hk; simp only [revBlockAFn, hk, ↓reduceDIte]; exact revBlockA_le ω_gap ⟨k, hk⟩
        have ha0_eq : phaseSeq Q inv2Q (b * (D : ℤ)) (revBlockAFn ω_gap) 0 = b * (D : ℤ) :=
          (centerMod_eq_of_modEq hQ (Int.ModEq.refl _) hDspec.2.2.2.1).symm
        have ha0_le : 2 * |phaseSeq Q inv2Q (b * (D : ℤ)) (revBlockAFn ω_gap) 0| ≤ (Q : ℤ) := by
          rw [ha0_eq]; exact hDspec.2.2.2.1.le
        have hag_le : 2 * |phaseSeq Q inv2Q (b * (D : ℤ)) (revBlockAFn ω_gap) g| ≤ (Q : ℤ) := by
          cases g with
          | zero => omega
          | succ _ => exact (two_mul_abs_centerMod_lt hQ _).le
        rcases gap_carry_bound g Q (revBlockAFn ω_gap)
            (phaseSeq Q inv2Q (b * (D : ℤ)) (revBlockAFn ω_gap)) jfn
            hQ_pos hA_le hjfn ha0_le hag_le with ⟨J, hJeq, _, hJabs⟩
        rw [ha0_eq] at hJeq
        have hF_eq : (∏ k ∈ Finset.range g, (revBlockAFn ω_gap k : ℤ)) =
            ((revBlockProd ω_gap : ℕ) : ℤ) := by
          unfold revBlockProd
          rw [← Fin.prod_univ_eq_prod_range (fun k => (revBlockAFn ω_gap k : ℤ)) g]
          push_cast
          apply Finset.prod_congr rfl; intro k _
          simp [revBlockAFn, k.isLt]
        have hJne : J ≠ 0 := by
          apply gap_carry_nonzero g Q (revBlockProd ω_gap) D b
            (phaseSeq Q inv2Q (b * (D : ℤ)) (revBlockAFn ω_gap) g) J hg1
            ((revBlockProd_odd ω_gap).mul hDspec.2.2.1)
          · rw [← hF_eq]; linarith
          · exact hb_ndvd
        exact ⟨J, hJne, hJabs, hJeq⟩
      exact smooth357_feasible_card_le g D₀ hD₀_spec.2.1 S_f
        (fun D' hD' => (Finset.mem_filter.mp hD').2.1)
        (fun D' hD' => by
          rcases hcarry D₀ hD₀_mem with ⟨J, hJne, hJle, hJeq⟩
          rcases hcarry D' hD' with ⟨J', hJ'ne, hJ'le, hJ'eq⟩
          have hD'_spec := Finset.mem_filter.mp hD'
          have hD'_le : D' ≤ 9 ^ (9 * d_res) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hD'_spec.1)
          have hH_g : 2 * 9 ^ (9 * (g + d_res)) < 2 ^ (9 * (H - 1)) := by
            have hpow : 9 ^ (9 * (g + d_res)) ≤ 9 ^ (9 * (G + d_res)) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hrat := gap_elimination_exact_ratio g d_res H Q D₀ D'
            (∏ k ∈ Finset.range g, (revBlockAFn ω_gap k : ℤ)) b
            (phaseSeq Q inv2Q (b * (D₀ : ℤ)) (revBlockAFn ω_gap) g)
            (phaseSeq Q inv2Q (b * (D' : ℤ)) (revBlockAFn ω_gap) g) J J'
            hQ hD₀_le hD'_le (by linarith) (by linarith) hJle hJ'le
            hD₀_spec.2.2.2.2 hD'_spec.2.2.2.2 hH_g
          have h2le9 : (2 ^ (9 * g) : ℤ) ≤ (9 ^ (9 * g) : ℤ) := by
            exact_mod_cast Nat.pow_le_pow_left (by omega : 2 ≤ 9) (9 * g)
          exact ⟨J, J', hJne, hJ'ne, by linarith, by linarith, hrat⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  set term : ℕ → ℕ → RevPath W → Prop := fun t g ω =>
    ∃ h : t ≤ W,
      isTresPrefix S d_res Q inv2Q a₀ (revPathTake t h ω) = true ∧
      t + d_res + g ≤ W ∧
      (2 ^ (9 * d_res) : ℤ) ∣ phaseSeq Q inv2Q a₀ (revBlockAFn ω) t ∧
      ¬ ((2 ^ 9 : ℤ) ∣ (phaseSeq Q inv2Q a₀ (revBlockAFn ω) t / (2 ^ (9 * d_res) : ℤ))) ∧
      phaseSeq Q inv2Q a₀ (revBlockAFn ω) (t + d_res) =
        (phaseSeq Q inv2Q a₀ (revBlockAFn ω) t / (2 ^ (9 * d_res) : ℤ)) *
          ((∏ k ∈ Finset.range d_res, revBlockAFn ω (t + k) : ℕ) : ℤ) ∧
      (2 ^ (9 * (H - 1)) : ℤ) ∣ phaseSeq Q inv2Q a₀ (revBlockAFn ω) (t + d_res + g)
  have hpoint : ∀ ω : RevPath W,
      (if dyadicExitEv W S d_res H G Q a₀ ω then revBlockPathProb W u ω else 0) ≤
        ∑ t ∈ Finset.range W, ∑ g ∈ Finset.Icc 1 G,
          if term t g ω then revBlockPathProb W u ω else 0 := by
    intro ω
    by_cases hev : dyadicExitEv W S d_res H G Q a₀ ω
    · simp only [hev, ↓reduceIte]
      rcases hev with ⟨t, htW, hle, htr, g, hg1, hgG, htdg, hd1, hd2, hd3, hd4⟩
      have ht_mem : t ∈ Finset.range W := Finset.mem_range.mpr htW
      have hg_mem : g ∈ Finset.Icc 1 G := Finset.mem_Icc.mpr ⟨hg1, hgG⟩
      have htg : term t g ω := ⟨hle, htr, htdg, hd1, hd2, hd3, hd4⟩
      have hinner : revBlockPathProb W u ω ≤
          ∑ g' ∈ Finset.Icc 1 G, if term t g' ω then revBlockPathProb W u ω else 0 := by
        have h := Finset.single_le_sum
          (f := fun g' => if term t g' ω then revBlockPathProb W u ω else 0)
          (fun _ _ => by split_ifs <;> [exact revBlockPathProb_nonneg _ _ _; exact le_rfl]) hg_mem
        simpa [htg] using h
      exact hinner.trans (Finset.single_le_sum
        (f := fun t' => ∑ g' ∈ Finset.Icc 1 G, if term t' g' ω then revBlockPathProb W u ω else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by
          split_ifs <;> [exact revBlockPathProb_nonneg _ _ _; exact le_rfl])) ht_mem)
    · simp only [hev, ↓reduceIte]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
        split_ifs <;> [exact revBlockPathProb_nonneg _ _ _; exact le_rfl]))
  have htg_bound : ∀ t ∈ Finset.range W, ∀ g ∈ Finset.Icc 1 G,
      (∑ ω : RevPath W, if term t g ω then revBlockPathProb W u ω else 0) ≤
        (∑ ω_pref : RevPath t,
          if isTresPrefix S d_res Q inv2Q a₀ ω_pref = true then
            revBlockPathProb t u ω_pref
          else 0) *
        (5 * ((36 * (G : ℝ) + 1) ^ 3) * (15645 / Real.sqrt ((d_res : ℝ) + 1))) := by
    intro t _ g hg
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
    have hgG : g ≤ G := (Finset.mem_Icc.mp hg).2
    by_cases htdg : t + d_res + g ≤ W
    · have heqW : t + (d_res + (g + (W - (t + d_res + g)))) = W := by omega
      rw [← Equiv.sum_comp (revPathCast heqW),
        ← Equiv.sum_comp (revPathSplitEquiv t (d_res + (g + (W - (t + d_res + g))))).symm,
        Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum; intro ω_pref _
      set a_t : ℤ := phaseSeq Q inv2Q a₀ (revBlockAFn ω_pref) t
      set b : ℤ := a_t / (2 ^ (9 * d_res) : ℤ)
      set u_t : Fin 5 := revEndState t u ω_pref
      let feasSet : RevPath g → Finset ℕ := fun ω_gap =>
        (Finset.range (9 ^ (9 * d_res) + 1)).filter (fun D =>
          IsSmooth357 D ∧ Odd D ∧ 2 * |b * (D : ℤ)| < (Q : ℤ) ∧
          (2 ^ (9 * (H - 1)) : ℤ) ∣ phaseSeq Q inv2Q (b * (D : ℤ)) (revBlockAFn ω_gap) g)
      by_cases htr : isTresPrefix S d_res Q inv2Q a₀ ω_pref = true
      · simp only [htr, ↓reduceIte]
        by_cases hb_ndvd : ¬ ((2 ^ 9 : ℤ) ∣ b)
        · rw [← Equiv.sum_comp (revPathSplitEquiv d_res (g + (W - (t + d_res + g)))).symm,
            Fintype.sum_prod_type]
          have hstep_res : ∀ ω_res : RevPath d_res,
              (∑ ω_gt : RevPath (g + (W - (t + d_res + g))),
                if term t g (revPathCast heqW ((revPathSplitEquiv t _).symm
                    (ω_pref, (revPathSplitEquiv d_res _).symm (ω_res, ω_gt)))) then
                  revBlockPathProb W u (revPathCast heqW ((revPathSplitEquiv t _).symm
                    (ω_pref, (revPathSplitEquiv d_res _).symm (ω_res, ω_gt))))
                else 0) ≤
              revBlockPathProb t u ω_pref * revBlockPathProb d_res u_t ω_res *
                (∑ u_mid : Fin 5, ∑ ω_gap : RevPath g,
                  if revBlockProd ω_res ∈ feasSet ω_gap then
                    revBlockPathProb g u_mid ω_gap
                  else 0) := by
            intro ω_res
            rw [← Equiv.sum_comp (revPathSplitEquiv g (W - (t + d_res + g))).symm,
              Fintype.sum_prod_type]
            have hgap_le : ∀ ω_gap : RevPath g,
                (∑ ω_tail : RevPath (W - (t + d_res + g)),
                  if term t g (revPathCast heqW ((revPathSplitEquiv t _).symm
                      (ω_pref, (revPathSplitEquiv d_res _).symm
                        (ω_res, (revPathSplitEquiv g _).symm (ω_gap, ω_tail))))) then
                    revBlockPathProb W u (revPathCast heqW ((revPathSplitEquiv t _).symm
                      (ω_pref, (revPathSplitEquiv d_res _).symm
                        (ω_res, (revPathSplitEquiv g _).symm (ω_gap, ω_tail)))))
                  else 0) ≤
                revBlockPathProb t u ω_pref * revBlockPathProb d_res u_t ω_res *
                  (if revBlockProd ω_res ∈ feasSet ω_gap then
                    revBlockPathProb g (revEndState d_res u_t ω_res) ω_gap
                  else 0) := by
              intro ω_gap
              have htail_le : ∀ ω_tail : RevPath (W - (t + d_res + g)),
                  (if term t g (revPathCast heqW ((revPathSplitEquiv t _).symm
                      (ω_pref, (revPathSplitEquiv d_res _).symm
                        (ω_res, (revPathSplitEquiv g _).symm (ω_gap, ω_tail))))) then
                    revBlockPathProb W u (revPathCast heqW ((revPathSplitEquiv t _).symm
                      (ω_pref, (revPathSplitEquiv d_res _).symm
                        (ω_res, (revPathSplitEquiv g _).symm (ω_gap, ω_tail)))))
                  else 0) ≤
                  (if revBlockProd ω_res ∈ feasSet ω_gap then
                    revBlockPathProb t u ω_pref * revBlockPathProb d_res u_t ω_res *
                      revBlockPathProb g (revEndState d_res u_t ω_res) ω_gap *
                      revBlockPathProb (W - (t + d_res + g))
                        (revEndState g (revEndState d_res u_t ω_res) ω_gap) ω_tail
                  else 0) := by
                intro ω_tail
                set ω_full : RevPath W := revPathCast heqW ((revPathSplitEquiv t _).symm
                  (ω_pref, (revPathSplitEquiv d_res _).symm
                    (ω_res, (revPathSplitEquiv g _).symm (ω_gap, ω_tail))))
                have hprob_full : revBlockPathProb W u ω_full =
                    revBlockPathProb t u ω_pref * revBlockPathProb d_res u_t ω_res *
                      revBlockPathProb g (revEndState d_res u_t ω_res) ω_gap *
                      revBlockPathProb (W - (t + d_res + g))
                        (revEndState g (revEndState d_res u_t ω_res) ω_gap) ω_tail := by
                  dsimp [ω_full, u_t]
                  rw [revBlockPathProb_cast heqW, revBlockPathProb_add, revBlockPathProb_add,
                    revBlockPathProb_add]
                  ring
                by_cases hterm : term t g ω_full
                · have hmem : revBlockProd ω_res ∈ feasSet ω_gap := by
                    rcases hterm with ⟨_, _, _, _, _, htd_eq, hdvdH⟩
                    have hpref_agree : ∀ i < t, revBlockAFn ω_full i = revBlockAFn ω_pref i := by
                      intro i hi
                      dsimp [ω_full]
                      rw [revBlockAFn_cast heqW, revBlockAFn_split_left _ _ hi]
                    have ha_t_eq : phaseSeq Q inv2Q a₀ (revBlockAFn ω_full) t = a_t :=
                      phaseSeq_congr Q inv2Q a₀ hpref_agree
                    have hres_prod : (∏ k ∈ Finset.range d_res, revBlockAFn ω_full (t + k)) =
                        revBlockProd ω_res := by
                      dsimp [ω_full]
                      unfold revBlockProd
                      rw [← Fin.prod_univ_eq_prod_range (fun k => revBlockAFn _ (t + k)) d_res]
                      apply Finset.prod_congr rfl; intro k _
                      rw [revBlockAFn_cast heqW, revBlockAFn_split_right _ _ (by omega),
                        revBlockAFn_split_left _ _ k.isLt]
                      simp [revBlockAFn, k.isLt]
                    have hgap_agree : ∀ k < g, revBlockAFn ω_full (t + d_res + k) = revBlockAFn ω_gap k := by
                      intro k hk
                      dsimp [ω_full]
                      have hidx : t + d_res + k = t + (d_res + k) := by omega
                      rw [revBlockAFn_cast heqW, hidx,
                        revBlockAFn_split_right _ _ (by omega),
                        revBlockAFn_split_right _ _ (by omega),
                        revBlockAFn_split_left _ _ hk]
                    rw [ha_t_eq, hres_prod] at htd_eq
                    have hcent_bD : 2 * |b * (revBlockProd ω_res : ℤ)| < (Q : ℤ) := by
                      rw [← htd_eq]
                      cases htd : t + d_res with
                      | zero => exact two_mul_abs_centerMod_lt hQ _
                      | succ _ => exact two_mul_abs_centerMod_lt hQ _
                    have hshift_eq :
                        phaseSeq Q inv2Q a₀ (revBlockAFn ω_full) (t + d_res + g) =
                          phaseSeq Q inv2Q (b * (revBlockProd ω_res : ℤ)) (revBlockAFn ω_gap) g := by
                      rw [phaseSeq_shift hQ inv2Q a₀ (revBlockAFn ω_full) (t + d_res) g, htd_eq]
                      exact phaseSeq_congr Q inv2Q _ hgap_agree
                    rw [hshift_eq] at hdvdH
                    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (revBlockProd_le ω_res)),
                      revBlockProd_isSmooth357 ω_res, revBlockProd_odd ω_res, hcent_bD, hdvdH⟩
                  simp only [hterm, hmem, ↓reduceIte, hprob_full]
                  exact le_rfl
                · simp only [hterm, ↓reduceIte]
                  split_ifs
                  · exact mul_nonneg (mul_nonneg (mul_nonneg (revBlockPathProb_nonneg _ _ _)
                      (revBlockPathProb_nonneg _ _ _)) (revBlockPathProb_nonneg _ _ _))
                      (revBlockPathProb_nonneg _ _ _)
                  · exact le_rfl
              calc
                (∑ ω_tail : RevPath (W - (t + d_res + g)), _)
                    ≤ ∑ ω_tail : RevPath (W - (t + d_res + g)),
                        if revBlockProd ω_res ∈ feasSet ω_gap then
                          revBlockPathProb t u ω_pref * revBlockPathProb d_res u_t ω_res *
                            revBlockPathProb g (revEndState d_res u_t ω_res) ω_gap *
                            revBlockPathProb (W - (t + d_res + g))
                              (revEndState g (revEndState d_res u_t ω_res) ω_gap) ω_tail
                        else 0 := Finset.sum_le_sum (fun ω_tail _ => htail_le ω_tail)
                _ = revBlockPathProb t u ω_pref * revBlockPathProb d_res u_t ω_res *
                      (if revBlockProd ω_res ∈ feasSet ω_gap then
                        revBlockPathProb g (revEndState d_res u_t ω_res) ω_gap
                      else 0) := by
                        split_ifs
                        · rw [← Finset.mul_sum, revBlockPathProb_sum_eq_one, mul_one]
                        · simp
            calc
              (∑ ω_gap : RevPath g, ∑ ω_tail : RevPath (W - (t + d_res + g)), _)
                  ≤ ∑ ω_gap : RevPath g,
                      revBlockPathProb t u ω_pref * revBlockPathProb d_res u_t ω_res *
                        (if revBlockProd ω_res ∈ feasSet ω_gap then
                          revBlockPathProb g (revEndState d_res u_t ω_res) ω_gap
                        else 0) := Finset.sum_le_sum (fun ω_gap _ => hgap_le ω_gap)
              _ = revBlockPathProb t u ω_pref * revBlockPathProb d_res u_t ω_res *
                    (∑ ω_gap : RevPath g,
                      if revBlockProd ω_res ∈ feasSet ω_gap then
                        revBlockPathProb g (revEndState d_res u_t ω_res) ω_gap
                      else 0) := (Finset.mul_sum _ _ _).symm
              _ ≤ revBlockPathProb t u ω_pref * revBlockPathProb d_res u_t ω_res *
                    (∑ u_mid : Fin 5, ∑ ω_gap : RevPath g,
                      if revBlockProd ω_res ∈ feasSet ω_gap then
                        revBlockPathProb g u_mid ω_gap
                      else 0) := by
                        apply mul_le_mul_of_nonneg_left _
                          (mul_nonneg (revBlockPathProb_nonneg _ _ _) (revBlockPathProb_nonneg _ _ _))
                        exact Finset.single_le_sum
                          (f := fun u_mid => ∑ ω_gap : RevPath g,
                            if revBlockProd ω_res ∈ feasSet ω_gap then
                              revBlockPathProb g u_mid ω_gap
                            else 0)
                          (fun _ _ => Finset.sum_nonneg (fun _ _ => by
                            split_ifs <;> [exact revBlockPathProb_nonneg _ _ _; exact le_rfl]))
                          (Finset.mem_univ (revEndState d_res u_t ω_res))
          have hswap_inner :
              (∑ ω_res : RevPath d_res,
                revBlockPathProb t u ω_pref * revBlockPathProb d_res u_t ω_res *
                  (∑ u_mid : Fin 5, ∑ ω_gap : RevPath g,
                    if revBlockProd ω_res ∈ feasSet ω_gap then
                      revBlockPathProb g u_mid ω_gap
                    else 0)) =
              revBlockPathProb t u ω_pref *
                (∑ u_mid : Fin 5, ∑ ω_gap : RevPath g, revBlockPathProb g u_mid ω_gap *
                  (∑ ω_res : RevPath d_res,
                    if revBlockProd ω_res ∈ feasSet ω_gap then
                      revBlockPathProb d_res u_t ω_res
                    else 0)) := by
            have h1 :
                (∑ ω_res : RevPath d_res,
                  revBlockPathProb t u ω_pref * revBlockPathProb d_res u_t ω_res *
                    (∑ u_mid : Fin 5, ∑ ω_gap : RevPath g,
                      if revBlockProd ω_res ∈ feasSet ω_gap then
                        revBlockPathProb g u_mid ω_gap
                      else 0)) =
                revBlockPathProb t u ω_pref *
                  (∑ ω_res : RevPath d_res, ∑ u_mid : Fin 5, ∑ ω_gap : RevPath g,
                    if revBlockProd ω_res ∈ feasSet ω_gap then
                      revBlockPathProb d_res u_t ω_res * revBlockPathProb g u_mid ω_gap
                    else 0) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro ω_res _
              rw [mul_assoc, Finset.mul_sum]
              congr 1
              apply Finset.sum_congr rfl; intro u_mid _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro ω_gap _
              split_ifs <;> ring
            rw [h1]; congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro u_mid _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro ω_gap _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ω_res _
            split_ifs <;> ring
          have hinner_anti : ∀ (u_mid : Fin 5) (ω_gap : RevPath g),
              (∑ ω_res : RevPath d_res,
                if revBlockProd ω_res ∈ feasSet ω_gap then
                  revBlockPathProb d_res u_t ω_res
                else 0) ≤
              ((36 * (G : ℝ) + 1) ^ 3) * (15645 / Real.sqrt ((d_res : ℝ) + 1)) := by
            intro _ ω_gap
            have hsum_D :
                (∑ ω_res : RevPath d_res,
                  if revBlockProd ω_res ∈ feasSet ω_gap then revBlockPathProb d_res u_t ω_res else 0) =
                ∑ D ∈ feasSet ω_gap, ∑ ω_res : RevPath d_res,
                  if revBlockProd ω_res = D then revBlockPathProb d_res u_t ω_res else 0 := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro ω_res _
              rw [Finset.sum_ite_eq (feasSet ω_gap) (revBlockProd ω_res)]
            rw [hsum_D]
            have hcard_le : ((feasSet ω_gap).card : ℝ) ≤ (36 * (G : ℝ) + 1) ^ 3 := by
              have h1 := hfeas_card b g ω_gap hg1 hgG hb_ndvd
              have h2 : (36 * g + 1) ^ 3 ≤ (36 * G + 1) ^ 3 :=
                Nat.pow_le_pow_left (by omega) 3
              have h3 : ((feasSet ω_gap).card : ℝ) ≤ ((36 * G + 1) ^ 3 : ℕ) := by
                exact_mod_cast h1.trans h2
              simpa using h3
            calc
              (∑ D ∈ feasSet ω_gap, ∑ ω_res : RevPath d_res,
                  if revBlockProd ω_res = D then revBlockPathProb d_res u_t ω_res else 0)
                  ≤ ∑ _D ∈ feasSet ω_gap, (15645 / Real.sqrt ((d_res : ℝ) + 1)) :=
                    Finset.sum_le_sum (fun D _ => revBlock_prod_atom_le d_res u_t D)
              _ = ((feasSet ω_gap).card : ℝ) * (15645 / Real.sqrt ((d_res : ℝ) + 1)) := by simp
              _ ≤ ((36 * (G : ℝ) + 1) ^ 3) * (15645 / Real.sqrt ((d_res : ℝ) + 1)) :=
                    mul_le_mul_of_nonneg_right hcard_le (by positivity)
          calc
            (∑ ω_res : RevPath d_res, ∑ ω_gt : RevPath (g + (W - (t + d_res + g))), _)
                ≤ revBlockPathProb t u ω_pref *
                    (∑ u_mid : Fin 5, ∑ ω_gap : RevPath g, revBlockPathProb g u_mid ω_gap *
                      (∑ ω_res : RevPath d_res,
                        if revBlockProd ω_res ∈ feasSet ω_gap then
                          revBlockPathProb d_res u_t ω_res
                        else 0)) :=
                  (Finset.sum_le_sum (fun ω_res _ => hstep_res ω_res)).trans_eq hswap_inner
            _ ≤ revBlockPathProb t u ω_pref *
                  (∑ u_mid : Fin 5, ∑ ω_gap : RevPath g, revBlockPathProb g u_mid ω_gap *
                    (((36 * (G : ℝ) + 1) ^ 3) * (15645 / Real.sqrt ((d_res : ℝ) + 1)))) := by
                  apply mul_le_mul_of_nonneg_left _ (revBlockPathProb_nonneg t u ω_pref)
                  apply Finset.sum_le_sum; intro u_mid _
                  apply Finset.sum_le_sum; intro ω_gap _
                  exact mul_le_mul_of_nonneg_left (hinner_anti u_mid ω_gap)
                    (revBlockPathProb_nonneg g u_mid ω_gap)
            _ = revBlockPathProb t u ω_pref *
                  (5 * ((36 * (G : ℝ) + 1) ^ 3) * (15645 / Real.sqrt ((d_res : ℝ) + 1))) := by
                  congr 1
                  have hsum_u : ∀ u_mid : Fin 5,
                      (∑ ω_gap : RevPath g, revBlockPathProb g u_mid ω_gap *
                        (((36 * (G : ℝ) + 1) ^ 3) * (15645 / Real.sqrt ((d_res : ℝ) + 1)))) =
                      ((36 * (G : ℝ) + 1) ^ 3) * (15645 / Real.sqrt ((d_res : ℝ) + 1)) := by
                    intro u_mid
                    rw [← Finset.sum_mul, revBlockPathProb_sum_eq_one, one_mul]
                  simp_rw [hsum_u]
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  norm_num; ring
        · have hzero : ∀ ω_rest : RevPath (d_res + (g + (W - (t + d_res + g)))),
              (if term t g (revPathCast heqW ((revPathSplitEquiv t _).symm (ω_pref, ω_rest))) then
                revBlockPathProb W u (revPathCast heqW ((revPathSplitEquiv t _).symm (ω_pref, ω_rest)))
              else 0) = 0 := by
            intro ω_rest
            have hnt : ¬ term t g (revPathCast heqW ((revPathSplitEquiv t _).symm (ω_pref, ω_rest))) := by
              rintro ⟨_, _, _, _, hndvd_full, _, _⟩
              apply hndvd_full
              have hagree : phaseSeq Q inv2Q a₀
                  (revBlockAFn (revPathCast heqW ((revPathSplitEquiv t _).symm (ω_pref, ω_rest)))) t = a_t := by
                apply phaseSeq_congr
                intro i hi
                rw [revBlockAFn_cast heqW, revBlockAFn_split_left _ _ hi]
              rw [hagree]
              exact not_not.mp hb_ndvd
            simp only [hnt, ↓reduceIte]
          simp_rw [hzero]
          rw [Finset.sum_const_zero]
          exact mul_nonneg (revBlockPathProb_nonneg t u ω_pref) (by positivity)
      · have hite : (if isTresPrefix S d_res Q inv2Q a₀ ω_pref = true then
            revBlockPathProb t u ω_pref else 0) = 0 := by
          rw [ite_eq_right]; intro h; exact False.elim (htr h)
        rw [hite, zero_mul]
        have hzero : ∀ ω_rest : RevPath (d_res + (g + (W - (t + d_res + g)))),
            (if term t g (revPathCast heqW ((revPathSplitEquiv t _).symm (ω_pref, ω_rest))) then
              revBlockPathProb W u (revPathCast heqW ((revPathSplitEquiv t _).symm (ω_pref, ω_rest)))
            else 0) = 0 := by
          intro ω_rest
          have hnt : ¬ term t g (revPathCast heqW ((revPathSplitEquiv t _).symm (ω_pref, ω_rest))) := by
            rintro ⟨hle, htr_full, _⟩
            rw [revPathTake_cast_split heqW ω_pref ω_rest] at htr_full
            exact htr htr_full
          simp only [hnt, ↓reduceIte]
        simp_rw [hzero]
        rw [Finset.sum_const_zero]
    · have hzero : ∀ ω : RevPath W, (if term t g ω then revBlockPathProb W u ω else 0) = 0 := by
        intro ω
        have hnt : ¬ term t g ω := by rintro ⟨_, _, hle, _⟩; exact htdg hle
        simp only [hnt, ↓reduceIte]
      simp_rw [hzero]
      rw [Finset.sum_const_zero]
      exact mul_nonneg
        (Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact revBlockPathProb_nonneg _ _ _; exact le_rfl]))
        (by positivity)
  have hswap :
      (∑ ω : RevPath W, ∑ t ∈ Finset.range W, ∑ g ∈ Finset.Icc 1 G,
        if term t g ω then revBlockPathProb W u ω else 0) =
      ∑ t ∈ Finset.range W, ∑ g ∈ Finset.Icc 1 G, ∑ ω : RevPath W,
        if term t g ω then revBlockPathProb W u ω else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    exact Finset.sum_comm
  calc
    (∑ ω : RevPath W, if dyadicExitEv W S d_res H G Q a₀ ω then revBlockPathProb W u ω else 0)
        ≤ ∑ t ∈ Finset.range W, ∑ g ∈ Finset.Icc 1 G, ∑ ω : RevPath W,
            if term t g ω then revBlockPathProb W u ω else 0 :=
          (Finset.sum_le_sum (fun ω _ => hpoint ω)).trans_eq hswap
    _ ≤ ∑ t ∈ Finset.range W, ∑ _g ∈ Finset.Icc 1 G,
          ((∑ ω_pref : RevPath t,
              if isTresPrefix S d_res Q inv2Q a₀ ω_pref = true then
                revBlockPathProb t u ω_pref
              else 0) *
            (5 * ((36 * (G : ℝ) + 1) ^ 3) * (15645 / Real.sqrt ((d_res : ℝ) + 1)))) :=
          Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun g hg => htg_bound t ht g hg))
    _ = (∑ t ∈ Finset.range W, ∑ ω_pref : RevPath t,
            if isTresPrefix S d_res Q inv2Q a₀ ω_pref = true then
              revBlockPathProb t u ω_pref
            else 0) *
          ((G : ℝ) * 5 * ((36 * (G : ℝ) + 1) ^ 3) * (15645 / Real.sqrt ((d_res : ℝ) + 1))) := by
          have hcardG : ((Finset.Icc 1 G).card : ℝ) = (G : ℝ) := by
            have h : (Finset.Icc 1 G).card = G := by rw [Nat.card_Icc]; omega
            exact_mod_cast h
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro t _
          rw [Finset.sum_const, nsmul_eq_mul, hcardG]; ring
    _ ≤ 1 * ((G : ℝ) * 5 * ((36 * (G : ℝ) + 1) ^ 3) * (15645 / Real.sqrt ((d_res : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (isTresPrefix_sum_prob_le_one W S d_res Q inv2Q a₀ u)
            (by positivity)
    _ = (G : ℝ) * 5 * ((36 * (G : ℝ) + 1) ^ 3) * (15645 / Real.sqrt ((d_res : ℝ) + 1)) := one_mul _

/-- Window block count `W = ⌈1.002 * M / 9⌉` from `stages-1-2-fourier.md`, Section 3. -/
noncomputable def windowLen (M : ℝ) : ℕ :=
  Nat.ceil ((1002 / 1000 : ℝ) * M / 9)

/-- Probability under the stationary reversed chain that at most `B` large prephases occur
    during a window of `W` length-9 blocks starting from newest chart `u` and initial phase `a₀`. -/
noncomputable def revWindowFewLargeProb (W Q : ℕ) (u : Fin 5) (a₀ : ℤ) (B : ℕ) : ℝ :=
  ∑ ω : RevPath W,
    if largePhaseCount W Q (inv2Pow9 Q) a₀ (revBlockAFn ω) ≤ B then
      revBlockPathProb W u ω
    else 0

/-- Multi-scale exponent `e_j = 1 / 25^(j + 1)` (yielding disjoint `[e_j, 20 e_j) ⊂ (0, 1)`). -/
noncomputable def scaleExp (j : ℕ) : ℝ :=
  (1 : ℝ) / (25 : ℝ) ^ (j + 1)

noncomputable def scaleS (M : ℝ) (j : ℕ) : ℕ := Nat.ceil (M ^ scaleExp j)
noncomputable def scaleD (M : ℝ) (j : ℕ) : ℕ := Nat.floor (M ^ (10 * scaleExp j))
noncomputable def scaleH (M : ℝ) (j : ℕ) : ℕ := Nat.ceil (M ^ (20 * scaleExp j))
noncomputable def scaleG (B : ℕ) (M : ℝ) (j : ℕ) : ℕ := (B + 1) * scaleS M j + B + 1

/-- Pure Bernoulli lower bound `1 + m * δ ≤ (1 + δ)^m` for `0 ≤ δ`. -/
lemma one_add_mul_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    1 + (m : ℝ) * δ ≤ (1 + δ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have hnn : 0 ≤ (m : ℝ) * δ ^ 2 := by positivity
    nlinarith

/-- Explicit quantitative multi-scale union bound on `revWindowFewLargeProb` given the
    scale-hierarchy inequalities (`stages-1-2-fourier.md`, Lemma 3.1). -/
theorem revWindowFewLargeProb_union_bound (B W Q : ℕ) (hQ : Odd Q) (u : Fin 5) (a₀ : ℤ)
    (hcop : Nat.Coprime a₀.natAbs Q)
    (hM_pos : 0 < log2R (Q : ℝ))
    (h9W_le : ((9 * W : ℕ) : ℝ) ≤ (1005 / 1000 : ℝ) * log2R (Q : ℝ))
    (hdisj : ∀ j < B + 1, scaleH (log2R (Q : ℝ)) (j + 1) ≤ scaleS (log2R (Q : ℝ)) j)
    (hSH : ∀ j < B + 2, 1 ≤ scaleS (log2R (Q : ℝ)) j ∧
      scaleS (log2R (Q : ℝ)) j + 2 * scaleD (log2R (Q : ℝ)) j + 2 < scaleH (log2R (Q : ℝ)) j)
    (hH_gap : ∀ j < B + 2,
      2 * 9 ^ (9 * (scaleG B (log2R (Q : ℝ)) j + scaleD (log2R (Q : ℝ)) j)) <
        2 ^ (9 * (scaleH (log2R (Q : ℝ)) j - 1)))
    (hW_pig : (Nat.floor (log2R (Q : ℝ) / 9) + 1) + (B + 1) * scaleS (log2R (Q : ℝ)) 0 + B < W) :
    revWindowFewLargeProb W Q u a₀ B ≤
      18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * log2R (Q : ℝ)) +
      ∑ j ∈ Finset.range (B + 2),
        ((W : ℝ) ^ 2 * 18 *
            (996423 / 1000000 : ℝ) ^ (9 * (scaleH (log2R (Q : ℝ)) j - scaleS (log2R (Q : ℝ)) j + 1)) +
         (scaleG B (log2R (Q : ℝ)) j : ℝ) * 5 *
            ((36 * (scaleG B (log2R (Q : ℝ)) j : ℝ) + 1) ^ 3) *
            (15645 / Real.sqrt ((scaleD (log2R (Q : ℝ)) j : ℝ) + 1))) := by
  classical
  set M : ℝ := log2R (Q : ℝ)
  set inv2Q := inv2Pow9 Q
  set L_max : ℕ := Nat.floor (M / 9) + 1
  have hinv := two_pow_nine_mul_inv2Pow9_modEq hQ
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := by rcases hQ with ⟨k, rfl⟩; positivity
  have hcover : ∀ ω : RevPath W,
      largePhaseCount W Q inv2Q a₀ (revBlockAFn ω) ≤ B →
      (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (revBlockProd ω : ℝ) ∨
      ∃ j ∈ Finset.range (B + 2),
        realSlopeExitEv W (scaleH M j - scaleS M j + 1) ω ∨
        dyadicExitEv W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q a₀ ω := by
    intro ω hfew
    by_cases hprod : (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (revBlockProd ω : ℝ)
    · exact Or.inl hprod
    · right
      push Not at hprod
      have hprod_lt_Q : revBlockProd ω < Q := by
        have h1 : (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) < (Q : ℝ) := by
          rw [← two_rpow_log2R hQ_posR]
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        have h2 : (revBlockProd ω : ℝ) < (Q : ℝ) := hprod.trans h1
        exact_mod_cast h2
      have hprefix_lt_Q : ∀ i ≤ W, (∏ k ∈ Finset.range i, revBlockAFn ω k) < Q := by
        intro i hiW
        have hle_tot : (∏ k ∈ Finset.range i, revBlockAFn ω k) ≤ revBlockProd ω := by
          have heq_univ : revBlockProd ω = ∏ k ∈ Finset.range W, revBlockAFn ω k := by
            unfold revBlockProd
            rw [← Fin.prod_univ_eq_prod_range (fun k => revBlockAFn ω k) W]
            apply Finset.prod_congr rfl; intro k _; simp [revBlockAFn, k.isLt]
          rw [heq_univ]
          have hsub : Finset.range i ⊆ Finset.range W := Finset.range_mono hiW
          rw [← Finset.prod_sdiff hsub]
          have hpos_sdiff : 1 ≤ ∏ k ∈ Finset.range W \ Finset.range i, revBlockAFn ω k := by
            apply Finset.one_le_prod; intro k _
            unfold revBlockAFn; split_ifs with hk
            · exact (revBlockA_isSmooth357 ω ⟨k, hk⟩).1
            · exact le_rfl
          calc
            ∏ k ∈ Finset.range i, revBlockAFn ω k
                = 1 * ∏ k ∈ Finset.range i, revBlockAFn ω k := (one_mul _).symm
            _ ≤ (∏ k ∈ Finset.range W \ Finset.range i, revBlockAFn ω k) *
                  ∏ k ∈ Finset.range i, revBlockAFn ω k := Nat.mul_le_mul_right _ hpos_sdiff
        exact lt_of_le_of_lt hle_tot hprod_lt_Q
      have hne_all : ∀ i ≤ W, phaseSeq Q inv2Q a₀ (revBlockAFn ω) i ≠ 0 := by
        intro i hiW
        have hpos : 0 < ∏ k ∈ Finset.range i, revBlockAFn ω k := by
          apply Finset.prod_pos; intro k _
          unfold revBlockAFn; split_ifs with hk
          · exact (revBlockA_isSmooth357 ω ⟨k, hk⟩).1
          · exact Nat.zero_lt_one
        exact phaseSeq_ne_zero_of_prod_lt inv2Q hinv a₀ hcop (revBlockAFn ω) i hpos (hprefix_lt_Q i hiW)
      have hOdd_all : ∀ k, Odd (revBlockAFn ω k) := by
        intro k; unfold revBlockAFn; split_ifs with hk
        · exact revBlockA_odd ω ⟨k, hk⟩
        · exact odd_one
      have hAle_all : ∀ k, revBlockAFn ω k ≤ 9 ^ 9 := by
        intro k; unfold revBlockAFn; split_ifs with hk
        · exact revBlockA_le ω ⟨k, hk⟩
        · norm_num
      have hLmax_ok : ∀ a len, a + len ≤ W →
          (∀ k < len, isLargePhase Q (phaseSeq Q inv2Q a₀ (revBlockAFn ω) (a + k)) = false) →
          len ≤ L_max := by
        intro a len halen hsm
        cases len with
        | zero => exact Nat.zero_le _
        | succ r =>
          have h2lt := small_run_two_pow_lt hQ inv2Q hinv a₀ (revBlockAFn ω) a r
            (fun t _ => hOdd_all _) (fun t _ => hAle_all _)
            (fun t ht => hsm t (by omega)) (hne_all a (by omega))
          have h2ltR : (2 : ℝ) ^ ((9 * r : ℕ) : ℝ) < (2 : ℝ) ^ M := by
            rw [Real.rpow_natCast, two_rpow_log2R hQ_posR]
            exact_mod_cast h2lt
          have h9r_lt : ((9 * r : ℕ) : ℝ) < M :=
            (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2ltR
          have hr_lt : (r : ℝ) < M / 9 := by push_cast at h9r_lt; linarith
          have hr_le_fl : r ≤ Nat.floor (M / 9) := Nat.le_floor hr_lt.le
          dsimp [L_max]; omega
      rcases deterministic_two_long_runs
          (fun i => isLargePhase Q (phaseSeq Q inv2Q a₀ (revBlockAFn ω) i))
          W B L_max (scaleS M) (scaleH M) hfew hdisj
          (fun j hj => ⟨(hSH j hj).1, by have := (hSH j hj).2; omega⟩)
          hLmax_ok hW_pig with
        ⟨j, hj, a₁, i₁, a₂, hi1_ge, hi1_lt_a2, ha2_W, hgap_le, hsm1, hi1_big, hmin_tau, hsm2⟩
      refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
      set S := scaleS M j
      set d_res := scaleD M j
      set H := scaleH M j
      set tau := a₁ + S - 1
      have hSHj := hSH j hj
      have htau_le_i1 : tau ≤ i₁ := by omega
      have htau_lt_W : tau < W := by omega
      set v := (phaseSeq Q inv2Q a₀ (revBlockAFn ω) tau).natAbs.factorization 2 / 9
      by_cases hearly : i₁ - tau < v
      · left
        have hgt := early_real_slope_exit hQ inv2Q hinv a₀ (revBlockAFn ω) tau i₁ htau_le_i1
          (fun t _ => hOdd_all _) (fun t _ => hAle_all _)
          (fun t ht => by
            have hrew : tau + t = a₁ + (S - 1 + t) := by omega
            rw [hrew]; exact hsm1 (S - 1 + t) (by omega))
          hi1_big (hne_all tau (by omega)) hearly
        exact ⟨tau, htau_lt_W, i₁ + 1 - tau, by omega, by omega, hgt.le⟩
      · right
        have hstep1 : ∀ k < i₁ - tau,
            2 ^ 9 * phaseSeq Q inv2Q a₀ (revBlockAFn ω) (tau + (k + 1)) =
              (revBlockAFn ω (tau + k) : ℤ) * phaseSeq Q inv2Q a₀ (revBlockAFn ω) (tau + k) := by
          intro k hk
          rcases phaseSeq_carry_step Q inv2Q hinv a₀ (revBlockAFn ω) (tau + k) with ⟨jk, hjk⟩
          have hs1 : |phaseSeq Q inv2Q a₀ (revBlockAFn ω) (tau + k)| * (E_INV : ℤ) < (Q : ℤ) := by
            have h := hsm1 (S - 1 + k) (by omega)
            have hrew : a₁ + (S - 1 + k) = tau + k := by omega
            rw [hrew] at h
            simp only [isLargePhase, decide_eq_false_iff_not, not_le] at h; exact h
          have hs2 : |phaseSeq Q inv2Q a₀ (revBlockAFn ω) (tau + (k + 1))| * (E_INV : ℤ) < (Q : ℤ) := by
            have h := hsm1 (S - 1 + (k + 1)) (by omega)
            have hrew : a₁ + (S - 1 + (k + 1)) = tau + (k + 1) := by omega
            rw [hrew] at h
            simp only [isLargePhase, decide_eq_false_iff_not, not_le] at h; exact h
          exact (small_run_zero_carry Q _ _ _ jk (hAle_all _) hjk hs1 hs2).2
        have hdvd_v := (small_run_two_pow_dvd (i₁ - tau) (fun k => revBlockAFn ω (tau + k))
          (fun k => phaseSeq Q inv2Q a₀ (revBlockAFn ω) (tau + k))
          (fun k _ => hOdd_all _) hstep1).2
        simp only [Nat.add_zero] at hdvd_v
        have h9le_v2 : 9 * (i₁ - tau) ≤ (phaseSeq Q inv2Q a₀ (revBlockAFn ω) tau).natAbs.factorization 2 := by
          have hdvdN : 2 ^ (9 * (i₁ - tau)) ∣ (phaseSeq Q inv2Q a₀ (revBlockAFn ω) tau).natAbs := by
            rcases hdvd_v with ⟨q, hq⟩
            refine ⟨q.natAbs, ?_⟩
            have h := congrArg Int.natAbs hq
            simpa [Int.natAbs_mul] using h
          exact (Nat.prime_two.pow_dvd_iff_le_factorization
            (Int.natAbs_ne_zero.mpr (hne_all tau (by omega)))).mp hdvdN
        have hv_eq : v = i₁ - tau := by omega
        have hd_lt_v : d_res < v := by omega
        set t_res := tau + (v - d_res)
        have ht_res_lt_W : t_res < W := by omega
        have ht_res_add : t_res + d_res = i₁ := by omega
        have hfirst : firstSmallRunEnd S Q inv2Q a₀ (revBlockAFn ω) t_res = some tau := by
          apply firstSmallRunEnd_eq_some_of_first (by omega) (by omega)
          · intro k hk
            have hrew : tau - k = a₁ + (S - 1 - k) := by omega
            rw [hrew]; exact hsm1 (S - 1 - k) (by omega)
          · exact hne_all tau (by omega)
          · exact hmin_tau
        have htr_true : isTresPrefix S d_res Q inv2Q a₀ (revPathTake t_res ht_res_lt_W.le ω) = true := by
          unfold isTresPrefix
          rw [firstSmallRunEnd_congr (fun i hi => revBlockAFn_take ht_res_lt_W.le ω hi), hfirst]
          dsimp only
          rw [phaseSeq_congr Q inv2Q a₀ (k := tau) (fun i hi => revBlockAFn_take ht_res_lt_W.le ω (by omega))]
          simp only [decide_eq_true_eq]
          exact ⟨hd_lt_v, rfl⟩
        have hprod_pref := (small_run_two_pow_dvd (v - d_res) (fun k => revBlockAFn ω (tau + k))
          (fun k => phaseSeq Q inv2Q a₀ (revBlockAFn ω) (tau + k))
          (fun k _ => hOdd_all _) (fun k hk => hstep1 k (by omega))).1
        simp only [Nat.add_zero] at hprod_pref
        have hP_odd : Odd (∏ k ∈ Finset.range (v - d_res), revBlockAFn ω (tau + k)) := by
          have h : ∀ s : Finset ℕ, Odd (∏ k ∈ s, revBlockAFn ω (tau + k)) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.prod_insert ha]; exact (hOdd_all _).mul ih
          exact h _
        have hP_pos : 0 < ∏ k ∈ Finset.range (v - d_res), revBlockAFn ω (tau + k) :=
          Odd.pos hP_odd
        have hfac_t_res :
            (phaseSeq Q inv2Q a₀ (revBlockAFn ω) t_res).natAbs.factorization 2 + 9 * (v - d_res) =
              (phaseSeq Q inv2Q a₀ (revBlockAFn ω) tau).natAbs.factorization 2 := by
          have habs_eq :
              2 ^ (9 * (v - d_res)) * (phaseSeq Q inv2Q a₀ (revBlockAFn ω) t_res).natAbs =
                (∏ k ∈ Finset.range (v - d_res), revBlockAFn ω (tau + k)) *
                  (phaseSeq Q inv2Q a₀ (revBlockAFn ω) tau).natAbs := by
            have h := congrArg Int.natAbs hprod_pref
            have hcast : (∏ k ∈ Finset.range (v - d_res), (revBlockAFn ω (tau + k) : ℤ)) =
                ((∏ k ∈ Finset.range (v - d_res), revBlockAFn ω (tau + k) : ℕ) : ℤ) := by simp
            rw [hcast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h
            simpa [t_res] using h
          have hfac := congrArg (fun n => n.factorization 2) habs_eq
          rw [Nat.factorization_mul (by positivity) (Int.natAbs_ne_zero.mpr (hne_all t_res (by omega))),
            Nat.factorization_mul hP_pos.ne' (Int.natAbs_ne_zero.mpr (hne_all tau (by omega)))] at hfac
          simp only [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
            Finsupp.single_eq_same] at hfac
          have hP_v2 : (∏ k ∈ Finset.range (v - d_res), revBlockAFn ω (tau + k)).factorization 2 = 0 := by
            by_contra hne0
            have h2dvd : 2 ∣ ∏ k ∈ Finset.range (v - d_res), revBlockAFn ω (tau + k) := by
              have h1 := Nat.ordProj_dvd (∏ k ∈ Finset.range (v - d_res), revBlockAFn ω (tau + k)) 2
              exact dvd_trans (dvd_pow_self 2 hne0) h1
            rcases hP_odd with ⟨m, hm⟩
            omega
          rw [hP_v2, zero_add] at hfac
          omega
        have hdvd_tres : (2 ^ (9 * d_res) : ℤ) ∣ phaseSeq Q inv2Q a₀ (revBlockAFn ω) t_res := by
          have hpow_le : 9 * d_res ≤ (phaseSeq Q inv2Q a₀ (revBlockAFn ω) t_res).natAbs.factorization 2 := by
            omega
          have h1 : 2 ^ (9 * d_res) ∣ (phaseSeq Q inv2Q a₀ (revBlockAFn ω) t_res).natAbs :=
            dvd_trans (Nat.pow_dvd_pow 2 hpow_le) (Nat.ordProj_dvd _ 2)
          rcases h1 with ⟨q, hq⟩
          have hdvd_abs : (2 ^ (9 * d_res) : ℤ) ∣ |phaseSeq Q inv2Q a₀ (revBlockAFn ω) t_res| := by
            refine ⟨q, ?_⟩
            have hc : ((phaseSeq Q inv2Q a₀ (revBlockAFn ω) t_res).natAbs : ℤ) =
                (2 ^ (9 * d_res) : ℤ) * (q : ℤ) := by exact_mod_cast hq
            rwa [Int.natCast_natAbs] at hc
          rcases abs_cases (phaseSeq Q inv2Q a₀ (revBlockAFn ω) t_res) with ⟨h, _⟩ | ⟨h, _⟩
          · rwa [h] at hdvd_abs
          · rw [h] at hdvd_abs; exact dvd_neg.mp hdvd_abs
        have hb_ndvd :
            ¬ ((2 ^ 9 : ℤ) ∣ (phaseSeq Q inv2Q a₀ (revBlockAFn ω) t_res / (2 ^ (9 * d_res) : ℤ))) := by
          intro h29
          have hdvd_big : (2 ^ (9 * d_res + 9) : ℤ) ∣ phaseSeq Q inv2Q a₀ (revBlockAFn ω) t_res := by
            rcases hdvd_tres with ⟨b0, hb0⟩
            have hb_eq : phaseSeq Q inv2Q a₀ (revBlockAFn ω) t_res / (2 ^ (9 * d_res) : ℤ) = b0 := by
              rw [hb0, Int.mul_ediv_cancel_left _ (by positivity)]
            rw [hb_eq] at h29
            rcases h29 with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            rw [hb0, hc, pow_add]; ring
          have hdvdN : 2 ^ (9 * d_res + 9) ∣ (phaseSeq Q inv2Q a₀ (revBlockAFn ω) t_res).natAbs := by
            rcases hdvd_big with ⟨c, hc⟩
            refine ⟨c.natAbs, ?_⟩
            have h := congrArg Int.natAbs hc
            simpa [Int.natAbs_mul] using h
          have hle_v2 := (Nat.prime_two.pow_dvd_iff_le_factorization
            (Int.natAbs_ne_zero.mpr (hne_all t_res (by omega)))).mp hdvdN
          omega
        have hstep_res : ∀ k < d_res,
            2 ^ 9 * phaseSeq Q inv2Q a₀ (revBlockAFn ω) (t_res + (k + 1)) =
              (revBlockAFn ω (t_res + k) : ℤ) * phaseSeq Q inv2Q a₀ (revBlockAFn ω) (t_res + k) := by
          intro k hk
          have h1 := hstep1 (v - d_res + k) (by omega)
          have hrew1 : tau + (v - d_res + k + 1) = t_res + (k + 1) := by omega
          have hrew2 : tau + (v - d_res + k) = t_res + k := by omega
          rwa [hrew1, hrew2] at h1
        have hprod_res := (small_run_two_pow_dvd d_res (fun k => revBlockAFn ω (t_res + k))
          (fun k => phaseSeq Q inv2Q a₀ (revBlockAFn ω) (t_res + k))
          (fun k _ => hOdd_all _) hstep_res).1
        simp only [Nat.add_zero] at hprod_res
        have ha_i1_eq :
            phaseSeq Q inv2Q a₀ (revBlockAFn ω) (t_res + d_res) =
              (phaseSeq Q inv2Q a₀ (revBlockAFn ω) t_res / (2 ^ (9 * d_res) : ℤ)) *
                ((∏ k ∈ Finset.range d_res, revBlockAFn ω (t_res + k) : ℕ) : ℤ) := by
          rcases hdvd_tres with ⟨b0, hb0⟩
          have hb_eq : phaseSeq Q inv2Q a₀ (revBlockAFn ω) t_res / (2 ^ (9 * d_res) : ℤ) = b0 := by
            rw [hb0, Int.mul_ediv_cancel_left _ (by positivity)]
          rw [hb_eq]
          have hcast : (∏ k ∈ Finset.range d_res, (revBlockAFn ω (t_res + k) : ℤ)) =
              ((∏ k ∈ Finset.range d_res, revBlockAFn ω (t_res + k) : ℕ) : ℤ) := by simp
          rw [hcast, hb0] at hprod_res
          have hmul : (2 ^ (9 * d_res) : ℤ) * phaseSeq Q inv2Q a₀ (revBlockAFn ω) (t_res + d_res) =
              (2 ^ (9 * d_res) : ℤ) *
                (b0 * ((∏ k ∈ Finset.range d_res, revBlockAFn ω (t_res + k) : ℕ) : ℤ)) := by
            linarith
          exact mul_left_cancel₀ (by positivity : (2 ^ (9 * d_res) : ℤ) ≠ 0) hmul
        have hstep2 : ∀ k < H - 1,
            2 ^ 9 * phaseSeq Q inv2Q a₀ (revBlockAFn ω) (a₂ + (k + 1)) =
              (revBlockAFn ω (a₂ + k) : ℤ) * phaseSeq Q inv2Q a₀ (revBlockAFn ω) (a₂ + k) := by
          intro k hk
          rcases phaseSeq_carry_step Q inv2Q hinv a₀ (revBlockAFn ω) (a₂ + k) with ⟨jk, hjk⟩
          have hs1 : |phaseSeq Q inv2Q a₀ (revBlockAFn ω) (a₂ + k)| * (E_INV : ℤ) < (Q : ℤ) := by
            have h := hsm2 k (by omega)
            simp only [isLargePhase, decide_eq_false_iff_not, not_le] at h; exact h
          have hs2 : |phaseSeq Q inv2Q a₀ (revBlockAFn ω) (a₂ + (k + 1))| * (E_INV : ℤ) < (Q : ℤ) := by
            have h := hsm2 (k + 1) (by omega)
            simp only [isLargePhase, decide_eq_false_iff_not, not_le] at h; exact h
          exact (small_run_zero_carry Q _ _ _ jk (hAle_all _) hjk hs1 hs2).2
        have hdvd_a2 := (small_run_two_pow_dvd (H - 1) (fun k => revBlockAFn ω (a₂ + k))
          (fun k => phaseSeq Q inv2Q a₀ (revBlockAFn ω) (a₂ + k))
          (fun k _ => hOdd_all _) hstep2).2
        simp only [Nat.add_zero] at hdvd_a2
        refine ⟨t_res, ht_res_lt_W, ht_res_lt_W.le, htr_true, a₂ - i₁, by omega, hgap_le,
          by omega, hdvd_tres, hb_ndvd, ha_i1_eq, ?_⟩
        have hrew : t_res + d_res + (a₂ - i₁) = a₂ := by omega
        rwa [hrew]
  unfold revWindowFewLargeProb
  have hpt : ∀ ω : RevPath W,
      (if largePhaseCount W Q inv2Q a₀ (revBlockAFn ω) ≤ B then revBlockPathProb W u ω else 0) ≤
      (if (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (revBlockProd ω : ℝ) then revBlockPathProb W u ω else 0) +
      ∑ j ∈ Finset.range (B + 2),
        ((if realSlopeExitEv W (scaleH M j - scaleS M j + 1) ω then revBlockPathProb W u ω else 0) +
         (if dyadicExitEv W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q a₀ ω then
            revBlockPathProb W u ω else 0)) := by
    intro ω
    have hnn := revBlockPathProb_nonneg W u ω
    have hterm_nn : ∀ j ∈ Finset.range (B + 2),
        0 ≤ (if realSlopeExitEv W (scaleH M j - scaleS M j + 1) ω then revBlockPathProb W u ω else 0) +
          (if dyadicExitEv W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q a₀ ω then
            revBlockPathProb W u ω else 0) :=
      fun _ _ => add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
    have hsum_nn := Finset.sum_nonneg hterm_nn
    have h1nn : 0 ≤ (if (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (revBlockProd ω : ℝ) then
        revBlockPathProb W u ω else 0) := by split_ifs <;> linarith
    by_cases hfew : largePhaseCount W Q inv2Q a₀ (revBlockAFn ω) ≤ B
    · simp only [hfew, ↓reduceIte]
      rcases hcover ω hfew with h1 | ⟨j, hj, h2 | h3⟩
      · simp only [h1, ↓reduceIte]; linarith
      · have hle_j : revBlockPathProb W u ω ≤
            (if realSlopeExitEv W (scaleH M j - scaleS M j + 1) ω then revBlockPathProb W u ω else 0) +
            (if dyadicExitEv W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q a₀ ω then
              revBlockPathProb W u ω else 0) := by
          simp only [h2, ↓reduceIte]; split_ifs <;> linarith
        have hle_sum := hle_j.trans (Finset.single_le_sum hterm_nn hj)
        linarith
      · have hle_j : revBlockPathProb W u ω ≤
            (if realSlopeExitEv W (scaleH M j - scaleS M j + 1) ω then revBlockPathProb W u ω else 0) +
            (if dyadicExitEv W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q a₀ ω then
              revBlockPathProb W u ω else 0) := by
          simp only [h3, ↓reduceIte]; split_ifs <;> linarith
        have hle_sum := hle_j.trans (Finset.single_le_sum hterm_nn hj)
        linarith
    · simp only [hfew, ↓reduceIte]; linarith
  calc
    (∑ ω : RevPath W,
        if largePhaseCount W Q inv2Q a₀ (revBlockAFn ω) ≤ B then revBlockPathProb W u ω else 0)
        ≤ (∑ ω : RevPath W,
            if (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (revBlockProd ω : ℝ) then
              revBlockPathProb W u ω else 0) +
          ∑ j ∈ Finset.range (B + 2),
            ((∑ ω : RevPath W,
              if realSlopeExitEv W (scaleH M j - scaleS M j + 1) ω then
                revBlockPathProb W u ω else 0) +
             (∑ ω : RevPath W,
              if dyadicExitEv W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q a₀ ω then
                revBlockPathProb W u ω else 0)) := by
          have h1 := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hpt ω)
          rw [Finset.sum_add_distrib, Finset.sum_comm] at h1
          refine h1.trans_eq ?_
          congr 1
          apply Finset.sum_congr rfl; intro j _
          exact Finset.sum_add_distrib
    _ ≤ 18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * M) +
          ∑ j ∈ Finset.range (B + 2),
            ((W : ℝ) ^ 2 * 18 * (996423 / 1000000 : ℝ) ^ (9 * (scaleH M j - scaleS M j + 1)) +
             (scaleG B M j : ℝ) * 5 * ((36 * (scaleG B M j : ℝ) + 1) ^ 3) *
               (15645 / Real.sqrt ((scaleD M j : ℝ) + 1))) := by
          refine add_le_add (revBlock_prod_exceed_le W u M h9W_le) (Finset.sum_le_sum ?_)
          intro j hj
          have hj' : j < B + 2 := Finset.mem_range.mp hj
          exact add_le_add
            (real_slope_exit_scale_bound W (scaleH M j - scaleS M j + 1) (by omega) u)
            (dyadic_exit_scale_bound W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q
              hQ a₀ u (hH_gap j hj'))

/-- **Lemma 3.1 (Many large phases per window, `stages-1-2-fourier.md`, Section 3):**
    For every fixed `B : ℕ` and every `ε > 0`, there exists `M₀ > 0` such that for every
    odd `Q` with `log₂ Q ≥ M₀`, every newest chart `u : Fin 5`, and every primitive
    initial phase `a₀` (`Nat.Coprime a₀.natAbs Q`),
    `revWindowFewLargeProb (windowLen (log₂ Q)) Q u a₀ B ≤ ε`. -/
theorem rev_window_few_large_phases_tendsto_zero (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ (Q : ℕ), Odd Q → M₀ ≤ log2R (Q : ℝ) →
        ∀ (u : Fin 5) (a₀ : ℤ), Nat.Coprime a₀.natAbs Q →
          revWindowFewLargeProb (windowLen (log2R (Q : ℝ))) Q u a₀ B ≤ ε := by
  classical
  -- Choose explicit polynomial threshold `Y₀ ≥ 100` for `y_min = M ^ (1 / 25^(B + 2))`
  let Kexp : ℕ := 2 * 25 ^ (B + 2) + 1
  let Cdyad : ℝ := ((B : ℝ) + 2) * (3 * (B : ℝ) + 3) * 5 * (110 * ((B : ℝ) + 1)) ^ 3 * 15645
  let Y₀ : ℝ := max (max 100 (9000 * ((B : ℝ) + 2)))
    (max (max (100 * (Kexp : ℝ)) (54000 / ε))
      (max (3 * Cdyad / ε) (54 * ((B : ℝ) + 2) / ε)))
  have hY0_ge100 : 100 ≤ Y₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hY0_pos : 0 < Y₀ := by linarith
  let M₀ : ℝ := Y₀ ^ (25 ^ (B + 2))
  have hM0_pos : 0 < M₀ := pow_pos hY0_pos _
  refine ⟨M₀, hM0_pos, ?_⟩
  intro Q hQ hM_ge u a₀ hcop
  set M : ℝ := log2R (Q : ℝ)
  set W : ℕ := windowLen M
  have hM_ge_Y0 : Y₀ ≤ M := by
    have hpow : Y₀ ≤ Y₀ ^ (25 ^ (B + 2)) := by
      have h1 : (1 : ℝ) ≤ Y₀ := by linarith
      have hexp : 1 ≤ 25 ^ (B + 2) := Nat.one_le_pow _ _ (by omega)
      calc
        Y₀ = Y₀ ^ 1 := (pow_one Y₀).symm
        _ ≤ Y₀ ^ (25 ^ (B + 2)) := pow_le_pow_right₀ h1 hexp
    exact hpow.trans hM_ge
  have hM_ge100 : 100 ≤ M := hY0_ge100.trans hM_ge_Y0
  have hM_ge1 : 1 ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  -- Key scaling properties for every `j < B + 2`: `y_j := M ^ scaleExp j ≥ Y₀`
  have hy_ge : ∀ j < B + 2, Y₀ ≤ M ^ scaleExp j := by
    intro j hj
    have hexp_ge : scaleExp (B + 1) ≤ scaleExp j := by
      unfold scaleExp
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hY_eq : Y₀ = M₀ ^ scaleExp (B + 1) := by
      dsimp [M₀, scaleExp]
      rw [← Real.rpow_natCast Y₀, ← Real.rpow_mul hY0_pos.le]
      have hne : ((25 : ℝ) ^ (B + 2)) ≠ 0 := by positivity
      have hmul : ((25 ^ (B + 2) : ℕ) : ℝ) * (1 / (25 : ℝ) ^ (B + 2)) = 1 := by
        push_cast; field_simp [hne]
      rw [hmul, Real.rpow_one]
    calc
      Y₀ = M₀ ^ scaleExp (B + 1) := hY_eq
      _ ≤ M ^ scaleExp (B + 1) := Real.rpow_le_rpow hM0_pos.le hM_ge (by unfold scaleExp; positivity)
      _ ≤ M ^ scaleExp j := Real.rpow_le_rpow_of_exponent_le hM_ge1 hexp_ge
  have hy_pow_M : ∀ j : ℕ, (M ^ scaleExp j) ^ (25 ^ (j + 1)) = M := by
    intro j
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
    unfold scaleExp
    have hne : ((25 : ℝ) ^ (j + 1)) ≠ 0 := by positivity
    have hmul : (1 / (25 : ℝ) ^ (j + 1)) * ((25 ^ (j + 1) : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [hne]
    rw [hmul, Real.rpow_one]
  -- Window length inequalities: `9 * W ≤ 1.005 * M` and `W ≤ M`
  have hW_lt : (W : ℝ) < (1002 / 1000 : ℝ) * M / 9 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hW_ge : (1002 / 1000 : ℝ) * M / 9 ≤ (W : ℝ) := Nat.le_ceil _
  have h9W_le : ((9 * W : ℕ) : ℝ) ≤ (1005 / 1000 : ℝ) * M := by
    have hM_ge3000 : 3000 ≤ M := by
      have : 9000 * ((B : ℝ) + 2) ≤ Y₀ := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    push_cast; linarith
  have hW_le_M : (W : ℝ) ≤ M := by linarith
  -- Scale interval disjointness & spacing for `j < B + 2`
  have hdisj : ∀ j < B + 1, scaleH M (j + 1) ≤ scaleS M j := by
    intro j hj
    unfold scaleH scaleS
    set y := M ^ scaleExp j
    have hy100 : 100 ≤ y := hY0_ge100.trans (hy_ge j (by omega))
    have hrew : M ^ (20 * scaleExp (j + 1)) = y ^ ((4 : ℝ) / 5) := by
      dsimp [y, scaleExp]
      rw [← Real.rpow_mul hM_pos.le]
      congr 1; rw [pow_succ]; ring
    rw [hrew]
    have hle_y : y ^ ((4 : ℝ) / 5) + 1 ≤ y := by
      set z := y ^ ((1 : ℝ) / 5)
      have hz_nn : 0 ≤ z := Real.rpow_nonneg (by linarith) _
      have hz5 : z ^ 5 = y := by
        dsimp [z]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      have hz4 : z ^ 4 = y ^ ((4 : ℝ) / 5) := by
        dsimp [z]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      have hz_ge2 : 2 ≤ z := by
        by_contra hlt
        push Not at hlt
        have hlt5 : z ^ 5 < 2 ^ 5 := pow_lt_pow_left₀ hlt hz_nn (by omega)
        norm_num at hlt5
        linarith
      rw [← hz4, ← hz5]
      have hz4_ge : 16 ≤ z ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ z ^ 4 := pow_le_pow_left₀ (by norm_num) hz_ge2 4
      have hz5_ge : 2 * z ^ 4 ≤ z ^ 5 := by
        calc 2 * z ^ 4 ≤ z * z ^ 4 := mul_le_mul_of_nonneg_right hz_ge2 (by positivity)
        _ = z ^ 5 := by ring
      linarith
    have hceil_lt : (Nat.ceil (y ^ ((4 : ℝ) / 5)) : ℝ) < y ^ ((4 : ℝ) / 5) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
    have hlt_S : (Nat.ceil (y ^ ((4 : ℝ) / 5)) : ℝ) < (Nat.ceil y : ℝ) :=
      lt_of_lt_of_le (hceil_lt.trans_le hle_y) (Nat.le_ceil y)
    exact Nat.le_of_lt (by exact_mod_cast hlt_S)
  have hSH : ∀ j < B + 2, 1 ≤ scaleS M j ∧ scaleS M j + 2 * scaleD M j + 2 < scaleH M j := by
    intro j hj
    set y := M ^ scaleExp j
    have hy100 : 100 ≤ y := hY0_ge100.trans (hy_ge j hj)
    have h10 : M ^ (10 * scaleExp j) = y ^ 10 := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, mul_comm]; norm_num
    have h20 : M ^ (20 * scaleExp j) = y ^ 20 := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, mul_comm]; norm_num
    have hS_lt : (scaleS M j : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
    have hS_ge1 : 1 ≤ scaleS M j := by
      have : (1 : ℝ) ≤ (scaleS M j : ℝ) := (by linarith : (1 : ℝ) ≤ y).trans (Nat.le_ceil y)
      exact_mod_cast this
    have hD_le : (scaleD M j : ℝ) ≤ y ^ 10 := by
      unfold scaleD; rw [h10]; exact Nat.floor_le (by positivity)
    have hH_ge : y ^ 20 ≤ (scaleH M j : ℝ) := by
      unfold scaleH; rw [h20]; exact Nat.le_ceil _
    have hgapR : (scaleS M j : ℝ) + 2 * (scaleD M j : ℝ) + 2 < (scaleH M j : ℝ) := by
      have hy10_ge : 100 ≤ y ^ 10 := by
        calc (100 : ℝ) ≤ y := hy100
        _ = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ 10 := pow_le_pow_right₀ (by linarith) (by omega)
      have hy_le10 : y ≤ y ^ 10 := by
        calc y = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ 10 := pow_le_pow_right₀ (by linarith) (by omega)
      have h100y10 : 100 * y ^ 10 ≤ y ^ 20 := by
        calc 100 * y ^ 10 ≤ y ^ 10 * y ^ 10 := mul_le_mul_of_nonneg_right hy10_ge (by positivity)
        _ = y ^ 20 := by ring
      linarith
    exact ⟨hS_ge1, by exact_mod_cast hgapR⟩
  -- Gap-elimination condition `2 * 9^(9*(G + d)) < 2^(9*(H - 1))` for every `j < B + 2`
  have hH_gap : ∀ j < B + 2,
      2 * 9 ^ (9 * (scaleG B M j + scaleD M j)) < 2 ^ (9 * (scaleH M j - 1)) := by
    intro j hj
    set y := M ^ scaleExp j
    have hyY0 : Y₀ ≤ y := hy_ge j hj
    have hy100 : 100 ≤ y := hY0_ge100.trans hyY0
    have hyB : 9000 * ((B : ℝ) + 2) ≤ y :=
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hyY0
    have h10 : M ^ (10 * scaleExp j) = y ^ 10 := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, mul_comm]; norm_num
    have h20 : M ^ (20 * scaleExp j) = y ^ 20 := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, mul_comm]; norm_num
    have hS_lt : (scaleS M j : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
    have hD_le : (scaleD M j : ℝ) ≤ y ^ 10 := by unfold scaleD; rw [h10]; exact Nat.floor_le (by positivity)
    have hH_ge : y ^ 20 ≤ (scaleH M j : ℝ) := by unfold scaleH; rw [h20]; exact Nat.le_ceil _
    have hG_le : (scaleG B M j : ℝ) ≤ y ^ 2 := by
      unfold scaleG
      push_cast
      have hB_le : ((B : ℝ) + 1) * (scaleS M j : ℝ) ≤ ((B : ℝ) + 1) * (y + 1) :=
        mul_le_mul_of_nonneg_left hS_lt.le (by positivity)
      have hB1 : ((B : ℝ) + 1) * (y + 1) ≤ (y / 10) * (2 * y) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have hy_sq : y ≤ y ^ 2 := by
        calc y = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ 2 := pow_le_pow_right₀ (by linarith) (by omega)
      have hmul_sq : (y / 10) * (2 * y) = (1 / 5 : ℝ) * y ^ 2 := by ring
      linarith
    have hexpR : 4 * ((scaleG B M j : ℝ) + (scaleD M j : ℝ)) + 2 < (scaleH M j : ℝ) := by
      have hy10_ge : y ^ 2 ≤ y ^ 10 := pow_le_pow_right₀ (by linarith) (by omega)
      have hy10_100 : 100 ≤ y ^ 10 := by
        calc (100 : ℝ) ≤ y := hy100
        _ = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ 10 := pow_le_pow_right₀ (by linarith) (by omega)
      have h100y10 : 100 * y ^ 10 ≤ y ^ 20 := by
        calc 100 * y ^ 10 ≤ y ^ 10 * y ^ 10 := mul_le_mul_of_nonneg_right hy10_100 (by positivity)
        _ = y ^ 20 := by ring
      linarith
    have hexpN : 36 * (scaleG B M j + scaleD M j) + 1 < 9 * (scaleH M j - 1) := by
      have h1 : 4 * (scaleG B M j + scaleD M j) + 2 < scaleH M j := by exact_mod_cast hexpR
      omega
    calc
      2 * 9 ^ (9 * (scaleG B M j + scaleD M j))
          ≤ 2 * (2 ^ 4) ^ (9 * (scaleG B M j + scaleD M j)) :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : 9 ≤ 2 ^ 4) _)
      _ = 2 ^ (36 * (scaleG B M j + scaleD M j) + 1) := by
            rw [← pow_mul, pow_succ']; congr 1; ring
      _ < 2 ^ (9 * (scaleH M j - 1)) := Nat.pow_lt_pow_right (by omega) hexpN
  -- Pigeonhole budget `L_max + (B + 1) * scaleS M 0 + B < W` with `L_max = ⌊M / 9⌋ + 1`
  set L_max : ℕ := Nat.floor (M / 9) + 1
  have hW_pig : L_max + (B + 1) * scaleS M 0 + B < W := by
    set y0 := M ^ scaleExp 0
    have hy0_Y0 : Y₀ ≤ y0 := hy_ge 0 (by omega)
    have hy0_B : 9000 * ((B : ℝ) + 2) ≤ y0 :=
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hy0_Y0
    have hy0_100 : 100 ≤ y0 := hY0_ge100.trans hy0_Y0
    have hM_eq : y0 ^ 25 = M := by simpa using hy_pow_M 0
    have hS0_lt : (scaleS M 0 : ℝ) < y0 + 1 := Nat.ceil_lt_add_one (by linarith)
    have hLmax_le : (L_max : ℝ) ≤ M / 9 + 1 := by
      dsimp [L_max]; push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ M / 9)]
    have hy0_25 : 100 * y0 ^ 2 ≤ M := by
      rw [← hM_eq]
      calc 100 * y0 ^ 2 ≤ y0 * y0 ^ 2 := mul_le_mul_of_nonneg_right hy0_100 (by positivity)
      _ = y0 ^ 3 := by ring
      _ ≤ y0 ^ 25 := pow_le_pow_right₀ (by linarith) (by omega)
    have hBS0 : ((B : ℝ) + 1) * (scaleS M 0 : ℝ) ≤ (1 / 450000 : ℝ) * M := by
      have h1 : ((B : ℝ) + 1) * (scaleS M 0 : ℝ) ≤ (y0 / 9000) * (2 * y0) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have h2 : (y0 / 9000) * (2 * y0) = (1 / 4500 : ℝ) * y0 ^ 2 := by ring
      linarith
    have hB_le_M : (B : ℝ) ≤ (1 / 900000 : ℝ) * M := by
      have hy0_le_M : 100 * y0 ≤ M := by
        have h1 : y0 ≤ y0 ^ 2 := by
          calc y0 = y0 ^ 1 := (pow_one y0).symm
          _ ≤ y0 ^ 2 := pow_le_pow_right₀ (by linarith) (by omega)
        linarith
      linarith
    have hW_big : 1000000 ≤ M := by
      have h10000 : (10000 : ℝ) ≤ y0 ^ 2 := by
        calc (10000 : ℝ) = 100 ^ 2 := by norm_num
        _ ≤ y0 ^ 2 := pow_le_pow_left₀ (by norm_num) hy0_100 2
      linarith
    have hltR : (L_max : ℝ) + ((B : ℝ) + 1) * (scaleS M 0 : ℝ) + (B : ℝ) < (W : ℝ) := by
      linarith
    exact_mod_cast hltR
  have hunion := revWindowFewLargeProb_union_bound B W Q hQ u a₀ hcop hM_pos h9W_le
    hdisj hSH hH_gap hW_pig
  -- Finally bound all 3 contributions each by `ε / 3`!
  have hterm1 : 18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * M) ≤ ε / 3 := by
    have hM_big : 54000 / ε ≤ M :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hM_ge_Y0)
    have hM_ge3000 : 3000 ≤ M := by
      have : 9000 * ((B : ℝ) + 2) ≤ Y₀ := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    set n := Nat.floor ((39 / 10000 : ℝ) * M)
    have hn_ge : (1 / 1000 : ℝ) * M ≤ (n : ℝ) := by
      have h1 : (39 / 10000 : ℝ) * M - 1 < (n : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hpow_ge : (1 / 1000 : ℝ) * M ≤ (2 : ℝ) ^ ((39 / 10000 : ℝ) * M) := by
      have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((39 / 10000 : ℝ) * M) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
      exact hn_ge.trans (h1.trans h2)
    have hinv_le : (2 : ℝ) ^ (-(39 / 10000 : ℝ) * M) ≤ 1000 / M := by
      have hneg : -(39 / 10000 : ℝ) * M = -((39 / 10000 : ℝ) * M) := by ring
      rw [hneg, Real.rpow_neg (by norm_num), inv_eq_one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _) hM_pos]
      linarith
    have h18_le : 18 * (1000 / M) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_iff₀ hM_pos]
      have h2 := (div_le_iff₀ hε).mp hM_big
      linarith
    exact (mul_le_mul_of_nonneg_left hinv_le (by norm_num)).trans h18_le
  have hterm_scale : ∀ j ∈ Finset.range (B + 2),
      (W : ℝ) ^ 2 * 18 * (996423 / 1000000 : ℝ) ^ (9 * (scaleH M j - scaleS M j + 1)) +
      (scaleG B M j : ℝ) * 5 * ((36 * (scaleG B M j : ℝ) + 1) ^ 3) *
        (15645 / Real.sqrt ((scaleD M j : ℝ) + 1)) ≤
      (18 / Y₀) + (Cdyad / ((B : ℝ) + 2)) / Y₀ := by
    intro j hj
    have hj' : j < B + 2 := Finset.mem_range.mp hj
    set y := M ^ scaleExp j
    have hyY0 : Y₀ ≤ y := hy_ge j hj'
    have hy100 : 100 ≤ y := hY0_ge100.trans hyY0
    have hy_pos : 0 < y := by linarith
    have h10 : M ^ (10 * scaleExp j) = y ^ 10 := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, mul_comm]; norm_num
    have h20 : M ^ (20 * scaleExp j) = y ^ 20 := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, mul_comm]; norm_num
    have hS_lt : (scaleS M j : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
    have hH_ge : y ^ 20 ≤ (scaleH M j : ℝ) := by unfold scaleH; rw [h20]; exact Nat.le_ceil _
    -- Bound real-slope term by `18 / Y₀` via Bernoulli `(1 + 3/97)^m ≥ y`
    have hslope_le :
        (W : ℝ) ^ 2 * 18 * (996423 / 1000000 : ℝ) ^ (9 * (scaleH M j - scaleS M j + 1)) ≤ 18 / Y₀ := by
      set n := scaleH M j - scaleS M j + 1
      have hlam9 : (996423 / 1000000 : ℝ) ^ 9 ≤ 97 / 100 := by norm_num
      have hK_le_y : 100 * (Kexp : ℝ) ≤ y :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hyY0)
      have hn_ge : (Kexp : ℝ) * (34 * y) ≤ (n : ℝ) := by
        have h1 : (scaleH M j : ℝ) - (scaleS M j : ℝ) ≤ (n : ℝ) := by
          dsimp [n]
          have hSHj := (hSH j hj').2
          have hsub : ((scaleH M j - scaleS M j : ℕ) : ℝ) = (scaleH M j : ℝ) - (scaleS M j : ℝ) :=
            Nat.cast_sub (by omega)
          push_cast; linarith
        have hy20_big : (Kexp : ℝ) * (34 * y) + (y + 1) ≤ y ^ 20 := by
          have h100y2 : 100 * y ^ 2 ≤ y ^ 20 := by
            calc 100 * y ^ 2 ≤ y * y ^ 2 := mul_le_mul_of_nonneg_right hy100 (by positivity)
            _ = y ^ 3 := by ring
            _ ≤ y ^ 20 := pow_le_pow_right₀ (by linarith) (by omega)
          have hKy : (Kexp : ℝ) * (34 * y) ≤ (y / 100) * (34 * y) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have h1 : (y / 100) * (34 * y) = (34 / 100 : ℝ) * y ^ 2 := by ring
          have hy_le_sq : y ≤ y ^ 2 := by
            calc y = y ^ 1 := (pow_one y).symm
            _ ≤ y ^ 2 := pow_le_pow_right₀ (by linarith) (by omega)
          have hy2_ge100 : 100 ≤ y ^ 2 := by linarith
          linarith
        linarith
      set m := n / Kexp
      have hK_pos : 0 < Kexp := by dsimp [Kexp]; positivity
      have hm_ge : 33 * y ≤ (m : ℝ) := by
        have hdiv : (n : ℝ) / (Kexp : ℝ) - 1 < (m : ℝ) := by
          have hq : Kexp * m + Kexp > n := by
            change n < Kexp * (n / Kexp) + Kexp
            rw [mul_comm]
            exact Nat.lt_div_mul_add hK_pos
          have hqR : (Kexp : ℝ) * (m : ℝ) + (Kexp : ℝ) > (n : ℝ) := by exact_mod_cast hq
          have hK_posR : (0 : ℝ) < (Kexp : ℝ) := Nat.cast_pos.mpr hK_pos
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_posR]
          linarith
        have h34 : 34 * y ≤ (n : ℝ) / (Kexp : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hK_pos)]; linarith
        linarith
      have hbern : y ≤ ((100 / 97 : ℝ)) ^ m := by
        have h10097 : (100 / 97 : ℝ) = 1 + 3 / 97 := by norm_num
        rw [h10097]
        have hb := one_add_mul_le_pow (by norm_num : (0 : ℝ) ≤ 3 / 97) m
        linarith
      have hpow_ge : y ^ Kexp ≤ (100 / 97 : ℝ) ^ n := by
        have hKm_le : Kexp * m ≤ n := Nat.mul_div_le n Kexp
        calc
          y ^ Kexp ≤ ((100 / 97 : ℝ) ^ m) ^ Kexp := pow_le_pow_left₀ hy_pos.le hbern Kexp
          _ = (100 / 97 : ℝ) ^ (Kexp * m) := by rw [← pow_mul, mul_comm]
          _ ≤ (100 / 97 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hKm_le
      have hdecay : (996423 / 1000000 : ℝ) ^ (9 * n) ≤ 1 / y ^ Kexp := by
        have h1 : (996423 / 1000000 : ℝ) ^ (9 * n) ≤ (97 / 100 : ℝ) ^ n := by
          rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hlam9 n
        have h2 : (97 / 100 : ℝ) ^ n ≤ 1 / y ^ Kexp := by
          rw [le_div_iff₀ (pow_pos hy_pos Kexp)]
          have hinv100 : (97 / 100 : ℝ) ^ n * (100 / 97 : ℝ) ^ n = 1 := by
            rw [← mul_pow]; norm_num
          have hmul := mul_le_mul_of_nonneg_left hpow_ge (by positivity : (0 : ℝ) ≤ (97 / 100 : ℝ) ^ n)
          linarith
        exact h1.trans h2
      have hW2_le : (W : ℝ) ^ 2 ≤ y ^ (2 * 25 ^ (B + 2)) := by
        have hM_le : M ≤ y ^ (25 ^ (B + 2)) := by
          rw [← hy_pow_M j]
          exact pow_le_pow_right₀ (by linarith) (Nat.pow_le_pow_right (by omega) (by omega))
        calc
          (W : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg W) hW_le_M 2
          _ ≤ (y ^ (25 ^ (B + 2))) ^ 2 := pow_le_pow_left₀ hM_pos.le hM_le 2
          _ = y ^ (2 * 25 ^ (B + 2)) := by rw [← pow_mul, mul_comm]
      calc
        (W : ℝ) ^ 2 * 18 * (996423 / 1000000 : ℝ) ^ (9 * n)
            ≤ y ^ (2 * 25 ^ (B + 2)) * 18 * (1 / y ^ Kexp) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hW2_le (by norm_num)) hdecay
                (by positivity) (by positivity)
        _ = 18 / y := by
              dsimp [Kexp]
              have hne : y ^ (2 * 25 ^ (B + 2)) ≠ 0 := (pow_pos hy_pos _).ne'
              rw [pow_succ y (2 * 25 ^ (B + 2))]
              field_simp [hne, hy_pos.ne']
        _ ≤ 18 / Y₀ := div_le_div_of_nonneg_left (by norm_num) hY0_pos hyY0
    -- Bound dyadic-exit term by `(Cdyad / (B + 2)) / Y₀`
    have hdyad_le :
        (scaleG B M j : ℝ) * 5 * ((36 * (scaleG B M j : ℝ) + 1) ^ 3) *
          (15645 / Real.sqrt ((scaleD M j : ℝ) + 1)) ≤
        (Cdyad / ((B : ℝ) + 2)) / Y₀ := by
      have hG_le : (scaleG B M j : ℝ) ≤ (3 * (B : ℝ) + 3) * y := by
        unfold scaleG
        push_cast
        have h1 : ((B : ℝ) + 1) * (scaleS M j : ℝ) ≤ ((B : ℝ) + 1) * (2 * y) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : ((B : ℝ) + 1) * 1 ≤ ((B : ℝ) + 1) * y :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h36G_le : 36 * (scaleG B M j : ℝ) + 1 ≤ 110 * ((B : ℝ) + 1) * y := by
        have h1 : (1 : ℝ) ≤ ((B : ℝ) + 1) * y := by
          calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ ((B : ℝ) + 1) * y := mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
        linarith
      have hsqrt_ge : y ^ 5 ≤ Real.sqrt ((scaleD M j : ℝ) + 1) := by
        have hfl : y ^ 10 < (scaleD M j : ℝ) + 1 := by
          unfold scaleD; rw [h10]; exact Nat.lt_floor_add_one _
        have hsq : (y ^ 5) ^ 2 = y ^ 10 := by ring
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ y ^ 5), hsq]
        exact Real.sqrt_le_sqrt hfl.le
      have hinv_sqrt : 15645 / Real.sqrt ((scaleD M j : ℝ) + 1) ≤ 15645 / y ^ 5 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hy_pos 5) hsqrt_ge
      have hnum_le :
          (scaleG B M j : ℝ) * 5 * ((36 * (scaleG B M j : ℝ) + 1) ^ 3) ≤
            (3 * (B : ℝ) + 3) * y * 5 * ((110 * ((B : ℝ) + 1) * y) ^ 3) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hG_le (by norm_num))
          (pow_le_pow_left₀ (by positivity) h36G_le 3) (by positivity) (by positivity)
      calc
        (scaleG B M j : ℝ) * 5 * ((36 * (scaleG B M j : ℝ) + 1) ^ 3) *
            (15645 / Real.sqrt ((scaleD M j : ℝ) + 1))
            ≤ ((3 * (B : ℝ) + 3) * y * 5 * ((110 * ((B : ℝ) + 1) * y) ^ 3)) * (15645 / y ^ 5) :=
              mul_le_mul hnum_le hinv_sqrt (by positivity) (by positivity)
        _ = (Cdyad / ((B : ℝ) + 2)) / y := by
              dsimp [Cdyad]
              have hB2 : ((B : ℝ) + 2) ≠ 0 := by positivity
              field_simp [hB2, hy_pos.ne']
        _ ≤ (Cdyad / ((B : ℝ) + 2)) / Y₀ :=
              div_le_div_of_nonneg_left (by dsimp [Cdyad]; positivity) hY0_pos hyY0
    exact add_le_add hslope_le hdyad_le
  have hsum_scales :
      (∑ j ∈ Finset.range (B + 2),
        ((W : ℝ) ^ 2 * 18 * (996423 / 1000000 : ℝ) ^ (9 * (scaleH M j - scaleS M j + 1)) +
         (scaleG B M j : ℝ) * 5 * ((36 * (scaleG B M j : ℝ) + 1) ^ 3) *
           (15645 / Real.sqrt ((scaleD M j : ℝ) + 1)))) ≤
      ε / 3 + ε / 3 := by
    have h1 := Finset.sum_le_sum hterm_scale
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hB2_pos : (0 : ℝ) < (B : ℝ) + 2 := by positivity
    have hrew : ((B + 2 : ℕ) : ℝ) * (18 / Y₀ + (Cdyad / ((B : ℝ) + 2)) / Y₀) =
        18 * ((B : ℝ) + 2) / Y₀ + Cdyad / Y₀ := by
      push_cast; field_simp [hB2_pos.ne']
    rw [hrew] at h1
    have hY_slope : 54 * ((B : ℝ) + 2) / ε ≤ Y₀ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hY_dyad : 3 * Cdyad / ε ≤ Y₀ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hs1 : 18 * ((B : ℝ) + 2) / Y₀ ≤ ε / 3 := by
      rw [div_le_iff₀ hY0_pos]
      have h := (div_le_iff₀ hε).mp hY_slope
      linarith
    have hs2 : Cdyad / Y₀ ≤ ε / 3 := by
      rw [div_le_iff₀ hY0_pos]
      have h := (div_le_iff₀ hε).mp hY_dyad
      linarith
    linarith
  linarith

end OuroborosNaturalDensity
