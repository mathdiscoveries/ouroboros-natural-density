/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosNaturalDensity.Stage2Fourier
public import OuroborosNaturalDensity.Stage3Census

@[expose] public section

namespace OuroborosNaturalDensity

/-!
# Stage 3 Reversed Markov Concentration, Exponential Mixing, and Parameter Inequalities

Pure-kernel Lean 4 formalization (complete proof, standard Lean axioms only) of the shared
probabilistic and analytic infrastructure for Stages 3 and 4 of
`papers/ouroboros/research/natural-density-almost-bounded/stages-3-4-transport-density.md`:

1. Exact 5-state reversed Markov transition kernel, terminal reward `h(s) = 1 / (5 * π_s)`,
   and exact prefix-suffix Markov factorization (`revWordProb_split`, `revWordProb_prefix_marginal`).
2. Closed-form 5-state Poisson potential `(I - P_rev) g = f`, elementary finite Hoeffding's lemma
   (zero convexity/measure-theory imports), and finite-sum Markov Azuma–Hoeffding concentration.
3. Concrete concentration bounds for all four Stage 3/4 observables: prime valuations
   `v_3(A_n), v_5(A_n), v_7(A_n)` (upper and lower tails), log-slope `S_n = n log 2 - log A_n`
   (two-sided concentration and late-barrier tail beyond `h_0`), and reversed offset fractional
   moment `E_rev[(B_k / 2^k)^{11/100}] ≤ 5100`.
4. Exponential mixing of the 5-state reversed chain (`|E_rev[h(s_j) | s_0 = u] - 1| ≤ 6 * (96/100)^j`).
5. Exact pure-kernel parameter inequalities (`check.py`, `verify_stage3_4_parameters`) and universal `O(1)`
   modulus-cut iteration count (`N_cuts = 256`, independent of `L`).
-/

/-! ## 1. Reversed 5-State Markov Chain and Exact Prefix-Suffix Factorization -/

/-- Stationary reversed single-edge probability from newest state `u` to predecessor `(s, b)`. -/
noncomputable def revEdgeProb (u s : Fin 5) (b : Bool) : ℝ :=
  if nextState s b = u then (1 / 2 : ℝ) * ((piNum s : ℝ) / (piNum u : ℝ)) else 0

/-- Stationary reversed 1-step state transition probability `P_rev(u, s)`. -/
noncomputable def revTransProb (u s : Fin 5) : ℝ :=
  revEdgeProb u s false + revEdgeProb u s true

/-- Exact reversed path weight `(1 / 2^n) * (π(s) / π(u))`. -/
noncomputable def revPathWt (n : ℕ) (s u : Fin 5) : ℝ :=
  ((1 : ℝ) / 2 ^ n) * ((piNum s : ℝ) / (piNum u : ℝ))

/-- Terminal reward `h(s) = 1 / (5 * π_s) = 3 / piNum s`: for a reversed path conditioned on
    endpoint `u` with weight `revPathWt n s u = 2^{-n} * (π_s / π_u)`, multiplying by `h(s)` gives
    `2^{-n} / (5 * π_u)`, and multiplying by the endpoint stationary mass `π_u` (as in
    `Stage4Coarse.lean`) recovers the forward path weight `2^{-n} / 5`. -/
noncomputable def revTermReward (s : Fin 5) : ℝ :=
  (3 : ℝ) / (piNum s : ℝ)

lemma piNum_pos_real (s : Fin 5) : (0 : ℝ) < (piNum s : ℝ) := by
  fin_cases s <;> norm_num [piNum]

lemma revPathWt_nonneg (n : ℕ) (s u : Fin 5) : 0 ≤ revPathWt n s u := by
  unfold revPathWt
  have h1 := piNum_pos_real s
  have h2 := piNum_pos_real u
  positivity

lemma revTermReward_bounds (s : Fin 5) :
    (3 / 5 : ℝ) ≤ revTermReward s ∧ revTermReward s ≤ 3 := by
  fin_cases s <;> norm_num [revTermReward, piNum]

lemma revEdgeProb_nonneg (u s : Fin 5) (b : Bool) : 0 ≤ revEdgeProb u s b := by
  unfold revEdgeProb
  split_ifs
  · have h1 := piNum_pos_real s
    have h2 := piNum_pos_real u
    positivity
  · exact le_rfl

lemma revTransProb_nonneg (u s : Fin 5) : 0 ≤ revTransProb u s :=
  add_nonneg (revEdgeProb_nonneg u s false) (revEdgeProb_nonneg u s true)

lemma revEdgeProb_sum_eq_one (u : Fin 5) :
    (∑ s : Fin 5, ∑ b : Bool, revEdgeProb u s b) = 1 := by
  fin_cases u <;>
    simp [revEdgeProb, nextState, evenDst, oddDst, piNum, Fin.sum_univ_five] <;>
    norm_num

lemma revTransProb_sum_eq_one (u : Fin 5) :
    (∑ s : Fin 5, revTransProb u s) = 1 := by
  have h := revEdgeProb_sum_eq_one u
  simpa [revTransProb, Fintype.sum_bool, add_comm] using h

lemma revTransProb_stationary (s : Fin 5) :
    (∑ u : Fin 5, ((piNum u : ℝ) / 15) * revTransProb u s) = (piNum s : ℝ) / 15 := by
  fin_cases s <;>
    simp [revTransProb, revEdgeProb, nextState, evenDst, oddDst, piNum, Fin.sum_univ_five] <;>
    norm_num

lemma revTermReward_stationary_mean :
    (∑ s : Fin 5, ((piNum s : ℝ) / 15) * revTermReward s) = 1 := by
  simp [revTermReward, piNum, Fin.sum_univ_five]
  norm_num

/-- Exact reversed Markov prefix-suffix splitting for any observable `F` on `(Fin (k + m) → Bool)`:
    summing over length-`(k + m)` reversed paths from newest chart `u` factors cleanly into the
    newest `k` bits from intermediate state `s_mid` and the older `m` bits from `s_0` to `s_mid`. -/
theorem revWordProb_split (k m : ℕ) (u : Fin 5)
    (F : Fin 5 → (Fin (k + m) → Bool) → ℝ) :
    (∑ s : Fin 5, ∑ w : Fin (k + m) → Bool,
      if (wordAff s (List.ofFn w)).1 = u then revPathWt (k + m) s u * F s w else 0) =
    ∑ s_mid : Fin 5, ∑ w_new : Fin k → Bool,
      if (wordAff s_mid (List.ofFn w_new)).1 = u then
        revPathWt k s_mid u *
          (∑ s : Fin 5, ∑ w_old : Fin m → Bool,
            if (wordAff s (List.ofFn w_old)).1 = s_mid then
              revPathWt m s s_mid * F s (finAppendEquiv k m (w_new, w_old))
            else 0)
      else 0 := by
  have hre : ∀ s : Fin 5,
      (∑ w : Fin (k + m) → Bool,
        if (wordAff s (List.ofFn w)).1 = u then revPathWt (k + m) s u * F s w else 0) =
      ∑ w_new : Fin k → Bool, ∑ w_old : Fin m → Bool,
        if (wordAff (wordAff s (List.ofFn w_old)).1 (List.ofFn w_new)).1 = u then
          revPathWt (k + m) s u * F s (finAppendEquiv k m (w_new, w_old))
        else 0 := by
    intro s
    rw [← Equiv.sum_comp (finAppendEquiv k m), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro w_new _
    apply Finset.sum_congr rfl; intro w_old _
    rw [list_ofFn_finAppendEquiv, (wordAff_append s (List.ofFn w_new) (List.ofFn w_old)).1]
  simp_rw [hre]
  have hpart : ∀ s : Fin 5, ∀ w_new : Fin k → Bool, ∀ w_old : Fin m → Bool,
      (if (wordAff (wordAff s (List.ofFn w_old)).1 (List.ofFn w_new)).1 = u then
        revPathWt (k + m) s u * F s (finAppendEquiv k m (w_new, w_old))
      else 0) =
      ∑ s_mid : Fin 5,
        if (wordAff s_mid (List.ofFn w_new)).1 = u ∧ (wordAff s (List.ofFn w_old)).1 = s_mid then
          revPathWt k s_mid u * (revPathWt m s s_mid * F s (finAppendEquiv k m (w_new, w_old)))
        else 0 := by
    intro s w_new w_old
    rw [Finset.sum_eq_single (wordAff s (List.ofFn w_old)).1]
    · simp only [and_true]
      split_ifs
      · unfold revPathWt
        have hsm : (piNum (wordAff s (List.ofFn w_old)).1 : ℝ) ≠ 0 := (piNum_pos_real _).ne'
        rw [pow_add]
        field_simp [hsm]
      · rfl
    · intro s_mid _ hne
      have hne' : ¬ ((wordAff s (List.ofFn w_old)).1 = s_mid) := fun h => hne h.symm
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpart]
  -- Reorder sums: `s`, `w_new`, `w_old`, `s_mid` -> `s_mid`, `w_new`, `s`, `w_old`
  trans (∑ s : Fin 5, ∑ s_mid : Fin 5, ∑ w_new : Fin k → Bool, ∑ w_old : Fin m → Bool,
      if (wordAff s_mid (List.ofFn w_new)).1 = u ∧ (wordAff s (List.ofFn w_old)).1 = s_mid then
        revPathWt k s_mid u * (revPathWt m s s_mid * F s (finAppendEquiv k m (w_new, w_old)))
      else 0)
  · apply Finset.sum_congr rfl; intro s _
    rw [Finset.sum_comm]
    trans (∑ w_new : Fin k → Bool, ∑ s_mid : Fin 5, ∑ w_old : Fin m → Bool,
        if (wordAff s_mid (List.ofFn w_new)).1 = u ∧ (wordAff s (List.ofFn w_old)).1 = s_mid then
          revPathWt k s_mid u * (revPathWt m s s_mid * F s (finAppendEquiv k m (w_new, w_old)))
        else 0)
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w_new _
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s_mid _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w_new _
    by_cases hu : (wordAff s_mid (List.ofFn w_new)).1 = u
    · simp only [hu, true_and, ↓reduceIte]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w_old _
      split_ifs <;> ring
    · simp [hu]

/-- Exact newest-`k` marginal law: an observable depending only on the newest `k` reverse edges
    `(s_mid, w_new)` has identical expectation under `revWordProb (k + m) u` and `revWordProb k u`. -/
theorem revWordProb_prefix_marginal (k m : ℕ) (u : Fin 5)
    (G : Fin 5 → (Fin k → Bool) → ℝ) :
    (∑ s : Fin 5, ∑ w : Fin (k + m) → Bool,
      if (wordAff s (List.ofFn w)).1 = u then
        revPathWt (k + m) s u *
          G (wordAff s (List.drop k (List.ofFn w))).1 (fun i => w ⟨i.1, by omega⟩)
      else 0) =
    ∑ s_mid : Fin 5, ∑ w_new : Fin k → Bool,
      if (wordAff s_mid (List.ofFn w_new)).1 = u then
        revPathWt k s_mid u * G s_mid w_new
      else 0 := by
  rw [revWordProb_split k m u
    (fun s w => G (wordAff s (List.drop k (List.ofFn w))).1 (fun i => w ⟨i.1, by omega⟩))]
  apply Finset.sum_congr rfl; intro s_mid _
  apply Finset.sum_congr rfl; intro w_new _
  split_ifs with hu
  · congr 1
    have hinner :
        (∑ s : Fin 5, ∑ w_old : Fin m → Bool,
          if (wordAff s (List.ofFn w_old)).1 = s_mid then
            revPathWt m s s_mid *
              G (wordAff s (List.drop k (List.ofFn (finAppendEquiv k m (w_new, w_old))))).1
                (fun i => finAppendEquiv k m (w_new, w_old) ⟨i.1, by omega⟩)
          else 0) =
        G s_mid w_new *
          (∑ s : Fin 5, ∑ w_old : Fin m → Bool,
            if (wordAff s (List.ofFn w_old)).1 = s_mid then
              ((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum s_mid : ℝ))
            else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w_old _
      split_ifs with hs
      · have hdrop : List.drop k (List.ofFn (finAppendEquiv k m (w_new, w_old))) = List.ofFn w_old := by
          rw [list_ofFn_finAppendEquiv, List.drop_append_of_le_length (by simp)]
          simp
        have htake : (fun i : Fin k => finAppendEquiv k m (w_new, w_old) ⟨i.1, by omega⟩) = w_new := by
          ext i; simp [finAppendEquiv, i.isLt]
        rw [hdrop, htake, hs]
        unfold revPathWt; ring
      · ring
    rw [hinner, revPath_prob_sum_eq_one m s_mid, mul_one]
  · rfl

/-! ## 2. Exact 5-State Poisson Potential & Finite Markov Azuma–Hoeffding -/

/-- Closed-form solution `g = poissonSol f` to `(I - P_rev) g = f` normalized by `g 0 = 0`,
    valid for every stationary-centered `f : Fin 5 → ℝ` (`∑ u, piNum u * f u = 0`). -/
noncomputable def poissonSol (f : Fin 5 → ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (16 / 5 : ℝ) * f 1 + (8 / 15 : ℝ) * f 2 + (8 / 5 : ℝ) * f 3 + (8 / 5 : ℝ) * f 4
  | ⟨2, _⟩ => (6 / 5 : ℝ) * f 1 + (6 / 5 : ℝ) * f 2 + (8 / 5 : ℝ) * f 3 + (8 / 5 : ℝ) * f 4
  | ⟨3, _⟩ => (6 / 5 : ℝ) * f 1 + (1 / 5 : ℝ) * f 2 + (8 / 5 : ℝ) * f 3 + (3 / 5 : ℝ) * f 4
  | ⟨4, _⟩ => (6 / 5 : ℝ) * f 1 + (1 / 5 : ℝ) * f 2 + (8 / 5 : ℝ) * f 3 + (8 / 5 : ℝ) * f 4

lemma poissonSol_eq (f : Fin 5 → ℝ)
    (hmean : (∑ u : Fin 5, (piNum u : ℝ) * f u) = 0) (u : Fin 5) :
    poissonSol f u - (∑ s : Fin 5, revTransProb u s * poissonSol f s) = f u := by
  have hm : 5 * f 0 + 3 * f 1 + f 2 + 4 * f 3 + 2 * f 4 = 0 := by
    simpa [Fin.sum_univ_five, piNum] using hmean
  fin_cases u <;>
    simp [poissonSol, revTransProb, revEdgeProb, nextState, evenDst, oddDst, piNum,
      Fin.sum_univ_five] <;>
    linarith

lemma abs_poissonSol_le (f : Fin 5 → ℝ) {M : ℝ} (hM : ∀ u : Fin 5, |f u| ≤ M) (u : Fin 5) :
    |poissonSol f u| ≤ 7 * M := by
  have h1 := hM 1
  have h2 := hM 2
  have h3 := hM 3
  have h4 := hM 4
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  fin_cases u
  · simp [poissonSol]; linarith
  · dsimp [poissonSol]
    have htri :
        |(16 / 5 : ℝ) * f 1 + (8 / 15 : ℝ) * f 2 + (8 / 5 : ℝ) * f 3 + (8 / 5 : ℝ) * f 4| ≤
          (16 / 5 : ℝ) * |f 1| + (8 / 15 : ℝ) * |f 2| + (8 / 5 : ℝ) * |f 3| + (8 / 5 : ℝ) * |f 4| := by
      have ha := abs_add_le ((16 / 5 : ℝ) * f 1 + (8 / 15 : ℝ) * f 2 + (8 / 5 : ℝ) * f 3) ((8 / 5 : ℝ) * f 4)
      have hb := abs_add_le ((16 / 5 : ℝ) * f 1 + (8 / 15 : ℝ) * f 2) ((8 / 5 : ℝ) * f 3)
      have hc := abs_add_le ((16 / 5 : ℝ) * f 1) ((8 / 15 : ℝ) * f 2)
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 5),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 15),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5)] at ha hb hc
      linarith
    linarith
  · dsimp [poissonSol]
    have htri :
        |(6 / 5 : ℝ) * f 1 + (6 / 5 : ℝ) * f 2 + (8 / 5 : ℝ) * f 3 + (8 / 5 : ℝ) * f 4| ≤
          (6 / 5 : ℝ) * |f 1| + (6 / 5 : ℝ) * |f 2| + (8 / 5 : ℝ) * |f 3| + (8 / 5 : ℝ) * |f 4| := by
      have ha := abs_add_le ((6 / 5 : ℝ) * f 1 + (6 / 5 : ℝ) * f 2 + (8 / 5 : ℝ) * f 3) ((8 / 5 : ℝ) * f 4)
      have hb := abs_add_le ((6 / 5 : ℝ) * f 1 + (6 / 5 : ℝ) * f 2) ((8 / 5 : ℝ) * f 3)
      have hc := abs_add_le ((6 / 5 : ℝ) * f 1) ((6 / 5 : ℝ) * f 2)
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5)] at ha hb hc
      linarith
    linarith
  · dsimp [poissonSol]
    have htri :
        |(6 / 5 : ℝ) * f 1 + (1 / 5 : ℝ) * f 2 + (8 / 5 : ℝ) * f 3 + (3 / 5 : ℝ) * f 4| ≤
          (6 / 5 : ℝ) * |f 1| + (1 / 5 : ℝ) * |f 2| + (8 / 5 : ℝ) * |f 3| + (3 / 5 : ℝ) * |f 4| := by
      have ha := abs_add_le ((6 / 5 : ℝ) * f 1 + (1 / 5 : ℝ) * f 2 + (8 / 5 : ℝ) * f 3) ((3 / 5 : ℝ) * f 4)
      have hb := abs_add_le ((6 / 5 : ℝ) * f 1 + (1 / 5 : ℝ) * f 2) ((8 / 5 : ℝ) * f 3)
      have hc := abs_add_le ((6 / 5 : ℝ) * f 1) ((1 / 5 : ℝ) * f 2)
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)] at ha hb hc
      linarith
    linarith
  · dsimp [poissonSol]
    have htri :
        |(6 / 5 : ℝ) * f 1 + (1 / 5 : ℝ) * f 2 + (8 / 5 : ℝ) * f 3 + (8 / 5 : ℝ) * f 4| ≤
          (6 / 5 : ℝ) * |f 1| + (1 / 5 : ℝ) * |f 2| + (8 / 5 : ℝ) * |f 3| + (8 / 5 : ℝ) * |f 4| := by
      have ha := abs_add_le ((6 / 5 : ℝ) * f 1 + (1 / 5 : ℝ) * f 2 + (8 / 5 : ℝ) * f 3) ((8 / 5 : ℝ) * f 4)
      have hb := abs_add_le ((6 / 5 : ℝ) * f 1 + (1 / 5 : ℝ) * f 2) ((8 / 5 : ℝ) * f 3)
      have hc := abs_add_le ((6 / 5 : ℝ) * f 1) ((1 / 5 : ℝ) * f 2)
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5)] at ha hb hc
      linarith
    linarith

/-- Cumulative edge reward along a newest-first parity word `w` starting from state `s`. -/
def wordReward (r : Fin 5 → Bool → ℝ) : Fin 5 → List Bool → ℝ
  | _, [] => 0
  | s, b :: w => wordReward r s w + r (wordAff s w).1 b

/-- Stationary mean of an edge reward `r : Fin 5 → Bool → ℝ`. -/
noncomputable def edgeMean (r : Fin 5 → Bool → ℝ) : ℝ :=
  (1 / 30 : ℝ) * ∑ s : Fin 5, (piNum s : ℝ) * (r s false + r s true)

/-- 1-step conditional reversed mean of the centered edge reward `r - edgeMean r`. -/
noncomputable def centeredEdgeBar (r : Fin 5 → Bool → ℝ) (u : Fin 5) : ℝ :=
  ∑ s : Fin 5, ∑ b : Bool, revEdgeProb u s b * (r s b - edgeMean r)

lemma wordReward_sub_const (r : Fin 5 → Bool → ℝ) (c : ℝ) (s : Fin 5) (w : List Bool) :
    wordReward (fun s' b => r s' b - c) s w = wordReward r s w - (w.length : ℝ) * c := by
  induction w with
  | nil => simp [wordReward]
  | cons b w ih =>
    simp only [wordReward, ih, List.length_cons, Nat.cast_succ]
    ring

lemma centeredEdgeBar_stationary_zero (r : Fin 5 → Bool → ℝ) :
    (∑ u : Fin 5, (piNum u : ℝ) * centeredEdgeBar r u) = 0 := by
  have h1 : ∀ u : Fin 5,
      (piNum u : ℝ) * centeredEdgeBar r u =
        ∑ s : Fin 5, ∑ b : Bool,
          if nextState s b = u then (1 / 2 : ℝ) * (piNum s : ℝ) * (r s b - edgeMean r) else 0 := by
    intro u
    unfold centeredEdgeBar
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    unfold revEdgeProb
    split_ifs
    · have hpu : (piNum u : ℝ) ≠ 0 := (piNum_pos_real u).ne'
      field_simp [hpu]
    · ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  trans (∑ s : Fin 5, ∑ b : Bool, (1 / 2 : ℝ) * (piNum s : ℝ) * (r s b - edgeMean r))
  · apply Finset.sum_congr rfl; intro s _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_eq_single (nextState s b)]
    · simp
    · intro u _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp_rw [Fintype.sum_bool]
    have hpi15 : (∑ s : Fin 5, (piNum s : ℝ)) = 15 := by
      simp [Fin.sum_univ_five, piNum]; norm_num
    set S : ℝ := ∑ s' : Fin 5, (piNum s' : ℝ) * (r s' false + r s' true)
    have hmean_eq : edgeMean r = (1 / 30 : ℝ) * S := rfl
    rw [hmean_eq]
    have hexp :
        (∑ s : Fin 5,
          ((1 / 2 : ℝ) * (piNum s : ℝ) * (r s true - (1 / 30 : ℝ) * S) +
           (1 / 2 : ℝ) * (piNum s : ℝ) * (r s false - (1 / 30 : ℝ) * S))) =
        (1 / 2 : ℝ) * S - (1 / 30 : ℝ) * (∑ s : Fin 5, (piNum s : ℝ)) * S := by
      calc
        (∑ s : Fin 5,
          ((1 / 2 : ℝ) * (piNum s : ℝ) * (r s true - (1 / 30 : ℝ) * S) +
           (1 / 2 : ℝ) * (piNum s : ℝ) * (r s false - (1 / 30 : ℝ) * S)))
            = ∑ s : Fin 5, ((1 / 2 : ℝ) * ((piNum s : ℝ) * (r s false + r s true)) -
                (piNum s : ℝ) * ((1 / 30 : ℝ) * S)) := by
              apply Finset.sum_congr rfl; intro s _; ring
        _ = (1 / 2 : ℝ) * S - (∑ s : Fin 5, (piNum s : ℝ)) * ((1 / 30 : ℝ) * S) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (1 / 2 : ℝ) * S - (1 / 30 : ℝ) * (∑ s : Fin 5, (piNum s : ℝ)) * S := by ring
    rw [hexp, hpi15]; ring

/-- Elementary quadratic exponential upper bound: for `|y| ≤ 1`, `Real.exp y ≤ 1 + y + y^2`. -/
lemma exp_le_one_add_sq {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 := by
  have hb := Real.exp_bound (x := y) (n := 2) hy (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, y ^ m / (Nat.factorial m : ℝ)) = 1 + y := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have hle : Real.exp y - (1 + y) ≤ |Real.exp y - (1 + y)| := le_abs_self _
  have hcoeff : |y| ^ 2 * ((2 : ℝ) + 1) / ((Nat.factorial 2 : ℝ) * (2 : ℝ)) ≤ y ^ 2 := by
    rw [sq_abs]
    have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [hfac]
    nlinarith [sq_nonneg y]
  linarith

/-- Elementary finite Hoeffding MGF bound (zero convexity imports): for any finite probability law
    `p` and zero-mean random variable `X` with `|X i| ≤ B`, `∑ p i * exp(t * X i) ≤ exp(t^2 * B^2)`
    for EVERY `t : ℝ`. -/
theorem finite_hoeffding_mgf {ι : Type*} [Fintype ι] (p X : ι → ℝ) {B : ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : (∑ i, p i) = 1)
    (hmean : (∑ i, p i * X i) = 0) (hbnd : ∀ i, |X i| ≤ B) (t : ℝ) :
    (∑ i, p i * Real.exp (t * X i)) ≤ Real.exp (t ^ 2 * B ^ 2) := by
  have hB_nn : 0 ≤ B := by
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      exact le_trans (abs_nonneg _) (hbnd i₀)
    · have : (∑ i : ι, p i) = 0 := Finset.sum_eq_zero (fun i _ => absurd ⟨i⟩ hne)
      linarith
  by_cases hsmall : |t| * B ≤ 1
  · have hpt : ∀ i, p i * Real.exp (t * X i) ≤
        p i * (1 + t * X i + t ^ 2 * B ^ 2) := by
      intro i
      have hty : |t * X i| ≤ 1 := by
        rw [abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_left (hbnd i) (abs_nonneg t)) hsmall
      have hexp := exp_le_one_add_sq hty
      have hsq : (t * X i) ^ 2 ≤ t ^ 2 * B ^ 2 := by
        rw [mul_pow]
        have hx2 : (X i) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs (X i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbnd i) 2
        exact mul_le_mul_of_nonneg_left hx2 (sq_nonneg t)
      exact mul_le_mul_of_nonneg_left (by linarith) (hp_nn i)
    have hsum_le : (∑ i, p i * Real.exp (t * X i)) ≤ 1 + t ^ 2 * B ^ 2 := by
      calc
        (∑ i, p i * Real.exp (t * X i))
            ≤ ∑ i, p i * (1 + t * X i + t ^ 2 * B ^ 2) :=
              Finset.sum_le_sum (fun i _ => hpt i)
        _ = (∑ i, p i) + t * (∑ i, p i * X i) + (t ^ 2 * B ^ 2) * (∑ i, p i) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro i _; ring
        _ = 1 + t ^ 2 * B ^ 2 := by rw [hp_sum, hmean]; ring
    exact hsum_le.trans (by linarith [Real.add_one_le_exp (t ^ 2 * B ^ 2)])
  · push Not at hsmall
    have hpt : ∀ i, p i * Real.exp (t * X i) ≤ p i * Real.exp (t ^ 2 * B ^ 2) := by
      intro i
      have h1 : t * X i ≤ |t| * B := by
        calc t * X i ≤ |t * X i| := le_abs_self _
          _ = |t| * |X i| := abs_mul t (X i)
          _ ≤ |t| * B := mul_le_mul_of_nonneg_left (hbnd i) (abs_nonneg t)
      have h2 : |t| * B ≤ t ^ 2 * B ^ 2 := by
        have hsq : (|t| * B) ^ 2 = t ^ 2 * B ^ 2 := by rw [mul_pow, sq_abs]
        nlinarith [hsmall]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h1.trans h2)) (hp_nn i)
    calc
      (∑ i, p i * Real.exp (t * X i))
          ≤ ∑ i, p i * Real.exp (t ^ 2 * B ^ 2) := Finset.sum_le_sum (fun i _ => hpt i)
      _ = (∑ i, p i) * Real.exp (t ^ 2 * B ^ 2) := by rw [Finset.sum_mul]
      _ = Real.exp (t ^ 2 * B ^ 2) := by rw [hp_sum, one_mul]

/-- Exact 1-step martingale increment MGF induction along the 5-state reversed chain. -/
theorem rev_martingale_mgf_le (r : Fin 5 → Bool → ℝ) {Rmax : ℝ}
    (hr : ∀ s b, |r s b| ≤ Rmax) (n : ℕ) (u : Fin 5) (t : ℝ) :
    let g := poissonSol (centeredEdgeBar r)
    (∑ s : Fin 5, ∑ w : Fin n → Bool,
      if (wordAff s (List.ofFn w)).1 = u then
        revPathWt n s u *
          Real.exp (t * (wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r + g s - g u))
      else 0) ≤
    Real.exp ((n : ℝ) * t ^ 2 * (30 * Rmax) ^ 2) := by
  intro g
  have hR0 : 0 ≤ Rmax := le_trans (abs_nonneg _) (hr 0 false)
  have hmean_abs : |edgeMean r| ≤ Rmax := by
    unfold edgeMean
    have htri : |∑ s : Fin 5, (piNum s : ℝ) * (r s false + r s true)| ≤
        ∑ s : Fin 5, |(piNum s : ℝ) * (r s false + r s true)| := Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ s : Fin 5, |(piNum s : ℝ) * (r s false + r s true)| ≤
        (piNum s : ℝ) * (2 * Rmax) := by
      intro s
      rw [abs_mul, abs_of_pos (piNum_pos_real s)]
      have hadd := abs_add_le (r s false) (r s true)
      have hf := hr s false
      have ht := hr s true
      exact mul_le_mul_of_nonneg_left (by linarith) (piNum_pos_real s).le
    have hsum_le : ∑ s : Fin 5, |(piNum s : ℝ) * (r s false + r s true)| ≤ 30 * Rmax := by
      calc
        ∑ s : Fin 5, |(piNum s : ℝ) * (r s false + r s true)|
            ≤ ∑ s : Fin 5, (piNum s : ℝ) * (2 * Rmax) := Finset.sum_le_sum (fun s _ => hterm s)
        _ = (∑ s : Fin 5, (piNum s : ℝ)) * (2 * Rmax) := by rw [Finset.sum_mul]
        _ = 15 * (2 * Rmax) := by
              have h15 : (∑ s : Fin 5, (piNum s : ℝ)) = 15 := by
                simp [Fin.sum_univ_five, piNum]; norm_num
              rw [h15]
        _ = 30 * Rmax := by ring
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 30)]
    linarith
  have hr0_bnd : ∀ s b, |r s b - edgeMean r| ≤ 2 * Rmax := by
    intro s b
    have h1 := abs_sub (r s b) (edgeMean r)
    have h2 := hr s b
    linarith
  have hbar_bnd : ∀ u' : Fin 5, |centeredEdgeBar r u'| ≤ 2 * Rmax := by
    intro u'
    unfold centeredEdgeBar
    calc
      |∑ s : Fin 5, ∑ b : Bool, revEdgeProb u' s b * (r s b - edgeMean r)|
          ≤ ∑ s : Fin 5, |∑ b : Bool, revEdgeProb u' s b * (r s b - edgeMean r)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin 5, ∑ b : Bool, |revEdgeProb u' s b * (r s b - edgeMean r)| :=
            Finset.sum_le_sum (fun s _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ s : Fin 5, ∑ b : Bool, revEdgeProb u' s b * (2 * Rmax) := by
            apply Finset.sum_le_sum; intro s _
            apply Finset.sum_le_sum; intro b _
            rw [abs_mul, abs_of_nonneg (revEdgeProb_nonneg u' s b)]
            exact mul_le_mul_of_nonneg_left (hr0_bnd s b) (revEdgeProb_nonneg u' s b)
      _ = (∑ s : Fin 5, ∑ b : Bool, revEdgeProb u' s b) * (2 * Rmax) := by
            simp_rw [← Finset.sum_mul]
      _ = 2 * Rmax := by rw [revEdgeProb_sum_eq_one u', one_mul]
  have hg_bnd : ∀ u' : Fin 5, |g u'| ≤ 14 * Rmax := by
    intro u'
    have h := abs_poissonSol_le (centeredEdgeBar r) hbar_bnd u'
    linarith
  have hstep_mgf : ∀ u' : Fin 5,
      (∑ s' : Fin 5, ∑ b : Bool,
        revEdgeProb u' s' b * Real.exp (t * (r s' b - edgeMean r + g s' - g u'))) ≤
      Real.exp (t ^ 2 * (30 * Rmax) ^ 2) := by
    intro u'
    let p : Fin 5 × Bool → ℝ := fun q => revEdgeProb u' q.1 q.2
    let X : Fin 5 × Bool → ℝ := fun q => r q.1 q.2 - edgeMean r + g q.1 - g u'
    have hp_nn : ∀ q, 0 ≤ p q := fun q => revEdgeProb_nonneg u' q.1 q.2
    have hp_sum : (∑ q : Fin 5 × Bool, p q) = 1 := by
      rw [Fintype.sum_prod_type]; exact revEdgeProb_sum_eq_one u'
    have hX_mean : (∑ q : Fin 5 × Bool, p q * X q) = 0 := by
      rw [Fintype.sum_prod_type]
      have hpo := poissonSol_eq (centeredEdgeBar r) (centeredEdgeBar_stationary_zero r) u'
      have hsplit :
          (∑ s' : Fin 5, ∑ b : Bool, revEdgeProb u' s' b * (r s' b - edgeMean r + g s' - g u')) =
          centeredEdgeBar r u' + (∑ s' : Fin 5, revTransProb u' s' * g s') -
            (∑ s' : Fin 5, ∑ b : Bool, revEdgeProb u' s' b) * g u' := by
        unfold centeredEdgeBar revTransProb
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro s' _
        simp only [Fintype.sum_bool]
        ring
      rw [hsplit, revEdgeProb_sum_eq_one u', one_mul]
      dsimp [g] at *; linarith
    have hX_bnd : ∀ q, |X q| ≤ 30 * Rmax := by
      intro q
      dsimp [X]
      have h1 := abs_sub (r q.1 q.2 - edgeMean r + g q.1) (g u')
      have h2 := abs_add_le (r q.1 q.2 - edgeMean r) (g q.1)
      have h3 := hr0_bnd q.1 q.2
      have h4 := hg_bnd q.1
      have h5 := hg_bnd u'
      linarith
    have hhf := finite_hoeffding_mgf p X hp_nn hp_sum hX_mean hX_bnd t
    simpa [p, X, Fintype.sum_prod_type] using hhf
  induction n generalizing u with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, Real.exp_zero]
    rw [Finset.sum_eq_single u]
    · simp [List.ofFn_zero, wordAff, wordReward, revPathWt, (piNum_pos_real u).ne']
    · intro s _ hne
      simp [List.ofFn_zero, wordAff, hne]
    · intro h; exact absurd (Finset.mem_univ u) h
  | succ n ih =>
    have hpeel :
        (∑ s : Fin 5, ∑ w : Fin (n + 1) → Bool,
          if (wordAff s (List.ofFn w)).1 = u then
            revPathWt (n + 1) s u *
              Real.exp (t * (wordReward r s (List.ofFn w) - ((n + 1 : ℕ) : ℝ) * edgeMean r + g s - g u))
          else 0) =
        ∑ s' : Fin 5, ∑ b : Bool,
          revEdgeProb u s' b * Real.exp (t * (r s' b - edgeMean r + g s' - g u)) *
            (∑ s : Fin 5, ∑ w' : Fin n → Bool,
              if (wordAff s (List.ofFn w')).1 = s' then
                revPathWt n s s' *
                  Real.exp (t * (wordReward r s (List.ofFn w') - (n : ℝ) * edgeMean r + g s - g s'))
              else 0) := by
      -- Split `w : Fin (n + 1) → Bool` via `Fin.consEquiv` into newest bit `b` and tail `w'`
      have hre : ∀ s : Fin 5,
          (∑ w : Fin (n + 1) → Bool,
            if (wordAff s (List.ofFn w)).1 = u then
              revPathWt (n + 1) s u *
                Real.exp (t * (wordReward r s (List.ofFn w) - ((n + 1 : ℕ) : ℝ) * edgeMean r + g s - g u))
            else 0) =
          ∑ b : Bool, ∑ w' : Fin n → Bool,
            if nextState (wordAff s (List.ofFn w')).1 b = u then
              revPathWt (n + 1) s u *
                Real.exp (t * (wordReward r s (List.ofFn w') + r (wordAff s (List.ofFn w')).1 b -
                  ((n + 1 : ℕ) : ℝ) * edgeMean r + g s - g u))
            else 0 := by
        intro s
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)), Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro w' _
        have hlist : List.ofFn (Fin.consEquiv (fun _ : Fin (n + 1) => Bool) (b, w')) =
            b :: List.ofFn w' := by
          simp [Fin.consEquiv, List.ofFn_succ]
        rw [hlist]
        have hst : (wordAff s (b :: List.ofFn w')).1 = nextState (wordAff s (List.ofFn w')).1 b := by
          cases b <;> simp [wordAff, nextState]
        rw [hst, wordReward]
      simp_rw [hre]
      have hpart : ∀ s : Fin 5, ∀ b : Bool, ∀ w' : Fin n → Bool,
          (if nextState (wordAff s (List.ofFn w')).1 b = u then
            revPathWt (n + 1) s u *
              Real.exp (t * (wordReward r s (List.ofFn w') + r (wordAff s (List.ofFn w')).1 b -
                ((n + 1 : ℕ) : ℝ) * edgeMean r + g s - g u))
          else 0) =
          ∑ s' : Fin 5,
            if (wordAff s (List.ofFn w')).1 = s' then
              revEdgeProb u s' b * Real.exp (t * (r s' b - edgeMean r + g s' - g u)) *
                (revPathWt n s s' *
                  Real.exp (t * (wordReward r s (List.ofFn w') - (n : ℝ) * edgeMean r + g s - g s')))
            else 0 := by
        intro s b w'
        rw [Finset.sum_eq_single (wordAff s (List.ofFn w')).1]
        · simp only [↓reduceIte]
          unfold revEdgeProb
          split_ifs with hns
          · unfold revPathWt
            have hps' : (piNum (wordAff s (List.ofFn w')).1 : ℝ) ≠ 0 := (piNum_pos_real _).ne'
            have hwt : ((1 : ℝ) / 2 ^ (n + 1)) * ((piNum s : ℝ) / (piNum u : ℝ)) =
                ((1 / 2 : ℝ) * ((piNum (wordAff s (List.ofFn w')).1 : ℝ) / (piNum u : ℝ))) *
                (((1 : ℝ) / 2 ^ n) * ((piNum s : ℝ) / (piNum (wordAff s (List.ofFn w')).1 : ℝ))) := by
              rw [pow_succ]; field_simp [hps']
            have hexp :
                Real.exp (t * (wordReward r s (List.ofFn w') + r (wordAff s (List.ofFn w')).1 b -
                  ((n + 1 : ℕ) : ℝ) * edgeMean r + g s - g u)) =
                Real.exp (t * (r (wordAff s (List.ofFn w')).1 b - edgeMean r +
                  g (wordAff s (List.ofFn w')).1 - g u)) *
                Real.exp (t * (wordReward r s (List.ofFn w') - (n : ℝ) * edgeMean r +
                  g s - g (wordAff s (List.ofFn w')).1)) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            rw [hwt, hexp]; ring
          · ring
        · intro s' _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hpart]
      trans (∑ s' : Fin 5, ∑ b : Bool, ∑ s : Fin 5, ∑ w' : Fin n → Bool,
          if (wordAff s (List.ofFn w')).1 = s' then
            revEdgeProb u s' b * Real.exp (t * (r s' b - edgeMean r + g s' - g u)) *
              (revPathWt n s s' *
                Real.exp (t * (wordReward r s (List.ofFn w') - (n : ℝ) * edgeMean r + g s - g s')))
          else 0)
      · -- Move `s'` out, then `b` out
        trans (∑ s : Fin 5, ∑ s' : Fin 5, ∑ b : Bool, ∑ w' : Fin n → Bool,
            if (wordAff s (List.ofFn w')).1 = s' then
              revEdgeProb u s' b * Real.exp (t * (r s' b - edgeMean r + g s' - g u)) *
                (revPathWt n s s' *
                  Real.exp (t * (wordReward r s (List.ofFn w') - (n : ℝ) * edgeMean r + g s - g s')))
            else 0)
        · apply Finset.sum_congr rfl; intro s _
          trans (∑ b : Bool, ∑ s' : Fin 5, ∑ w' : Fin n → Bool,
              if (wordAff s (List.ofFn w')).1 = s' then
                revEdgeProb u s' b * Real.exp (t * (r s' b - edgeMean r + g s' - g u)) *
                  (revPathWt n s s' *
                    Real.exp (t * (wordReward r s (List.ofFn w') - (n : ℝ) * edgeMean r + g s - g s')))
              else 0)
          · apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s' _
          rw [Finset.sum_comm]
      · apply Finset.sum_congr rfl; intro s' _
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w' _
        split_ifs <;> ring
    rw [hpeel]
    calc
      (∑ s' : Fin 5, ∑ b : Bool,
        revEdgeProb u s' b * Real.exp (t * (r s' b - edgeMean r + g s' - g u)) *
          (∑ s : Fin 5, ∑ w' : Fin n → Bool,
            if (wordAff s (List.ofFn w')).1 = s' then
              revPathWt n s s' *
                Real.exp (t * (wordReward r s (List.ofFn w') - (n : ℝ) * edgeMean r + g s - g s'))
            else 0))
          ≤ ∑ s' : Fin 5, ∑ b : Bool,
              revEdgeProb u s' b * Real.exp (t * (r s' b - edgeMean r + g s' - g u)) *
                Real.exp ((n : ℝ) * t ^ 2 * (30 * Rmax) ^ 2) := by
            apply Finset.sum_le_sum; intro s' _
            apply Finset.sum_le_sum; intro b _
            exact mul_le_mul_of_nonneg_left (ih s')
              (mul_nonneg (revEdgeProb_nonneg u s' b) (Real.exp_pos _).le)
      _ = (∑ s' : Fin 5, ∑ b : Bool,
            revEdgeProb u s' b * Real.exp (t * (r s' b - edgeMean r + g s' - g u))) *
            Real.exp ((n : ℝ) * t ^ 2 * (30 * Rmax) ^ 2) := by
            simp_rw [← Finset.sum_mul]
      _ ≤ Real.exp (t ^ 2 * (30 * Rmax) ^ 2) *
            Real.exp ((n : ℝ) * t ^ 2 * (30 * Rmax) ^ 2) :=
            mul_le_mul_of_nonneg_right (hstep_mgf u) (Real.exp_pos _).le
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * t ^ 2 * (30 * Rmax) ^ 2) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Upper-tail Markov Azuma–Hoeffding inequality on the 5-state reversed chain:
    for any edge reward `|r| ≤ Rmax` (`Rmax > 0`), `n ≥ 1`, `v ≥ 0`,
    `Pr_rev(wordReward r - n * edgeMean r ≥ v + 28 * Rmax) ≤ exp(-v^2 / (3600 * n * Rmax^2))`. -/
theorem rev_azuma_hoeffding_upper (r : Fin 5 → Bool → ℝ) {Rmax : ℝ}
    (hR : 0 < Rmax) (hr : ∀ s b, |r s b| ≤ Rmax)
    (n : ℕ) (hn : 1 ≤ n) (u : Fin 5) {v : ℝ} (hv : 0 ≤ v) :
    (∑ s : Fin 5, ∑ w : Fin n → Bool,
      if (wordAff s (List.ofFn w)).1 = u ∧
         v + 28 * Rmax ≤ wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r then
        revPathWt n s u
      else 0) ≤
    Real.exp (-(v ^ 2) / (3600 * (n : ℝ) * Rmax ^ 2)) := by
  set g := poissonSol (centeredEdgeBar r)
  have hmean_abs : |edgeMean r| ≤ Rmax := by
    unfold edgeMean
    have htri := Finset.abs_sum_le_sum_abs (fun s : Fin 5 => (piNum s : ℝ) * (r s false + r s true)) Finset.univ
    have hterm : ∀ s : Fin 5, |(piNum s : ℝ) * (r s false + r s true)| ≤ (piNum s : ℝ) * (2 * Rmax) := by
      intro s
      rw [abs_mul, abs_of_pos (piNum_pos_real s)]
      exact mul_le_mul_of_nonneg_left (by linarith [abs_add_le (r s false) (r s true), hr s false, hr s true])
        (piNum_pos_real s).le
    have hsum : ∑ s : Fin 5, |(piNum s : ℝ) * (r s false + r s true)| ≤ 30 * Rmax := by
      calc _ ≤ ∑ s : Fin 5, (piNum s : ℝ) * (2 * Rmax) := Finset.sum_le_sum (fun s _ => hterm s)
        _ = (∑ s : Fin 5, (piNum s : ℝ)) * (2 * Rmax) := by rw [Finset.sum_mul]
        _ = 30 * Rmax := by simp [Fin.sum_univ_five, piNum]; ring
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 30)]
    linarith
  have hbar_bnd : ∀ u' : Fin 5, |centeredEdgeBar r u'| ≤ 2 * Rmax := by
    intro u'
    unfold centeredEdgeBar
    calc
      |∑ s : Fin 5, ∑ b : Bool, revEdgeProb u' s b * (r s b - edgeMean r)|
          ≤ ∑ s : Fin 5, ∑ b : Bool, |revEdgeProb u' s b * (r s b - edgeMean r)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum (fun s _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ s : Fin 5, ∑ b : Bool, revEdgeProb u' s b * (2 * Rmax) := by
            apply Finset.sum_le_sum; intro s _
            apply Finset.sum_le_sum; intro b _
            rw [abs_mul, abs_of_nonneg (revEdgeProb_nonneg u' s b)]
            exact mul_le_mul_of_nonneg_left (by linarith [abs_sub (r s b) (edgeMean r), hr s b])
              (revEdgeProb_nonneg u' s b)
      _ = (∑ s : Fin 5, ∑ b : Bool, revEdgeProb u' s b) * (2 * Rmax) := by simp_rw [← Finset.sum_mul]
      _ = 2 * Rmax := by rw [revEdgeProb_sum_eq_one u', one_mul]
  have hg_bnd : ∀ u' : Fin 5, |g u'| ≤ 14 * Rmax := fun u' => by
    linarith [abs_poissonSol_le (centeredEdgeBar r) hbar_bnd u']
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set B : ℝ := 30 * Rmax
  have hB_pos : 0 < B := by positivity
  set t : ℝ := v / (2 * (n : ℝ) * B ^ 2)
  have ht_nn : 0 ≤ t := by positivity
  have hmarkov :
      (∑ s : Fin 5, ∑ w : Fin n → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
           v + 28 * Rmax ≤ wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r then
          revPathWt n s u
        else 0) ≤
      Real.exp (-(t * v)) *
        (∑ s : Fin 5, ∑ w : Fin n → Bool,
          if (wordAff s (List.ofFn w)).1 = u then
            revPathWt n s u *
              Real.exp (t * (wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r + g s - g u))
          else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro w _
    by_cases hu : (wordAff s (List.ofFn w)).1 = u
    · by_cases hbig : v + 28 * Rmax ≤ wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r
      · simp only [hu, hbig, and_self, ↓reduceIte]
        have hgs : -14 * Rmax ≤ g s := by linarith [(abs_le.mp (hg_bnd s)).1]
        have hgu : g u ≤ 14 * Rmax := (abs_le.mp (hg_bnd u)).2
        have hM_ge : v ≤ wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r + g s - g u := by
          linarith
        have hexp_ge : 1 ≤ Real.exp (-(t * v)) *
            Real.exp (t * (wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r + g s - g u)) := by
          rw [← Real.exp_add]
          have harg : 0 ≤ -(t * v) + t * (wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r + g s - g u) := by
            have : -(t * v) + t * (wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r + g s - g u) =
                t * ((wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r + g s - g u) - v) := by ring
            rw [this]; exact mul_nonneg ht_nn (by linarith)
          exact Real.one_le_exp harg
        calc
          revPathWt n s u = revPathWt n s u * 1 := (mul_one _).symm
          _ ≤ revPathWt n s u * (Real.exp (-(t * v)) *
                Real.exp (t * (wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r + g s - g u))) :=
                mul_le_mul_of_nonneg_left hexp_ge (revPathWt_nonneg n s u)
          _ = Real.exp (-(t * v)) * (revPathWt n s u *
                Real.exp (t * (wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r + g s - g u))) := by ring
      · simp only [hu, hbig, and_false, ↓reduceIte]
        exact mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (revPathWt_nonneg n s u) (Real.exp_pos _).le)
    · simp [hu]
  have hmgf := rev_martingale_mgf_le r hr n u t
  have hcomb :
      Real.exp (-(t * v)) * Real.exp ((n : ℝ) * t ^ 2 * B ^ 2) =
        Real.exp (-(v ^ 2) / (3600 * (n : ℝ) * Rmax ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [t, B]
    field_simp [hn_pos.ne', hR.ne']
    ring
  exact hmarkov.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq hcomb)

/-- Lower-tail Markov Azuma–Hoeffding inequality on the 5-state reversed chain:
    obtained immediately by negating `r`. -/
theorem rev_azuma_hoeffding_lower (r : Fin 5 → Bool → ℝ) {Rmax : ℝ}
    (hR : 0 < Rmax) (hr : ∀ s b, |r s b| ≤ Rmax)
    (n : ℕ) (hn : 1 ≤ n) (u : Fin 5) {v : ℝ} (hv : 0 ≤ v) :
    (∑ s : Fin 5, ∑ w : Fin n → Bool,
      if (wordAff s (List.ofFn w)).1 = u ∧
         wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r ≤ -(v + 28 * Rmax) then
        revPathWt n s u
      else 0) ≤
    Real.exp (-(v ^ 2) / (3600 * (n : ℝ) * Rmax ^ 2)) := by
  let r' : Fin 5 → Bool → ℝ := fun s b => -r s b
  have hr' : ∀ s b, |r' s b| ≤ Rmax := fun s b => by simp [r', hr s b]
  have hneg_rw : ∀ s w, wordReward r' s w = -wordReward r s w := by
    intro s w
    induction w with
    | nil => simp [wordReward]
    | cons b w ih => simp [wordReward, r', ih]; ring
  have hneg_mean : edgeMean r' = -edgeMean r := by
    unfold edgeMean
    simp only [r']
    have hsum : (∑ s : Fin 5, (piNum s : ℝ) * (-r s false + -r s true)) =
        -(∑ s : Fin 5, (piNum s : ℝ) * (r s false + r s true)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro s _; ring
    rw [hsum]; ring
  have hup := rev_azuma_hoeffding_upper r' hR hr' n hn u hv
  convert hup using 2 with s _
  apply Finset.sum_congr rfl; intro w _
  rw [hneg_rw, hneg_mean]
  have hiff :
      wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r ≤ -(v + 28 * Rmax) ↔
      v + 28 * Rmax ≤ -wordReward r s (List.ofFn w) - (n : ℝ) * -edgeMean r := by
    constructor <;> intro h <;> linarith
  simp only [hiff]

/-- Two-sided Markov Azuma–Hoeffding inequality on the 5-state reversed chain. -/
theorem rev_azuma_hoeffding_two_sided (r : Fin 5 → Bool → ℝ) {Rmax : ℝ}
    (hR : 0 < Rmax) (hr : ∀ s b, |r s b| ≤ Rmax)
    (n : ℕ) (hn : 1 ≤ n) (u : Fin 5) {v : ℝ} (hv : 0 ≤ v) :
    (∑ s : Fin 5, ∑ w : Fin n → Bool,
      if (wordAff s (List.ofFn w)).1 = u ∧
         v + 28 * Rmax ≤ |wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r| then
        revPathWt n s u
      else 0) ≤
    2 * Real.exp (-(v ^ 2) / (3600 * (n : ℝ) * Rmax ^ 2)) := by
  have hup := rev_azuma_hoeffding_upper r hR hr n hn u hv
  have hlo := rev_azuma_hoeffding_lower r hR hr n hn u hv
  have hsplit :
      (∑ s : Fin 5, ∑ w : Fin n → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
           v + 28 * Rmax ≤ |wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r| then
          revPathWt n s u
        else 0) ≤
      (∑ s : Fin 5, ∑ w : Fin n → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
           v + 28 * Rmax ≤ wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r then
          revPathWt n s u
        else 0) +
      (∑ s : Fin 5, ∑ w : Fin n → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
           wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r ≤ -(v + 28 * Rmax) then
          revPathWt n s u
        else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro s _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro w _
    have hwt := revPathWt_nonneg n s u
    by_cases hu : (wordAff s (List.ofFn w)).1 = u
    · by_cases habs : v + 28 * Rmax ≤ |wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r|
      · rcases le_abs.mp habs with h1 | h2
        · have h1' : v + 28 * Rmax ≤ wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r := h1
          simp only [hu, habs, h1', and_self, ↓reduceIte]
          split_ifs <;> linarith
        · have h2' : wordReward r s (List.ofFn w) - (n : ℝ) * edgeMean r ≤ -(v + 28 * Rmax) := by linarith
          simp only [hu, habs, h2', and_self, ↓reduceIte]
          split_ifs <;> linarith
      · simp only [hu, habs, and_false, ↓reduceIte]
        split_ifs <;> linarith
    · simp [hu]
  linarith

/-! ## 3. Concrete Stage 3 & Stage 4 Observables (Prime Valuations, Log-Slope, Offset Moment) -/

/-- Edge reward counting `v_p(stepMult s b)` for a prime `p`. -/
noncomputable def edgeVp (p : ℕ) (s : Fin 5) (b : Bool) : ℝ :=
  if b then ((oddDig s).factorization p : ℝ) else 0

lemma wordReward_edgeVp_eq (p : ℕ) (s : Fin 5) (w : List Bool) :
    wordReward (edgeVp p) s w = (((wordAff s w).2.1.factorization p : ℕ) : ℝ) := by
  induction w with
  | nil => simp [wordReward, wordAff]
  | cons b w ih =>
    cases b
    · simp [wordReward, wordAff, edgeVp, ih]
    · simp only [wordReward, wordAff, edgeVp, ↓reduceIte, ih]
      have hd : oddDig (wordAff s w).1 ≠ 0 := (oddDig_pos _).ne'
      have hA : (wordAff s w).2.1 ≠ 0 := (wordAff_A_pos s w).ne'
      rw [Nat.factorization_mul hd hA, Finsupp.add_apply, Nat.cast_add]
      ring

lemma edgeVp_bound_two (p : ℕ) (hp : p = 3 ∨ p = 5 ∨ p = 7) (s : Fin 5) (b : Bool) :
    |edgeVp p s b| ≤ 2 := by
  have hval : (oddDig s).factorization p ≤ 2 := by
    have h93 : (9 : ℕ).factorization 3 = 2 := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.Prime.factorization_pow (by decide)]
      simp
    have h33 : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self (by decide)
    have h55 : (5 : ℕ).factorization 5 = 1 := Nat.Prime.factorization_self (by decide)
    have h77 : (7 : ℕ).factorization 7 = 1 := Nat.Prime.factorization_self (by decide)
    rcases hp with rfl | rfl | rfl <;> fin_cases s <;> simp [oddDig]
    · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
    · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
    · omega
    · omega
    · omega
    · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
    · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
    · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
    · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
    · omega
    · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
    · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
  unfold edgeVp
  split_ifs
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hval
  · norm_num

lemma edgeMean_v3 : edgeMean (edgeVp 3) = 4 / 15 := by
  unfold edgeMean edgeVp
  have h5 : (5 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h7 : (7 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h3 : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self (by decide)
  have h9 : (9 : ℕ).factorization 3 = 2 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.Prime.factorization_pow (by decide)]
    simp
  simp [Fin.sum_univ_five, piNum, oddDig, h5, h7, h3, h9]
  norm_num

lemma edgeMean_v5 : edgeMean (edgeVp 5) = 1 / 6 := by
  unfold edgeMean edgeVp
  have h5 : (5 : ℕ).factorization 5 = 1 := Nat.Prime.factorization_self (by decide)
  have h7 : (7 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h3 : (3 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h9 : (9 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  simp [Fin.sum_univ_five, piNum, oddDig, h5, h7, h3, h9]
  norm_num

lemma edgeMean_v7 : edgeMean (edgeVp 7) = 1 / 30 := by
  unfold edgeMean edgeVp
  have h5 : (5 : ℕ).factorization 7 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h7 : (7 : ℕ).factorization 7 = 1 := Nat.Prime.factorization_self (by decide)
  have h3 : (3 : ℕ).factorization 7 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h9 : (9 : ℕ).factorization 7 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  simp [Fin.sum_univ_five, piNum, oddDig, h5, h7, h3, h9]

/-- Stationary prime valuation mean `m_p` for `p ∈ {3, 5, 7}` (`4/15, 1/6, 1/30`). -/
noncomputable def primeMean (p : ℕ) : ℝ :=
  if p = 3 then 4 / 15 else if p = 5 then 1 / 6 else 1 / 30

lemma edgeMean_vp_eq (p : ℕ) (hp : p = 3 ∨ p = 5 ∨ p = 7) :
    edgeMean (edgeVp p) = primeMean p := by
  rcases hp with rfl | rfl | rfl
  · simp [primeMean, edgeMean_v3]
  · simp [primeMean, edgeMean_v5]
  · simp [primeMean, edgeMean_v7]

/-- Upper-tail concentration for prime valuations `v_p(A_n)` (`p ∈ {3, 5, 7}`):
    for any `δ > 0` and `n ≥ 112 / δ`,
    `Pr_rev(v_p(A_n) > (m_p + δ) * n) ≤ exp(-δ^2 * n / 57600)`. -/
theorem rev_vp_upper_tail (p : ℕ) (hp : p = 3 ∨ p = 5 ∨ p = 7)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (hn : 112 / δ ≤ (n : ℝ)) (u : Fin 5) :
    (∑ s : Fin 5, ∑ w : Fin n → Bool,
      if (wordAff s (List.ofFn w)).1 = u ∧
         (primeMean p + δ) * (n : ℝ) < ((wordAff s (List.ofFn w)).2.1.factorization p : ℝ) then
        revPathWt n s u
      else 0) ≤
    Real.exp (-(δ ^ 2) * (n : ℝ) / 57600) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hn1 : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this; simp at hn_pos
  have hdn : 112 ≤ δ * (n : ℝ) := by linarith [(div_le_iff₀ hδ).mp hn]
  have hv_nn : 0 ≤ (δ / 2) * (n : ℝ) := by positivity
  have hup := rev_azuma_hoeffding_upper (edgeVp p) (by norm_num : (0 : ℝ) < 2)
    (edgeVp_bound_two p hp) n hn1 u hv_nn
  have hmon :
      (∑ s : Fin 5, ∑ w : Fin n → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
           (primeMean p + δ) * (n : ℝ) < ((wordAff s (List.ofFn w)).2.1.factorization p : ℝ) then
          revPathWt n s u
        else 0) ≤
      (∑ s : Fin 5, ∑ w : Fin n → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
           (δ / 2) * (n : ℝ) + 28 * 2 ≤ wordReward (edgeVp p) s (List.ofFn w) - (n : ℝ) * edgeMean (edgeVp p) then
          revPathWt n s u
        else 0) := by
    apply Finset.sum_le_sum; intro s _
    apply Finset.sum_le_sum; intro w _
    rw [wordReward_edgeVp_eq, edgeMean_vp_eq p hp]
    by_cases hu : (wordAff s (List.ofFn w)).1 = u
    · by_cases hgt : (primeMean p + δ) * (n : ℝ) < ((wordAff s (List.ofFn w)).2.1.factorization p : ℝ)
      · have hge : (δ / 2) * (n : ℝ) + 28 * 2 ≤
            ((wordAff s (List.ofFn w)).2.1.factorization p : ℝ) - (n : ℝ) * primeMean p := by
          linarith
        simp [hu, hgt, hge]
      · simp only [hu, hgt, and_false, ↓reduceIte]
        split_ifs
        · exact revPathWt_nonneg n s u
        · exact le_rfl
    · simp [hu]
  have hexp :
      -(((δ / 2) * (n : ℝ)) ^ 2) / (3600 * (n : ℝ) * 2 ^ 2) = -(δ ^ 2) * (n : ℝ) / 57600 := by
    field_simp [hn_pos.ne']
    ring
  rw [hexp] at hup
  exact hmon.trans hup

/-- Lower-tail concentration for prime valuations `v_p(A_n)` (`p ∈ {3, 5, 7}`):
    needed in Stage 4 Section 3 (`v_p(A_R) ≥ R / 60`). Since `m_p ≥ 1 / 30` for all
    `p ∈ {3, 5, 7}`, for every `n ≥ 6720` we have `Pr_rev(v_p(A_n) < n / 60) ≤ exp(-n / 207360000)`. -/
theorem rev_vp_lower_tail_sixtieth (p : ℕ) (hp : p = 3 ∨ p = 5 ∨ p = 7)
    (n : ℕ) (hn : 6720 ≤ n) (u : Fin 5) :
    (∑ s : Fin 5, ∑ w : Fin n → Bool,
      if (wordAff s (List.ofFn w)).1 = u ∧
         ((wordAff s (List.ofFn w)).2.1.factorization p : ℝ) < (n : ℝ) / 60 then
        revPathWt n s u
      else 0) ≤
    Real.exp (-(n : ℝ) / 207360000) := by
  have hm_ge : (1 / 30 : ℝ) ≤ primeMean p := by
    rcases hp with rfl | rfl | rfl <;> norm_num [primeMean]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnR : (6720 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hv_nn : 0 ≤ (n : ℝ) / 120 := by positivity
  have hlo := rev_azuma_hoeffding_lower (edgeVp p) (by norm_num : (0 : ℝ) < 2)
    (edgeVp_bound_two p hp) n (by omega) u hv_nn
  have hmon :
      (∑ s : Fin 5, ∑ w : Fin n → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
           ((wordAff s (List.ofFn w)).2.1.factorization p : ℝ) < (n : ℝ) / 60 then
          revPathWt n s u
        else 0) ≤
      (∑ s : Fin 5, ∑ w : Fin n → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
           wordReward (edgeVp p) s (List.ofFn w) - (n : ℝ) * edgeMean (edgeVp p) ≤
             -((n : ℝ) / 120 + 28 * 2) then
          revPathWt n s u
        else 0) := by
    apply Finset.sum_le_sum; intro s _
    apply Finset.sum_le_sum; intro w _
    rw [wordReward_edgeVp_eq, edgeMean_vp_eq p hp]
    by_cases hu : (wordAff s (List.ofFn w)).1 = u
    · by_cases hlt : ((wordAff s (List.ofFn w)).2.1.factorization p : ℝ) < (n : ℝ) / 60
      · have hle : ((wordAff s (List.ofFn w)).2.1.factorization p : ℝ) - (n : ℝ) * primeMean p ≤
            -((n : ℝ) / 120 + 28 * 2) := by
          have h1 : (n : ℝ) / 30 ≤ (n : ℝ) * primeMean p := by nlinarith
          linarith
        simp only [hu, hlt, hle, and_self, ↓reduceIte, le_rfl]
      · simp only [hu, hlt, and_false, ↓reduceIte]
        split_ifs
        · exact revPathWt_nonneg n s u
        · exact le_rfl
    · simp [hu]
  have hexp :
      -(((n : ℝ) / 120) ^ 2) / (3600 * (n : ℝ) * 2 ^ 2) = -(n : ℝ) / 207360000 := by
    field_simp [hn_pos.ne']
    ring
  rw [hexp] at hlo
  exact hmon.trans hlo

/-- Edge reward for the log-slope `S_n = n * log 2 - log A_n`. -/
noncomputable def edgeSlope (s : Fin 5) (b : Bool) : ℝ :=
  Real.log 2 - Real.log (stepMult s b : ℝ)

/-- Exact stationary log-slope drift `μ = (1 / 30) * log (2^30 / (3^8 * 5^5 * 7))`. -/
noncomputable def slopeDrift : ℝ :=
  (1 / 30 : ℝ) * Real.log ((2 ^ 30 : ℝ) / (3 ^ 8 * 5 ^ 5 * 7))

lemma wordReward_edgeSlope_eq (s : Fin 5) (w : List Bool) :
    wordReward edgeSlope s w =
      (w.length : ℝ) * Real.log 2 - Real.log ((wordAff s w).2.1 : ℝ) := by
  induction w with
  | nil => simp [wordReward, wordAff]
  | cons b w ih =>
    simp only [wordReward, ih, List.length_cons, Nat.cast_succ, edgeSlope]
    cases b
    · simp only [wordAff, stepMult, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Real.log_one]
      ring
    · simp only [wordAff, stepMult, ↓reduceIte]
      have hd : (oddDig (wordAff s w).1 : ℝ) ≠ 0 := by exact_mod_cast (oddDig_pos _).ne'
      have hA : ((wordAff s w).2.1 : ℝ) ≠ 0 := by exact_mod_cast (wordAff_A_pos s w).ne'
      rw [Nat.cast_mul, Real.log_mul hd hA]
      ring

lemma edgeSlope_bound_three (s : Fin 5) (b : Bool) : |edgeSlope s b| ≤ 3 := by
  unfold edgeSlope
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_step_nn : 0 ≤ Real.log (stepMult s b : ℝ) := by
    apply Real.log_nonneg
    cases b
    · simp [stepMult]
    · simp only [stepMult, ↓reduceIte]
      have h := oddDig_pos s
      exact_mod_cast h
  have hlog_step_le3 : Real.log (stepMult s b : ℝ) ≤ 3 := by
    have hle9 : (stepMult s b : ℝ) ≤ 9 := by
      cases b
      · norm_num [stepMult]
      · simp only [stepMult, ↓reduceIte]
        exact_mod_cast oddDig_le_nine s
    have h9lt : (9 : ℝ) ≤ Real.exp 3 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hpos : (0 : ℝ) < (stepMult s b : ℝ) := by
      cases b
      · norm_num [stepMult]
      · simp only [stepMult, ↓reduceIte]; exact_mod_cast oddDig_pos s
    calc
      Real.log (stepMult s b : ℝ) ≤ Real.log (Real.exp 3) :=
        Real.log_le_log hpos (hle9.trans h9lt)
      _ = 3 := Real.log_exp 3
  rw [abs_le]
  constructor <;> linarith

lemma edgeMean_edgeSlope_eq : edgeMean edgeSlope = slopeDrift := by
  unfold edgeMean edgeSlope slopeDrift
  simp only [Fin.sum_univ_five, piNum, stepMult, oddDig, Bool.false_eq_true, ↓reduceIte,
    Nat.cast_one, Real.log_one, sub_zero]
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hdiv :
      Real.log ((2 ^ 30 : ℝ) / (3 ^ 8 * 5 ^ 5 * 7)) =
        30 * Real.log 2 - (8 * Real.log 3 + 5 * Real.log 5 + Real.log 7) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  push_cast
  rw [hdiv, h9]
  ring

lemma slopeDrift_gt_one_sixtieth : (1 / 60 : ℝ) < slopeDrift := by
  have h := stage1_drift_gt_one_sixtieth_real
  unfold slopeDrift
  linarith [h.1, h.2]

/-- Two-sided Azuma–Hoeffding concentration for log-slope `S_n = n * log 2 - log A_n`
    around `slopeDrift * n`: directly reusable across Stage 3 and Stage 4 Section 3. -/
theorem rev_slope_two_sided_tail (n : ℕ) (hn : 1 ≤ n) (u : Fin 5) {v : ℝ} (hv : 0 ≤ v) :
    (∑ s : Fin 5, ∑ w : Fin n → Bool,
      if (wordAff s (List.ofFn w)).1 = u ∧
         v + 84 ≤ |((n : ℝ) * Real.log 2 - Real.log ((wordAff s (List.ofFn w)).2.1 : ℝ)) -
           (n : ℝ) * slopeDrift| then
        revPathWt n s u
      else 0) ≤
    2 * Real.exp (-(v ^ 2) / (32400 * (n : ℝ))) := by
  have hts := rev_azuma_hoeffding_two_sided edgeSlope (by norm_num : (0 : ℝ) < 3)
    edgeSlope_bound_three n hn u hv
  have hrew : (3600 * (n : ℝ) * 3 ^ 2) = 32400 * (n : ℝ) := by ring
  rw [hrew] at hts
  convert hts using 2 with s _
  apply Finset.sum_congr rfl; intro w _
  rw [wordReward_edgeSlope_eq, List.length_ofFn, edgeMean_edgeSlope_eq]
  norm_num

/-- Exponential lower tail for `S_j ≤ Real.log 2` at a single step `j ≥ 10200`:
    since `slopeDrift > 1 / 60`, `Pr_rev(S_j ≤ Real.log 2) ≤ exp(-j / 466560000)`. -/
theorem rev_slope_le_log2_tail (j : ℕ) (hj : 10200 ≤ j) (u : Fin 5) :
    (∑ s : Fin 5, ∑ w : Fin j → Bool,
      if (wordAff s (List.ofFn w)).1 = u ∧
         (j : ℝ) * Real.log 2 - Real.log ((wordAff s (List.ofFn w)).2.1 : ℝ) ≤ Real.log 2 then
        revPathWt j s u
      else 0) ≤
    Real.exp (-(j : ℝ) / 466560000) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hjR : (10200 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmu := slopeDrift_gt_one_sixtieth
  have hv_nn : 0 ≤ (j : ℝ) / 120 := by positivity
  have hlo := rev_azuma_hoeffding_lower edgeSlope (by norm_num : (0 : ℝ) < 3)
    edgeSlope_bound_three j (by omega) u hv_nn
  have hmon :
      (∑ s : Fin 5, ∑ w : Fin j → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
           (j : ℝ) * Real.log 2 - Real.log ((wordAff s (List.ofFn w)).2.1 : ℝ) ≤ Real.log 2 then
          revPathWt j s u
        else 0) ≤
      (∑ s : Fin 5, ∑ w : Fin j → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
           wordReward edgeSlope s (List.ofFn w) - (j : ℝ) * edgeMean edgeSlope ≤
             -((j : ℝ) / 120 + 28 * 3) then
          revPathWt j s u
        else 0) := by
    apply Finset.sum_le_sum; intro s _
    apply Finset.sum_le_sum; intro w _
    rw [wordReward_edgeSlope_eq, List.length_ofFn, edgeMean_edgeSlope_eq]
    by_cases hu : (wordAff s (List.ofFn w)).1 = u
    · by_cases hle : (j : ℝ) * Real.log 2 - Real.log ((wordAff s (List.ofFn w)).2.1 : ℝ) ≤ Real.log 2
      · have h1 : (j : ℝ) / 60 ≤ (j : ℝ) * slopeDrift := by nlinarith
        have h2 : (j : ℝ) * Real.log 2 - Real.log ((wordAff s (List.ofFn w)).2.1 : ℝ) -
            (j : ℝ) * slopeDrift ≤ -((j : ℝ) / 120 + 28 * 3) := by linarith
        simp only [hu, hle, h2, and_self, ↓reduceIte, le_rfl]
      · simp only [hu, hle, and_false, ↓reduceIte]
        split_ifs
        · exact revPathWt_nonneg j s u
        · exact le_rfl
    · simp [hu]
  have hexp : -(((j : ℝ) / 120) ^ 2) / (3600 * (j : ℝ) * 3 ^ 2) = -(j : ℝ) / 466560000 := by
    field_simp [hj_pos.ne']
    ring
  rw [hexp] at hlo
  exact hmon.trans hlo

/-- Exact newest-`j` marginal law for any `j ≤ n` (packaging `revWordProb_prefix_marginal`). -/
lemma revWordProb_prefix_marginal_le (j n : ℕ) (hjn : j ≤ n) (u : Fin 5)
    (G : Fin 5 → List Bool → ℝ) :
    (∑ s : Fin 5, ∑ w : Fin n → Bool,
      if (wordAff s (List.ofFn w)).1 = u then
        revPathWt n s u *
          G (wordAff s (List.drop j (List.ofFn w))).1 (List.take j (List.ofFn w))
      else 0) =
    ∑ s_mid : Fin 5, ∑ w_new : Fin j → Bool,
      if (wordAff s_mid (List.ofFn w_new)).1 = u then
        revPathWt j s_mid u * G s_mid (List.ofFn w_new)
      else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjn
  have hm := revWordProb_prefix_marginal j m u (fun s_mid w_new => G s_mid (List.ofFn w_new))
  rw [← hm]
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro w _
  have htake : List.take j (List.ofFn w) = List.ofFn (fun i : Fin j => w ⟨i.1, by omega⟩) := by
    apply List.ext_getElem <;> simp
  rw [htake]

/-- Late-barrier union bound beyond `h₀ ≥ 10200`: for any `n ≥ h₀` and newest chart `u`,
    the reversed probability that some step `j ∈ (h₀, n]` has newest-`j` log-slope `S_j ≤ log 2`
    is bounded by `466560001 * exp(-h₀ / 466560000)`. -/
theorem rev_late_barrier_tail (n h₀ : ℕ) (hh₀ : 10200 ≤ h₀) (u : Fin 5) :
    (∑ s : Fin 5, ∑ w : Fin n → Bool,
      if (wordAff s (List.ofFn w)).1 = u ∧
         ∃ j ∈ Finset.Ioc h₀ n,
           (j : ℝ) * Real.log 2 -
             Real.log ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
               (List.take j (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2 then
        revPathWt n s u
      else 0) ≤
    (466560001 : ℝ) * Real.exp (-(h₀ : ℝ) / 466560000) := by
  have hunion :
      (∑ s : Fin 5, ∑ w : Fin n → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
           ∃ j ∈ Finset.Ioc h₀ n,
             (j : ℝ) * Real.log 2 -
               Real.log ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
                 (List.take j (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2 then
          revPathWt n s u
        else 0) ≤
      ∑ j ∈ Finset.Ioc h₀ n,
        (∑ s : Fin 5, ∑ w : Fin n → Bool,
          if (wordAff s (List.ofFn w)).1 = u ∧
             (j : ℝ) * Real.log 2 -
               Real.log ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
                 (List.take j (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2 then
            revPathWt n s u
          else 0) := by
    calc
      (∑ s : Fin 5, ∑ w : Fin n → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
           ∃ j ∈ Finset.Ioc h₀ n,
             (j : ℝ) * Real.log 2 -
               Real.log ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
                 (List.take j (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2 then
          revPathWt n s u
        else 0)
          ≤ ∑ s : Fin 5, ∑ w : Fin n → Bool, ∑ j ∈ Finset.Ioc h₀ n,
              if (wordAff s (List.ofFn w)).1 = u ∧
                 (j : ℝ) * Real.log 2 -
                   Real.log ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
                     (List.take j (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2 then
                revPathWt n s u
              else 0 := by
            apply Finset.sum_le_sum; intro s _
            apply Finset.sum_le_sum; intro w _
            split_ifs with h
            · rcases h with ⟨hu, j, hj, hS⟩
              have hle := Finset.single_le_sum (f := fun j : ℕ =>
                if (wordAff s (List.ofFn w)).1 = u ∧
                   (j : ℝ) * Real.log 2 -
                     Real.log ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
                       (List.take j (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2 then
                  revPathWt n s u else 0) (fun i _ => by
                    split_ifs
                    · exact revPathWt_nonneg n s u
                    · exact le_rfl) hj
              simpa [hu, hS] using hle
            · apply Finset.sum_nonneg; intro j _
              split_ifs
              · exact revPathWt_nonneg n s u
              · exact le_rfl
      _ = ∑ s : Fin 5, ∑ j ∈ Finset.Ioc h₀ n, ∑ w : Fin n → Bool,
            if (wordAff s (List.ofFn w)).1 = u ∧
               (j : ℝ) * Real.log 2 -
                 Real.log ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
                   (List.take j (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2 then
              revPathWt n s u
            else 0 := by
            apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_comm]
      _ = ∑ j ∈ Finset.Ioc h₀ n, ∑ s : Fin 5, ∑ w : Fin n → Bool,
            if (wordAff s (List.ofFn w)).1 = u ∧
               (j : ℝ) * Real.log 2 -
                 Real.log ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
                   (List.take j (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2 then
              revPathWt n s u
            else 0 := Finset.sum_comm
  have hterm : ∀ j ∈ Finset.Ioc h₀ n,
      (∑ s : Fin 5, ∑ w : Fin n → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
           (j : ℝ) * Real.log 2 -
             Real.log ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
               (List.take j (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2 then
          revPathWt n s u
        else 0) ≤
      Real.exp (-(j : ℝ) / 466560000) := by
    intro j hj
    have hj_mem := Finset.mem_Ioc.mp hj
    have hm := revWordProb_prefix_marginal_le j n hj_mem.2 u
      (fun s_mid l =>
        if (j : ℝ) * Real.log 2 - Real.log ((wordAff s_mid l).2.1 : ℝ) ≤ Real.log 2
        then (1 : ℝ) else 0)
    have hlhs :
        (∑ s : Fin 5, ∑ w : Fin n → Bool,
          if (wordAff s (List.ofFn w)).1 = u ∧
             (j : ℝ) * Real.log 2 -
               Real.log ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
                 (List.take j (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2 then
            revPathWt n s u
          else 0) =
        ∑ s_mid : Fin 5, ∑ w_new : Fin j → Bool,
          if (wordAff s_mid (List.ofFn w_new)).1 = u ∧
             (j : ℝ) * Real.log 2 - Real.log ((wordAff s_mid (List.ofFn w_new)).2.1 : ℝ) ≤ Real.log 2 then
            revPathWt j s_mid u
          else 0 := by
      trans (∑ s : Fin 5, ∑ w : Fin n → Bool,
          if (wordAff s (List.ofFn w)).1 = u then
            revPathWt n s u *
              (if (j : ℝ) * Real.log 2 -
                 Real.log ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
                   (List.take j (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2
               then (1 : ℝ) else 0)
          else 0)
      · apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro w _
        by_cases hu : (wordAff s (List.ofFn w)).1 = u
        · by_cases hS : (j : ℝ) * Real.log 2 -
              Real.log ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
                (List.take j (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2
          · simp [hu, hS]
          · simp [hu, hS]
        · simp [hu]
      · rw [hm]
        apply Finset.sum_congr rfl; intro s_mid _
        apply Finset.sum_congr rfl; intro w_new _
        by_cases hu : (wordAff s_mid (List.ofFn w_new)).1 = u
        · by_cases hS : (j : ℝ) * Real.log 2 - Real.log ((wordAff s_mid (List.ofFn w_new)).2.1 : ℝ) ≤ Real.log 2
          · simp [hu, hS]
          · simp [hu, hS]
        · simp [hu]
    rw [hlhs]
    exact rev_slope_le_log2_tail j (by omega) u
  have hgeom :
      (∑ j ∈ Finset.Ioc h₀ n, Real.exp (-(j : ℝ) / 466560000)) ≤
        (466560001 : ℝ) * Real.exp (-(h₀ : ℝ) / 466560000) := by
    set ρ : ℝ := Real.exp (-(1 : ℝ) / 466560000)
    have hρ_pos : 0 < ρ := Real.exp_pos _
    have hρ_lt1 : ρ < 1 := by
      rw [show (1 : ℝ) = Real.exp 0 by simp]
      exact Real.exp_lt_exp.mpr (by norm_num)
    have h1mρ : (1 : ℝ) / 466560001 ≤ 1 - ρ := by
      have h := Real.add_one_le_exp ((1 : ℝ) / 466560000)
      have hprod : ρ * Real.exp ((1 : ℝ) / 466560000) = 1 := by
        dsimp [ρ]; rw [← Real.exp_add]; norm_num
      have hρ_le : ρ ≤ 466560000 / 466560001 := by
        have h1 : (466560001 / 466560000 : ℝ) ≤ Real.exp (1 / 466560000) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hρ_pos.le
        rw [hprod] at h2
        linarith
      linarith
    have hsum_le :
        (∑ j ∈ Finset.Ioc h₀ n, Real.exp (-(j : ℝ) / 466560000)) ≤
          Real.exp (-(h₀ : ℝ) / 466560000) * (∑ m ∈ Finset.range (n - h₀ + 1), ρ ^ m) := by
      have hsub : Finset.Ioc h₀ n ⊆ Finset.image (fun m => h₀ + m) (Finset.range (n - h₀ + 1)) := by
        intro j hj
        have hjm := Finset.mem_Ioc.mp hj
        exact Finset.mem_image.mpr ⟨j - h₀, Finset.mem_range.mpr (by omega), by omega⟩
      have h1 : (∑ j ∈ Finset.Ioc h₀ n, Real.exp (-(j : ℝ) / 466560000)) ≤
          ∑ j ∈ Finset.image (fun m => h₀ + m) (Finset.range (n - h₀ + 1)),
            Real.exp (-(j : ℝ) / 466560000) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)
      rw [Finset.sum_image (fun a _ b _ hab => by omega)] at h1
      refine h1.trans_eq ?_
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _
      have hpow : ρ ^ m = Real.exp (-(m : ℝ) / 466560000) := by
        dsimp [ρ]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow, ← Real.exp_add]
      congr 1; push_cast; ring
    have hgeo : (∑ m ∈ Finset.range (n - h₀ + 1), ρ ^ m) ≤ (466560001 : ℝ) := by
      rw [geom_sum_eq hρ_lt1.ne]
      have hnum : 1 - ρ ^ (n - h₀ + 1) ≤ 1 := by linarith [pow_nonneg hρ_pos.le (n - h₀ + 1)]
      have hrew : (ρ ^ (n - h₀ + 1) - 1) / (ρ - 1) = (1 - ρ ^ (n - h₀ + 1)) / (1 - ρ) := by
        field_simp [sub_ne_zero.mpr hρ_lt1.ne, sub_ne_zero.mpr hρ_lt1.ne']
        ring
      rw [hrew, div_le_iff₀ (by linarith)]
      nlinarith
    calc
      (∑ j ∈ Finset.Ioc h₀ n, Real.exp (-(j : ℝ) / 466560000))
          ≤ Real.exp (-(h₀ : ℝ) / 466560000) * (∑ m ∈ Finset.range (n - h₀ + 1), ρ ^ m) := hsum_le
      _ ≤ Real.exp (-(h₀ : ℝ) / 466560000) * 466560001 :=
            mul_le_mul_of_nonneg_left hgeo (Real.exp_pos _).le
      _ = 466560001 * Real.exp (-(h₀ : ℝ) / 466560000) := by ring
  exact hunion.trans ((Finset.sum_le_sum hterm).trans hgeom)

/-- Subadditivity `(a + b)^t ≤ a^t + b^t` for `a, b ≥ 0` and `t ≤ 1`. -/
lemma rpow_add_le_of_le_one {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht1 : t ≤ 1) :
    (a + b) ^ t ≤ a ^ t + b ^ t := by
  by_cases h0 : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    simp only [add_zero]
    exact le_add_of_nonneg_right (Real.rpow_nonneg le_rfl t)
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
    have hpow_pos : 0 < (a + b) ^ t := Real.rpow_pos_of_pos hpos t
    have ha_div : a / (a + b) ≤ (a / (a + b)) ^ t := by
      by_cases ha0 : a = 0
      · subst ha0; simp [Real.rpow_nonneg]
      · have hdiv_pos : 0 < a / (a + b) := div_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hpos
        have hdiv_le1 : a / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        calc a / (a + b) = (a / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (a / (a + b)) ^ t := Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le1 ht1
    have hb_div : b / (a + b) ≤ (b / (a + b)) ^ t := by
      by_cases hb0 : b = 0
      · subst hb0; simp [Real.rpow_nonneg]
      · have hdiv_pos : 0 < b / (a + b) := div_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hpos
        have hdiv_le1 : b / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        calc b / (a + b) = (b / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (b / (a + b)) ^ t := Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le1 ht1
    have hsum : 1 ≤ (a / (a + b)) ^ t + (b / (a + b)) ^ t := by
      have h1 : a / (a + b) + b / (a + b) = 1 := by field_simp [hpos.ne']
      linarith
    rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div,
      one_le_div hpow_pos] at hsum
    exact hsum

/-- Deterministic prefix-product upper bound for the normalized offset `B_k / 2^k`:
    `B_k / 2^k ≤ (1/2) * ∑_{j < k} D_j / 2^j`, where `D_j` is the product of the newest `j` steps. -/
lemma wordAff_B_div_le_prefix_sum (s : Fin 5) (w : List Bool) :
    ((wordAff s w).2.2 : ℝ) / (2 : ℝ) ^ w.length ≤
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range w.length,
        ((wordAff (wordAff s (List.drop j w)).1 (List.take j w)).2.1 : ℝ) / (2 : ℝ) ^ j := by
  induction w with
  | nil => simp [wordAff]
  | cons b w ih =>
    have hstep_sum :
        (∑ j ∈ Finset.range (b :: w).length,
          ((wordAff (wordAff s (List.drop j (b :: w))).1 (List.take j (b :: w))).2.1 : ℝ) / (2 : ℝ) ^ j) =
        1 + ((stepMult (wordAff s w).1 b : ℝ) / 2) *
          (∑ j ∈ Finset.range w.length,
            ((wordAff (wordAff s (List.drop j w)).1 (List.take j w)).2.1 : ℝ) / (2 : ℝ) ^ j) := by
      rw [List.length_cons, Finset.sum_range_succ']
      have h0 : ((wordAff (wordAff s (List.drop 0 (b :: w))).1 (List.take 0 (b :: w))).2.1 : ℝ) / (2 : ℝ) ^ 0 = 1 := by
        simp [wordAff]
      rw [h0, add_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro j hj
      have hjlt : j < w.length := Finset.mem_range.mp hj
      simp only [List.drop_succ_cons, List.take_succ_cons]
      have hst_eq : (wordAff (wordAff s (List.drop j w)).1 (List.take j w)).1 = (wordAff s w).1 := by
        have happ := (wordAff_append s (List.take j w) (List.drop j w)).1
        rw [List.take_append_drop] at happ
        exact happ.symm
      have hstep :
          ((wordAff (wordAff s (List.drop (j + 1) (b :: w))).1
              (List.take (j + 1) (b :: w))).2.1 : ℝ) / (2 : ℝ) ^ (j + 1) =
          ((stepMult (wordAff s w).1 b : ℝ) / 2) *
            (((wordAff (wordAff s (List.drop j w)).1 (List.take j w)).2.1 : ℝ) / (2 : ℝ) ^ j) := by
        simp only [List.drop_succ_cons, List.take_succ_cons]
        cases b
        · simp only [wordAff, stepMult, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, pow_succ]
          ring
        · simp only [wordAff, stepMult, ↓reduceIte, hst_eq, Nat.cast_mul, pow_succ]
          ring
      exact hstep
    rw [hstep_sum]
    cases b
    · simp only [wordAff, stepMult, Bool.false_eq_true, ↓reduceIte, List.length_cons, pow_succ,
        Nat.cast_one]
      have h1 : ((wordAff s w).2.2 : ℝ) / ((2 : ℝ) ^ w.length * 2) =
          (1 / 2 : ℝ) * (((wordAff s w).2.2 : ℝ) / (2 : ℝ) ^ w.length) := by ring
      rw [h1]
      linarith
    · simp only [wordAff, stepMult, ↓reduceIte, List.length_cons, pow_succ, Nat.cast_add,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow_ne : (2 : ℝ) ^ w.length ≠ 0 := by positivity
      have h1 :
          ((oddDig (wordAff s w).1 : ℝ) * ((wordAff s w).2.2 : ℝ) + (2 : ℝ) ^ w.length) /
            ((2 : ℝ) ^ w.length * 2) =
          (1 / 2 : ℝ) + ((oddDig (wordAff s w).1 : ℝ) / 2) *
            (((wordAff s w).2.2 : ℝ) / (2 : ℝ) ^ w.length) := by
        field_simp [hpow_ne]; ring
      rw [h1]
      have hd_nn : (0 : ℝ) ≤ (oddDig (wordAff s w).1 : ℝ) / 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left ih hd_nn
      linarith

/-- Uniform reversed offset fractional-moment bound (`stages-3-4-transport-density.md`, Section 2):
    `E_rev[(B_k / 2^k)^{11/100} | u] ≤ 5100` for ALL `k : ℕ` and `u : Fin 5`. -/
theorem rev_offset_fractional_moment_le (k : ℕ) (u : Fin 5) :
    (∑ s : Fin 5, ∑ w : Fin k → Bool,
      if (wordAff s (List.ofFn w)).1 = u then
        revPathWt k s u *
          (((wordAff s (List.ofFn w)).2.2 : ℝ) / (2 : ℝ) ^ k) ^ (11 / 100 : ℝ)
      else 0) ≤ 5100 := by
  have hsub_sum : ∀ (m : ℕ) (f : ℕ → ℝ), (∀ i, 0 ≤ f i) →
      (∑ i ∈ Finset.range m, f i) ^ (11 / 100 : ℝ) ≤
        ∑ i ∈ Finset.range m, (f i) ^ (11 / 100 : ℝ) := by
    intro m f hf
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range m, f i := Finset.sum_nonneg (fun i _ => hf i)
      have h1 := rpow_add_le_of_le_one hsum_nn (hf m) (by norm_num : (11 / 100 : ℝ) ≤ 1)
      linarith
  have hpt : ∀ (s : Fin 5) (w : Fin k → Bool),
      (((wordAff s (List.ofFn w)).2.2 : ℝ) / (2 : ℝ) ^ k) ^ (11 / 100 : ℝ) ≤
        ∑ j ∈ Finset.range k,
          (((wordAff (wordAff s (List.drop j (List.ofFn w))).1
            (List.take j (List.ofFn w))).2.1 : ℝ) / (2 : ℝ) ^ j) ^ (11 / 100 : ℝ) := by
    intro s w
    have hB := wordAff_B_div_le_prefix_sum s (List.ofFn w)
    rw [List.length_ofFn] at hB
    have hle1 : ((wordAff s (List.ofFn w)).2.2 : ℝ) / (2 : ℝ) ^ k ≤
        ∑ j ∈ Finset.range k,
          ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
            (List.take j (List.ofFn w))).2.1 : ℝ) / (2 : ℝ) ^ j := by
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k,
          ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
            (List.take j (List.ofFn w))).2.1 : ℝ) / (2 : ℝ) ^ j :=
        Finset.sum_nonneg (fun j _ => by positivity)
      linarith
    exact (Real.rpow_le_rpow (by positivity) hle1 (by norm_num)).trans
      (hsub_sum k _ (fun j => by positivity))
  have hbound_sum :
      (∑ s : Fin 5, ∑ w : Fin k → Bool,
        if (wordAff s (List.ofFn w)).1 = u then
          revPathWt k s u *
            (((wordAff s (List.ofFn w)).2.2 : ℝ) / (2 : ℝ) ^ k) ^ (11 / 100 : ℝ)
        else 0) ≤
      ∑ j ∈ Finset.range k, revFractionalMoment j u := by
    calc
      (∑ s : Fin 5, ∑ w : Fin k → Bool,
        if (wordAff s (List.ofFn w)).1 = u then
          revPathWt k s u *
            (((wordAff s (List.ofFn w)).2.2 : ℝ) / (2 : ℝ) ^ k) ^ (11 / 100 : ℝ)
        else 0)
          ≤ ∑ s : Fin 5, ∑ w : Fin k → Bool,
              if (wordAff s (List.ofFn w)).1 = u then
                revPathWt k s u *
                  ∑ j ∈ Finset.range k,
                    (((wordAff (wordAff s (List.drop j (List.ofFn w))).1
                      (List.take j (List.ofFn w))).2.1 : ℝ) / (2 : ℝ) ^ j) ^ (11 / 100 : ℝ)
              else 0 := by
            apply Finset.sum_le_sum; intro s _
            apply Finset.sum_le_sum; intro w _
            split_ifs
            · exact mul_le_mul_of_nonneg_left (hpt s w) (revPathWt_nonneg k s u)
            · exact le_rfl
      _ = ∑ j ∈ Finset.range k,
            ∑ s : Fin 5, ∑ w : Fin k → Bool,
              if (wordAff s (List.ofFn w)).1 = u then
                revPathWt k s u *
                  (((wordAff (wordAff s (List.drop j (List.ofFn w))).1
                    (List.take j (List.ofFn w))).2.1 : ℝ) / (2 : ℝ) ^ j) ^ (11 / 100 : ℝ)
              else 0 := by
            trans (∑ s : Fin 5, ∑ j ∈ Finset.range k, ∑ w : Fin k → Bool,
                if (wordAff s (List.ofFn w)).1 = u then
                  revPathWt k s u *
                    (((wordAff (wordAff s (List.drop j (List.ofFn w))).1
                      (List.take j (List.ofFn w))).2.1 : ℝ) / (2 : ℝ) ^ j) ^ (11 / 100 : ℝ)
                else 0)
            · apply Finset.sum_congr rfl; intro s _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro w _
              split_ifs
              · rw [Finset.mul_sum]
              · simp
            · rw [Finset.sum_comm]
      _ = ∑ j ∈ Finset.range k, revFractionalMoment j u := by
            apply Finset.sum_congr rfl; intro j hj
            have hjk : j ≤ k := (Finset.mem_range.mp hj).le
            have hm := revWordProb_prefix_marginal_le j k hjk u
              (fun s_mid l => (((wordAff s_mid l).2.1 : ℝ) / (2 : ℝ) ^ j) ^ (11 / 100 : ℝ))
            rw [hm]
            unfold revFractionalMoment revPathWt
            rfl
  have hgeo :
      (∑ j ∈ Finset.range k, revFractionalMoment j u) ≤ 5100 := by
    calc
      (∑ j ∈ Finset.range k, revFractionalMoment j u)
          ≤ ∑ j ∈ Finset.range k,
              (15 * (1000000 / 837748 : ℝ)) * (996423 / 1000000 : ℝ) ^ j :=
            Finset.sum_le_sum (fun j _ => reversed_fractional_moment_le j u)
      _ = (15 * (1000000 / 837748 : ℝ)) * ∑ j ∈ Finset.range k, (996423 / 1000000 : ℝ) ^ j := by
            rw [← Finset.mul_sum]
      _ ≤ (15 * (1000000 / 837748 : ℝ)) * (1000000 / 3577 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [geom_sum_eq (by norm_num : (996423 / 1000000 : ℝ) ≠ 1)]
            have hpow_nn : (0 : ℝ) ≤ (996423 / 1000000 : ℝ) ^ k := by positivity
            have hrew : ((996423 / 1000000 : ℝ) ^ k - 1) / (996423 / 1000000 - 1) =
                (1 - (996423 / 1000000 : ℝ) ^ k) * (1000000 / 3577 : ℝ) := by
              ring
            rw [hrew]
            nlinarith
      _ ≤ 5100 := by norm_num
  exact hbound_sum.trans hgeo

/-- Polynomial tail for the normalized offset `V = B_k / 2^k` at `P = 30`:
    `Pr_rev(B_k / 2^k > k^30 | u) ≤ 5100 / k^3` for all `k ≥ 1` and `u : Fin 5`. -/
theorem rev_offset_tail_le (k : ℕ) (hk : 1 ≤ k) (u : Fin 5) :
    (∑ s : Fin 5, ∑ w : Fin k → Bool,
      if (wordAff s (List.ofFn w)).1 = u ∧
         ((k : ℝ) ^ 30) < ((wordAff s (List.ofFn w)).2.2 : ℝ) / (2 : ℝ) ^ k then
        revPathWt k s u
      else 0) ≤
    5100 / (k : ℝ) ^ 3 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk3_le : (k : ℝ) ^ 3 ≤ ((k : ℝ) ^ 30) ^ (11 / 100 : ℝ) := by
    rw [← Real.rpow_natCast (k : ℝ) 30, ← Real.rpow_mul hk_pos.le, ← Real.rpow_natCast (k : ℝ) 3]
    exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
  have hmarkov :
      (k : ℝ) ^ 3 *
        (∑ s : Fin 5, ∑ w : Fin k → Bool,
          if (wordAff s (List.ofFn w)).1 = u ∧
             ((k : ℝ) ^ 30) < ((wordAff s (List.ofFn w)).2.2 : ℝ) / (2 : ℝ) ^ k then
            revPathWt k s u
          else 0) ≤
      (∑ s : Fin 5, ∑ w : Fin k → Bool,
        if (wordAff s (List.ofFn w)).1 = u then
          revPathWt k s u *
            (((wordAff s (List.ofFn w)).2.2 : ℝ) / (2 : ℝ) ^ k) ^ (11 / 100 : ℝ)
        else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro w _
    by_cases hu : (wordAff s (List.ofFn w)).1 = u
    · by_cases hgt : (k : ℝ) ^ 30 < ((wordAff s (List.ofFn w)).2.2 : ℝ) / (2 : ℝ) ^ k
      · simp only [hu, hgt, and_self, ↓reduceIte]
        have hrp : (k : ℝ) ^ 3 ≤ (((wordAff s (List.ofFn w)).2.2 : ℝ) / (2 : ℝ) ^ k) ^ (11 / 100 : ℝ) :=
          hk3_le.trans (Real.rpow_le_rpow (by positivity) hgt.le (by norm_num))
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hrp (revPathWt_nonneg k s u)
      · simp only [hu, hgt, and_false, ↓reduceIte, mul_zero]
        exact mul_nonneg (revPathWt_nonneg k s u) (Real.rpow_nonneg (by positivity) _)
    · simp [hu]
  rw [le_div_iff₀ (pow_pos hk_pos 3), mul_comm]
  exact hmarkov.trans (rev_offset_fractional_moment_le k u)

/-! ## 4. Exponential Mixing of the 5-State Reversed Chain -/

/-- Exact `j`-step reversed expectation of a state function `f : Fin 5 → ℝ`. -/
noncomputable def revStateExpect (j : ℕ) (u : Fin 5) (f : Fin 5 → ℝ) : ℝ :=
  ∑ s : Fin 5, ∑ w : Fin j → Bool,
    if (wordAff s (List.ofFn w)).1 = u then revPathWt j s u * f s else 0

lemma revStateExpect_zero (u : Fin 5) (f : Fin 5 → ℝ) :
    revStateExpect 0 u f = f u := by
  unfold revStateExpect
  rw [Finset.sum_eq_single u]
  · simp [List.ofFn_zero, wordAff, revPathWt, (piNum_pos_real u).ne']
  · intro s _ hne; simp [List.ofFn_zero, wordAff, hne]
  · intro h; exact absurd (Finset.mem_univ u) h

lemma revStateExpect_succ (j : ℕ) (u : Fin 5) (f : Fin 5 → ℝ) :
    revStateExpect (j + 1) u f = ∑ s' : Fin 5, revTransProb u s' * revStateExpect j s' f := by
  unfold revStateExpect
  have hre : ∀ s : Fin 5,
      (∑ w : Fin (j + 1) → Bool,
        if (wordAff s (List.ofFn w)).1 = u then revPathWt (j + 1) s u * f s else 0) =
      ∑ b : Bool, ∑ w' : Fin j → Bool,
        if nextState (wordAff s (List.ofFn w')).1 b = u then
          revPathWt (j + 1) s u * f s
        else 0 := by
    intro s
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j + 1) => Bool)), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro w' _
    have hlist : List.ofFn (Fin.consEquiv (fun _ : Fin (j + 1) => Bool) (b, w')) = b :: List.ofFn w' := by
      simp [Fin.consEquiv, List.ofFn_succ]
    rw [hlist]
    have hst : (wordAff s (b :: List.ofFn w')).1 = nextState (wordAff s (List.ofFn w')).1 b := by
      cases b <;> simp [wordAff, nextState]
    rw [hst]
  simp_rw [hre]
  have hpart : ∀ s : Fin 5, ∀ b : Bool, ∀ w' : Fin j → Bool,
      (if nextState (wordAff s (List.ofFn w')).1 b = u then revPathWt (j + 1) s u * f s else 0) =
      ∑ s' : Fin 5,
        if (wordAff s (List.ofFn w')).1 = s' then
          revEdgeProb u s' b * (revPathWt j s s' * f s)
        else 0 := by
    intro s b w'
    rw [Finset.sum_eq_single (wordAff s (List.ofFn w')).1]
    · simp only [↓reduceIte]
      unfold revEdgeProb
      split_ifs
      · unfold revPathWt
        have hps' : (piNum (wordAff s (List.ofFn w')).1 : ℝ) ≠ 0 := (piNum_pos_real _).ne'
        rw [pow_succ]; field_simp [hps']
      · ring
    · intro s' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpart]
  calc
    (∑ s : Fin 5, ∑ b : Bool, ∑ w' : Fin j → Bool, ∑ s' : Fin 5,
        if (wordAff s (List.ofFn w')).1 = s' then
          revEdgeProb u s' b * (revPathWt j s s' * f s)
        else 0)
        = ∑ s' : Fin 5, ∑ s : Fin 5, ∑ b : Bool, ∑ w' : Fin j → Bool,
            if (wordAff s (List.ofFn w')).1 = s' then
              revEdgeProb u s' b * (revPathWt j s s' * f s)
            else 0 := by
          trans (∑ s : Fin 5, ∑ s' : Fin 5, ∑ b : Bool, ∑ w' : Fin j → Bool,
              if (wordAff s (List.ofFn w')).1 = s' then
                revEdgeProb u s' b * (revPathWt j s s' * f s)
              else 0)
          · apply Finset.sum_congr rfl; intro s _
            trans (∑ b : Bool, ∑ s' : Fin 5, ∑ w' : Fin j → Bool,
                if (wordAff s (List.ofFn w')).1 = s' then
                  revEdgeProb u s' b * (revPathWt j s s' * f s)
                else 0)
            · apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_comm]
            · rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
    _ = ∑ s' : Fin 5, revTransProb u s' *
          ∑ s : Fin 5, ∑ w' : Fin j → Bool,
            if (wordAff s (List.ofFn w')).1 = s' then revPathWt j s s' * f s else 0 := by
          apply Finset.sum_congr rfl; intro s' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro w' _
          simp only [Fintype.sum_bool, revTransProb]
          split_ifs <;> ring

/-- 3-step Doeblin minorization: every state `u : Fin 5` reaches state `0` in 3 reversed steps
    with probability at least `1 / 8`. -/
lemma revTransProb_three_step_zero_ge (u : Fin 5) :
    (1 / 8 : ℝ) ≤ revStateExpect 3 u (fun s => if s = 0 then (1 : ℝ) else 0) := by
  simp only [revStateExpect_succ, revStateExpect_zero]
  fin_cases u <;>
    simp [revTransProb, revEdgeProb, nextState, evenDst, oddDst, piNum, Fin.sum_univ_five] <;>
    norm_num

/-- Range contraction by `1` in a single Markov step: if `m ≤ f s ≤ M` for all `s`,
    then `m ≤ revStateExpect j u f ≤ M` for all `j, u`. -/
lemma revStateExpect_mem_Icc (j : ℕ) (u : Fin 5) (f : Fin 5 → ℝ) {m M : ℝ}
    (hm : ∀ s, m ≤ f s) (hM : ∀ s, f s ≤ M) :
    m ≤ revStateExpect j u f ∧ revStateExpect j u f ≤ M := by
  induction j generalizing u with
  | zero => rw [revStateExpect_zero]; exact ⟨hm u, hM u⟩
  | succ j ih =>
    rw [revStateExpect_succ]
    constructor
    · calc m = (∑ s' : Fin 5, revTransProb u s') * m := by rw [revTransProb_sum_eq_one, one_mul]
        _ = ∑ s' : Fin 5, revTransProb u s' * m := by rw [Finset.sum_mul]
        _ ≤ ∑ s' : Fin 5, revTransProb u s' * revStateExpect j s' f :=
            Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (ih s').1 (revTransProb_nonneg u s'))
    · calc ∑ s' : Fin 5, revTransProb u s' * revStateExpect j s' f
          ≤ ∑ s' : Fin 5, revTransProb u s' * M :=
            Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (ih s').2 (revTransProb_nonneg u s'))
        _ = (∑ s' : Fin 5, revTransProb u s') * M := by rw [Finset.sum_mul]
        _ = M := by rw [revTransProb_sum_eq_one, one_mul]

/-- 3-step Doeblin oscillation contraction by `7 / 8`. -/
lemma revStateExpect_three_osc_contraction (f : Fin 5 → ℝ) {m M : ℝ}
    (hm : ∀ s, m ≤ f s) (hM : ∀ s, f s ≤ M) (u₁ u₂ : Fin 5) :
    |revStateExpect 3 u₁ f - revStateExpect 3 u₂ f| ≤ (7 / 8 : ℝ) * (M - m) := by
  have hbound : ∀ u : Fin 5,
      m + (1 / 8 : ℝ) * (f 0 - m) ≤ revStateExpect 3 u f ∧
      revStateExpect 3 u f ≤ M - (1 / 8 : ℝ) * (M - f 0) := by
    intro u
    have hlow : ∀ s : Fin 5, m + (if s = 0 then (1 : ℝ) else 0) * (f 0 - m) ≤ f s := by
      intro s; split_ifs with h
      · subst h; linarith
      · linarith [hm s]
    have hhi : ∀ s : Fin 5, f s ≤ M - (if s = 0 then (1 : ℝ) else 0) * (M - f 0) := by
      intro s; split_ifs with h
      · subst h; linarith
      · linarith [hM s]
    have hlin : ∀ (g : Fin 5 → ℝ) (c a : ℝ),
        revStateExpect 3 u (fun s => c + a * g s) = c + a * revStateExpect 3 u g := by
      intro g c a
      unfold revStateExpect
      have h1 : (∑ s : Fin 5, ∑ w : Fin 3 → Bool,
          if (wordAff s (List.ofFn w)).1 = u then revPathWt 3 s u * (c + a * g s) else 0) =
          c * (∑ s : Fin 5, ∑ w : Fin 3 → Bool,
            if (wordAff s (List.ofFn w)).1 = u then revPathWt 3 s u else 0) +
          a * (∑ s : Fin 5, ∑ w : Fin 3 → Bool,
            if (wordAff s (List.ofFn w)).1 = u then revPathWt 3 s u * g s else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro w _
        split_ifs <;> ring
      rw [h1]
      have hprob : (∑ s : Fin 5, ∑ w : Fin 3 → Bool,
          if (wordAff s (List.ofFn w)).1 = u then revPathWt 3 s u else 0) = 1 :=
        revPath_prob_sum_eq_one 3 u
      rw [hprob, mul_one]
    have hmono : ∀ g₁ g₂ : Fin 5 → ℝ, (∀ s, g₁ s ≤ g₂ s) →
        revStateExpect 3 u g₁ ≤ revStateExpect 3 u g₂ := by
      intro g₁ g₂ hg
      unfold revStateExpect
      apply Finset.sum_le_sum; intro s _
      apply Finset.sum_le_sum; intro w _
      split_ifs
      · exact mul_le_mul_of_nonneg_left (hg s) (revPathWt_nonneg 3 s u)
      · exact le_rfl
    have h0 := revTransProb_three_step_zero_ge u
    have hf0_lo : 0 ≤ f 0 - m := by linarith [hm 0]
    have hf0_hi : 0 ≤ M - f 0 := by linarith [hM 0]
    constructor
    · have h1 := hmono (fun s => m + (f 0 - m) * (if s = 0 then (1 : ℝ) else 0)) f
        (fun s => by linarith [hlow s])
      rw [hlin] at h1
      nlinarith
    · have h1 := hmono f (fun s => M + (-(M - f 0)) * (if s = 0 then (1 : ℝ) else 0))
        (fun s => by linarith [hhi s])
      rw [hlin] at h1
      nlinarith
  have hu1 := hbound u₁
  have hu2 := hbound u₂
  rw [abs_le]
  constructor <;> linarith

lemma revStateExpect_add (j k : ℕ) (u : Fin 5) (f : Fin 5 → ℝ) :
    revStateExpect (j + k) u f = revStateExpect j u (fun s => revStateExpect k s f) := by
  induction j generalizing u with
  | zero => simp [revStateExpect_zero]
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega, revStateExpect_succ, revStateExpect_succ]
    apply Finset.sum_congr rfl; intro s' _
    rw [ih s']

lemma revStateExpect_stationary_invariant (j : ℕ) (f : Fin 5 → ℝ) :
    (∑ u : Fin 5, ((piNum u : ℝ) / 15) * revStateExpect j u f) =
      ∑ s : Fin 5, ((piNum s : ℝ) / 15) * f s := by
  induction j with
  | zero =>
    apply Finset.sum_congr rfl; intro u _; rw [revStateExpect_zero]
  | succ j ih =>
    simp_rw [revStateExpect_succ, Finset.mul_sum]
    rw [Finset.sum_comm]
    trans (∑ s' : Fin 5, ((piNum s' : ℝ) / 15) * revStateExpect j s' f)
    · apply Finset.sum_congr rfl; intro s' _
      have hpull :
          (∑ u : Fin 5, ((piNum u : ℝ) / 15) * (revTransProb u s' * revStateExpect j s' f)) =
          (∑ u : Fin 5, ((piNum u : ℝ) / 15) * revTransProb u s') * revStateExpect j s' f := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u _; ring
      rw [hpull, revTransProb_stationary s']
    · exact ih

/-- Exponential mixing of the 5-state reversed Markov chain for any bounded state function `f`:
    if `m ≤ f s ≤ M` for all `s : Fin 5`, then for EVERY `j : ℕ` and `u : Fin 5`,
    `|E_rev[f(s_j) | s_0 = u] - E_π[f]| ≤ (8 / 7) * (96 / 100)^j * (M - m)`. -/
theorem rev_state_mixing (f : Fin 5 → ℝ) {m M : ℝ}
    (hm : ∀ s, m ≤ f s) (hM : ∀ s, f s ≤ M) (j : ℕ) (u : Fin 5) :
    |revStateExpect j u f - ∑ s : Fin 5, ((piNum s : ℝ) / 15) * f s| ≤
      (8 / 7 : ℝ) * (96 / 100 : ℝ) ^ j * (M - m) := by
  have hosc_step : ∀ q : ℕ, ∀ u₁ u₂ : Fin 5,
      |revStateExpect (3 * q) u₁ f - revStateExpect (3 * q) u₂ f| ≤
        (7 / 8 : ℝ) ^ q * (M - m) := by
    intro q
    induction q with
    | zero =>
      intro u₁ u₂
      simp only [Nat.mul_zero, revStateExpect_zero, pow_zero, one_mul]
      rw [abs_le]; constructor <;> linarith [hm u₁, hM u₁, hm u₂, hM u₂]
    | succ q ih =>
      intro u₁ u₂
      let g : Fin 5 → ℝ := fun s => revStateExpect (3 * q) s f
      have hmin_ex : ∃ s₀ : Fin 5, ∀ s : Fin 5, g s₀ ≤ g s := by
        obtain ⟨s₀, _, hs₀⟩ := Finset.exists_min_image Finset.univ g ⟨0, Finset.mem_univ 0⟩
        exact ⟨s₀, fun s => hs₀ s (Finset.mem_univ s)⟩
      rcases hmin_ex with ⟨s₀, hs₀⟩
      have hmax : ∀ s : Fin 5, g s ≤ g s₀ + (7 / 8 : ℝ) ^ q * (M - m) := by
        intro s
        have h := (abs_le.mp (ih s s₀)).2
        linarith
      rw [show 3 * (q + 1) = 3 + 3 * q by omega, revStateExpect_add, revStateExpect_add]
      have hc := revStateExpect_three_osc_contraction g hs₀ hmax u₁ u₂
      have hrhs : (7 / 8 : ℝ) * (g s₀ + (7 / 8 : ℝ) ^ q * (M - m) - g s₀) =
          (7 / 8 : ℝ) ^ (q + 1) * (M - m) := by rw [pow_succ]; ring
      linarith
  have hosc_j : ∀ u₁ u₂ : Fin 5,
      |revStateExpect j u₁ f - revStateExpect j u₂ f| ≤ (7 / 8 : ℝ) ^ (j / 3) * (M - m) := by
    intro u₁ u₂
    set q := j / 3
    set r := j % 3
    have hj_eq : j = r + 3 * q := by omega
    rw [hj_eq, revStateExpect_add, revStateExpect_add]
    let g : Fin 5 → ℝ := fun s => revStateExpect (3 * q) s f
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_min_image Finset.univ g ⟨0, Finset.mem_univ 0⟩
    have hlo : ∀ s, g s₀ ≤ g s := fun s => hs₀ s (Finset.mem_univ s)
    have hhi : ∀ s, g s ≤ g s₀ + (7 / 8 : ℝ) ^ q * (M - m) := fun s => by
      linarith [(abs_le.mp (hosc_step q s s₀)).2]
    have h1 := revStateExpect_mem_Icc r u₁ g hlo hhi
    have h2 := revStateExpect_mem_Icc r u₂ g hlo hhi
    rw [abs_le]; constructor <;> linarith
  have hmean_diff :
      |revStateExpect j u f - ∑ s : Fin 5, ((piNum s : ℝ) / 15) * f s| ≤
        (7 / 8 : ℝ) ^ (j / 3) * (M - m) := by
    rw [← revStateExpect_stationary_invariant j f]
    have hpi1 : (∑ v : Fin 5, ((piNum v : ℝ) / 15)) = 1 := by
      simp [Fin.sum_univ_five, piNum]; norm_num
    have hrew : revStateExpect j u f - ∑ v : Fin 5, ((piNum v : ℝ) / 15) * revStateExpect j v f =
        ∑ v : Fin 5, ((piNum v : ℝ) / 15) * (revStateExpect j u f - revStateExpect j v f) := by
      calc
        revStateExpect j u f - ∑ v : Fin 5, ((piNum v : ℝ) / 15) * revStateExpect j v f
            = (∑ v : Fin 5, ((piNum v : ℝ) / 15)) * revStateExpect j u f -
                ∑ v : Fin 5, ((piNum v : ℝ) / 15) * revStateExpect j v f := by rw [hpi1, one_mul]
        _ = ∑ v : Fin 5, ((piNum v : ℝ) / 15) * revStateExpect j u f -
              ∑ v : Fin 5, ((piNum v : ℝ) / 15) * revStateExpect j v f := by rw [Finset.sum_mul]
        _ = ∑ v : Fin 5, (((piNum v : ℝ) / 15) * revStateExpect j u f -
              ((piNum v : ℝ) / 15) * revStateExpect j v f) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ v : Fin 5, ((piNum v : ℝ) / 15) * (revStateExpect j u f - revStateExpect j v f) := by
              apply Finset.sum_congr rfl; intro v _; ring
    rw [hrew]
    calc
      |∑ v : Fin 5, ((piNum v : ℝ) / 15) * (revStateExpect j u f - revStateExpect j v f)|
          ≤ ∑ v : Fin 5, |((piNum v : ℝ) / 15) * (revStateExpect j u f - revStateExpect j v f)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v : Fin 5, ((piNum v : ℝ) / 15) * ((7 / 8 : ℝ) ^ (j / 3) * (M - m)) := by
            apply Finset.sum_le_sum; intro v _
            have hp_nn : 0 ≤ (piNum v : ℝ) / 15 := by have := piNum_pos_real v; positivity
            rw [abs_mul, abs_of_nonneg hp_nn]
            exact mul_le_mul_of_nonneg_left (hosc_j u v) hp_nn
      _ = (∑ v : Fin 5, ((piNum v : ℝ) / 15)) * ((7 / 8 : ℝ) ^ (j / 3) * (M - m)) := by
            rw [Finset.sum_mul]
      _ = (7 / 8 : ℝ) ^ (j / 3) * (M - m) := by rw [hpi1, one_mul]
  have hpow_le : (7 / 8 : ℝ) ^ (j / 3) ≤ (8 / 7 : ℝ) * (96 / 100 : ℝ) ^ j := by
    have h78_lt : (7 / 8 : ℝ) ≤ (96 / 100 : ℝ) ^ 3 := by norm_num
    have hq_le : (7 / 8 : ℝ) ^ (j / 3 + 1) ≤ (96 / 100 : ℝ) ^ j := by
      have h1 : (7 / 8 : ℝ) ^ (j / 3 + 1) ≤ ((96 / 100 : ℝ) ^ 3) ^ (j / 3 + 1) :=
        pow_le_pow_left₀ (by norm_num) h78_lt _
      rw [← pow_mul] at h1
      have h2 : ((96 / 100 : ℝ) ^ (3 * (j / 3 + 1))) ≤ (96 / 100 : ℝ) ^ j :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact h1.trans h2
    rw [pow_succ] at hq_le
    linarith
  have hMm : 0 ≤ M - m := by linarith [hm 0, hM 0]
  exact hmean_diff.trans (mul_le_mul_of_nonneg_right hpow_le hMm)

/-- Exponential mixing for the Stage 3/4 terminal reward `revTermReward s = 1 / (5 * π_s)`:
    `|E_rev[h(s_j) | s_0 = u] - 1| ≤ 6 * (96 / 100)^j` for all `j : ℕ`, `u : Fin 5`. -/
theorem rev_mixing_terminal_reward (j : ℕ) (u : Fin 5) :
    |revStateExpect j u revTermReward - 1| ≤ 6 * (96 / 100 : ℝ) ^ j := by
  have h := rev_state_mixing revTermReward
    (fun s => (revTermReward_bounds s).1) (fun s => (revTermReward_bounds s).2) j u
  rw [revTermReward_stationary_mean] at h
  have hpow : 0 ≤ (96 / 100 : ℝ) ^ j := by positivity
  linarith

/-! ## 5. Pure-Kernel Stage 3/4 Parameter Inequalities & Universal `O(1)` Cut Count -/

/-- Exact stage parameter `α = 10001 / 10000`. -/
noncomputable def stageAlpha : ℝ := 10001 / 10000

/-- Exact `θ = (4/15 + 1/1000) log₂ 3 + (1/6 + 1/1000) log₂ 5 + (1/30 + 1/1000) log₂ 7`. -/
noncomputable def stageTheta : ℝ :=
  (4 / 15 + 1 / 1000 : ℝ) * log2R 3 +
  (1 / 6 + 1 / 1000 : ℝ) * log2R 5 +
  (1 / 30 + 1 / 1000 : ℝ) * log2R 7

/-- Parameter inequality 1 (`check.py`, `verify_stage3_4_parameters`): `θ < 92 / 100`. -/
theorem param_theta_lt_092 : stageTheta < 92 / 100 := by
  have hlog2_pos : 0 < Real.log 2 := log2_pos
  have h3_100 : (3 : ℝ) ^ (100 : ℕ) < (2 : ℝ) ^ (159 : ℕ) := by
    exact_mod_cast (by decide : 3 ^ 100 < 2 ^ 159)
  have h5_100 : (5 : ℝ) ^ (100 : ℕ) < (2 : ℝ) ^ (233 : ℕ) := by
    exact_mod_cast (by decide : 5 ^ 100 < 2 ^ 233)
  have h7_100 : (7 : ℝ) ^ (100 : ℕ) < (2 : ℝ) ^ (281 : ℕ) := by
    have hnat : 7 ^ 100 < 2 ^ 281 := by
      rw [show (281 : ℕ) = 200 + 81 by decide, pow_add]; decide
    exact_mod_cast hnat
  have hlog2_lt : ∀ (a : ℝ) (k : ℕ), 0 < a → a ^ (100 : ℕ) < (2 : ℝ) ^ k →
      log2R a < (k : ℝ) / 100 := by
    intro a k ha hpow
    have h1 := Real.log_lt_log (pow_pos ha 100) hpow
    rw [Real.log_pow, Real.log_pow] at h1
    unfold log2R
    rw [div_lt_div_iff₀ hlog2_pos (by norm_num : (0 : ℝ) < 100)]
    push_cast at h1 ⊢
    linarith
  have h3 := hlog2_lt 3 159 (by norm_num) h3_100
  have h5 := hlog2_lt 5 233 (by norm_num) h5_100
  have h7 := hlog2_lt 7 281 (by norm_num) h7_100
  unfold stageTheta
  norm_num at h3 h5 h7 ⊢
  linarith

/-- Parameter inequality 2 (`check.py`, `verify_stage3_4_parameters`):
    `(11 / 100) * (α^3 - 1) + 1 / 10000 < (-Real.log (996423 / 1000000)) / 20`. -/
theorem param_alpha_cemetery_margin :
    (11 / 100 : ℝ) * (stageAlpha ^ 3 - 1) + 1 / 10000 <
      (-Real.log (996423 / 1000000 : ℝ)) / 20 := by
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 996423 / 1000000)
  unfold stageAlpha
  norm_num at hlog ⊢
  linarith

/-- Parameter inequality 3 (`check.py`, `verify_stage3_4_parameters`):
    `(1 / 10^7) / Real.log 3 < 1 / 6000000`. -/
theorem param_qstar_absorption :
    ((1 : ℝ) / 10 ^ 7) / Real.log 3 < 1 / 6000000 := by
  have hlog3_ge : (2 / 3 : ℝ) ≤ Real.log 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlog3_pos : 0 < Real.log 3 := by linarith
  rw [div_lt_div_iff₀ hlog3_pos (by norm_num : (0 : ℝ) < 6000000)]
  linarith

/-- Parameter inequality 4 (`check.py`, `verify_stage3_4_parameters`):
    `Real.log 3150 / 20 < 403 / 1000` (giving `3150^K / x < x^{-0.597}`). -/
theorem param_log_3150_div_20 :
    Real.log 3150 / 20 < 403 / 1000 := by
  have hexp_step : (22385 / 10000 : ℝ) ≤ Real.exp (403 / 500 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 403 / 500) 6
    simp [Finset.sum_range_succ, Nat.factorial] at h
    norm_num at h
    linarith
  have h3150_lt : (3150 : ℝ) < Real.exp (806 / 100 : ℝ) := by
    have h10 : (3150 : ℝ) < (22385 / 10000 : ℝ) ^ 10 := by norm_num
    have hpow : (22385 / 10000 : ℝ) ^ 10 ≤ (Real.exp (403 / 500 : ℝ)) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hexp_step 10
    rw [← Real.exp_nat_mul] at hpow
    have harg : (10 : ℕ) * (403 / 500 : ℝ) = 806 / 100 := by norm_num
    rw [harg] at hpow
    exact lt_of_lt_of_le h10 hpow
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 3150) h3150_lt
  rw [Real.log_exp] at hlog
  linarith

/-- Parameter inequality 5 (`check.py`, `verify_stage3_4_parameters`):
    `C_1 := 3 * (1 + 2^(11/100) * (15 * 1000000 / 837748) * (996423 / 3577)) < 16230`. -/
theorem param_stage4_C1_lt_16230 :
    3 * (1 + (2 : ℝ) ^ (11 / 100 : ℝ) * (15 * 1000000 / 837748 : ℝ) * (996423 / 3577 : ℝ)) <
      16230 := by
  have h2_11 : (2 : ℝ) ^ (11 / 100 : ℝ) ≤ 27 / 25 := by
    have h100 : (2 : ℝ) ^ (11 : ℕ) ≤ (27 / 25 : ℝ) ^ (100 : ℕ) := by norm_num
    have h1 : ((2 : ℝ) ^ (11 : ℕ)) ^ (1 / 100 : ℝ) ≤ ((27 / 25 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h100 (by norm_num)
    rw [← Real.rpow_natCast (2 : ℝ) 11, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (27 / 25 : ℝ) 100, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    exact h1
  linarith

/-- Parameter inequality 6 (`check.py`, `verify_stage3_4_parameters`):
    `((α^3 - 1) + Real.log (9 / 2) / 10^5) / slopeDrift < 1 / 20 - 1 / 10^5`. -/
theorem param_shifted_band_fits :
    ((stageAlpha ^ 3 - 1) + Real.log (9 / 2 : ℝ) / 10 ^ 5) / slopeDrift <
      1 / 20 - 1 / 10 ^ 5 := by
  have hmu := slopeDrift_gt_one_sixtieth
  have hmu_pos : 0 < slopeDrift := by linarith
  have hlog92 : Real.log (9 / 2 : ℝ) ≤ 7 / 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 2)
    linarith
  rw [div_lt_iff₀ hmu_pos]
  unfold stageAlpha
  nlinarith

/-- Stage 3/4 cutoff length `J_* = ⌊log x / 10^9⌋`. -/
noncomputable def stageJStar (x : ℝ) : ℕ :=
  Nat.floor (Real.log x / 1000000000)

/-- Stage 3/4 target coarse modulus `q_* = 3^{e_3(J_*)} * 5^{e_5(J_*)} * 7^{e_7(J_*)}`. -/
noncomputable def stageQStar (x : ℝ) : ℕ :=
  3 ^ decCutE3 (stageJStar x) * 5 ^ decCutE5 (stageJStar x) * 7 ^ decCutE7 (stageJStar x)

/-- Parameter inequality 7 (`check.py`, `verify_stage3_4_parameters`):
    `(stageQStar x : ℝ) ≤ x ^ (1 / 10^7 : ℝ)` for EVERY `x ≥ 1`. -/
theorem param_qstar_le_rpow (x : ℝ) (hx : 1 ≤ x) :
    (stageQStar x : ℝ) ≤ x ^ ((1 : ℝ) / 10 ^ 7) := by
  have hx_pos : 0 < x := by linarith
  set J := stageJStar x
  by_cases hJ0 : J = 0
  · have hq1 : stageQStar x = 1 := by
      unfold stageQStar; rw [show stageJStar x = 0 from hJ0]
      decide
    rw [hq1, Nat.cast_one]
    exact Real.one_le_rpow hx (by norm_num)
  · have hJ1 : 1 ≤ J := Nat.pos_of_ne_zero hJ0
    have he3 : decCutE3 J ≤ J := by unfold decCutE3; omega
    have he5 : decCutE5 J ≤ J := by unfold decCutE5; omega
    have he7 : decCutE7 J ≤ J := by unfold decCutE7; omega
    have hq_le : stageQStar x ≤ 105 ^ J := by
      unfold stageQStar
      change 3 ^ decCutE3 J * 5 ^ decCutE5 J * 7 ^ decCutE7 J ≤ 105 ^ J
      calc
        3 ^ decCutE3 J * 5 ^ decCutE5 J * 7 ^ decCutE7 J
            ≤ 3 ^ J * 5 ^ J * 7 ^ J :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he3)
                (Nat.pow_le_pow_right (by omega) he5))
                (Nat.pow_le_pow_right (by omega) he7)
        _ = (3 * 5 * 7) ^ J := by rw [mul_pow, mul_pow]
        _ = 105 ^ J := by norm_num
    have hq_leR : (stageQStar x : ℝ) ≤ (105 : ℝ) ^ J := by exact_mod_cast hq_le
    have hlog105 : Real.log (105 : ℝ) ≤ 7 := by
      have h105 : (105 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
      have h1 := Real.log_le_log (by norm_num) h105
      rw [Real.log_pow] at h1
      have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      push_cast at h1
      linarith
    have hJ_le : (J : ℝ) ≤ Real.log x / 1000000000 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hx) (by norm_num))
    have hlog_le : Real.log ((105 : ℝ) ^ J) ≤ ((1 : ℝ) / 10 ^ 7) * Real.log x := by
      rw [Real.log_pow]
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
      have h1 : (J : ℝ) * Real.log 105 ≤ (J : ℝ) * 7 :=
        mul_le_mul_of_nonneg_left hlog105 (Nat.cast_nonneg J)
      linarith
    calc
      (stageQStar x : ℝ) ≤ (105 : ℝ) ^ J := hq_leR
      _ = Real.exp (Real.log ((105 : ℝ) ^ J)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (((1 : ℝ) / 10 ^ 7) * Real.log x) := Real.exp_le_exp.mpr hlog_le
      _ = x ^ ((1 : ℝ) / 10 ^ 7) := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]

/-- Exact binary ceiling `ceil(log₂ q)` for `q ≥ 2`, returning `0` for `q ≤ 1`. -/
def ceilLog2 (q : ℕ) : ℕ :=
  if q ≤ 1 then 0 else Nat.log2 (q - 1) + 1

lemma ceilLog2_bounds {q : ℕ} (hq : 2 ≤ q) :
    q ≤ 2 ^ ceilLog2 q ∧ 2 ^ ceilLog2 q < 2 * q := by
  have hnot : ¬ (q ≤ 1) := by omega
  unfold ceilLog2
  simp only [hnot, ↓reduceIte]
  have hsub : q - 1 ≠ 0 := by omega
  have hlo : 2 ^ Nat.log2 (q - 1) ≤ q - 1 := Nat.log2_self_le hsub
  have hhi : q - 1 < 2 ^ (Nat.log2 (q - 1) + 1) := Nat.lt_log2_self
  rw [pow_succ] at hhi ⊢
  omega

lemma ceilLog2_mono {a b : ℕ} (hab : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  unfold ceilLog2
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · omega
  · have ha_ne : a - 1 ≠ 0 := by omega
    have hlog : Nat.log2 (a - 1) ≤ Nat.log2 (b - 1) := by
      by_contra hlt
      have hgt : Nat.log2 (b - 1) + 1 ≤ Nat.log2 (a - 1) := by omega
      have hlo : 2 ^ Nat.log2 (a - 1) ≤ a - 1 := Nat.log2_self_le ha_ne
      have hhi : b - 1 < 2 ^ (Nat.log2 (b - 1) + 1) := Nat.lt_log2_self
      have hpow : 2 ^ (Nat.log2 (b - 1) + 1) ≤ 2 ^ Nat.log2 (a - 1) :=
        Nat.pow_le_pow_right (by omega) hgt
      omega
    omega

/-- Geometric contraction `decCutNext k ≤ 93 * k / 100` for every `k ≥ 600`. -/
theorem decCutNext_le_93_100 (k : ℕ) (hk : 600 ≤ k) :
    decCutNext k ≤ 93 * k / 100 := by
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
    calc (3 ^ e3) ^ 100 = (3 ^ 100) ^ e3 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ 159) ^ e3 := Nat.pow_lt_pow_left h3_100 (by omega)
      _ = 2 ^ (159 * e3) := by rw [← pow_mul]
  have h5_pow : (5 ^ e5) ^ 100 < 2 ^ (233 * e5) := by
    calc (5 ^ e5) ^ 100 = (5 ^ 100) ^ e5 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ 233) ^ e5 := Nat.pow_lt_pow_left h5_100 (by omega)
      _ = 2 ^ (233 * e5) := by rw [← pow_mul]
  have h7_pow : (7 ^ e7) ^ 100 < 2 ^ (281 * e7) := by
    calc (7 ^ e7) ^ 100 = (7 ^ 100) ^ e7 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ 281) ^ e7 := Nat.pow_lt_pow_left h7_100 (by omega)
      _ = 2 ^ (281 * e7) := by rw [← pow_mul]
  set m := 93 * k / 100
  have hexp : 159 * e3 + 233 * e5 + 281 * e7 < 100 * (m - 1) := by
    have h1 : 3000 * e3 ≤ 803 * k + 2999 := by dsimp [e3, decCutE3]; omega
    have h2 : 3000 * e5 ≤ 503 * k + 2999 := by dsimp [e5, decCutE5]; omega
    have h3 : 3000 * e7 ≤ 103 * k + 2999 := by dsimp [e7, decCutE7]; omega
    have hm : 100 * m ≥ 93 * k - 99 := by dsimp [m]; omega
    omega
  have hprod100 : (3 ^ e3 * 5 ^ e5 * 7 ^ e7) ^ 100 < (2 ^ (m - 1)) ^ 100 := by
    calc
      (3 ^ e3 * 5 ^ e5 * 7 ^ e7) ^ 100
          = (3 ^ e3) ^ 100 * (5 ^ e5) ^ 100 * (7 ^ e7) ^ 100 := by rw [mul_pow, mul_pow]
      _ < 2 ^ (159 * e3) * 2 ^ (233 * e5) * 2 ^ (281 * e7) :=
            Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h3_pow h5_pow) h7_pow
      _ = 2 ^ (159 * e3 + 233 * e5 + 281 * e7) := by rw [← pow_add, ← pow_add]
      _ < 2 ^ (100 * (m - 1)) := Nat.pow_lt_pow_right (by omega) hexp
      _ = (2 ^ (m - 1)) ^ 100 := by rw [mul_comm, pow_mul]
  have hq_lt : 3 ^ e3 * 5 ^ e5 * 7 ^ e7 < 2 ^ (m - 1) :=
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
  have hlog : Nat.log2 (3 ^ e3 * 5 ^ e5 * 7 ^ e7 - 1) < m - 1 :=
    (Nat.log2_lt hsub_ne).mpr (by omega)
  unfold decCutNext
  change Nat.log2 (3 ^ e3 * 5 ^ e5 * 7 ^ e7 - 1) + 1 ≤ m
  omega

/-- Exact Stage 3 modulus-cut map eq. (3.2) reducing `{3, 5, 7}`-smooth modulus `q` toward `q_*`. -/
def cutModStep (qStar q : ℕ) : ℕ :=
  let k := ceilLog2 q
  3 ^ min (q.factorization 3) (max (qStar.factorization 3) (decCutE3 k)) *
  5 ^ min (q.factorization 5) (max (qStar.factorization 5) (decCutE5 k)) *
  7 ^ min (q.factorization 7) (max (qStar.factorization 7) (decCutE7 k))

lemma cutModStep_isSmooth357 (qStar q : ℕ) : IsSmooth357 (cutModStep qStar q) := by
  unfold cutModStep
  refine isSmooth357_mul (isSmooth357_mul ?_ ?_) ?_
  · exact ⟨by positivity, fun p hp hd => by
      have hp3 : p ∣ 3 := hp.dvd_of_dvd_pow hd
      have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp3
      omega⟩
  · exact ⟨by positivity, fun p hp hd => by
      have hp5 : p ∣ 5 := hp.dvd_of_dvd_pow hd
      have : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp5
      omega⟩
  · exact ⟨by positivity, fun p hp hd => by
      have hp7 : p ∣ 7 := hp.dvd_of_dvd_pow hd
      have : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp7
      omega⟩

lemma cutModStep_dvd {qStar q : ℕ} (hq : IsSmooth357 q) :
    cutModStep qStar q ∣ q := by
  conv_rhs => rw [isSmooth357_eq_pow_prod hq]
  unfold cutModStep; dsimp only
  exact mul_dvd_mul
    (mul_dvd_mul (Nat.pow_dvd_pow 3 (min_le_left _ _)) (Nat.pow_dvd_pow 5 (min_le_left _ _)))
    (Nat.pow_dvd_pow 7 (min_le_left _ _))

lemma qStar_dvd_cutModStep {qStar q : ℕ} (hqs : IsSmooth357 qStar) (hdvd : qStar ∣ q)
    (hq_ne : q ≠ 0) :
    qStar ∣ cutModStep qStar q := by
  have hle : ∀ p, qStar.factorization p ≤ q.factorization p :=
    fun p => (Nat.factorization_le_iff_dvd hqs.1.ne' hq_ne).mpr hdvd p
  conv_lhs => rw [isSmooth357_eq_pow_prod hqs]
  unfold cutModStep; dsimp only
  exact mul_dvd_mul
    (mul_dvd_mul
      (Nat.pow_dvd_pow 3 (le_min (hle 3) (le_max_left _ _)))
      (Nat.pow_dvd_pow 5 (le_min (hle 5) (le_max_left _ _))))
    (Nat.pow_dvd_pow 7 (le_min (hle 7) (le_max_left _ _)))

lemma cutModStep_factorization (qStar q p : ℕ) (hp : p = 3 ∨ p = 5 ∨ p = 7) :
    (cutModStep qStar q).factorization p =
      min (q.factorization p) (max (qStar.factorization p)
        (if p = 3 then decCutE3 (ceilLog2 q)
         else if p = 5 then decCutE5 (ceilLog2 q)
         else decCutE7 (ceilLog2 q))) := by
  unfold cutModStep
  have h30 : (3 ^ min (q.factorization 3) (max (qStar.factorization 3) (decCutE3 (ceilLog2 q))) : ℕ) ≠ 0 := by positivity
  have h50 : (5 ^ min (q.factorization 5) (max (qStar.factorization 5) (decCutE5 (ceilLog2 q))) : ℕ) ≠ 0 := by positivity
  have h70 : (7 ^ min (q.factorization 7) (max (qStar.factorization 7) (decCutE7 (ceilLog2 q))) : ℕ) ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h30 h50) h70, Nat.factorization_mul h30 h50,
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.Prime.factorization_pow (by decide : Nat.Prime 3),
    Nat.Prime.factorization_pow (by decide : Nat.Prime 5),
    Nat.Prime.factorization_pow (by decide : Nat.Prime 7)]
  rcases hp with rfl | rfl | rfl <;> simp

/-- Universal constant `N_cuts = 256`: iterating eq. (3.2) reaches `q_*` in at most `256` steps
    from ANY `{3, 5, 7}`-smooth modulus `q` with `q_* ∣ q` and `ceilLog2 q ≤ 10^8 * J_*`
    (for every `J_* ≥ 600`), independently of `L = log x`. -/
def N_cuts : ℕ := 256

lemma pow_93_255_lt : 10 ^ 8 * 93 ^ 255 < 100 ^ 255 := by
  have h51 : (93 : ℕ) ^ 51 * 40 < 100 ^ 51 := by decide
  have h5 : ((93 : ℕ) ^ 51 * 40) ^ 5 < (100 ^ 51) ^ 5 := Nat.pow_lt_pow_left h51 (by omega)
  have h40 : 10 ^ 8 < 40 ^ 5 := by decide
  have hl : ((93 : ℕ) ^ 51 * 40) ^ 5 = 40 ^ 5 * 93 ^ 255 := by
    rw [mul_pow, ← pow_mul, mul_comm]
  have hr : (100 ^ 51) ^ 5 = 100 ^ 255 := by rw [← pow_mul]
  rw [hl, hr] at h5
  have hlt : 10 ^ 8 * 93 ^ 255 < 40 ^ 5 * 93 ^ 255 :=
    Nat.mul_lt_mul_of_pos_right h40 (by positivity)
  exact lt_trans hlt h5

theorem cutModStep_iter_reaches_qStar (JStar : ℕ) (hJ : 600 ≤ JStar) :
    let qStar := 3 ^ decCutE3 JStar * 5 ^ decCutE5 JStar * 7 ^ decCutE7 JStar
    ∀ q : ℕ, IsSmooth357 q → qStar ∣ q → ceilLog2 q ≤ 10 ^ 8 * JStar →
      (cutModStep qStar)^[N_cuts] q = qStar := by
  intro qStar q hq hdvd hk0
  have hqs_sm : IsSmooth357 qStar := by
    refine isSmooth357_mul (isSmooth357_mul ?_ ?_) ?_
    · exact ⟨by positivity, fun p hp hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hd); omega⟩
    · exact ⟨by positivity, fun p hp hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hd); omega⟩
    · exact ⟨by positivity, fun p hp hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hd); omega⟩
  have hqs_fac : qStar.factorization 3 = decCutE3 JStar ∧
      qStar.factorization 5 = decCutE5 JStar ∧
      qStar.factorization 7 = decCutE7 JStar := by
    have h30 : (3 ^ decCutE3 JStar : ℕ) ≠ 0 := by positivity
    have h50 : (5 ^ decCutE5 JStar : ℕ) ≠ 0 := by positivity
    have h70 : (7 ^ decCutE7 JStar : ℕ) ≠ 0 := by positivity
    dsimp [qStar]
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [Nat.factorization_mul (mul_ne_zero h30 h50) h70, Nat.factorization_mul h30 h50,
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.Prime.factorization_pow (by decide : Nat.Prime 3),
        Nat.Prime.factorization_pow (by decide : Nat.Prime 5),
        Nat.Prime.factorization_pow (by decide : Nat.Prime 7)]
      simp
  have hprod_ge2 : ∀ k : ℕ, 1 ≤ decCutE3 k →
      2 ≤ 3 ^ decCutE3 k * 5 ^ decCutE5 k * 7 ^ decCutE7 k := by
    intro k hk3
    have h3g : 3 ≤ 3 ^ decCutE3 k := by
      calc 3 = 3 ^ 1 := rfl
        _ ≤ 3 ^ decCutE3 k := Nat.pow_le_pow_right (by omega) hk3
    have h5g : 1 ≤ 5 ^ decCutE5 k := Nat.one_le_pow _ _ (by omega)
    have h7g : 1 ≤ 7 ^ decCutE7 k := Nat.one_le_pow _ _ (by omega)
    have h35 : 3 ≤ 3 ^ decCutE3 k * 5 ^ decCutE5 k := by nlinarith
    nlinarith
  have hceil_eq_next : ∀ k : ℕ, 1 ≤ decCutE3 k →
      ceilLog2 (3 ^ decCutE3 k * 5 ^ decCutE5 k * 7 ^ decCutE7 k) = decCutNext k := by
    intro k hk3
    have hge2 := hprod_ge2 k hk3
    unfold ceilLog2 decCutNext
    have hnot : ¬ (3 ^ decCutE3 k * 5 ^ decCutE5 k * 7 ^ decCutE7 k ≤ 1) := by omega
    simp [hnot]
  have hqs_lt : ceilLog2 qStar ≤ JStar := by
    have he3 : 1 ≤ decCutE3 JStar := by unfold decCutE3; omega
    have hceq : ceilLog2 qStar = decCutNext JStar := hceil_eq_next JStar he3
    rw [hceq]
    exact (decCutNext_le_93_100 JStar hJ).trans (by omega)
  -- Fixed point once `ceilLog2 q' ≤ JStar`
  have hone_step : ∀ q' : ℕ, IsSmooth357 q' → qStar ∣ q' → ceilLog2 q' ≤ JStar →
      cutModStep qStar q' = qStar := by
    intro q' hq' hd' hk'
    have hle : ∀ p, qStar.factorization p ≤ q'.factorization p :=
      fun p => (Nat.factorization_le_iff_dvd hqs_sm.1.ne' hq'.1.ne').mpr hd' p
    have he3 : decCutE3 (ceilLog2 q') ≤ decCutE3 JStar := by unfold decCutE3; omega
    have he5 : decCutE5 (ceilLog2 q') ≤ decCutE5 JStar := by unfold decCutE5; omega
    have he7 : decCutE7 (ceilLog2 q') ≤ decCutE7 JStar := by unfold decCutE7; omega
    unfold cutModStep; dsimp only
    rw [hqs_fac.1, hqs_fac.2.1, hqs_fac.2.2,
      max_eq_left he3, max_eq_left he5, max_eq_left he7,
      min_eq_right (hqs_fac.1 ▸ hle 3), min_eq_right (hqs_fac.2.1 ▸ hle 5),
      min_eq_right (hqs_fac.2.2 ▸ hle 7)]
  -- Invariant along iterations + geometric shrinkage of `ceilLog2`
  have hinv : ∀ m : ℕ,
      IsSmooth357 ((cutModStep qStar)^[m] q) ∧ qStar ∣ (cutModStep qStar)^[m] q ∧
      (ceilLog2 ((cutModStep qStar)^[m] q) ≤ JStar ∨
        100 ^ m * ceilLog2 ((cutModStep qStar)^[m] q) ≤ 93 ^ m * ceilLog2 q) := by
    intro m
    induction m with
    | zero => exact ⟨hq, hdvd, Or.inr (by simp)⟩
    | succ m ih =>
      rcases ih with ⟨hsm_m, hd_m, hcase⟩
      set qm := (cutModStep qStar)^[m] q
      have hnext_eq : (cutModStep qStar)^[m + 1] q = cutModStep qStar qm :=
        Function.iterate_succ_apply' (cutModStep qStar) m q
      rw [hnext_eq]
      refine ⟨cutModStep_isSmooth357 qStar qm, qStar_dvd_cutModStep hqs_sm hd_m hsm_m.1.ne', ?_⟩
      by_cases hleJ : ceilLog2 qm ≤ JStar
      · left
        rw [hone_step qm hsm_m hd_m hleJ]
        exact hqs_lt
      · have hgtJ : JStar < ceilLog2 qm := by omega
        have hstep_le : ceilLog2 (cutModStep qStar qm) ≤ 93 * ceilLog2 qm / 100 := by
          have he3 : decCutE3 JStar ≤ decCutE3 (ceilLog2 qm) := by unfold decCutE3; omega
          have he5 : decCutE5 JStar ≤ decCutE5 (ceilLog2 qm) := by unfold decCutE5; omega
          have he7 : decCutE7 JStar ≤ decCutE7 (ceilLog2 qm) := by unfold decCutE7; omega
          have hq_le : cutModStep qStar qm ≤
              3 ^ decCutE3 (ceilLog2 qm) * 5 ^ decCutE5 (ceilLog2 qm) * 7 ^ decCutE7 (ceilLog2 qm) := by
            unfold cutModStep; dsimp only
            rw [hqs_fac.1, hqs_fac.2.1, hqs_fac.2.2,
              max_eq_right he3, max_eq_right he5, max_eq_right he7]
            exact Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (min_le_right _ _))
                (Nat.pow_le_pow_right (by omega) (min_le_right _ _)))
              (Nat.pow_le_pow_right (by omega) (min_le_right _ _))
          have hcm := ceilLog2_mono hq_le
          have he3_pos : 1 ≤ decCutE3 (ceilLog2 qm) := by unfold decCutE3; omega
          rw [hceil_eq_next (ceilLog2 qm) he3_pos] at hcm
          exact hcm.trans (decCutNext_le_93_100 (ceilLog2 qm) (by omega))
        rcases hcase with hbad | hgeo
        · exact absurd hbad hleJ
        · right
          have h100 : 100 * ceilLog2 (cutModStep qStar qm) ≤ 93 * ceilLog2 qm := by omega
          calc
            100 ^ (m + 1) * ceilLog2 (cutModStep qStar qm)
                = 100 ^ m * (100 * ceilLog2 (cutModStep qStar qm)) := by rw [pow_succ]; ring
            _ ≤ 100 ^ m * (93 * ceilLog2 qm) := Nat.mul_le_mul_left _ h100
            _ = 93 * (100 ^ m * ceilLog2 qm) := by ring
            _ ≤ 93 * (93 ^ m * ceilLog2 q) := Nat.mul_le_mul_left _ hgeo
            _ = 93 ^ (m + 1) * ceilLog2 q := by rw [pow_succ]; ring
  rcases hinv 255 with ⟨hsm255, hd255, hcase255⟩
  have hleJ255 : ceilLog2 ((cutModStep qStar)^[255] q) ≤ JStar := by
    rcases hcase255 with h | hgeo
    · exact h
    · have h1 : 100 ^ 255 * ceilLog2 ((cutModStep qStar)^[255] q) ≤ 93 ^ 255 * (10 ^ 8 * JStar) :=
        hgeo.trans (Nat.mul_le_mul_left _ hk0)
      have h2 : 93 ^ 255 * (10 ^ 8 * JStar) < 100 ^ 255 * JStar := by
        calc 93 ^ 255 * (10 ^ 8 * JStar) = (10 ^ 8 * 93 ^ 255) * JStar := by ring
          _ < 100 ^ 255 * JStar := Nat.mul_lt_mul_of_pos_right pow_93_255_lt (by omega)
      have hlt : 100 ^ 255 * ceilLog2 ((cutModStep qStar)^[255] q) < 100 ^ 255 * JStar :=
        lt_of_le_of_lt h1 h2
      exact (Nat.lt_of_mul_lt_mul_left hlt).le
  unfold N_cuts
  rw [Function.iterate_succ_apply']
  exact hone_step _ hsm255 hd255 hleJ255

end OuroborosNaturalDensity
