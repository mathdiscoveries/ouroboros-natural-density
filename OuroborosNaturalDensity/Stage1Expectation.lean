/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosNaturalDensity.Stage1Moment

@[expose] public section

namespace OuroborosNaturalDensity

/-- Single-step state transition of the 5-state decimal shortcut chain under parity bit `b`. -/
def nextState (s : Fin 5) (b : Bool) : Fin 5 :=
  if b then oddDst s else evenDst s

/-- Single-step odd-digit multiplier (`1` on even step, `oddDig s` on odd step). -/
def stepMult (s : Fin 5) (b : Bool) : ℕ :=
  if b then oddDig s else 1

/-- Splitting a newest-first word `w ++ [b₀]` at its oldest bit `b₀` factors `wordAff`
    through the first step `(nextState s b₀, stepMult s b₀)`. -/
lemma wordAff_append_singleton_state_and_A (s : Fin 5) (w : List Bool) (b₀ : Bool) :
    (wordAff s (w ++ [b₀])).1 = (wordAff (nextState s b₀) w).1 ∧
    (wordAff s (w ++ [b₀])).2.1 = (wordAff (nextState s b₀) w).2.1 * stepMult s b₀ := by
  induction w with
  | nil =>
    cases b₀ <;> simp [wordAff, nextState, stepMult]
  | cons b w ih =>
    rcases ih with ⟨hs, hA⟩
    cases b
    · simp only [List.cons_append, wordAff, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by rw [hs], hA⟩
    · simp only [List.cons_append, wordAff, ↓reduceIte]
      exact ⟨by rw [hs], by rw [hs, hA]; ring⟩

/-- Explicit equivalence `(Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool)` appending the oldest bit
    at `Fin.last k` via `Fin.snoc`. -/
def finSnocEquiv (k : ℕ) : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last k))
  left_inv p := by
    rcases p with ⟨w, b⟩
    simp [Fin.init_snoc, Fin.snoc_last]
  right_inv f := Fin.snoc_init_self f

lemma list_ofFn_snoc {k : ℕ} (w : Fin k → Bool) (b : Bool) :
    List.ofFn (Fin.snoc w b) = List.ofFn w ++ [b] := by
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Exact finite-sum forward fractional moment at `t = 11 / 100` over all `2^k` binary words
    from starting state `s : Fin 5`:
    `E_s[(A_k / 2^k)^{11/100}] = (1 / 2^k) * ∑_{w : Fin k → Bool} (A(s, w) / 2^k)^{11/100}`. -/
noncomputable def fwdFractionalMoment (k : ℕ) (s : Fin 5) : ℝ :=
  ((1 : ℝ) / 2 ^ k) *
    ∑ w : Fin k → Bool,
      (((wordAff s (List.ofFn w)).2.1 : ℝ) / 2 ^ k) ^ (11 / 100 : ℝ)

/-- Super-eigenvector-weighted forward fractional moment:
    `(1 / 2^k) * ∑_{w : Fin k → Bool} (A(s, w) / 2^k)^{11/100} * u(s_end(s, w))`. -/
noncomputable def fwdWeightedMoment (k : ℕ) (s : Fin 5) : ℝ :=
  ((1 : ℝ) / 2 ^ k) *
    ∑ w : Fin k → Bool,
      (((wordAff s (List.ofFn w)).2.1 : ℝ) / 2 ^ k) ^ (11 / 100 : ℝ) *
        (stage1U (wordAff s (List.ofFn w)).1 : ℝ)

/-- Exact finite-sum stationary reversed fractional moment at `t = 11 / 100` from newest
    chart `u : Fin 5` (`stages-1-2-fourier.md`, Lemma 1.2): sums
    `2^{-k} * (π(s) / π(u)) * (A(s, w) / 2^k)^{11/100}` over all oldest states `s : Fin 5`
    and length-`k` binary words `w` ending at `(wordAff s (List.ofFn w)).1 = u`. -/
noncomputable def revFractionalMoment (k : ℕ) (u : Fin 5) : ℝ :=
  ∑ s : Fin 5, ∑ w : Fin k → Bool,
    if (wordAff s (List.ofFn w)).1 = u then
      ((1 : ℝ) / 2 ^ k) * ((piNum s : ℝ) / (piNum u : ℝ)) *
        (((wordAff s (List.ofFn w)).2.1 : ℝ) / 2 ^ k) ^ (11 / 100 : ℝ)
    else 0

/-- Sanity check confirming the reversed-path weights `2^{-k} * (π(s) / π(u))` form an exact
    probability distribution over all length-`k` reversed paths starting from newest chart `u`. -/
theorem revPath_prob_sum_eq_one (k : ℕ) (u : Fin 5) :
    (∑ s : Fin 5, ∑ w : Fin k → Bool,
      if (wordAff s (List.ofFn w)).1 = u then
        ((1 : ℝ) / 2 ^ k) * ((piNum s : ℝ) / (piNum u : ℝ))
      else 0) = 1 := by
  have hpi_pos : ∀ s : Fin 5, (0 : ℝ) < (piNum s : ℝ) := by
    intro s; fin_cases s <;> norm_num [piNum]
  have hmass : ∀ k : ℕ, ∀ u : Fin 5,
      (∑ s : Fin 5, ∑ w : Fin k → Bool,
        if (wordAff s (List.ofFn w)).1 = u then
          ((1 : ℝ) / 2 ^ k) * (piNum s : ℝ)
        else 0) = (piNum u : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro u
      simp [List.ofFn_zero, wordAff]
    | succ k ih =>
      intro u
      have hsplit : ∀ s : Fin 5,
          (∑ w : Fin (k + 1) → Bool,
            if (wordAff s (List.ofFn w)).1 = u then
              ((1 : ℝ) / 2 ^ (k + 1)) * (piNum s : ℝ)
            else 0) =
          (1 / 2 : ℝ) * (piNum s : ℝ) *
            ((∑ w : Fin k → Bool,
                if (wordAff (evenDst s) (List.ofFn w)).1 = u then ((1 : ℝ) / 2 ^ k) else 0) +
             (∑ w : Fin k → Bool,
                if (wordAff (oddDst s) (List.ofFn w)).1 = u then ((1 : ℝ) / 2 ^ k) else 0)) := by
        intro s
        rw [← Equiv.sum_comp (finSnocEquiv k), Fintype.sum_prod_type_right]
        simp only [finSnocEquiv, Equiv.coe_fn_mk, list_ofFn_snoc,
          wordAff_append_singleton_state_and_A, Fintype.sum_bool, nextState,
          Bool.false_eq_true, ↓reduceIte]
        have hterm : ∀ (s' : Fin 5),
            (∑ w : Fin k → Bool,
              if (wordAff s' (List.ofFn w)).1 = u then
                ((1 : ℝ) / 2 ^ (k + 1)) * (piNum s : ℝ)
              else 0) =
            (1 / 2 : ℝ) * (piNum s : ℝ) *
              (∑ w : Fin k → Bool,
                if (wordAff s' (List.ofFn w)).1 = u then ((1 : ℝ) / 2 ^ k) else 0) := by
          intro s'
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          split_ifs
          · rw [pow_succ]; ring
          · ring
        rw [hterm (oddDst s), hterm (evenDst s)]
        ring
      simp_rw [hsplit]
      have hstat : ∀ s' : Fin 5,
          (∑ s : Fin 5, if evenDst s = s' then (piNum s : ℝ) else 0) +
          (∑ s : Fin 5, if oddDst s = s' then (piNum s : ℝ) else 0) = 2 * (piNum s' : ℝ) := by
        intro s'
        have h := pi_stationary s'
        have hr : ((2 * piNum s' : ℕ) : ℝ) =
            (((∑ s : Fin 5, if evenDst s = s' then piNum s else 0) +
              (∑ s : Fin 5, if oddDst s = s' then piNum s else 0) : ℕ) : ℝ) := by
          exact_mod_cast h
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, apply_ite Nat.cast,
          Nat.cast_zero] at hr
        exact hr.symm
      set f : Fin 5 → ℝ := fun s' =>
        ∑ w : Fin k → Bool, if (wordAff s' (List.ofFn w)).1 = u then ((1 : ℝ) / 2 ^ k) else 0
      have hreorg :
          (∑ s : Fin 5, (1 / 2 : ℝ) * (piNum s : ℝ) * (f (evenDst s) + f (oddDst s))) =
          (1 / 2 : ℝ) * ∑ s' : Fin 5,
            ((∑ s : Fin 5, if evenDst s = s' then (piNum s : ℝ) else 0) +
             (∑ s : Fin 5, if oddDst s = s' then (piNum s : ℝ) else 0)) * f s' := by
        have hpart : ∀ (g : Fin 5 → Fin 5),
            (∑ s : Fin 5, (piNum s : ℝ) * f (g s)) =
            ∑ s' : Fin 5, (∑ s : Fin 5, if g s = s' then (piNum s : ℝ) else 0) * f s' := by
          intro g
          trans (∑ s : Fin 5, ∑ s' : Fin 5, if g s = s' then (piNum s : ℝ) * f s' else 0)
          · apply Finset.sum_congr rfl
            intro s _
            simp
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro s' _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro s _
            split_ifs <;> ring
        have h1 := hpart evenDst
        have h2 := hpart oddDst
        calc
          (∑ s : Fin 5, (1 / 2 : ℝ) * (piNum s : ℝ) * (f (evenDst s) + f (oddDst s)))
              = (1 / 2 : ℝ) * ((∑ s : Fin 5, (piNum s : ℝ) * f (evenDst s)) +
                  (∑ s : Fin 5, (piNum s : ℝ) * f (oddDst s))) := by
                rw [← Finset.sum_add_distrib, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro s _; ring
          _ = (1 / 2 : ℝ) *
                ((∑ s' : Fin 5, (∑ s : Fin 5, if evenDst s = s' then (piNum s : ℝ) else 0) * f s') +
                 (∑ s' : Fin 5, (∑ s : Fin 5, if oddDst s = s' then (piNum s : ℝ) else 0) * f s')) := by
                rw [h1, h2]
          _ = (1 / 2 : ℝ) * ∑ s' : Fin 5,
                ((∑ s : Fin 5, if evenDst s = s' then (piNum s : ℝ) else 0) +
                 (∑ s : Fin 5, if oddDst s = s' then (piNum s : ℝ) else 0)) * f s' := by
                rw [← Finset.sum_add_distrib]
                congr 1
                apply Finset.sum_congr rfl
                intro s' _; ring
      calc
        (∑ s : Fin 5, (1 / 2 : ℝ) * (piNum s : ℝ) * (f (evenDst s) + f (oddDst s)))
            = (1 / 2 : ℝ) * ∑ s' : Fin 5,
                ((∑ s : Fin 5, if evenDst s = s' then (piNum s : ℝ) else 0) +
                 (∑ s : Fin 5, if oddDst s = s' then (piNum s : ℝ) else 0)) * f s' := hreorg
        _ = (1 / 2 : ℝ) * ∑ s' : Fin 5, (2 * (piNum s' : ℝ)) * f s' := by
              congr 1; apply Finset.sum_congr rfl; intro s' _; rw [hstat s']
        _ = ∑ s' : Fin 5, (piNum s' : ℝ) * f s' := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s' _; ring
        _ = ∑ s' : Fin 5, ∑ w : Fin k → Bool,
              if (wordAff s' (List.ofFn w)).1 = u then ((1 : ℝ) / 2 ^ k) * (piNum s' : ℝ) else 0 := by
              apply Finset.sum_congr rfl
              intro s' _
              dsimp [f]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro w _
              split_ifs <;> ring
        _ = (piNum u : ℝ) := ih u
  have hdiv :
      (∑ s : Fin 5, ∑ w : Fin k → Bool,
        if (wordAff s (List.ofFn w)).1 = u then
          ((1 : ℝ) / 2 ^ k) * ((piNum s : ℝ) / (piNum u : ℝ))
        else 0) =
      (∑ s : Fin 5, ∑ w : Fin k → Bool,
        if (wordAff s (List.ofFn w)).1 = u then
          ((1 : ℝ) / 2 ^ k) * (piNum s : ℝ)
        else 0) / (piNum u : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> ring
  rw [hdiv, hmass k u, div_self (hpi_pos u).ne']

/-- Exact `k`-step super-eigenvector contraction on the finite-sum weighted forward moment:
    `fwdWeightedMoment k s ≤ (stage1U s) * (996423 / 1000000)^k` for all `k : ℕ`, `s : Fin 5`. -/
theorem fwdWeightedMoment_le (k : ℕ) (s : Fin 5) :
    fwdWeightedMoment k s ≤ (stage1U s : ℝ) * (996423 / 1000000 : ℝ) ^ k := by
  induction k generalizing s with
  | zero =>
    unfold fwdWeightedMoment
    simp [wordAff]
  | succ k ih =>
    unfold fwdWeightedMoment
    rw [← Equiv.sum_comp (finSnocEquiv k), Fintype.sum_prod_type_right]
    simp only [finSnocEquiv, Equiv.coe_fn_mk, list_ofFn_snoc,
      wordAff_append_singleton_state_and_A, Fintype.sum_bool]
    have hfactor : ∀ b₀ : Bool,
        ((1 : ℝ) / 2 ^ (k + 1)) *
          (∑ w : Fin k → Bool,
            ((((wordAff (nextState s b₀) (List.ofFn w)).2.1 * stepMult s b₀ : ℕ) : ℝ) /
              2 ^ (k + 1)) ^ (11 / 100 : ℝ) *
              (stage1U (wordAff (nextState s b₀) (List.ofFn w)).1 : ℝ)) =
        (1 / 2 : ℝ) * (((stepMult s b₀ : ℝ) / 2) ^ (11 / 100 : ℝ) *
          fwdWeightedMoment k (nextState s b₀)) := by
      intro b₀
      unfold fwdWeightedMoment
      have hpull :
          (∑ w : Fin k → Bool,
            ((((wordAff (nextState s b₀) (List.ofFn w)).2.1 * stepMult s b₀ : ℕ) : ℝ) /
              2 ^ (k + 1)) ^ (11 / 100 : ℝ) *
              (stage1U (wordAff (nextState s b₀) (List.ofFn w)).1 : ℝ)) =
          ((stepMult s b₀ : ℝ) / 2) ^ (11 / 100 : ℝ) *
            ∑ w : Fin k → Bool,
              (((wordAff (nextState s b₀) (List.ofFn w)).2.1 : ℝ) / 2 ^ k) ^ (11 / 100 : ℝ) *
                (stage1U (wordAff (nextState s b₀) (List.ofFn w)).1 : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        have hsplit_div :
            ((((wordAff (nextState s b₀) (List.ofFn w)).2.1 * stepMult s b₀ : ℕ) : ℝ) /
              2 ^ (k + 1)) =
            ((stepMult s b₀ : ℝ) / 2) *
              (((wordAff (nextState s b₀) (List.ofFn w)).2.1 : ℝ) / 2 ^ k) := by
          rw [Nat.cast_mul, pow_succ]; ring
        rw [hsplit_div, Real.mul_rpow (by positivity) (by positivity)]
        ring
      rw [hpull, pow_succ]; ring
    rw [mul_add, hfactor true, hfactor false]
    have htrue := ih (oddDst s)
    have hfalse := ih (evenDst s)
    have hstep1 :
        (1 / 2 : ℝ) * (((stepMult s true : ℝ) / 2) ^ (11 / 100 : ℝ) *
            fwdWeightedMoment k (nextState s true)) +
        (1 / 2 : ℝ) * (((stepMult s false : ℝ) / 2) ^ (11 / 100 : ℝ) *
            fwdWeightedMoment k (nextState s false)) ≤
        ((1 / 2 : ℝ) * (((1 : ℝ) / 2) ^ (11 / 100 : ℝ) * (stage1U (evenDst s) : ℝ) +
          ((oddDig s : ℝ) / 2) ^ (11 / 100 : ℝ) * (stage1U (oddDst s) : ℝ))) *
          (996423 / 1000000 : ℝ) ^ k := by
      simp only [nextState, stepMult, Bool.false_eq_true, ↓reduceIte, Nat.cast_one]
      have hmul1 := mul_le_mul_of_nonneg_left htrue
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (oddDig s : ℝ) / 2) (11 / 100 : ℝ))
      have hmul2 := mul_le_mul_of_nonneg_left hfalse
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 2) (11 / 100 : ℝ))
      linarith only [hmul1, hmul2]
    have hcontr :
        (1 / 2 : ℝ) * (((1 : ℝ) / 2) ^ (11 / 100 : ℝ) * (stage1U (evenDst s) : ℝ) +
          ((oddDig s : ℝ) / 2) ^ (11 / 100 : ℝ) * (stage1U (oddDst s) : ℝ)) ≤
        (996423 / 1000000 : ℝ) * (stage1U s : ℝ) := by
      convert stage1_moment_contraction_real s using 2
      norm_num
    have hstep2 := mul_le_mul_of_nonneg_right hcontr
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 996423 / 1000000) k)
    have hrhs : ((996423 / 1000000 : ℝ) * (stage1U s : ℝ)) * (996423 / 1000000 : ℝ) ^ k =
        (stage1U s : ℝ) * (996423 / 1000000 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    exact hstep1.trans (hstep2.trans_eq hrhs)

/-- **Lemma 1.2 (Forward fractional moment bound, `stages-1-2-fourier.md`):**
    For every `k : ℕ` and every starting state `s : Fin 5`, the exact finite-sum expectation
    over all `2^k` length-`k` binary words satisfies
    `E_s[(A_k / 2^k)^{11/100}] ≤ (1000000 / 837748) * (996423 / 1000000)^k`. -/
theorem forward_fractional_moment_le (k : ℕ) (s : Fin 5) :
    fwdFractionalMoment k s ≤ (1000000 / 837748 : ℝ) * (996423 / 1000000 : ℝ) ^ k := by
  have hmin : ∀ s' : Fin 5, (837748 : ℝ) ≤ (stage1U s' : ℝ) := by
    intro s'; fin_cases s' <;> norm_num [stage1U]
  have hmax : (stage1U s : ℝ) ≤ 1000000 := by
    fin_cases s <;> norm_num [stage1U]
  have hlow : (837748 : ℝ) * fwdFractionalMoment k s ≤ fwdWeightedMoment k s := by
    unfold fwdFractionalMoment fwdWeightedMoment
    have hsum :
        (837748 : ℝ) * ∑ w : Fin k → Bool,
          (((wordAff s (List.ofFn w)).2.1 : ℝ) / 2 ^ k) ^ (11 / 100 : ℝ) ≤
        ∑ w : Fin k → Bool,
          (((wordAff s (List.ofFn w)).2.1 : ℝ) / 2 ^ k) ^ (11 / 100 : ℝ) *
            (stage1U (wordAff s (List.ofFn w)).1 : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w _
      have hterm_nn :
          (0 : ℝ) ≤ (((wordAff s (List.ofFn w)).2.1 : ℝ) / 2 ^ k) ^ (11 / 100 : ℝ) :=
        Real.rpow_nonneg (by positivity) _
      have hm := mul_le_mul_of_nonneg_left (hmin (wordAff s (List.ofFn w)).1) hterm_nn
      linarith only [hm]
    have h2pos : (0 : ℝ) ≤ (1 : ℝ) / 2 ^ k := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum h2pos
    linarith only [hmul]
  have hwt := fwdWeightedMoment_le k s
  have hup : (stage1U s : ℝ) * (996423 / 1000000 : ℝ) ^ k ≤
      1000000 * (996423 / 1000000 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right hmax (pow_nonneg (by norm_num) k)
  have hcomb : (837748 : ℝ) * fwdFractionalMoment k s ≤
      1000000 * (996423 / 1000000 : ℝ) ^ k :=
    hlow.trans (hwt.trans hup)
  linarith only [hcomb]

/-- **Lemma 1.2 (Stationary reversed fractional moment bound, `stages-1-2-fourier.md`):**
    For every `k : ℕ` and every newest chart `u : Fin 5`,
    `revFractionalMoment k u ≤ 15 * (1000000 / 837748) * (996423 / 1000000)^k`. -/
theorem reversed_fractional_moment_le (k : ℕ) (u : Fin 5) :
    revFractionalMoment k u ≤ 15 * (1000000 / 837748 : ℝ) * (996423 / 1000000 : ℝ) ^ k := by
  unfold revFractionalMoment
  have hpi_ge_one : (1 : ℝ) ≤ (piNum u : ℝ) := by
    fin_cases u <;> norm_num [piNum]
  have hpi_sum : (∑ s : Fin 5, (piNum s : ℝ)) = 15 := by
    rw [Fin.sum_univ_five]; norm_num [piNum]
  have hdrop :
      (∑ s : Fin 5, ∑ w : Fin k → Bool,
        if (wordAff s (List.ofFn w)).1 = u then
          ((1 : ℝ) / 2 ^ k) * ((piNum s : ℝ) / (piNum u : ℝ)) *
            (((wordAff s (List.ofFn w)).2.1 : ℝ) / 2 ^ k) ^ (11 / 100 : ℝ)
        else 0) ≤
      ∑ s : Fin 5, ((piNum s : ℝ) / (piNum u : ℝ)) * fwdFractionalMoment k s := by
    apply Finset.sum_le_sum
    intro s _
    unfold fwdFractionalMoment
    have hrhs :
        ((piNum s : ℝ) / (piNum u : ℝ)) *
          (((1 : ℝ) / 2 ^ k) *
            ∑ w : Fin k → Bool,
              (((wordAff s (List.ofFn w)).2.1 : ℝ) / 2 ^ k) ^ (11 / 100 : ℝ)) =
        ∑ w : Fin k → Bool,
          ((1 : ℝ) / 2 ^ k) * ((piNum s : ℝ) / (piNum u : ℝ)) *
            (((wordAff s (List.ofFn w)).2.1 : ℝ) / 2 ^ k) ^ (11 / 100 : ℝ) := by
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _; ring
    rw [hrhs]
    apply Finset.sum_le_sum
    intro w _
    split_ifs
    · exact le_rfl
    · positivity
  have hbound :
      (∑ s : Fin 5, ((piNum s : ℝ) / (piNum u : ℝ)) * fwdFractionalMoment k s) ≤
      ∑ s : Fin 5, ((piNum s : ℝ) / (piNum u : ℝ)) *
        ((1000000 / 837748 : ℝ) * (996423 / 1000000 : ℝ) ^ k) := by
    apply Finset.sum_le_sum
    intro s _
    exact mul_le_mul_of_nonneg_left (forward_fractional_moment_le k s) (by positivity)
  have hpull :
      (∑ s : Fin 5, ((piNum s : ℝ) / (piNum u : ℝ)) *
        ((1000000 / 837748 : ℝ) * (996423 / 1000000 : ℝ) ^ k)) =
      (15 / (piNum u : ℝ)) * ((1000000 / 837748 : ℝ) * (996423 / 1000000 : ℝ) ^ k) := by
    rw [← Finset.sum_mul, ← Finset.sum_div, hpi_sum]
  have h15 : (15 : ℝ) / (piNum u : ℝ) ≤ 15 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hfin :
      (15 / (piNum u : ℝ)) * ((1000000 / 837748 : ℝ) * (996423 / 1000000 : ℝ) ^ k) ≤
      15 * (1000000 / 837748 : ℝ) * (996423 / 1000000 : ℝ) ^ k := by
    have hnn : (0 : ℝ) ≤ (1000000 / 837748 : ℝ) * (996423 / 1000000 : ℝ) ^ k := by positivity
    have hm := mul_le_mul_of_nonneg_right h15 hnn
    linarith only [hm]
  exact hdrop.trans (hbound.trans (by rw [hpull]; exact hfin))

/-- Exact integer 200th-power certificate for `γ = -log₂(996423/1000000) > 0.005`:
    `2 * 996423^200 < 1000000^200` (proved cleanly via 25th- and 8th-power pure-kernel steps). -/
theorem stage1_gamma_gt_005 : 2 * 996423 ^ 200 < 1000000 ^ 200 := by
  have h25 : 996423 ^ 25 ≤ 91432 * 10 ^ 145 := by decide
  have h8 : 2 * 91432 ^ 8 < 100000 ^ 8 := by decide
  have h200 : 996423 ^ 200 ≤ 91432 ^ 8 * (10 ^ 145) ^ 8 := by
    calc
      996423 ^ 200 = (996423 ^ 25) ^ 8 := by rw [← pow_mul]
      _ ≤ (91432 * 10 ^ 145) ^ 8 := Nat.pow_le_pow_left h25 8
      _ = 91432 ^ 8 * (10 ^ 145) ^ 8 := by rw [mul_pow]
  have h10 : 100000 ^ 8 * (10 ^ 145) ^ 8 = 1000000 ^ 200 := by
    have h1 : (100000 : ℕ) = 10 ^ 5 := by decide
    have h2 : (1000000 : ℕ) = 10 ^ 6 := by decide
    rw [h1, h2, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  have hpos : 0 < (10 ^ 145) ^ 8 := by positivity
  calc
    2 * 996423 ^ 200 ≤ 2 * (91432 ^ 8 * (10 ^ 145) ^ 8) := Nat.mul_le_mul_left 2 h200
    _ = (2 * 91432 ^ 8) * (10 ^ 145) ^ 8 := by ring
    _ < 100000 ^ 8 * (10 ^ 145) ^ 8 := Nat.mul_lt_mul_of_pos_right h8 hpos
    _ = 1000000 ^ 200 := h10

/-- Real-valued exponent corollary (`γ = -log₂ λ > 0.005`):
    `996423 / 1000000 < 2 ^ (-(5 / 1000))`. -/
theorem stage1_gamma_gt_005_real :
    (996423 / 1000000 : ℝ) < (2 : ℝ) ^ (-(5 / 1000 : ℝ)) := by
  have hpow : (996423 / 1000000 : ℝ) ^ (200 : ℕ) <
      ((2 : ℝ) ^ (-(5 / 1000 : ℝ))) ^ (200 : ℕ) := by
    have hrhs : ((2 : ℝ) ^ (-(5 / 1000 : ℝ))) ^ (200 : ℕ) = (1 : ℝ) / 2 := by
      rw [← Real.rpow_natCast _ 200, ← Real.rpow_mul (by norm_num)]
      have hexp : -(5 / 1000 : ℝ) * (200 : ℕ) = (-1 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg_one, one_div]
    rw [hrhs, div_pow, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hr : ((2 * 996423 ^ 200 : ℕ) : ℝ) < ((1000000 ^ 200 : ℕ) : ℝ) := by
      exact_mod_cast stage1_gamma_gt_005
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
    linarith only [hr]
  exact lt_of_pow_lt_pow_left₀ 200 (Real.rpow_nonneg (by norm_num) _) hpow

end OuroborosNaturalDensity
