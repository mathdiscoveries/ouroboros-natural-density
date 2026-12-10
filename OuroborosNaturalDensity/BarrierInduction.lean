/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosNaturalDensity.Stage1Moment
public import OuroborosNaturalDensity.ClassicalStage12

@[expose] public section

namespace OuroborosNaturalDensity

/-- Pure-`ℕ` inductive barrier invariant for the classical Collatz shortcut map `Tcl`:
    if `n ≥ 1`, `j ≤ n`, and `Tcl^[i] n ≥ n` for all `i ≤ j`, then
    `(3 * n - j) * (2^j * Tcl^[j] n) ≤ 3 * n * n * A_j`, where `A_j = (clWordAff (clParityWord n j)).1`. -/
lemma cl_barrier_invariant (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : j ≤ n)
    (hsurv : ∀ i ≤ j, n ≤ Tcl^[i] n) :
    (3 * n - j) * (2 ^ j * Tcl^[j] n) ≤
      3 * n * n * (clWordAff (clParityWord n j)).1 := by
  induction j with
  | zero =>
    simp [clParityWord, clWordAff]
  | succ j ih =>
    have ih' := ih (by omega) (fun i hi => hsurv i (by omega))
    set m := Tcl^[j] n
    set m' := Tcl^[j + 1] n
    set A := (clWordAff (clParityWord n j)).1
    have hiter : m' = Tcl m := Function.iterate_succ_apply' Tcl j n
    have hm_ge : n ≤ m := hsurv j (by omega)
    by_cases hpar : m % 2 = 0
    · have hb : (m % 2 == 1) = false := by simp [hpar]
      have hA_eq : (clWordAff (clParityWord n (j + 1))).1 = A := by
        simp [clParityWord, m, hb, clWordAff, A]
      rw [hA_eq]
      have h2m' : 2 * m' = m := by rw [hiter]; exact two_mul_Tcl_even m hpar
      have hpow : 2 ^ (j + 1) * m' = 2 ^ j * m := by
        calc 2 ^ (j + 1) * m' = 2 ^ j * (2 * m') := by rw [pow_succ]; ring
          _ = 2 ^ j * m := by rw [h2m']
      rw [hpow]
      exact le_trans (Nat.mul_le_mul_right _ (by omega : 3 * n - (j + 1) ≤ 3 * n - j)) ih'
    · have hpar1 : m % 2 = 1 := by omega
      have hb : (m % 2 == 1) = true := by simp [hpar1]
      have hA_eq : (clWordAff (clParityWord n (j + 1))).1 = 3 * A := by
        simp [clParityWord, m, hb, clWordAff, A]
      rw [hA_eq]
      have h2m' : 2 * m' = 3 * m + 1 := by rw [hiter]; exact two_mul_Tcl_odd m hpar1
      have hpow : 2 ^ (j + 1) * m' = 2 ^ j * (3 * m + 1) := by
        calc 2 ^ (j + 1) * m' = 2 ^ j * (2 * m') := by rw [pow_succ]; ring
          _ = 2 ^ j * (3 * m + 1) := by rw [h2m']
      have hstep1 : 3 * n * (3 * m + 1) ≤ (3 * n + 1) * (3 * m) := by nlinarith
      have hstep2 : (3 * n + 1) * (3 * n - (j + 1)) ≤ (3 * n) * (3 * n - j) := by
        set x := 3 * n - (j + 1)
        have hsub : 3 * n - j = x + 1 := by omega
        have hle : x ≤ 3 * n := by omega
        rw [hsub]
        nlinarith
      have hmul :
          (3 * n) * ((3 * n - (j + 1)) * (2 ^ (j + 1) * m')) ≤
          (3 * n) * (3 * n * n * (3 * A)) := by
        calc
          (3 * n) * ((3 * n - (j + 1)) * (2 ^ (j + 1) * m'))
              = (3 * n - (j + 1)) * 2 ^ j * (3 * n * (3 * m + 1)) := by rw [hpow]; ring
          _ ≤ (3 * n - (j + 1)) * 2 ^ j * ((3 * n + 1) * (3 * m)) :=
                Nat.mul_le_mul_left _ hstep1
          _ = ((3 * n + 1) * (3 * n - (j + 1))) * (3 * (2 ^ j * m)) := by ring
          _ ≤ ((3 * n) * (3 * n - j)) * (3 * (2 ^ j * m)) :=
                Nat.mul_le_mul_right _ hstep2
          _ = (3 * n) * 3 * ((3 * n - j) * (2 ^ j * m)) := by ring
          _ ≤ (3 * n) * 3 * (3 * n * n * A) := Nat.mul_le_mul_left _ ih'
          _ = (3 * n) * (3 * n * n * (3 * A)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < 3 * n)

/-- **Baker-free classical `S_j ≥ -1` barrier induction (`Tcl`):**
    If `n ≥ 2^(L - 1)`, `L + K ≤ 2^(L - 1)`, and `Tcl^[j] n ≥ n` for all `0 ≤ j ≤ L + K`,
    then `2^(j - 1) ≤ (clWordAff (clParityWord n j)).1` for EVERY `0 ≤ j ≤ L + K`
    (equivalently `A_j / 2^j ≥ 1 / 2`, i.e., `S_j = log₂(A_j / 2^j) ≥ -1`). -/
theorem cl_barrier_induction (L K n : ℕ)
    (hn : 2 ^ (L - 1) ≤ n) (hLK : L + K ≤ 2 ^ (L - 1))
    (hsurv : ∀ j ≤ L + K, n ≤ Tcl^[j] n) :
    ∀ j ≤ L + K, 2 ^ (j - 1) ≤ (clWordAff (clParityWord n j)).1 := by
  intro j hj
  cases j with
  | zero =>
    simp [clParityWord, clWordAff]
  | succ j =>
    have hpow_ge1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_pow _ _ (by omega)
    have hn1 : 1 ≤ n := le_trans hpow_ge1 hn
    have hjn : j + 1 ≤ n := le_trans hj (le_trans hLK hn)
    have hinv := cl_barrier_invariant n hn1 (j + 1) hjn (fun i hi => hsurv i (le_trans hi hj))
    have h2n : 2 * n ≤ 3 * n - (j + 1) := by omega
    have hsurv_j : n ≤ Tcl^[j + 1] n := hsurv (j + 1) hj
    have hlow : 2 * n * (2 ^ (j + 1) * n) ≤
        (3 * n - (j + 1)) * (2 ^ (j + 1) * Tcl^[j + 1] n) :=
      Nat.mul_le_mul h2n (Nat.mul_le_mul_left _ hsurv_j)
    have hcomb : (n * n) * (2 * 2 ^ (j + 1)) ≤ (n * n) * (3 * (clWordAff (clParityWord n (j + 1))).1) := by
      have h := le_trans hlow hinv
      linarith
    have hnn_pos : 0 < n * n := Nat.mul_pos hn1 hn1
    have hcancel : 2 * 2 ^ (j + 1) ≤ 3 * (clWordAff (clParityWord n (j + 1))).1 :=
      Nat.le_of_mul_le_mul_left hcomb hnn_pos
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    rw [hpow] at hcancel
    simp only [Nat.add_sub_cancel]
    omega

/-- Pure-`ℕ` inductive barrier invariant for the decimal Ouroboros shortcut map `T10`:
    if `n ≥ 1`, `j + 1 ≤ n`, and `T10^[i] n ≥ n` for all `i ≤ j`, then
    `(2 * n - 1 - j) * (2^j * T10^[j] n) ≤ (2 * n - 1) * n * A_j`,
    where `A_j = (wordAff ⟨n % 5, _⟩ (parityWord n j)).2.1`. -/
lemma dec_barrier_invariant (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : j + 1 ≤ n)
    (hsurv : ∀ i ≤ j, n ≤ T10^[i] n) :
    (2 * n - 1 - j) * (2 ^ j * T10^[j] n) ≤
      (2 * n - 1) * n * (wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n j)).2.1 := by
  induction j with
  | zero =>
    simp [parityWord, wordAff]
  | succ j ih =>
    have ih' := ih (by omega) (fun i hi => hsurv i (by omega))
    set s0 : Fin 5 := ⟨n % 5, Nat.mod_lt n (by omega)⟩
    set m := T10^[j] n
    set m' := T10^[j + 1] n
    set res := wordAff s0 (parityWord n j)
    have hcorr := wordAff_correct n j
    have hs_eq : (⟨m % 5, Nat.mod_lt m (by omega)⟩ : Fin 5) = res.1 := hcorr.1
    have hiter : m' = T10 m := Function.iterate_succ_apply' T10 j n
    have hm_ge : n ≤ m := hsurv j (by omega)
    have hm'_ge : n ≤ m' := hsurv (j + 1) le_rfl
    by_cases hpar : m % 2 = 0
    · have hb : (m % 2 == 1) = false := by simp [hpar]
      have hA_eq : (wordAff s0 (parityWord n (j + 1))).2.1 = res.2.1 := by
        simp [parityWord, m, hb, wordAff, res]
      rw [hA_eq]
      have h2m' : 2 * m' = m := by rw [hiter]; exact two_mul_T10_even m hpar
      have hpow : 2 ^ (j + 1) * m' = 2 ^ j * m := by
        calc 2 ^ (j + 1) * m' = 2 ^ j * (2 * m') := by rw [pow_succ]; ring
          _ = 2 ^ j * m := by rw [h2m']
      rw [hpow]
      exact le_trans (Nat.mul_le_mul_right _ (by omega : 2 * n - 1 - (j + 1) ≤ 2 * n - 1 - j)) ih'
    · have hpar1 : m % 2 = 1 := by omega
      have hb : (m % 2 == 1) = true := by simp [hpar1]
      set d := oddDig res.1
      have hA_eq : (wordAff s0 (parityWord n (j + 1))).2.1 = d * res.2.1 := by
        simp [parityWord, m, hb, wordAff, res, d]
      rw [hA_eq]
      have h2m' : 2 * m' = d * m + 1 := by
        rw [hiter, two_mul_T10_odd m hpar1, hs_eq]
      have hpow : 2 ^ (j + 1) * m' = 2 ^ j * (d * m + 1) := by
        calc 2 ^ (j + 1) * m' = 2 ^ j * (2 * m') := by rw [pow_succ]; ring
          _ = 2 ^ j * (d * m + 1) := by rw [h2m']
      -- Crucial odd-step lower bound: for EVERY odd digit d ∈ {1,3,5,7,9}, d * m ≥ 2 * n - 1!
      -- (When d = 1, 2 * m' = m + 1 with m' ≥ n forces m ≥ 2 * n - 1; when d ≥ 3, d * m ≥ 3 * n.)
      have hdm : 2 * n - 1 ≤ d * m := by
        have hd_cases : d = 1 ∨ 3 ≤ d := by
          dsimp [d]; rcases oddDig_odd res.1 with ⟨t, ht⟩; omega
        rcases hd_cases with hd1 | hd3
        · rw [hd1, one_mul] at h2m' ⊢; omega
        · have h3 : 2 * n - 1 ≤ 3 * n := by omega
          nlinarith
      have hstep1 : (2 * n - 1) * (d * m + 1) ≤ (2 * n) * (d * m) := by
        set p := 2 * n - 1
        have hp : 2 * n = p + 1 := by omega
        rw [hp]
        nlinarith
      have hstep2 : (2 * n) * (2 * n - 1 - (j + 1)) ≤ (2 * n - 1) * (2 * n - 1 - j) := by
        set p := 2 * n - 1
        set q := 2 * n - 1 - (j + 1)
        have hp : 2 * n = p + 1 := by omega
        have hq : 2 * n - 1 - j = q + 1 := by omega
        have hqp : q ≤ p := by omega
        rw [hp, hq]
        nlinarith
      have hmul :
          (2 * n - 1) * ((2 * n - 1 - (j + 1)) * (2 ^ (j + 1) * m')) ≤
          (2 * n - 1) * ((2 * n - 1) * n * (d * res.2.1)) := by
        calc
          (2 * n - 1) * ((2 * n - 1 - (j + 1)) * (2 ^ (j + 1) * m'))
              = (2 * n - 1 - (j + 1)) * 2 ^ j * ((2 * n - 1) * (d * m + 1)) := by
                rw [hpow]; ring
          _ ≤ (2 * n - 1 - (j + 1)) * 2 ^ j * ((2 * n) * (d * m)) :=
                Nat.mul_le_mul_left _ hstep1
          _ = ((2 * n) * (2 * n - 1 - (j + 1))) * (d * (2 ^ j * m)) := by ring
          _ ≤ ((2 * n - 1) * (2 * n - 1 - j)) * (d * (2 ^ j * m)) :=
                Nat.mul_le_mul_right _ hstep2
          _ = (2 * n - 1) * d * ((2 * n - 1 - j) * (2 ^ j * m)) := by ring
          _ ≤ (2 * n - 1) * d * ((2 * n - 1) * n * res.2.1) :=
                Nat.mul_le_mul_left _ ih'
          _ = (2 * n - 1) * ((2 * n - 1) * n * (d * res.2.1)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < 2 * n - 1)

/-- **Baker-free decimal Ouroboros `S_j ≥ -1` barrier induction (`T10`):**
    If `n ≥ 5 * 2^(L - 1)`, `L + K + 1 ≤ 5 * 2^(L - 1)`, and `T10^[j] n ≥ n` for all
    `0 ≤ j ≤ L + K`, then `2^(j - 1) ≤ (wordAff ⟨n % 5, _⟩ (parityWord n j)).2.1` for
    EVERY `0 ≤ j ≤ L + K` (equivalently `A_j / 2^j ≥ 1 / 2`, i.e., `S_j = log₂(A_j / 2^j) ≥ -1`). -/
theorem dec_barrier_induction (L K n : ℕ)
    (hn : 5 * 2 ^ (L - 1) ≤ n) (hLK : L + K + 1 ≤ 5 * 2 ^ (L - 1))
    (hsurv : ∀ j ≤ L + K, n ≤ T10^[j] n) :
    ∀ j ≤ L + K,
      2 ^ (j - 1) ≤ (wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n j)).2.1 := by
  intro j hj
  cases j with
  | zero =>
    simp [parityWord, wordAff]
  | succ j =>
    have hpow_ge1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_pow _ _ (by omega)
    have hn1 : 1 ≤ n := by omega
    have hjn : (j + 1) + 1 ≤ n := by omega
    have hinv := dec_barrier_invariant n hn1 (j + 1) hjn (fun i hi => hsurv i (le_trans hi hj))
    have hn_le : n ≤ 2 * n - 1 - (j + 1) := by omega
    have hsurv_j : n ≤ T10^[j + 1] n := hsurv (j + 1) hj
    have hlow : n * (2 ^ (j + 1) * n) ≤
        (2 * n - 1 - (j + 1)) * (2 ^ (j + 1) * T10^[j + 1] n) :=
      Nat.mul_le_mul hn_le (Nat.mul_le_mul_left _ hsurv_j)
    set A := (wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n (j + 1))).2.1
    have h2n_lt : 2 * n - 1 ≤ 2 * n := by omega
    have hup : (2 * n - 1) * n * A ≤ (2 * n) * n * A :=
      Nat.mul_le_mul_right A (Nat.mul_le_mul_right n h2n_lt)
    have hcomb : (n * n) * 2 ^ (j + 1) ≤ (n * n) * (2 * A) := by
      have h := le_trans (le_trans hlow hinv) hup
      linarith
    have hnn_pos : 0 < n * n := Nat.mul_pos hn1 hn1
    have hcancel : 2 ^ (j + 1) ≤ 2 * A :=
      Nat.le_of_mul_le_mul_left hcomb hnn_pos
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    rw [hpow] at hcancel
    simp only [Nat.add_sub_cancel]
    omega

end OuroborosNaturalDensity
