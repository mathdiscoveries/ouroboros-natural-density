/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalIdealComparison

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 3 Section 3B: Exact-to-Ideal Uniform `Q`-Block Passage

Pure-kernel Lean 4 formalization (standard Lean axioms only) of the exact-to-ideal integer subset
passage (Section 3, eq. (3.4) of `classical-stages-3-4-transport-density.md`), using uniform
`Q = 3^K` blocks on `(⌊x/2⌋, ⌊x⌋]` so the entire passage stays 100% finite (`Finset.sum`, zero
`MeasureTheory`):
1. Exact inverse-affine bijection between first-passage orbits `n ∈ Ioc a b` landing in `B` within
   `1 ≤ k ≤ K` steps and `(y, k, w)` with `y ∈ B ∩ Ioc (⌊x⌋/2) ⌊x⌋`, `2^k y ≡ B_k(w) [ZMOD 3^{s_k}]`,
   exact barrier survival `v_i(y) > ⌊x⌋`, and exact source band `a < v_k(y) ≤ b`.
2. Exact formula `(3^K : ℝ) * clIdealStepMeas n K x u z_lo z_hi n n (modFin (3^K) y)` matching
   the slope weight `3^{s_n} / 2^n` on residue classes `2^n y ≡ B_n [ZMOD 3^{s_n}]`.
3. Combined exact-vs-ideal + `Q`-block freezing error bound (`O(K^2 * 3^K / x + x^(-1/250))`),
   giving `cl_exact_firstPassage_approx_ideal`.
-/

/-! ## 1. Exact Inverse-Affine Identity & Bijection -/

lemma clInvVal_append (y : ℝ) (w₁ w₂ : List Bool) :
    clInvVal y (w₁ ++ w₂) = clInvVal (clInvVal y w₂) w₁ := by
  induction w₁ with
  | nil => rfl
  | cons b w₁ ih =>
    cases b <;> simp [clInvVal, ih]

lemma clIdealVal_eq_mul_pow (y : ℝ) (w : List Bool) :
    clIdealVal y w = y * ((2 : ℝ) ^ w.length / (3 : ℝ) ^ listOnes w) := by
  induction w with
  | nil => simp [clIdealVal, listOnes]
  | cons b w ih =>
    cases b
    · simp only [clIdealVal, List.length_cons, listOnes, List.count_cons,
        show (false == true) = false by rfl, Bool.false_eq_true, ↓reduceIte, ih]
      rw [pow_succ]; ring
    · simp only [clIdealVal, List.length_cons, listOnes, List.count_cons,
        beq_self_eq_true, ↓reduceIte, ih]
      rw [pow_succ, pow_succ]; ring

/-- Exact forward-inverse identity: `clInvVal (Tcl^[k] n) (clParityWord n k).reverse = n`. -/
lemma clInvVal_clParityWord (n k : ℕ) :
    clInvVal ((Tcl^[k] n : ℕ) : ℝ) (clParityWord n k).reverse = (n : ℝ) := by
  induction k with
  | zero => simp [clParityWord, clInvVal]
  | succ k ih =>
    simp only [clParityWord, List.reverse_cons, clInvVal_append, Function.iterate_succ_apply']
    have hstep : clInvVal ((Tcl (Tcl^[k] n) : ℕ) : ℝ) [Tcl^[k] n % 2 == 1] = ((Tcl^[k] n : ℕ) : ℝ) := by
      set m := Tcl^[k] n
      by_cases hodd : m % 2 = 1
      · have hbeq : (m % 2 == 1) = true := by simp [hodd]
        rw [hbeq]
        simp only [clInvVal]
        have hT : Tcl m = (3 * m + 1) / 2 := by unfold Tcl; simp [hodd]
        have heven : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
        have hR : (2 : ℝ) * ((Tcl m : ℕ) : ℝ) = 3 * (m : ℝ) + 1 := by
          rw [hT]; exact_mod_cast heven
        linarith
      · have hev : m % 2 = 0 := by omega
        have hbeq : (m % 2 == 1) = false := by simp [hev]
        rw [hbeq]
        simp only [clInvVal]
        have hT : Tcl m = m / 2 := by unfold Tcl; simp [hev]
        have heven : 2 * (m / 2) = m := by omega
        have hR : (2 : ℝ) * ((Tcl m : ℕ) : ℝ) = (m : ℝ) := by
          rw [hT]; exact_mod_cast heven
        linarith
    rw [hstep, ih]

/-- Exact affine formula for `clInvVal y w.reverse`:
    `(clWordAff w).1 * clInvVal y w.reverse + (clWordAff w).2 = 2 ^ w.length * y`. -/
lemma clWordAff_mul_clInvVal (y : ℝ) (w : List Bool) :
    ((clWordAff w).1 : ℝ) * clInvVal y w.reverse + ((clWordAff w).2 : ℝ) =
      (2 : ℝ) ^ w.length * y := by
  induction w generalizing y with
  | nil => simp [clWordAff, clInvVal]
  | cons b w ih =>
    simp only [List.reverse_cons, clInvVal_append, List.length_cons]
    cases b
    · simp only [clWordAff, Bool.false_eq_true, ↓reduceIte, clInvVal]
      have h := ih (2 * y)
      rw [pow_succ]; linarith
    · simp only [clWordAff, ↓reduceIte, clInvVal]
      have h := ih ((2 * y - 1) / 3)
      push_cast
      rw [pow_succ]
      linarith

/-- Inverse reconstruction: given `y : ℕ` and `w : List Bool` such that
    `2^|w| * y ≡ B(w) [ZMOD A(w)]` and `0 ≤ clInvVal (y : ℝ) w.reverse`,
    there exists a unique `n : ℕ` with `(n : ℝ) = clInvVal (y : ℝ) w.reverse`,
    `Tcl^[w.length] n = y`, and `clParityWord n w.length = w`! -/
lemma exists_nat_of_clInvVal (y : ℕ) (w : List Bool)
    (hcong : ((2 ^ w.length : ℤ) * (y : ℤ)) ≡ ((clWordAff w).2 : ℤ) [ZMOD ((clWordAff w).1 : ℤ)])
    (hnn : 0 ≤ clInvVal (y : ℝ) w.reverse) :
    ∃ n : ℕ, (n : ℝ) = clInvVal (y : ℝ) w.reverse ∧
      Tcl^[w.length] n = y ∧ clParityWord n w.length = w := by
  induction w generalizing y with
  | nil =>
    exact ⟨y, by simp [clInvVal], rfl, rfl⟩
  | cons b w ih =>
    have hA_pos : 0 < (clWordAff w).1 := clWordAff_A_pos w
    cases b
    · -- `b = false`: reverse step `y' = 2 * y`, so `Tcl y' = y` and `y' % 2 = 0`!
      simp only [clWordAff, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hcong
      have hcong' : ((2 ^ w.length : ℤ) * ((2 * y : ℕ) : ℤ)) ≡ ((clWordAff w).2 : ℤ) [ZMOD ((clWordAff w).1 : ℤ)] := by
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hcong
      have hnn' : 0 ≤ clInvVal ((2 * y : ℕ) : ℝ) w.reverse := by
        simpa [List.reverse_cons, clInvVal_append, clInvVal] using hnn
      obtain ⟨n, hnR, hTn, hpw⟩ := ih (2 * y) hcong' hnn'
      refine ⟨n, ?_, ?_, ?_⟩
      · simpa [List.reverse_cons, clInvVal_append, clInvVal] using hnR
      · rw [List.length_cons, Function.iterate_succ_apply', hTn]
        unfold Tcl; simp
      · rw [List.length_cons, clParityWord, hTn, hpw]
        simp
    · -- `b = true`: `3 * A_w ∣ (2^(|w|+1) * y - (3 * B_w + 2^|w|))`, so `3 ∣ (2 * y - 1)`!
      simp only [clWordAff, ↓reduceIte, List.length_cons] at hcong
      have hdvd3 : (3 : ℤ) ∣ ((2 ^ (w.length + 1) : ℤ) * (y : ℤ) - (3 * (clWordAff w).2 + 2 ^ w.length : ℤ)) :=
        dvd_trans (dvd_mul_right (3 : ℤ) ((clWordAff w).1 : ℤ))
          (by simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using Int.modEq_iff_dvd.mp hcong.symm)
      have h3_dvd_2y1 : (3 : ℤ) ∣ (2 * (y : ℤ) - 1) := by
        have hrew : (2 ^ (w.length + 1) : ℤ) * (y : ℤ) - (3 * (clWordAff w).2 + 2 ^ w.length : ℤ) =
            (2 ^ w.length : ℤ) * (2 * (y : ℤ) - 1) - 3 * ((clWordAff w).2 : ℤ) := by
          rw [pow_succ]; ring
        rw [hrew] at hdvd3
        have h1 : (3 : ℤ) ∣ (2 ^ w.length : ℤ) * (2 * (y : ℤ) - 1) := by
          have := dvd_add hdvd3 (dvd_mul_right (3 : ℤ) ((clWordAff w).2 : ℤ))
          simpa using this
        have hcop : IsCoprime (3 : ℤ) (2 ^ w.length : ℤ) := by
          have h1 : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by norm_num⟩
          exact h1.pow_right
        exact hcop.dvd_of_dvd_mul_left h1
      -- Since `clInvVal ((2y - 1)/3) w.reverse ≥ 0`, we must have `y ≥ 1` (if `y = 0`, `2y - 1 = -1` not div by 3!).
      have hy1 : 1 ≤ y := by
        by_contra h0; push_neg at h0; interval_cases y
        norm_num at h3_dvd_2y1
      set y' : ℕ := (2 * y - 1) / 3
      have hy'_eq : 3 * y' = 2 * y - 1 := by
        rcases h3_dvd_2y1 with ⟨q, hq⟩
        have hq_nn : 0 ≤ q := by omega
        have hqN : 3 * q.toNat = 2 * y - 1 := by omega
        omega
      have hy'_odd : y' % 2 = 1 := by omega
      have hy'_R : (y' : ℝ) = (2 * (y : ℝ) - 1) / 3 := by
        have hR : (3 : ℝ) * (y' : ℝ) = 2 * (y : ℝ) - 1 := by
          have : 3 * y' + 1 = 2 * y := by omega
          have hR' : (3 : ℝ) * (y' : ℝ) + 1 = 2 * (y : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have hcong' : ((2 ^ w.length : ℤ) * (y' : ℤ)) ≡ ((clWordAff w).2 : ℤ) [ZMOD ((clWordAff w).1 : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have hdvd := Int.modEq_iff_dvd.mp hcong
        push_cast at hdvd
        have h3y' : (3 : ℤ) * (y' : ℤ) = 2 * (y : ℤ) - 1 := by omega
        have hrew : (3 : ℤ) * ((clWordAff w).2 : ℤ) + (2 ^ w.length : ℤ) - (2 ^ (w.length + 1) : ℤ) * (y : ℤ) =
            (3 : ℤ) * (((clWordAff w).2 : ℤ) - (2 ^ w.length : ℤ) * (y' : ℤ)) := by
          rw [pow_succ]
          have h1 : (2 ^ w.length : ℤ) * 2 * (y : ℤ) = (2 ^ w.length : ℤ) * (3 * (y' : ℤ) + 1) := by
            rw [h3y']; ring
          linarith
        rw [hrew] at hdvd
        exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp hdvd
      have hnn' : 0 ≤ clInvVal (y' : ℝ) w.reverse := by
        rw [hy'_R]; simpa [List.reverse_cons, clInvVal_append, clInvVal] using hnn
      obtain ⟨n, hnR, hTn, hpw⟩ := ih y' hcong' hnn'
      refine ⟨n, ?_, ?_, ?_⟩
      · simpa [List.reverse_cons, clInvVal_append, clInvVal, ← hy'_R] using hnR
      · rw [List.length_cons, Function.iterate_succ_apply', hTn]
        unfold Tcl; simp [hy'_odd]; omega
      · rw [List.length_cons, clParityWord, hTn, hpw]
        simp [hy'_odd]

/-- Exact formula for `(3^K : ℝ) * clIdealStepMeas n K x u z_lo z_hi n n (modFin (3^K) y)`:
    for `n ≤ K`, multiplying by `3^K` collapses the `U`-average to the exact slope weight
    `3^{s_n} / 2^n` on residue classes `2^n * y ≡ B_n [ZMOD 3^{s_n}]`! -/
theorem cl_Q_mul_clIdealStepMeas_eq (n K : ℕ) (hnK : n ≤ K) (x u z_lo z_hi : ℝ) (y : ℕ) :
    ((3 ^ K : ℕ) : ℝ) *
      clIdealStepMeas n K x u z_lo z_hi n n (modFin (by positivity : 0 < 3 ^ K) (y : ℤ)) =
    ∑ w : Fin n → Bool,
      letI := Classical.decPred (fun w : Fin n → Bool =>
        clIdealBarrier u n w ∧ clIdealBand x u z_lo z_hi w ∧
          ((2 ^ n : ℤ) * (y : ℤ)) ≡ ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)])
      if clIdealBarrier u n w ∧ clIdealBand x u z_lo z_hi w ∧
          ((2 ^ n : ℤ) * (y : ℤ)) ≡ ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)]
      then ((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ n else 0 := by
  classical
  have h3K_pos : 0 < 3 ^ K := by positivity
  have h3K_odd : Odd (3 ^ K) := (by decide : Odd 3).pow
  unfold clIdealStepMeas clWordResMeas
  rw [← mul_assoc]
  have hcoeff : ((3 ^ K : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ n * ((3 ^ K : ℕ) : ℝ))) = 1 / (2 : ℝ) ^ n := by
    have h1 : ((3 ^ K : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h1, h2]
  rw [hcoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hle_n : listOnes (List.ofFn w) ≤ n := le_trans List.count_le_length (by simp)
  have hle_K : listOnes (List.ofFn w) ≤ K := le_trans hle_n hnK
  set s := listOnes (List.ofFn w)
  have hA : (clWordAff (List.ofFn w)).1 = 3 ^ s := clWordAff_A_eq_pow_three _
  set B := (clWordAff (List.ofFn w)).2
  by_cases hcond : clIdealBarrier u n w ∧ clIdealBand x u z_lo z_hi w
  · simp only [hcond, hle_n, and_self, true_and, ↓reduceIte]
    -- Count `U : Fin (3^K)` with `2^{-n}(3^s U + B) ≡ y [ZMOD 3^K]`: equals `3^s` if `2^n y ≡ B [ZMOD 3^s]`, else `0`!
    have h2K := two_pow_mul_inv2PowMod_modEq h3K_odd n
    have hy_mod := modFin_val_modEq h3K_pos (y : ℤ)
    have hiff : ∀ U : Fin (3 ^ K),
        modFin h3K_pos (inv2PowMod (3 ^ K) n * (((3 ^ s : ℕ) : ℤ) * (U.1 : ℤ) + (B : ℤ))) =
          modFin h3K_pos (y : ℤ) ↔
        ((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) ≡ (2 ^ n : ℤ) * (y : ℤ) [ZMOD (3 ^ K : ℤ)] := by
      intro U
      constructor
      · intro heq
        have h1 : inv2PowMod (3 ^ K) n * (((3 ^ s : ℕ) : ℤ) * (U.1 : ℤ) + (B : ℤ)) ≡ (y : ℤ) [ZMOD ((3 ^ K : ℕ) : ℤ)] := by
          have ha := (modFin_val_modEq h3K_pos
            (inv2PowMod (3 ^ K) n * (((3 ^ s : ℕ) : ℤ) * (U.1 : ℤ) + (B : ℤ)))).symm
          rw [heq] at ha
          exact ha.trans hy_mod
        have h2 := (Int.ModEq.refl (2 ^ n : ℤ)).mul h1
        have h3 : (2 ^ n : ℤ) * (inv2PowMod (3 ^ K) n * ((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ))) ≡
            ((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) [ZMOD (3 ^ K : ℤ)] := by
          rw [← mul_assoc]; simpa [one_mul] using h2K.mul (Int.ModEq.refl _)
        exact h3.symm.trans (by simpa [Nat.cast_pow] using h2)
      · intro hcong
        have h1 := (Int.ModEq.refl (inv2PowMod (3 ^ K) n)).mul hcong
        have h2 : inv2PowMod (3 ^ K) n * ((2 ^ n : ℤ) * (y : ℤ)) ≡ (y : ℤ) [ZMOD (3 ^ K : ℤ)] := by
          have hrew : inv2PowMod (3 ^ K) n * ((2 ^ n : ℤ) * (y : ℤ)) =
              ((2 ^ n : ℤ) * inv2PowMod (3 ^ K) n) * (y : ℤ) := by ring
          rw [hrew]; simpa [one_mul] using h2K.mul (Int.ModEq.refl _)
        have h3 := (modFin_val_modEq h3K_pos
          (inv2PowMod (3 ^ K) n * (((3 ^ s : ℕ) : ℤ) * (U.1 : ℤ) + (B : ℤ)))).trans
            (h1.trans (h2.trans hy_mod.symm))
        have h3N : (modFin h3K_pos (inv2PowMod (3 ^ K) n * (((3 ^ s : ℕ) : ℤ) * (U.1 : ℤ) + (B : ℤ)))).1 ≡
            (modFin h3K_pos (y : ℤ)).1 [MOD 3 ^ K] := by exact_mod_cast h3
        rw [Nat.ModEq, Nat.mod_eq_of_lt (modFin h3K_pos _).2, Nat.mod_eq_of_lt (modFin h3K_pos _).2] at h3N
        exact Fin.ext h3N
    rw [hA]
    have hle_ite : (if listOnes (List.ofFn w) ≤ n then
        ∑ U : Fin (3 ^ K),
          if modFin h3K_pos (inv2PowMod (3 ^ K) n * (((3 ^ s : ℕ) : ℤ) * (U.1 : ℤ) + (B : ℤ))) =
              modFin h3K_pos (y : ℤ)
          then (1 : ℝ) else 0
        else 0) =
      ((Finset.univ.filter (fun U : Fin (3 ^ K) =>
        modFin h3K_pos (inv2PowMod (3 ^ K) n * (((3 ^ s : ℕ) : ℤ) * (U.1 : ℤ) + (B : ℤ))) =
          modFin h3K_pos (y : ℤ))).card : ℝ) := by
      rw [if_pos hle_n]
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt_eq :
        Finset.univ.filter (fun U : Fin (3 ^ K) =>
          modFin h3K_pos (inv2PowMod (3 ^ K) n * (((3 ^ s : ℕ) : ℤ) * (U.1 : ℤ) + (B : ℤ))) =
            modFin h3K_pos (y : ℤ)) =
        Finset.univ.filter (fun U : Fin (3 ^ K) =>
          ((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) ≡ (2 ^ n : ℤ) * (y : ℤ) [ZMOD (3 ^ K : ℤ)]) := by
      ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff U
    rw [hle_ite, hfilt_eq]
    by_cases hsol : ((2 ^ n : ℤ) * (y : ℤ)) ≡ ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((3 ^ s : ℕ) : ℤ)]
    · rw [if_pos hsol]
      have hdvd_s : (3 ^ s : ℤ) ∣ ((2 ^ n : ℤ) * (y : ℤ) - (B : ℤ)) :=
        Int.modEq_iff_dvd.mp (by simpa using hsol.symm)
      rcases hdvd_s with ⟨q_diff, hq_diff⟩
      have h3Ks_pos : 0 < 3 ^ (K - s) := by positivity
      have hsp : 3 ^ K = 3 ^ (K - s) * 3 ^ s := by rw [← pow_add, Nat.sub_add_cancel hle_K]
      have hspZ : (3 ^ K : ℤ) = (3 ^ s : ℤ) * (3 ^ (K - s) : ℤ) := by
        exact_mod_cast (by rw [← pow_add, Nat.add_sub_of_le hle_K] : 3 ^ K = 3 ^ s * 3 ^ (K - s))
      have hU_iff : ∀ U : Fin (3 ^ K),
          (((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) ≡ (2 ^ n : ℤ) * (y : ℤ) [ZMOD (3 ^ K : ℤ)]) ↔
          U.1 % 3 ^ (K - s) = (modFin h3Ks_pos q_diff).1 := by
        intro U
        have h1 : (((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) ≡ (2 ^ n : ℤ) * (y : ℤ) [ZMOD (3 ^ K : ℤ)]) ↔
            (U.1 : ℤ) ≡ q_diff [ZMOD (3 ^ (K - s) : ℤ)] := by
          rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, hspZ]
          have hsub : (2 ^ n : ℤ) * (y : ℤ) - ((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) =
              (3 ^ s : ℤ) * (q_diff - (U.1 : ℤ)) := by linarith
          rw [hsub]; exact mul_dvd_mul_iff_left (by positivity : (3 ^ s : ℤ) ≠ 0)
        rw [h1]
        constructor
        · intro hc
          have h2 := hc.trans (modFin_val_modEq h3Ks_pos q_diff).symm
          have h2N : U.1 ≡ (modFin h3Ks_pos q_diff).1 [MOD 3 ^ (K - s)] := by exact_mod_cast h2
          rwa [Nat.ModEq, Nat.mod_eq_of_lt (modFin h3Ks_pos q_diff).2] at h2N
        · intro hm
          have h2N : U.1 ≡ (modFin h3Ks_pos q_diff).1 [MOD 3 ^ (K - s)] := by
            rw [Nat.ModEq, Nat.mod_eq_of_lt (modFin h3Ks_pos q_diff).2]; exact hm
          have h2 : (U.1 : ℤ) ≡ ((modFin h3Ks_pos q_diff).1 : ℤ) [ZMOD (3 ^ (K - s) : ℤ)] := by exact_mod_cast h2N
          exact h2.trans (modFin_val_modEq h3Ks_pos q_diff)
      have hfilt2 :
          Finset.univ.filter (fun U : Fin (3 ^ K) =>
            ((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) ≡ (2 ^ n : ℤ) * (y : ℤ) [ZMOD (3 ^ K : ℤ)]) =
          Finset.univ.filter (fun U : Fin (3 ^ K) => U.1 % 3 ^ (K - s) = (modFin h3Ks_pos q_diff).1) := by
        ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hU_iff U
      rw [hfilt2]
      have hcard : (Finset.univ.filter (fun U : Fin (3 ^ K) => U.1 % 3 ^ (K - s) = (modFin h3Ks_pos q_diff).1)).card = 3 ^ s := by
        let e : Fin (3 ^ s) ≃ {U : Fin (3 ^ K) // U.1 % 3 ^ (K - s) = (modFin h3Ks_pos q_diff).1} :=
          { toFun := fun t =>
              ⟨⟨t.1 * 3 ^ (K - s) + (modFin h3Ks_pos q_diff).1, by
                have ht : t.1 + 1 ≤ 3 ^ s := t.2
                have hr : (modFin h3Ks_pos q_diff).1 < 3 ^ (K - s) := (modFin h3Ks_pos q_diff).2
                nlinarith [hsp]⟩, by
                  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (modFin h3Ks_pos q_diff).2]⟩
            invFun := fun U =>
              ⟨U.1.1 / 3 ^ (K - s), (Nat.div_lt_iff_lt_mul h3Ks_pos).mpr (by nlinarith [U.1.2, hsp])⟩
            left_inv := fun t => Fin.ext (by
              dsimp; rw [mul_comm t.1, Nat.mul_add_div h3Ks_pos,
                Nat.div_eq_of_lt (modFin h3Ks_pos q_diff).2, add_zero])
            right_inv := fun U => Subtype.ext (Fin.ext (by
              dsimp; have hdm := Nat.div_add_mod U.1.1 (3 ^ (K - s))
              have hU : U.1.1 % 3 ^ (K - s) = (modFin h3Ks_pos q_diff).1 := U.2; nlinarith)) }
        rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
      rw [hcard]; ring
    · rw [if_neg hsol]
      have hzero : ∀ U : Fin (3 ^ K),
          ¬ (((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) ≡ (2 ^ n : ℤ) * (y : ℤ) [ZMOD (3 ^ K : ℤ)]) := by
        intro U hcong
        have hdvd_sK : (3 ^ s : ℤ) ∣ (3 ^ K : ℤ) := by exact_mod_cast Nat.pow_dvd_pow 3 hle_K
        have hred := hcong.of_dvd hdvd_sK
        have h0 : ((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) ≡ (B : ℤ) [ZMOD (3 ^ s : ℤ)] := by
          rw [Int.modEq_iff_dvd]; ring_nf; exact dvd_neg.mpr (dvd_mul_left _ _)
        exact hsol (by simpa using hred.symm.trans h0)
      have hemp : Finset.univ.filter (fun U : Fin (3 ^ K) =>
          ((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) ≡ (2 ^ n : ℤ) * (y : ℤ) [ZMOD (3 ^ K : ℤ)]) = ∅ := by
        ext U; simp [hzero U]
      rw [hemp]; simp
  · have hnot1 : ¬ (clIdealBarrier u n w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ n) :=
      fun h => hcond ⟨h.1, h.2.1⟩
    have hnot2 : ¬ (clIdealBarrier u n w ∧ clIdealBand x u z_lo z_hi w ∧
        ((2 ^ n : ℤ) * (y : ℤ)) ≡ ((clWordAff (List.ofFn w)).2 : ℤ) [ZMOD ((clWordAff (List.ofFn w)).1 : ℤ)]) :=
      fun h => hcond ⟨h.1, h.2.1⟩
    simp only [hnot1, hnot2, ↓reduceIte, mul_zero]

end ClassicalNaturalDensity
