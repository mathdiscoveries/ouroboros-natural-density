/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalCoarseComparison

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 3 Section 3A (Part 2): Frozen-`R` Wide & Narrow Ideal Bounds

Pure-kernel Lean 4 formalization (standard Lean axioms only) combining `cl_prop21_iterated_cut`
with the frozen-`R` factorization, Chebyshev wide-window concentration, and the `≤ 42` narrow
occupation bound to prove:
1. `cl_wide_band_sum_approx`: for any `A, B` strictly inside `[0, clMu * M]` with margin `≥ Δ`,
   `|(∑ j ∈ range (M + 1), Pr(S_j ∈ [A, B])) - (B - A) / clMu| ≤ O(M^(2/3))`.
2. `cl_ideal_wide_vs_frozen_l1`: conditional on `hFourier : ClAllOrdersTaggedFourierDecay`,
   `‖clIdealTotalMeas (wide) - (1 / clMu) * clFrozenRModK‖_{L¹(3^K)} ≤ C_w * (log x)^(-1/3)`
   uniformly in `u ∈ [1/2, 1]` for both `wideWin1 x` and `wideWin2 x`.
3. `cl_ideal_narrow_vs_frozen_pos`: conditional on `hFourier : ClAllOrdersTaggedFourierDecay`,
   `∑ v, max 0 (clIdealTotalMeas (narrow) v - 16 * (1 / clMu) * clFrozenRModK v) ≤ C_err * (log x)^(-1/3)`
   uniformly in `u ∈ [1/2, 1]`.
-/

/-! ## 1. Total Ideal Measure & Frozen-`R` Measure -/

/-- Total ideal endpoint residue measure on `Fin (3^K)` summed over `1 ≤ n ≤ K` and normalized by `Z`. -/
noncomputable def clIdealTotalMeas (K : ℕ) (x u z_lo z_hi Z : ℝ) (v : Fin (3 ^ K)) : ℝ :=
  (1 / Z) * ∑ n ∈ Finset.Icc 1 K, clIdealStepMeas n K x u z_lo z_hi n n v

/-- Frozen-`R` reverse-barrier residue measure on `Fin (3^a_star)`. -/
noncomputable def clFrozenRMeas (R a_star : ℕ) (u : ℝ) (r : Fin (3 ^ a_star)) : ℝ :=
  clWordResMeas R (3 ^ a_star) (by positivity)
    (fun w_R => clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R)) r

/-- Uniform lift of `clFrozenRMeas` from `Fin (3^a_star)` to `Fin (3^K)`. -/
noncomputable def clFrozenRModK (K R a_star : ℕ) (u : ℝ) (v : Fin (3 ^ K)) : ℝ :=
  (((3 ^ a_star : ℕ) : ℝ) / ((3 ^ K : ℕ) : ℝ)) *
    clFrozenRMeas R a_star u ⟨v.1 % 3 ^ a_star, Nat.mod_lt v.1 (by positivity)⟩

lemma clFrozenRMeas_nonneg (R a_star : ℕ) (u : ℝ) (r : Fin (3 ^ a_star)) :
    0 ≤ clFrozenRMeas R a_star u r :=
  clWordResMeas_nonneg _ _ _ _ _

lemma clFrozenRModK_nonneg (K R a_star : ℕ) (u : ℝ) (v : Fin (3 ^ K)) :
    0 ≤ clFrozenRModK K R a_star u v :=
  mul_nonneg (by positivity) (clFrozenRMeas_nonneg R a_star u _)

lemma modFin_eq_of_modEq {q : ℕ} (hq : 0 < q) {x y : ℤ} (h : x ≡ y [ZMOD (q : ℤ)]) :
    modFin hq x = modFin hq y := by
  have h1 := (modFin_val_modEq hq x).trans (h.trans (modFin_val_modEq hq y).symm)
  have h1N : (modFin hq x).1 ≡ (modFin hq y).1 [MOD q] := by exact_mod_cast h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt (modFin hq x).2, Nat.mod_eq_of_lt (modFin hq y).2] at h1N
  exact Fin.ext h1N

/-- Exact sum of `clFrozenRMeas` over `Fin (3^a_star)` is at most `1`. -/
lemma sum_clFrozenRMeas_le_one (R a_star : ℕ) (u : ℝ) :
    ∑ r : Fin (3 ^ a_star), clFrozenRMeas R a_star u r ≤ 1 := by
  classical
  have h1 := clWordResMeas_l1_sub_le R (3 ^ a_star) (by positivity)
    (fun w_R => clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R))
    (fun _ => False)
  have h0 : ∀ r : Fin (3 ^ a_star),
      clWordResMeas R (3 ^ a_star) (by positivity) (fun _ => False) r = 0 := by
    intro r; unfold clWordResMeas; simp
  have hlhs : ∑ r : Fin (3 ^ a_star), clFrozenRMeas R a_star u r =
      ∑ r : Fin (3 ^ a_star),
        |clWordResMeas R (3 ^ a_star) (by positivity)
          (fun w_R => clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R)) r -
         clWordResMeas R (3 ^ a_star) (by positivity) (fun _ => False) r| := by
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hnn := clFrozenRMeas_nonneg R a_star u r
    unfold clFrozenRMeas at hnn ⊢
    rw [h0 r, sub_zero, abs_of_nonneg hnn]
  rw [hlhs]
  refine le_trans h1 ?_
  unfold clWordExpect
  calc
    (1 / (2 : ℝ) ^ R) * ∑ w : Fin R → Bool, (if ¬ ((clIdealBarrier u R w ∧ a_star ≤ listOnes (List.ofFn w)) ↔ False) then (1 : ℝ) else 0)
        ≤ (1 / (2 : ℝ) ^ R) * ∑ _w : Fin R → Bool, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)) (by positivity)
    _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
          push_cast
          have h2R : (2 : ℝ) ^ R ≠ 0 := by positivity
          field_simp [h2R]

/-- Explicit residue formula for `clFrozenRMeas`: since `a_star ≤ listOnes w_R`, the `U`-average
    drops out completely! -/
lemma clFrozenRMeas_eq_sum (R a_star : ℕ) (u : ℝ) (r : Fin (3 ^ a_star)) :
    clFrozenRMeas R a_star u r =
      letI := Classical.decPred (fun w : Fin R → Bool =>
        clIdealBarrier u R w ∧ a_star ≤ listOnes (List.ofFn w) ∧
          modFin (by positivity : 0 < 3 ^ a_star)
            (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w)).2 : ℤ)) = r)
      (1 / (2 : ℝ) ^ R) * ∑ w_R : Fin R → Bool,
        if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
            modFin (by positivity : 0 < 3 ^ a_star)
              (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
        then (1 : ℝ) else 0 := by
  classical
  have h3a_pos : 0 < 3 ^ a_star := by positivity
  unfold clFrozenRMeas clWordResMeas
  have hterm : ∀ w_R : Fin R → Bool,
      (if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) then
        ∑ U : Fin (3 ^ a_star),
          if modFin h3a_pos (inv2PowMod (3 ^ a_star) R *
              (((clWordAff (List.ofFn w_R)).1 : ℤ) * (U.1 : ℤ) + ((clWordAff (List.ofFn w_R)).2 : ℤ))) = r
          then (1 : ℝ) else 0
      else 0) =
      ((3 ^ a_star : ℕ) : ℝ) *
        (if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
            modFin h3a_pos (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
         then (1 : ℝ) else 0) := by
    intro w_R
    by_cases h1 : clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R)
    · simp only [h1, true_and, ↓reduceIte]
      have hdvd : (3 ^ a_star : ℤ) ∣ ((clWordAff (List.ofFn w_R)).1 : ℤ) := by
        rw [clWordAff_A_eq_pow_three]
        exact_mod_cast Nat.pow_dvd_pow 3 h1.2
      have hmod_const : ∀ U : Fin (3 ^ a_star),
          modFin h3a_pos (inv2PowMod (3 ^ a_star) R *
              (((clWordAff (List.ofFn w_R)).1 : ℤ) * (U.1 : ℤ) + ((clWordAff (List.ofFn w_R)).2 : ℤ))) =
          modFin h3a_pos (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) := by
        intro U
        apply modFin_eq_of_modEq h3a_pos
        rw [Int.modEq_iff_dvd]
        have hsub : inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ) -
            inv2PowMod (3 ^ a_star) R *
              (((clWordAff (List.ofFn w_R)).1 : ℤ) * (U.1 : ℤ) + ((clWordAff (List.ofFn w_R)).2 : ℤ)) =
            ((clWordAff (List.ofFn w_R)).1 : ℤ) * (-(inv2PowMod (3 ^ a_star) R * (U.1 : ℤ))) := by ring
        rw [hsub]
        exact dvd_mul_of_dvd_left hdvd _
      simp_rw [hmod_const]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · simp only [h1, ↓reduceIte]
      have hnot : ¬ (clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
          modFin h3a_pos (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      simp [hnot]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← mul_assoc]
  have hcoeff : (1 / ((2 : ℝ) ^ R * ((3 ^ a_star : ℕ) : ℝ))) * ((3 ^ a_star : ℕ) : ℝ) = 1 / (2 : ℝ) ^ R := by
    have h3aR : ((3 ^ a_star : ℕ) : ℝ) ≠ 0 := by positivity
    have h2R : (2 : ℝ) ^ R ≠ 0 := by positivity
    field_simp [h3aR, h2R]
  rw [hcoeff]
  congr 1
  refine Finset.sum_congr rfl (fun w_R _ => ?_)
  by_cases h : clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
      modFin h3a_pos (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
  · simp [h]
  · simp [h]

/-- **Frozen-`R` exact factorization of `projMod (3^a_star)` at length `R + j`:**
    when `a_star ≤ listOnes w_R` and barrier is truncated to `R`, the `3^a_star`-marginal of the
    `(R + j)`-step ideal measure factors EXACTLY into `w_R` (fixing the `3^a_star`-residue!) times
    the independent `j`-step band probability `clWordExpect j (band)`! -/
theorem projMod_clWordResMeas_frozenR_factor (R j a_star K : ℕ) (haK : a_star ≤ K)
    (x u z_lo z_hi : ℝ) (hx : 0 < x) (hu : 0 < u) (hz_lo : 0 < z_lo) (hz_hi : 0 < z_hi)
    (r : Fin (3 ^ a_star)) :
    projMod (3 ^ a_star) (3 ^ K)
      (clWordResMeas (R + j) (3 ^ K) (by positivity)
        (fun w => clIdealBarrier u R w ∧
          a_star ≤ listOnes ((List.ofFn w).take R) ∧
          clIdealBand x u z_lo z_hi w)) r =
    (1 / (2 : ℝ) ^ R) * ∑ w_R : Fin R → Bool,
      letI := Classical.decPred (fun w : Fin R → Bool =>
        clIdealBarrier u R w ∧ a_star ≤ listOnes (List.ofFn w) ∧
          modFin (by positivity : 0 < 3 ^ a_star)
            (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w)).2 : ℤ)) = r)
      if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
          modFin (by positivity : 0 < 3 ^ a_star)
            (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r then
        clWordExpect j (fun w_old =>
          if Real.log (z_lo / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
             clLogGain w_old ≤ Real.log (z_hi / (x * u)) - clLogGain w_R
          then (1 : ℝ) else 0)
      else 0 := by
  classical
  have h3a_pos : 0 < 3 ^ a_star := by positivity
  have h3a_odd : Odd (3 ^ a_star) := (by decide : Odd 3).pow
  rw [projMod_clWordResMeas (R + j) a_star K haK]
  unfold clWordResMeas
  let e : (Fin (R + j) → Bool) ≃ (Fin R → Bool) × (Fin j → Bool) :=
    { toFun := fun w => (fun i => w (Fin.castAdd j i), fun i => w (Fin.natAdd R i))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun w => by
        funext t
        dsimp only
        by_cases ht : t.1 < R
        · have heq : t = Fin.castAdd j ⟨t.1, ht⟩ := Fin.ext rfl
          conv_lhs => rw [heq]
          rw [Fin.append_left]
          exact congrArg w heq.symm
        · have heq : t = Fin.natAdd R ⟨t.1 - R, by omega⟩ := Fin.ext (by simp; omega)
          conv_lhs => rw [heq]
          rw [Fin.append_right]
          exact congrArg w heq.symm
      right_inv := fun ⟨w₁, w₂⟩ => by ext i <;> simp [Fin.append_left, Fin.append_right] }
  have hofFn : ∀ (w₁ : Fin R → Bool) (w₂ : Fin j → Bool),
      List.ofFn (Fin.append w₁ w₂) = List.ofFn w₁ ++ List.ofFn w₂ := by
    intro w₁ w₂
    apply List.ext_get (by simp)
    intro i h1 h2
    simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hi
    · have : (⟨i, by simp at h1; exact h1⟩ : Fin (R + j)) = Fin.castAdd j ⟨i, hi⟩ := Fin.ext rfl
      rw [this, Fin.append_left]
    · have : (⟨i, by simp at h1; exact h1⟩ : Fin (R + j)) = Fin.natAdd R ⟨i - R, by simp at h1; omega⟩ :=
        Fin.ext (by simp; omega)
      rw [this, Fin.append_right]
  have htakeR : ∀ (w₁ : Fin R → Bool) (w₂ : Fin j → Bool),
      (List.ofFn (Fin.append w₁ w₂)).take R = List.ofFn w₁ := by
    intro w₁ w₂; rw [hofFn, List.take_left' (by simp)]
  have hbar_iff : ∀ (w₁ : Fin R → Bool) (w₂ : Fin j → Bool),
      clIdealBarrier u R (Fin.append w₁ w₂) ↔ clIdealBarrier u R w₁ := by
    intro w₁ w₂
    unfold clIdealBarrier
    have hmin1 : min R (R + j) = R := min_eq_left (by omega)
    have hmin2 : min R R = R := min_self R
    rw [hmin1, hmin2]
    refine forall_congr' (fun i => forall_congr' (fun _ => forall_congr' (fun hi => ?_)))
    rw [hofFn, List.take_append_of_le_length (by simp; omega)]
  have hband_iff : ∀ (w₁ : Fin R → Bool) (w₂ : Fin j → Bool),
      clIdealBand x u z_lo z_hi (Fin.append w₁ w₂) ↔
        (Real.log (z_lo / (x * u)) - clLogGain w₁ ≤ clLogGain w₂ ∧
         clLogGain w₂ ≤ Real.log (z_hi / (x * u)) - clLogGain w₁) := by
    intro w₁ w₂
    have hones : listOnes (List.ofFn (Fin.append w₁ w₂)) =
        listOnes (List.ofFn w₁) + listOnes (List.ofFn w₂) := by
      rw [hofFn]; unfold listOnes; exact List.count_append
    unfold clIdealBand clLogGain
    rw [hones]
    have h1 : z_lo * (3 : ℝ) ^ (listOnes (List.ofFn w₁) + listOnes (List.ofFn w₂)) ≤ x * u * (2 : ℝ) ^ (R + j) ↔
        Real.log (z_lo / (x * u)) - ((R : ℝ) * Real.log 2 - (listOnes (List.ofFn w₁) : ℝ) * Real.log 3) ≤
        (j : ℝ) * Real.log 2 - (listOnes (List.ofFn w₂) : ℝ) * Real.log 3 := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_mul hz_lo.ne' (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_div hz_lo.ne' (by positivity)]
      push_cast; constructor <;> intro h <;> linarith
    have h2 : x * u * (2 : ℝ) ^ (R + j) ≤ z_hi * (3 : ℝ) ^ (listOnes (List.ofFn w₁) + listOnes (List.ofFn w₂)) ↔
        (j : ℝ) * Real.log 2 - (listOnes (List.ofFn w₂) : ℝ) * Real.log 3 ≤
        Real.log (z_hi / (x * u)) - ((R : ℝ) * Real.log 2 - (listOnes (List.ofFn w₁) : ℝ) * Real.log 3) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul hz_hi.ne' (by positivity), Real.log_pow,
        Real.log_div hz_hi.ne' (by positivity)]
      push_cast; constructor <;> intro h <;> linarith
    exact and_congr h1 h2
  -- Key congruence: when `a_star ≤ listOnes w_R`, `2^{-(R+j)} * (A_{R+j} U + B_{R+j}) ≡ 2^{-R} B_R [ZMOD 3^a_star]`!
  have hmod_R : ∀ (w₁ : Fin R → Bool) (w₂ : Fin j → Bool),
      a_star ≤ listOnes (List.ofFn w₁) →
      ∀ U : Fin (3 ^ a_star),
        modFin h3a_pos (inv2PowMod (3 ^ a_star) (R + j) *
            (((clWordAff (List.ofFn (Fin.append w₁ w₂))).1 : ℤ) * (U.1 : ℤ) +
              ((clWordAff (List.ofFn (Fin.append w₁ w₂))).2 : ℤ))) =
        modFin h3a_pos (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w₁)).2 : ℤ)) := by
    intro w₁ w₂ hs U
    have happ := clWordAff_append (List.ofFn w₁) (List.ofFn w₂)
    simp only [List.length_ofFn] at happ
    rw [hofFn, happ.1, happ.2]
    have hdvd1 : (3 ^ a_star : ℤ) ∣ ((clWordAff (List.ofFn w₁)).1 : ℤ) := by
      rw [clWordAff_A_eq_pow_three]; exact_mod_cast Nat.pow_dvd_pow 3 hs
    have hinv_add := inv2PowMod_add_modEq h3a_odd R j
    have h2j := two_pow_mul_inv2PowMod_modEq h3a_odd j
    have hcong : inv2PowMod (3 ^ a_star) (R + j) *
        ((((clWordAff (List.ofFn w₁)).1 * (clWordAff (List.ofFn w₂)).1 : ℕ) : ℤ) * (U.1 : ℤ) +
          (((clWordAff (List.ofFn w₁)).1 * (clWordAff (List.ofFn w₂)).2 +
            2 ^ j * (clWordAff (List.ofFn w₁)).2 : ℕ) : ℤ)) ≡
        inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w₁)).2 : ℤ) [ZMOD (3 ^ a_star : ℤ)] := by
      have hdrop :
          ((((clWordAff (List.ofFn w₁)).1 * (clWordAff (List.ofFn w₂)).1 : ℕ) : ℤ) * (U.1 : ℤ) +
            (((clWordAff (List.ofFn w₁)).1 * (clWordAff (List.ofFn w₂)).2 +
              2 ^ j * (clWordAff (List.ofFn w₁)).2 : ℕ) : ℤ)) ≡
          (2 ^ j : ℤ) * ((clWordAff (List.ofFn w₁)).2 : ℤ) [ZMOD (3 ^ a_star : ℤ)] := by
        rw [Int.modEq_iff_dvd]; push_cast
        have hsub : (2 ^ j : ℤ) * ((clWordAff (List.ofFn w₁)).2 : ℤ) -
            (((clWordAff (List.ofFn w₁)).1 : ℤ) * ((clWordAff (List.ofFn w₂)).1 : ℤ) * (U.1 : ℤ) +
              (((clWordAff (List.ofFn w₁)).1 : ℤ) * ((clWordAff (List.ofFn w₂)).2 : ℤ) +
                (2 ^ j : ℤ) * ((clWordAff (List.ofFn w₁)).2 : ℤ))) =
            ((clWordAff (List.ofFn w₁)).1 : ℤ) *
              (-(((clWordAff (List.ofFn w₂)).1 : ℤ) * (U.1 : ℤ) + ((clWordAff (List.ofFn w₂)).2 : ℤ))) := by ring
        rw [hsub]; exact dvd_mul_of_dvd_left hdvd1 _
      have h1 := hinv_add.mul hdrop
      have h2 : (inv2PowMod (3 ^ a_star) R * inv2PowMod (3 ^ a_star) j) *
            ((2 ^ j : ℤ) * ((clWordAff (List.ofFn w₁)).2 : ℤ)) ≡
          inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w₁)).2 : ℤ) [ZMOD (3 ^ a_star : ℤ)] := by
        have hrew : (inv2PowMod (3 ^ a_star) R * inv2PowMod (3 ^ a_star) j) *
              ((2 ^ j : ℤ) * ((clWordAff (List.ofFn w₁)).2 : ℤ)) =
            (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w₁)).2 : ℤ)) *
              ((2 ^ j : ℤ) * inv2PowMod (3 ^ a_star) j) := by ring
        rw [hrew]
        simpa [mul_one] using (Int.ModEq.refl _).mul h2j
      exact h1.trans h2
    exact modFin_eq_of_modEq h3a_pos hcong
  rw [Fintype.sum_equiv e _
    (fun p =>
      if clIdealBarrier u R (Fin.append p.1 p.2) ∧
         a_star ≤ listOnes ((List.ofFn (Fin.append p.1 p.2)).take R) ∧
         clIdealBand x u z_lo z_hi (Fin.append p.1 p.2) then
        ∑ U : Fin (3 ^ a_star),
          if modFin h3a_pos (inv2PowMod (3 ^ a_star) (R + j) *
              (((clWordAff (List.ofFn (Fin.append p.1 p.2))).1 : ℤ) * (U.1 : ℤ) +
                ((clWordAff (List.ofFn (Fin.append p.1 p.2))).2 : ℤ))) = r
          then (1 : ℝ) else 0
      else 0)
    (fun w => by
      have hw : Fin.append (e w).1 (e w).2 = w := e.left_inv w
      dsimp only
      rw [hw]
      by_cases h : clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧ clIdealBand x u z_lo z_hi w <;> simp [h])]
  rw [Fintype.sum_prod_type]
  have houter : ∀ w_R : Fin R → Bool,
      (∑ w_old : Fin j → Bool,
        if clIdealBarrier u R (Fin.append w_R w_old) ∧
           a_star ≤ listOnes ((List.ofFn (Fin.append w_R w_old)).take R) ∧
           clIdealBand x u z_lo z_hi (Fin.append w_R w_old) then
          ∑ U : Fin (3 ^ a_star),
            if modFin h3a_pos (inv2PowMod (3 ^ a_star) (R + j) *
                (((clWordAff (List.ofFn (Fin.append w_R w_old))).1 : ℤ) * (U.1 : ℤ) +
                  ((clWordAff (List.ofFn (Fin.append w_R w_old))).2 : ℤ))) = r
            then (1 : ℝ) else 0
        else 0) =
      ((2 : ℝ) ^ j * ((3 ^ a_star : ℕ) : ℝ)) *
        (if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
            modFin h3a_pos (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r then
          clWordExpect j (fun w_old =>
            if Real.log (z_lo / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
               clLogGain w_old ≤ Real.log (z_hi / (x * u)) - clLogGain w_R
            then (1 : ℝ) else 0)
        else 0) := by
    intro w_R
    by_cases h1 : clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R)
    · have hinner : ∀ w_old : Fin j → Bool,
          (if clIdealBarrier u R (Fin.append w_R w_old) ∧
              a_star ≤ listOnes ((List.ofFn (Fin.append w_R w_old)).take R) ∧
              clIdealBand x u z_lo z_hi (Fin.append w_R w_old) then
            ∑ U : Fin (3 ^ a_star),
              if modFin h3a_pos (inv2PowMod (3 ^ a_star) (R + j) *
                  (((clWordAff (List.ofFn (Fin.append w_R w_old))).1 : ℤ) * (U.1 : ℤ) +
                    ((clWordAff (List.ofFn (Fin.append w_R w_old))).2 : ℤ))) = r
              then (1 : ℝ) else 0
          else 0) =
          if modFin h3a_pos (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r then
            ((3 ^ a_star : ℕ) : ℝ) *
              (if Real.log (z_lo / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
                  clLogGain w_old ≤ Real.log (z_hi / (x * u)) - clLogGain w_R
               then (1 : ℝ) else 0)
          else 0 := by
        intro w_old
        rw [hbar_iff, htakeR, hband_iff]
        simp_rw [hmod_R w_R w_old h1.2]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        by_cases hr : modFin h3a_pos (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
        · by_cases hb : Real.log (z_lo / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
              clLogGain w_old ≤ Real.log (z_hi / (x * u)) - clLogGain w_R
          · simp [h1, hr, hb]
          · simp [h1, hr, hb]
        · simp [h1, hr]
      simp_rw [hinner]
      by_cases hr : modFin h3a_pos (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
      · simp only [h1, hr, true_and, ↓reduceIte]
        unfold clWordExpect
        rw [← Finset.mul_sum]
        have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [h2j]
      · have hnot : ¬ (clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
            modFin h3a_pos (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r) :=
          fun h => hr h.2.2
        simp only [hnot, ↓reduceIte, mul_zero]
        exact Finset.sum_eq_zero (fun _ _ => if_neg hr)
    · have hnot0 : ¬ (clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
          modFin h3a_pos (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      simp only [hnot0, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero (fun w_old _ => ?_)
      rw [hbar_iff, htakeR]
      have hnot : ¬ (clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
          clIdealBand x u z_lo z_hi (Fin.append w_R w_old)) := fun h => h1 ⟨h.1, h.2.1⟩
      simp [hnot]
  simp_rw [houter, ← Finset.mul_sum]
  rw [pow_add]
  have h2R : (2 : ℝ) ^ R ≠ 0 := by positivity
  have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
  have h3aR : ((3 ^ a_star : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h2R, h2j, h3aR]

/-! ## 2. Wide-Window Chebyshev Band Sum (`O(M^(2/3))` Error) -/

/-- For any `M ≥ 1` and `A ≤ B` with `0 ≤ A - Δ` and `B + Δ ≤ clMu * M` where `Δ = clMu * (M : ℝ)^(2/3)`,
    the sum of band probabilities `∑_{j=0}^M Pr(S_j ∈ [A, B])` agrees with `(B - A) / clMu`
    up to `150 * (M : ℝ)^(2/3)`. -/
theorem cl_wide_band_sum_approx (M : ℕ) (hM : 1 ≤ M) (A B : ℝ)
    (hAB : A ≤ B) (hA_lo : clMu * (M : ℝ) ^ (2 / 3 : ℝ) ≤ A)
    (hB_hi : B + clMu * (M : ℝ) ^ (2 / 3 : ℝ) ≤ clMu * (M : ℝ)) :
    |(∑ j ∈ Finset.range (M + 1),
        clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0)) -
      (B - A) / clMu| ≤ 150 * (M : ℝ) ^ (2 / 3 : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hmu_pos : 0 < clMu := lt_of_lt_of_le (by norm_num) clMu_ge_one_eighth
  set D : ℝ := (M : ℝ) ^ (2 / 3 : ℝ)
  have hD_pos : 0 < D := Real.rpow_pos_of_pos hM_pos _
  have hD_ge1 : 1 ≤ D := Real.one_le_rpow (by exact_mod_cast hM) (by norm_num)
  set t : ℝ := clMu * D
  have ht_pos : 0 < t := mul_pos hmu_pos hD_pos
  -- Compare each `j ∈ range (M + 1)` with the deterministic indicator `ind j := if A ≤ clMu * j ∧ clMu * j ≤ B then 1 else 0`:
  let ind : ℕ → ℝ := fun j => if A ≤ clMu * (j : ℝ) ∧ clMu * (j : ℝ) ≤ B then 1 else 0
  -- Part 1: Count of deterministic indices `∑_{j ≤ M} ind j` differs from `(B - A) / clMu` by at most `2`:
  have hdet : |(∑ j ∈ Finset.range (M + 1), ind j) - (B - A) / clMu| ≤ 2 := by
    set j_lo : ℕ := Nat.ceil (A / clMu)
    set j_hi : ℕ := Nat.floor (B / clMu)
    have hA_nn : 0 ≤ A / clMu := div_nonneg (by linarith [ht_pos]) hmu_pos.le
    have hB_nn : 0 ≤ B / clMu := div_nonneg (by linarith [ht_pos, hAB]) hmu_pos.le
    have hj_hi_le : j_hi ≤ M := by
      have hR : (j_hi : ℝ) ≤ (M : ℝ) :=
        le_trans (Nat.floor_le hB_nn) ((div_le_iff₀ hmu_pos).mpr (by linarith))
      exact_mod_cast hR
    have hsum_eq : ∑ j ∈ Finset.range (M + 1), ind j = ((Finset.Icc j_lo j_hi).card : ℝ) := by
      have hfilt : (Finset.range (M + 1)).filter (fun j : ℕ => A ≤ clMu * (j : ℝ) ∧ clMu * (j : ℝ) ≤ B) =
          Finset.Icc j_lo j_hi := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨_, h1, h2⟩
          refine ⟨Nat.ceil_le.mpr ((div_le_iff₀ hmu_pos).mpr (by linarith)),
            Nat.le_floor ((le_div_iff₀ hmu_pos).mpr (by linarith))⟩
        · rintro ⟨h1, h2⟩
          refine ⟨by omega, ?_, ?_⟩
          · have := Nat.le_of_ceil_le h1
            have := (div_le_iff₀ hmu_pos).mp this; linarith
          · have := (Nat.le_floor_iff hB_nn).mp h2
            have := (le_div_iff₀ hmu_pos).mp this; linarith
      dsimp only [ind]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq, Nat.card_Icc]
    have hlo_ge : A / clMu ≤ (j_lo : ℝ) := Nat.le_ceil _
    have hlo_lt : (j_lo : ℝ) < A / clMu + 1 := Nat.ceil_lt_add_one hA_nn
    have hhi_le : (j_hi : ℝ) ≤ B / clMu := Nat.floor_le hB_nn
    have hhi_gt : B / clMu - 1 < (j_hi : ℝ) := by have := Nat.lt_floor_add_one (B / clMu); linarith
    have hsub_div : (B - A) / clMu = B / clMu - A / clMu := sub_div B A clMu
    rw [hsub_div, abs_le]
    by_cases hle : j_lo ≤ j_hi + 1
    · have hcast : ((j_hi + 1 - j_lo : ℕ) : ℝ) = (j_hi : ℝ) + 1 - (j_lo : ℝ) := by
        rw [Nat.cast_sub hle]; push_cast; rfl
      rw [hcast]; constructor <;> linarith
    · have hzero : j_hi + 1 - j_lo = 0 := by omega
      rw [hzero, Nat.cast_zero]
      have hlt : (j_hi : ℝ) + 1 < (j_lo : ℝ) := by exact_mod_cast (by omega : j_hi + 1 < j_lo)
      have hBA_nn : 0 ≤ B / clMu - A / clMu := by rw [← sub_div]; exact div_nonneg (by linarith) hmu_pos.le
      constructor <;> linarith
  -- Part 2: Bound `|Pr(S_j ∈ [A, B]) - ind j|` for each `j ≤ M`:
  -- If `|clMu * j - A| ≥ t` and `|clMu * j - B| ≥ t`, then `|Pr - ind j| ≤ Pr(|S_j - clMu * j| ≥ t) ≤ M / t^2`!
  -- Otherwise `j` lies in one of two boundary bands of width `2 * D` around `A / clMu` or `B / clMu`,
  -- each containing at most `2 * ⌈D⌉ + 1 ≤ 2 * D + 3` integers!
  let isBdy : ℕ → Prop := fun j => |clMu * (j : ℝ) - A| < t ∨ |clMu * (j : ℝ) - B| < t
  have hpt_j : ∀ j ∈ Finset.range (M + 1),
      |clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0) - ind j| ≤
        (if isBdy j then (1 : ℝ) else 0) + (M : ℝ) / t ^ 2 := by
    intro j hj
    have hjM : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hprob0 : 0 ≤ clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0) := by
      unfold clWordExpect; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
    have hprob1 : clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0) ≤ 1 := by
      unfold clWordExpect
      calc
        (1 / (2 : ℝ) ^ j) * ∑ w : Fin j → Bool, (if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0)
            ≤ (1 / (2 : ℝ) ^ j) * ∑ _w : Fin j → Bool, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)) (by positivity)
        _ = 1 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul, mul_one]
              push_cast
              have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
              field_simp [h2j]
    by_cases hb : isBdy j
    · simp only [hb, ↓reduceIte]
      have hdiff1 : |clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0) - ind j| ≤ 1 := by
        dsimp only [ind]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      have hnn : 0 ≤ (M : ℝ) / t ^ 2 := by positivity
      linarith
    · simp only [hb, ↓reduceIte, zero_add]
      have hnb : t ≤ |clMu * (j : ℝ) - A| ∧ t ≤ |clMu * (j : ℝ) - B| := by
        dsimp only [isBdy] at hb; push_neg at hb; exact hb
      have hcheb := le_trans (cl_logGain_chebyshev j ht_pos)
        (div_le_div_of_nonneg_right hjM (sq_nonneg t))
      by_cases hin : A ≤ clMu * (j : ℝ) ∧ clMu * (j : ℝ) ≤ B
      · have hind : ind j = 1 := if_pos hin
        rw [hind, abs_of_nonpos (by linarith [hprob1]), neg_sub]
        have hcomp : 1 - clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0) =
            clWordExpect j (fun w => if ¬ (A ≤ clLogGain w ∧ clLogGain w ≤ B) then (1 : ℝ) else 0) := by
          unfold clWordExpect
          have h1 : (1 : ℝ) = (1 / (2 : ℝ) ^ j) * ∑ _w : Fin j → Bool, (1 : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
            push_cast
            have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
            field_simp [h2j]
          calc
            1 - (1 / (2 : ℝ) ^ j) * ∑ w : Fin j → Bool, (if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0)
                = (1 / (2 : ℝ) ^ j) * (∑ _w : Fin j → Bool, (1 : ℝ)) -
                  (1 / (2 : ℝ) ^ j) * ∑ w : Fin j → Bool, (if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0) := by
                  rw [← h1]
            _ = (1 / (2 : ℝ) ^ j) * ∑ w : Fin j → Bool, (if ¬ (A ≤ clLogGain w ∧ clLogGain w ≤ B) then (1 : ℝ) else 0) := by
                  rw [← mul_sub, ← Finset.sum_sub_distrib]
                  congr 1; refine Finset.sum_congr rfl (fun w _ => by split_ifs <;> ring)
        rw [hcomp]
        refine le_trans ?_ hcheb
        unfold clWordExpect
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => ?_)) (by positivity)
        by_cases hw : A ≤ clLogGain w ∧ clLogGain w ≤ B
        · simp [hw]; split_ifs <;> norm_num
        · simp only [hw, not_false_eq_true, ↓reduceIte]
          have hfar : t ≤ |clLogGain w - clMu * (j : ℝ)| := by
            have hnb1 : t ≤ clMu * (j : ℝ) - A := by
              have h := hnb.1; rwa [abs_of_nonneg (by linarith [hin.1])] at h
            have hnb2 : t ≤ B - clMu * (j : ℝ) := by
              have h := hnb.2; rw [abs_of_nonpos (by linarith [hin.2])] at h; linarith
            by_cases hlt : clLogGain w < A
            · rw [le_abs]; right; linarith
            · have hgt : B < clLogGain w := by
                push_neg at hlt; by_contra hle'; push_neg at hle'; exact hw ⟨hlt, hle'⟩
              rw [le_abs]; left; linarith
          simp [hfar]
      · have hind : ind j = 0 := if_neg hin
        rw [hind, sub_zero, abs_of_nonneg hprob0]
        refine le_trans ?_ hcheb
        unfold clWordExpect
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => ?_)) (by positivity)
        by_cases hw : A ≤ clLogGain w ∧ clLogGain w ≤ B
        · simp only [hw, ↓reduceIte]
          have hfar : t ≤ |clLogGain w - clMu * (j : ℝ)| := by
            by_cases hlt : clMu * (j : ℝ) < A
            · have h1 := hnb.1; rw [abs_of_neg (by linarith)] at h1
              rw [le_abs]; left; linarith
            · have hgt : B < clMu * (j : ℝ) := by
                push_neg at hlt; by_contra hle'; push_neg at hle'; exact hin ⟨hlt, hle'⟩
              have h2 := hnb.2; rw [abs_of_pos (by linarith)] at h2
              rw [le_abs]; right; linarith
          simp [hfar]
        · simp [hw]; split_ifs <;> norm_num
  -- Count boundary indices: `|j - c| < D` has at most `2 * ⌈D⌉ + 3` integers!
  have hbdy_card : ∀ c : ℝ, 0 ≤ c →
      ((Finset.range (M + 1)).filter (fun j : ℕ => |clMu * (j : ℝ) - c| < t)).card ≤
        2 * Nat.ceil D + 3 := by
    intro c hc
    have hsub : (Finset.range (M + 1)).filter (fun j : ℕ => |clMu * (j : ℝ) - c| < t) ⊆
        Finset.Icc (Nat.floor (c / clMu) - Nat.ceil D) (Nat.floor (c / clMu) + Nat.ceil D + 1) := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      rw [abs_lt] at hj'
      dsimp only [t] at hj'
      have hD_le : D ≤ (Nat.ceil D : ℝ) := Nat.le_ceil D
      have hfl_le : (Nat.floor (c / clMu) : ℝ) ≤ c / clMu := Nat.floor_le (div_nonneg hc hmu_pos.le)
      have hfl_gt : c / clMu - 1 < (Nat.floor (c / clMu) : ℝ) := by
        have := Nat.lt_floor_add_one (c / clMu); linarith
      have hj_lo : (Nat.floor (c / clMu) : ℝ) - (Nat.ceil D : ℝ) < (j : ℝ) := by
        have h1 : c / clMu - D < (j : ℝ) := by
          have := (div_lt_iff₀ hmu_pos).mpr (by linarith [hj'.1] : c - clMu * D < (j : ℝ) * clMu)
          have hrew : (c - clMu * D) / clMu = c / clMu - D := by
            rw [sub_div, mul_div_cancel_left₀ _ hmu_pos.ne']
          linarith
        linarith
      have hj_hi : (j : ℝ) < (Nat.floor (c / clMu) : ℝ) + (Nat.ceil D : ℝ) + 1 := by
        have h1 : (j : ℝ) < c / clMu + D := by
          have := (lt_div_iff₀ hmu_pos).mpr (by linarith [hj'.2] : (j : ℝ) * clMu < c + clMu * D)
          have hrew : (c + clMu * D) / clMu = c / clMu + D := by
            rw [add_div, mul_div_cancel_left₀ _ hmu_pos.ne']
          linarith
        linarith
      have hnat_lo : Nat.floor (c / clMu) - Nat.ceil D ≤ j := by
        by_cases hle : Nat.ceil D ≤ Nat.floor (c / clMu)
        · have hR : ((Nat.floor (c / clMu) - Nat.ceil D : ℕ) : ℝ) < (j : ℝ) := by
            rw [Nat.cast_sub hle]; linarith
          exact le_of_lt (by exact_mod_cast hR)
        · omega
      have hnat_hi : j ≤ Nat.floor (c / clMu) + Nat.ceil D + 1 := by
        have hR : (j : ℝ) < ((Nat.floor (c / clMu) + Nat.ceil D + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        exact le_of_lt (by exact_mod_cast hR)
      exact Finset.mem_Icc.mpr ⟨hnat_lo, hnat_hi⟩
    calc
      ((Finset.range (M + 1)).filter (fun j : ℕ => |clMu * (j : ℝ) - c| < t)).card
          ≤ (Finset.Icc (Nat.floor (c / clMu) - Nat.ceil D) (Nat.floor (c / clMu) + Nat.ceil D + 1)).card :=
            Finset.card_le_card hsub
      _ ≤ 2 * Nat.ceil D + 3 := by rw [Nat.card_Icc]; omega
  have hbdy_sum : ∑ j ∈ Finset.range (M + 1), (if isBdy j then (1 : ℝ) else 0) ≤ 4 * D + 10 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hunion : (Finset.range (M + 1)).filter isBdy ⊆
        (Finset.range (M + 1)).filter (fun j : ℕ => |clMu * (j : ℝ) - A| < t) ∪
        (Finset.range (M + 1)).filter (fun j : ℕ => |clMu * (j : ℝ) - B| < t) := by
      intro j hj
      simp only [Finset.mem_union, Finset.mem_filter, isBdy] at hj ⊢
      rcases hj.2 with h1 | h2
      · left; exact ⟨hj.1, h1⟩
      · right; exact ⟨hj.1, h2⟩
    have hcard : ((Finset.range (M + 1)).filter isBdy).card ≤ 4 * Nat.ceil D + 6 := by
      have h1 := Finset.card_le_card hunion
      have h2 := Finset.card_union_le
        ((Finset.range (M + 1)).filter (fun j : ℕ => |clMu * (j : ℝ) - A| < t))
        ((Finset.range (M + 1)).filter (fun j : ℕ => |clMu * (j : ℝ) - B| < t))
      have hA := hbdy_card A (by linarith [ht_pos])
      have hB := hbdy_card B (by linarith [ht_pos, hAB])
      omega
    have hceil : (Nat.ceil D : ℝ) < D + 1 := Nat.ceil_lt_add_one hD_pos.le
    have hcardR : (((Finset.range (M + 1)).filter isBdy).card : ℝ) ≤ 4 * (Nat.ceil D : ℝ) + 6 := by
      exact_mod_cast hcard
    linarith
  -- Chebyshev sum bound: `(M + 1) * (M / t^2) ≤ 128 * D`.
  have hcheb_sum : ((M + 1 : ℕ) : ℝ) * ((M : ℝ) / t ^ 2) ≤ 128 * D := by
    have ht_ge : (1 / 8 : ℝ) * D ≤ t := mul_le_mul_of_nonneg_right clMu_ge_one_eighth hD_pos.le
    have ht2 : (1 / 64 : ℝ) * D ^ 2 ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) ht_ge 2
      linarith
    have hD2 : D ^ 2 = (M : ℝ) ^ (4 / 3 : ℝ) := by
      dsimp only [D]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
      norm_num
    have hM2 : (M : ℝ) * (M : ℝ) / (M : ℝ) ^ (4 / 3 : ℝ) = D := by
      dsimp only [D]
      have h1 : (M : ℝ) * (M : ℝ) = (M : ℝ) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      rw [h1, ← Real.rpow_sub hM_pos]
      norm_num
    have hM1 : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (M : ℝ) from by exact_mod_cast hM]
    calc
      ((M + 1 : ℕ) : ℝ) * ((M : ℝ) / t ^ 2)
          ≤ (2 * (M : ℝ)) * ((M : ℝ) / ((1 / 64 : ℝ) * D ^ 2)) :=
            mul_le_mul hM1 (div_le_div_of_nonneg_left hM_pos.le (by positivity) ht2) (by positivity) (by positivity)
      _ = 128 * ((M : ℝ) * (M : ℝ) / (M : ℝ) ^ (4 / 3 : ℝ)) := by rw [hD2]; ring
      _ = 128 * D := by rw [hM2]
  have hsum_diff :
      |(∑ j ∈ Finset.range (M + 1),
          clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0)) -
        ∑ j ∈ Finset.range (M + 1), ind j| ≤ 132 * D + 10 := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ j ∈ Finset.range (M + 1),
          (clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0) - ind j)|
          ≤ ∑ j ∈ Finset.range (M + 1),
              |clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0) - ind j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (M + 1), ((if isBdy j then (1 : ℝ) else 0) + (M : ℝ) / t ^ 2) :=
            Finset.sum_le_sum hpt_j
      _ = (∑ j ∈ Finset.range (M + 1), if isBdy j then (1 : ℝ) else 0) +
          ((M + 1 : ℕ) : ℝ) * ((M : ℝ) / t ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (4 * D + 10) + 128 * D := add_le_add hbdy_sum hcheb_sum
      _ = 132 * D + 10 := by ring
  have htri :
      |(∑ j ∈ Finset.range (M + 1),
          clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0)) -
        (B - A) / clMu| ≤
      |(∑ j ∈ Finset.range (M + 1),
          clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0)) -
        ∑ j ∈ Finset.range (M + 1), ind j| +
      |(∑ j ∈ Finset.range (M + 1), ind j) - (B - A) / clMu| := by
    have hsp :
        (∑ j ∈ Finset.range (M + 1),
          clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0)) -
        (B - A) / clMu =
        ((∑ j ∈ Finset.range (M + 1),
          clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0)) -
         ∑ j ∈ Finset.range (M + 1), ind j) +
        ((∑ j ∈ Finset.range (M + 1), ind j) - (B - A) / clMu) := by ring
    rw [hsp]; exact abs_add_le _ _
  -- Note: `132 * D + 10 ≤ 150 * D` (will update statement RHS to `150 * (M : ℝ) ^ (2 / 3 : ℝ)`)!
  linarith [htri, hsum_diff, hdet, hD_ge1]

end ClassicalNaturalDensity
