/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosNaturalDensity.Stage3Transport

@[expose] public section

namespace OuroborosNaturalDensity

/-!
# Stage 4 Coarse Occupation, Narrow-to-Wide & Wide-vs-Wide Ideal Bounds

Pure-kernel Lean 4 formalization (complete proof, standard Lean axioms only) of the
first half of **Section 3** of
`papers/ouroboros/research/natural-density-almost-bounded/stages-3-4-transport-density.md`:

1. Freezing the newest `R = stageR x = ⌊L / 10^5⌋` reverse edges, `q_*`-divisibility absorption
   via `Stage3Markov.rev_vp_lower_tail_sixtieth`, late-barrier dropping via
   `Stage3Markov.rev_late_barrier_tail`, and exact factorization of `modMarginal qStar (idealMeasure)`
   against the common reverse-barrier measure `revBarrierMeasure` (`M_R(u)`).
2. **Wide-window coarse stabilization** (`wide_coarse_marginal_approx`): using
   `Stage3Markov.rev_slope_two_sided_tail`, `Stage3Markov.rev_mixing_terminal_reward`, and
   `Stage3Markov.param_shifted_band_fits`, the `stageQStar x`-marginal of `idealMeasure` on any
   wide window agrees in `L^1` with `(1 / slopeDrift) * revBarrierMeasure` up to
   `O((Real.log x)^{-1/3})`, uniformly in `u ∈ (1/2, 1]`.
3. **Narrow-shell coarse upper bound** (`narrow_occReward_le`, `narrow_coarse_upper_bound`):
   strong-Markov first-hit decomposition + `Stage1Expectation.reversed_fractional_moment_le` +
   `Stage3Markov.param_stage4_C1_lt_16230` bounds the rewarded narrow-band occupation uniformly by
   `16230`, yielding the one-sided coarse upper bound with explicit constant `C = 32460`.
4. **Lifted ideal comparisons on `ZMod (stageQ x)`** (`ideal_narrow_to_wide_l1`,
   `ideal_wide_to_wide_l1`): combining the coarse bounds with isometric lifts and
   `Stage3Transport.stage3_fine_residue_elimination` (Proposition 2.1).
-/

/-! ## 1. Frozen-Suffix Measure, `q_*`-Absorption, and Late-Barrier Dropping -/

/-- Log-slope `S(s, w) = |w| * log 2 - log A(s, w)` of a parity word `w` from state `s`. -/
noncomputable def revSuffixSlope (s : Fin 5) (w : List Bool) : ℝ :=
  (w.length : ℝ) * Real.log 2 - Real.log ((wordAff s w).2.1 : ℝ)

/-- Early ideal-barrier condition on the newest `R` reverse edges `(s_R, w_R)`:
    `x < idealVal s_R w_R i (x * u)` for all `1 ≤ i ≤ w_R.length`. -/
def earlyBarrier (x : ℝ) (s_R : Fin 5) (w_R : List Bool) (u : ℝ) : Prop :=
  ∀ i ∈ Finset.Icc 1 w_R.length, x < idealVal s_R w_R i (x * u)

/-- Frozen `R`-suffix residue `2^{-R} * B_R (mod q)` on `ZMod q`. -/
def revSuffixRes (q R : ℕ) [NeZero q] (B_R : ℕ) : ZMod q :=
  ((inv2PowMod q R * (B_R : ℤ) : ℤ) : ZMod q)

/-- Common reverse-barrier measure `M_R(u)` on `ZMod (stageQStar x)` depending only on the
    newest `R = stageR x` reverse edges and `u ∈ (1/2, 1]`. -/
noncomputable def revBarrierMeasure (x : ℝ) (u : ℝ) (a₀ : ZMod (stageQStar x)) : ℝ :=
  open Classical in
  let R := stageR x
  let qStar := stageQStar x
  ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
    ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
      if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
         qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1 ∧
         earlyBarrier x s_R (List.ofFn w_R) u ∧
         revSuffixRes qStar R (wordAff s_R (List.ofFn w_R)).2.2 = a₀ then
        revPathWt R s_R u_end
      else 0

/-- Expected rewarded occupation of the shifted log-slope band `(A, B]` over `1 ≤ j ≤ M`
    steps of the reversed 5-state chain starting from state `s_R`. -/
noncomputable def occReward (A B : ℝ) (M : ℕ) (s_R : Fin 5) : ℝ :=
  ∑ j ∈ Finset.Icc 1 M, ∑ s : Fin 5, ∑ w : Fin j → Bool,
    if (wordAff s (List.ofFn w)).1 = s_R ∧
       A < revSuffixSlope s (List.ofFn w) ∧ revSuffixSlope s (List.ofFn w) ≤ B then
      revPathWt j s s_R * revTermReward s
    else 0

/-- Factorized coarse `stageQStar x`-marginal obtained after dropping paths with
    `¬ (q_* ∣ D_R)` and dropping late barrier tests `i ∈ (R, n]`. -/
noncomputable def coarseFactorized (x z_minus z_plus Z : ℝ) (u : ℝ)
    (a₀ : ZMod (stageQStar x)) : ℝ :=
  open Classical in
  let R := stageR x
  let K := stageK x
  let qStar := stageQStar x
  (1 / Z) *
    ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
      ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
        if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
           qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1 ∧
           earlyBarrier x s_R (List.ofFn w_R) u ∧
           revSuffixRes qStar R (wordAff s_R (List.ofFn w_R)).2.2 = a₀ then
          revPathWt R s_R u_end *
            occReward
              (Real.log (z_minus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R))
              (Real.log (z_plus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R))
              (K - R) s_R
        else 0

lemma revBarrierMeasure_nonneg (x u : ℝ) (a₀ : ZMod (stageQStar x)) :
    0 ≤ revBarrierMeasure x u a₀ := by
  classical
  unfold revBarrierMeasure
  dsimp only
  apply Finset.sum_nonneg; intro u_end _
  apply mul_nonneg (by have := piNum_pos_real u_end; positivity)
  apply Finset.sum_nonneg; intro s_R _
  apply Finset.sum_nonneg; intro w_R _
  split_ifs
  · exact revPathWt_nonneg _ _ _
  · exact le_rfl

lemma revPathWt_sum_eq_one (n : ℕ) (u : Fin 5) :
    (∑ s : Fin 5, ∑ w : Fin n → Bool,
      if (wordAff s (List.ofFn w)).1 = u then revPathWt n s u else 0) = 1 := by
  unfold revPathWt
  exact revPath_prob_sum_eq_one n u

lemma revBarrierMeasure_sum_le_one (x u : ℝ) :
    (∑ a₀ : ZMod (stageQStar x), revBarrierMeasure x u a₀) ≤ 1 := by
  classical
  unfold revBarrierMeasure
  dsimp only
  set R := stageR x
  let qStar := stageQStar x
  have hpi1 : (∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15)) = 1 := by
    simp [Fin.sum_univ_five, piNum]; norm_num
  have hswap :
      (∑ a₀ : ZMod qStar, ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
        ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
          if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
             qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1 ∧
             earlyBarrier x s_R (List.ofFn w_R) u ∧
             revSuffixRes qStar R (wordAff s_R (List.ofFn w_R)).2.2 = a₀ then
            revPathWt R s_R u_end
          else 0) =
      ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
        ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
          if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
             qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1 ∧
             earlyBarrier x s_R (List.ofFn w_R) u then
            revPathWt R s_R u_end
          else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u_end _
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s_R _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w_R _
    by_cases h1 : (wordAff s_R (List.ofFn w_R)).1 = u_end
    · by_cases h2 : qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1
      · by_cases h3 : earlyBarrier x s_R (List.ofFn w_R) u
        · simp only [eq_true h1, eq_true h2, eq_true h3, true_and, ↓reduceIte]
          rw [Finset.sum_eq_single (revSuffixRes qStar R (wordAff s_R (List.ofFn w_R)).2.2)]
          · simp
          · intro a₀ _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [eq_true h1, eq_true h2, eq_false h3, true_and, false_and, ↓reduceIte,
            Finset.sum_const_zero]
      · simp only [eq_true h1, eq_false h2, true_and, false_and, ↓reduceIte, Finset.sum_const_zero]
    · simp only [eq_false h1, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hswap]
  calc
    (∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
        ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
          if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
             qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1 ∧
             earlyBarrier x s_R (List.ofFn w_R) u then
            revPathWt R s_R u_end
          else 0)
        ≤ ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
            ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
              if (wordAff s_R (List.ofFn w_R)).1 = u_end then revPathWt R s_R u_end else 0 := by
          apply Finset.sum_le_sum; intro u_end _
          apply mul_le_mul_of_nonneg_left _ (by have := piNum_pos_real u_end; positivity)
          apply Finset.sum_le_sum; intro s_R _
          apply Finset.sum_le_sum; intro w_R _
          by_cases hu : (wordAff s_R (List.ofFn w_R)).1 = u_end
          · simp only [eq_true hu, true_and, ↓reduceIte]
            split_ifs
            · exact le_rfl
            · exact revPathWt_nonneg R s_R u_end
          · simp only [eq_false hu, false_and, ↓reduceIte, le_rfl]
    _ = ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) * 1 := by
          apply Finset.sum_congr rfl; intro u_end _
          rw [revPathWt_sum_eq_one R u_end]
    _ = 1 := by simp [hpi1]

lemma occReward_nonneg (A B : ℝ) (M : ℕ) (s_R : Fin 5) :
    0 ≤ occReward A B M s_R := by
  unfold occReward
  apply Finset.sum_nonneg; intro j _
  apply Finset.sum_nonneg; intro s _
  apply Finset.sum_nonneg; intro w _
  split_ifs
  · exact mul_nonneg (revPathWt_nonneg j s s_R) (by linarith [(revTermReward_bounds s).1])
  · exact le_rfl

/-- Exact `q`-absorption identity: when `q` is odd, `5 ∣ q`, and `q ∣ D_R`, the residue
    distribution `wordResDist q (R + j)` of a concatenated word `(w_R ++ w_old)` collapses
    to the point mass at `revSuffixRes q R B_R`, independent of `(s, D_old, B_old, j)`. -/
theorem wordResDist_eq_pointMass_of_dvd_suffix {q : ℕ} [NeZero q] (hq : Odd q) (h5 : 5 ∣ q)
    (R j : ℕ) (s : Fin 5) {D_R D_old B_R B_old : ℕ} (hdvd : q ∣ D_R) (a₀ : ZMod q) :
    wordResDist q (R + j) s (D_R * D_old) (D_R * B_old + 2 ^ j * B_R) a₀ =
      if revSuffixRes q R B_R = a₀ then 1 else 0 := by
  have hq5_pos : 0 < q / 5 := by
    have hq_pos := Nat.pos_of_ne_zero (NeZero.ne q)
    rcases h5 with ⟨m, rfl⟩
    have hm : 0 < m := by omega
    simp [hm]
  have hinv_shift : inv2PowMod q (R + j) * (2 ^ j : ℤ) ≡ inv2PowMod q R [ZMOD (q : ℤ)] := by
    have h1 := two_pow_mul_inv2PowMod_modEq hq (R + j)
    have h2 := two_pow_mul_inv2PowMod_modEq hq R
    have hmul : inv2PowMod q R * ((2 ^ (R + j) : ℤ) * inv2PowMod q (R + j)) ≡
        inv2PowMod q R * 1 [ZMOD (q : ℤ)] := (Int.ModEq.refl _).mul h1
    have hrew : inv2PowMod q R * ((2 ^ (R + j) : ℤ) * inv2PowMod q (R + j)) =
        ((2 ^ R : ℤ) * inv2PowMod q R) * (inv2PowMod q (R + j) * (2 ^ j : ℤ)) := by
      rw [pow_add]; ring
    rw [hrew, mul_one] at hmul
    have h3 : ((2 ^ R : ℤ) * inv2PowMod q R) * (inv2PowMod q (R + j) * (2 ^ j : ℤ)) ≡
        1 * (inv2PowMod q (R + j) * (2 ^ j : ℤ)) [ZMOD (q : ℤ)] := h2.mul (Int.ModEq.refl _)
    rw [one_mul] at h3
    exact h3.symm.trans hmul
  have hconst : ∀ W : Fin (q / 5),
      ((inv2PowMod q (R + j) *
          (((D_R * D_old : ℕ) : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) +
            ((D_R * B_old + 2 ^ j * B_R : ℕ) : ℤ)) : ℤ) : ZMod q) =
      revSuffixRes q R B_R := by
    intro W
    unfold revSuffixRes
    rw [ZMod.intCast_eq_intCast_iff]
    rcases hdvd with ⟨m, hm⟩
    have harg :
        (((D_R * D_old : ℕ) : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) +
          ((D_R * B_old + 2 ^ j * B_R : ℕ) : ℤ)) ≡
        (2 ^ j : ℤ) * (B_R : ℤ) [ZMOD (q : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(m : ℤ) * ((D_old : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B_old : ℤ)), ?_⟩
      have hDR : (D_R : ℤ) = (q : ℤ) * (m : ℤ) := by exact_mod_cast hm
      push_cast
      rw [hDR]
      ring
    have hmul1 :
        inv2PowMod q (R + j) *
          (((D_R * D_old : ℕ) : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) +
            ((D_R * B_old + 2 ^ j * B_R : ℕ) : ℤ)) ≡
        (inv2PowMod q (R + j) * (2 ^ j : ℤ)) * (B_R : ℤ) [ZMOD (q : ℤ)] := by
      have h := harg.mul_left (inv2PowMod q (R + j))
      rwa [← mul_assoc] at h
    exact hmul1.trans (hinv_shift.mul_right (B_R : ℤ))
  unfold wordResDist
  simp_rw [hconst]
  by_cases ha : revSuffixRes q R B_R = a₀
  · simp only [eq_true ha, ↓reduceIte, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    have hne : ((q / 5 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq5_pos.ne'
    field_simp [hne]
  · simp only [eq_false ha, ↓reduceIte, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
      mul_zero]

/-- Splitting `idealAdmits` across `w = w_R ++ w_old` (`|w_R| = R`, `|w_old| = j`, `s_R = (wordAff s w_old).1`):
    early barriers depend ONLY on `(s_R, w_R, u)`, while the source-band inequality becomes
    `log(z_- / (x * u)) - S_R < S_old ≤ log(z_+ / (x * u)) - S_R`. -/
lemma idealAdmits_split_iff (x z_minus z_plus u : ℝ) (hx : 0 < x) (hu : 0 < u)
    (hzm : 0 < z_minus) (hzp : 0 < z_plus)
    (R j : ℕ) (s : Fin 5) (w_R : Fin R → Bool) (w_old : Fin j → Bool) :
    let w := List.ofFn (finAppendEquiv R j (w_R, w_old))
    let s_R := (wordAff s (List.ofFn w_old)).1
    idealAdmits x z_minus z_plus s w u ↔
      earlyBarrier x s_R (List.ofFn w_R) u ∧
      (∀ i ∈ Finset.Ioc R (R + j), x < idealVal s w i (x * u)) ∧
      Real.log (z_minus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R) <
        revSuffixSlope s (List.ofFn w_old) ∧
      revSuffixSlope s (List.ofFn w_old) ≤
        Real.log (z_plus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R) := by
  dsimp only
  set w := List.ofFn (finAppendEquiv R j (w_R, w_old))
  set s_R := (wordAff s (List.ofFn w_old)).1
  have hw_eq : w = List.ofFn w_R ++ List.ofFn w_old := list_ofFn_finAppendEquiv w_R w_old
  have hw_len : w.length = R + j := by rw [hw_eq, List.length_append, List.length_ofFn, List.length_ofFn]
  have htake_le : ∀ i ≤ R, List.take i w = List.take i (List.ofFn w_R) := by
    intro i hi
    rw [hw_eq, List.take_append_of_le_length (by rw [List.length_ofFn]; exact hi)]
  have hdrop_le : ∀ i ≤ R, List.drop i w = List.drop i (List.ofFn w_R) ++ List.ofFn w_old := by
    intro i hi
    rw [hw_eq, List.drop_append_of_le_length (by rw [List.length_ofFn]; exact hi)]
  have hideal_le : ∀ i ≤ R,
      idealVal s w i (x * u) = idealVal s_R (List.ofFn w_R) i (x * u) := by
    intro i hi
    unfold idealVal
    rw [htake_le i hi, hdrop_le i hi,
      (wordAff_append s (List.drop i (List.ofFn w_R)) (List.ofFn w_old)).1]
  have hbar_iff :
      (∀ i ∈ Finset.Icc 1 w.length, x < idealVal s w i (x * u)) ↔
      earlyBarrier x s_R (List.ofFn w_R) u ∧
      (∀ i ∈ Finset.Ioc R (R + j), x < idealVal s w i (x * u)) := by
    unfold earlyBarrier
    rw [hw_len, List.length_ofFn]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hi1 := Finset.mem_Icc.mp hi
        rw [← hideal_le i hi1.2]
        exact h i (Finset.mem_Icc.mpr ⟨hi1.1, by omega⟩)
      · have hi2 := Finset.mem_Ioc.mp hi
        exact h i (Finset.mem_Icc.mpr ⟨by omega, hi2.2⟩)
    · rintro ⟨h1, h2⟩ i hi
      have hi' := Finset.mem_Icc.mp hi
      by_cases hle : i ≤ R
      · rw [hideal_le i hle]
        exact h1 i (Finset.mem_Icc.mpr ⟨hi'.1, hle⟩)
      · exact h2 i (Finset.mem_Ioc.mpr ⟨by omega, hi'.2⟩)
  have hval_full :
      idealVal s w w.length (x * u) =
        x * u * Real.exp (revSuffixSlope s_R (List.ofFn w_R) + revSuffixSlope s (List.ofFn w_old)) := by
    unfold idealVal revSuffixSlope
    rw [List.take_length, List.drop_length, hw_len, List.length_ofFn, List.length_ofFn, hw_eq]
    simp only [wordAff]
    rw [(wordAff_append s (List.ofFn w_R) (List.ofFn w_old)).2]
    have hDR_pos : (0 : ℝ) < ((wordAff s_R (List.ofFn w_R)).2.1 : ℝ) :=
      Nat.cast_pos.mpr (wordAff_A_pos _ _)
    have hDold_pos : (0 : ℝ) < ((wordAff s (List.ofFn w_old)).2.1 : ℝ) :=
      Nat.cast_pos.mpr (wordAff_A_pos _ _)
    have hexp_eq :
        Real.exp (((R : ℝ) * Real.log 2 - Real.log ((wordAff s_R (List.ofFn w_R)).2.1 : ℝ)) +
          ((j : ℝ) * Real.log 2 - Real.log ((wordAff s (List.ofFn w_old)).2.1 : ℝ))) =
        (2 : ℝ) ^ (R + j) / (((wordAff s_R (List.ofFn w_R)).2.1 : ℝ) * ((wordAff s (List.ofFn w_old)).2.1 : ℝ)) := by
      rw [show ((R : ℝ) * Real.log 2 - Real.log ((wordAff s_R (List.ofFn w_R)).2.1 : ℝ)) +
            ((j : ℝ) * Real.log 2 - Real.log ((wordAff s (List.ofFn w_old)).2.1 : ℝ)) =
            ((R + j : ℕ) : ℝ) * Real.log 2 -
              (Real.log ((wordAff s_R (List.ofFn w_R)).2.1 : ℝ) +
                Real.log ((wordAff s (List.ofFn w_old)).2.1 : ℝ)) by push_cast; ring]
      rw [Real.exp_sub, Real.exp_add, Real.exp_log hDR_pos, Real.exp_log hDold_pos,
        Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hexp_eq, Nat.cast_mul]
    ring
  have hxu_pos : 0 < x * u := mul_pos hx hu
  have hlo_iff :
      z_minus < idealVal s w w.length (x * u) ↔
      Real.log (z_minus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R) <
        revSuffixSlope s (List.ofFn w_old) := by
    rw [hval_full, ← div_lt_iff₀' hxu_pos]
    constructor
    · intro h
      have h1 := Real.log_lt_log (div_pos hzm hxu_pos) h
      rw [Real.log_exp] at h1
      linarith
    · intro h
      have h1 : Real.log (z_minus / (x * u)) <
          revSuffixSlope s_R (List.ofFn w_R) + revSuffixSlope s (List.ofFn w_old) := by linarith
      have h2 := Real.exp_lt_exp.mpr h1
      rwa [Real.exp_log (div_pos hzm hxu_pos)] at h2
  have hhi_iff :
      idealVal s w w.length (x * u) ≤ z_plus ↔
      revSuffixSlope s (List.ofFn w_old) ≤
        Real.log (z_plus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R) := by
    rw [hval_full, ← le_div_iff₀' hxu_pos]
    constructor
    · intro h
      have h1 := Real.log_le_log (Real.exp_pos _) h
      rw [Real.log_exp] at h1
      linarith
    · intro h
      have h1 : revSuffixSlope s_R (List.ofFn w_R) + revSuffixSlope s (List.ofFn w_old) ≤
          Real.log (z_plus / (x * u)) := by linarith
      have h2 := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (div_pos hzp hxu_pos)] at h2
  unfold idealAdmits
  rw [hbar_iff, hlo_iff, hhi_iff]
  tauto

/-- Reversed probability that `¬ (stageQStar x ∣ D_R)` given newest chart `u_end`,
    bounded by `3 * exp(-R / 207360000)` via `rev_vp_lower_tail_sixtieth`. -/
theorem rev_qstar_not_dvd_tail (x : ℝ) (hx : Real.exp ((10 : ℝ) ^ 50) ≤ x) (u_end : Fin 5) :
    (∑ s_R : Fin 5, ∑ w_R : Fin (stageR x) → Bool,
      if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
         ¬ (stageQStar x ∣ (wordAff s_R (List.ofFn w_R)).2.1) then
        revPathWt (stageR x) s_R u_end
      else 0) ≤
    3 * Real.exp (-(stageR x : ℝ) / 207360000) := by
  set L := Real.log x
  set R := stageR x
  set JStar := stageJStar x
  have hL_ge : (10 : ℝ) ^ 50 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hR_ge : (6720 : ℕ) ≤ R := by
    apply Nat.le_floor
    push_cast; linarith [show (10 : ℝ) ^ 50 ≥ 6720 * 100000 by norm_num]
  have hJ_le : (JStar : ℝ) ≤ L / 1000000000 :=
    Nat.floor_le (by linarith [show (0 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num])
  have hR_lo : L / 100000 - 1 < (R : ℝ) := Nat.sub_one_lt_floor (L / 100000)
  have h60J : ((JStar + 1 : ℕ) : ℝ) < (R : ℝ) / 60 := by
    push_cast
    linarith [show (10 : ℝ) ^ 50 ≥ 10 ^ 12 by norm_num]
  have hdvd_of_vp : ∀ (s_R : Fin 5) (w_R : Fin R → Bool),
      (R : ℝ) / 60 ≤ ((wordAff s_R (List.ofFn w_R)).2.1.factorization 3 : ℝ) →
      (R : ℝ) / 60 ≤ ((wordAff s_R (List.ofFn w_R)).2.1.factorization 5 : ℝ) →
      (R : ℝ) / 60 ≤ ((wordAff s_R (List.ofFn w_R)).2.1.factorization 7 : ℝ) →
      stageQStar x ∣ (wordAff s_R (List.ofFn w_R)).2.1 := by
    intro s_R w_R h3 h5 h7
    set D := (wordAff s_R (List.ofFn w_R)).2.1
    have hD_ne : D ≠ 0 := (wordAff_A_pos _ _).ne'
    have he3 : decCutE3 JStar ≤ D.factorization 3 := by
      have h1 : decCutE3 JStar ≤ JStar + 1 := by unfold decCutE3; omega
      have h2 : (decCutE3 JStar : ℝ) ≤ (D.factorization 3 : ℝ) := by
        have h1R : (decCutE3 JStar : ℝ) ≤ ((JStar + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      exact_mod_cast h2
    have he5 : decCutE5 JStar ≤ D.factorization 5 := by
      have h1 : decCutE5 JStar ≤ JStar + 1 := by unfold decCutE5; omega
      have h2 : (decCutE5 JStar : ℝ) ≤ (D.factorization 5 : ℝ) := by
        have h1R : (decCutE5 JStar : ℝ) ≤ ((JStar + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      exact_mod_cast h2
    have he7 : decCutE7 JStar ≤ D.factorization 7 := by
      have h1 : decCutE7 JStar ≤ JStar + 1 := by unfold decCutE7; omega
      have h2 : (decCutE7 JStar : ℝ) ≤ (D.factorization 7 : ℝ) := by
        have h1R : (decCutE7 JStar : ℝ) ≤ ((JStar + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      exact_mod_cast h2
    have hd3 : 3 ^ decCutE3 JStar ∣ D :=
      (Nat.pow_dvd_pow 3 he3).trans (Nat.ordProj_dvd D 3)
    have hd5 : 5 ^ decCutE5 JStar ∣ D :=
      (Nat.pow_dvd_pow 5 he5).trans (Nat.ordProj_dvd D 5)
    have hd7 : 7 ^ decCutE7 JStar ∣ D :=
      (Nat.pow_dvd_pow 7 he7).trans (Nat.ordProj_dvd D 7)
    have hcop35 : Nat.Coprime (3 ^ decCutE3 JStar) (5 ^ decCutE5 JStar) :=
      ((by decide : Nat.Coprime 3 5).pow_left _).pow_right _
    have hcop357 : Nat.Coprime (3 ^ decCutE3 JStar * 5 ^ decCutE5 JStar) (7 ^ decCutE7 JStar) :=
      Nat.Coprime.mul_left (((by decide : Nat.Coprime 3 7).pow_left _).pow_right _)
        (((by decide : Nat.Coprime 5 7).pow_left _).pow_right _)
    unfold stageQStar
    exact hcop357.mul_dvd_of_dvd_of_dvd (hcop35.mul_dvd_of_dvd_of_dvd hd3 hd5) hd7
  have hsplit :
      (∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
        if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
           ¬ (stageQStar x ∣ (wordAff s_R (List.ofFn w_R)).2.1) then
          revPathWt R s_R u_end
        else 0) ≤
      (∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
        if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
           ((wordAff s_R (List.ofFn w_R)).2.1.factorization 3 : ℝ) < (R : ℝ) / 60 then
          revPathWt R s_R u_end else 0) +
      (∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
        if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
           ((wordAff s_R (List.ofFn w_R)).2.1.factorization 5 : ℝ) < (R : ℝ) / 60 then
          revPathWt R s_R u_end else 0) +
      (∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
        if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
           ((wordAff s_R (List.ofFn w_R)).2.1.factorization 7 : ℝ) < (R : ℝ) / 60 then
          revPathWt R s_R u_end else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro s_R _
    apply Finset.sum_le_sum; intro w_R _
    have hnn := revPathWt_nonneg R s_R u_end
    by_cases hu : (wordAff s_R (List.ofFn w_R)).1 = u_end
    · by_cases hnd : ¬ (stageQStar x ∣ (wordAff s_R (List.ofFn w_R)).2.1)
      · simp only [eq_true hu, eq_true hnd, true_and, and_self, ↓reduceIte]
        have hor : ((wordAff s_R (List.ofFn w_R)).2.1.factorization 3 : ℝ) < (R : ℝ) / 60 ∨
            ((wordAff s_R (List.ofFn w_R)).2.1.factorization 5 : ℝ) < (R : ℝ) / 60 ∨
            ((wordAff s_R (List.ofFn w_R)).2.1.factorization 7 : ℝ) < (R : ℝ) / 60 := by
          by_contra hall
          push Not at hall
          exact hnd (hdvd_of_vp s_R w_R hall.1 hall.2.1 hall.2.2)
        rcases hor with h3 | h5 | h7
        · simp only [eq_true h3, ↓reduceIte]; split_ifs <;> linarith
        · simp only [eq_true h5, ↓reduceIte]; split_ifs <;> linarith
        · simp only [eq_true h7, ↓reduceIte]; split_ifs <;> linarith
      · simp only [eq_true hu, eq_false hnd, and_false, true_and, ↓reduceIte]
        split_ifs <;> linarith
    · simp only [eq_false hu, false_and, ↓reduceIte]; linarith
  have ht3 := rev_vp_lower_tail_sixtieth 3 (Or.inl rfl) R hR_ge u_end
  have ht5 := rev_vp_lower_tail_sixtieth 5 (Or.inr (Or.inl rfl)) R hR_ge u_end
  have ht7 := rev_vp_lower_tail_sixtieth 7 (Or.inr (Or.inr rfl)) R hR_ge u_end
  linarith

/-- Exact `L^1` error on `ZMod (stageQStar x)` between `modMarginal qStar (idealMeasure ...)`
    and the factorized coarse measure `coarseFactorized`: bounded by the `q_*`-absorption tail
    plus the late-barrier tail beyond `R = stageR x`. -/
theorem modMarginal_idealMeasure_l1_coarseFactorized (x z_minus z_plus Z : ℝ)
    (hx : Real.exp ((10 : ℝ) ^ 50) ≤ x) (hzm : x ^ stageAlpha ≤ z_minus)
    (hzp : z_minus ≤ z_plus) (hZ : 0 < Z) {u : ℝ} (hu1 : 1 / 2 < u) (hu2 : u ≤ 1) :
    l1Dist (modMarginal (stageQStar_dvd_stageQ x) (idealMeasure x z_minus z_plus Z u))
           (coarseFactorized x z_minus z_plus Z u) ≤
      (stageK x : ℝ) / Z *
        (9 * Real.exp (-(stageR x : ℝ) / 207360000) +
          (1399680003 : ℝ) * Real.exp (-(stageR x : ℝ) / 466560000)) := by
  classical
  set L := Real.log x
  set K := stageK x
  set R := stageR x
  let qStar := stageQStar x
  let Q := stageQ x
  have hL_ge : (10 : ℝ) ^ 50 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hx_gt1 : 1 < x := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50)
    have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
    linarith
  have hx_pos : 0 < x := by linarith
  have hu_pos : 0 < u := by linarith
  have hzm_pos : 0 < z_minus := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hzm
  have hzp_pos : 0 < z_plus := lt_of_lt_of_le hzm_pos hzp
  have hR_ge : 10200 ≤ R := by
    apply Nat.le_floor
    push_cast; linarith [show (10 : ℝ) ^ 50 ≥ 10200 * 100000 by norm_num]
  have hJ_ge1 : 1 ≤ stageJStar x := by
    apply Nat.le_floor
    push_cast; linarith [show (10 : ℝ) ^ 50 ≥ (1000000000 : ℝ) by norm_num]
  have h5_qs : 5 ∣ qStar := five_dvd_stageQStar hJ_ge1
  have hR_le_K : R ≤ K := by
    apply Nat.floor_mono
    linarith [show (0 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num]
  -- Rewrite `modMarginal (idealMeasure)` as `(1/Z) * ∑ n ∈ Icc (R+1) K, idealAgeMeasure qStar ...`
  have hmarg_eq :
      modMarginal (stageQStar_dvd_stageQ x) (idealMeasure x z_minus z_plus Z u) =
      fun a₀ => (1 / Z) * ∑ j ∈ Finset.Icc 1 (K - R),
        idealAgeMeasure qStar x z_minus z_plus (R + j) u a₀ := by
    funext a₀
    unfold modMarginal idealMeasure
    have hlin :
        (∑ a : ZMod Q, if ZMod.castHom (stageQStar_dvd_stageQ x) (ZMod qStar) a = a₀ then
          (1 / Z) * ∑ n ∈ Finset.Icc 1 K, idealAgeMeasure Q x z_minus z_plus n u a else 0) =
        (1 / Z) * ∑ n ∈ Finset.Icc 1 K,
          modMarginal (stageQStar_dvd_stageQ x) (idealAgeMeasure Q x z_minus z_plus n u) a₀ := by
      unfold modMarginal
      rw [Finset.mul_sum]
      trans (∑ a : ZMod Q, ∑ n ∈ Finset.Icc 1 K,
          if ZMod.castHom (stageQStar_dvd_stageQ x) (ZMod qStar) a = a₀ then
            (1 / Z) * idealAgeMeasure Q x z_minus z_plus n u a else 0)
      · apply Finset.sum_congr rfl; intro a _
        split_ifs
        · rw [Finset.mul_sum]
        · simp
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro n _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        split_ifs <;> ring
    rw [hlin]
    congr 1
    have hcomm : ∀ n, modMarginal (stageQStar_dvd_stageQ x)
        (idealAgeMeasure Q x z_minus z_plus n u) a₀ =
        idealAgeMeasure qStar x z_minus z_plus n u a₀ := by
      intro n
      unfold modMarginal idealAgeMeasure
      trans (∑ s : Fin 5, ∑ w : Fin n → Bool,
          if idealAdmits x z_minus z_plus s (List.ofFn w) u then
            ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) *
              modMarginal (stageQStar_dvd_stageQ x)
                (wordResDist Q n s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2) a₀
          else 0)
      · unfold modMarginal
        trans (∑ a : ZMod Q, ∑ s : Fin 5, ∑ w : Fin n → Bool,
            if ZMod.castHom (stageQStar_dvd_stageQ x) (ZMod qStar) a = a₀ then
              if idealAdmits x z_minus z_plus s (List.ofFn w) u then
                ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) *
                  wordResDist Q n s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a
              else 0
            else 0)
        · apply Finset.sum_congr rfl; intro a _
          split_ifs
          · rfl
          · simp
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w _
          by_cases hadm : idealAdmits x z_minus z_plus s (List.ofFn w) u
          · simp only [eq_true hadm, ↓reduceIte, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            split_ifs <;> ring
          · simp only [eq_false hadm, ↓reduceIte, ite_self, Finset.sum_const_zero]
      · apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro w _
        split_ifs
        · rw [modMarginal_wordResDist (stageQ_odd x) h5_qs (stageQStar_dvd_stageQ x)]
        · rfl
    simp_rw [hcomm]
    -- Drop `n ≤ R` (identically zero by `idealAgeMeasure_eq_zero_of_small_n`)
    have hzero_small : ∀ n ∈ Finset.Icc 1 K, n ≤ R →
        idealAgeMeasure qStar x z_minus z_plus n u a₀ = 0 := by
      intro n _ hnR
      apply idealAgeMeasure_eq_zero_of_small_n x z_minus z_plus hx_gt1 hzm hu2
      have hR_le : (R : ℝ) ≤ L / 100000 := Nat.floor_le (by linarith)
      have hn_le : (n : ℝ) ≤ (R : ℝ) := by exact_mod_cast hnR
      linarith
    have hsub_sum :
        (∑ n ∈ Finset.Icc 1 K, idealAgeMeasure qStar x z_minus z_plus n u a₀) =
        ∑ n ∈ Finset.Ioc R K, idealAgeMeasure qStar x z_minus z_plus n u a₀ := by
      rw [← Finset.sum_subset (show Finset.Ioc R K ⊆ Finset.Icc 1 K by
        intro n hn; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega)]
      intro n hn hnot
      simp only [Finset.mem_Icc, Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn hnot
      rcases hnot with hle | hgt
      · exact hzero_small n (Finset.mem_Icc.mpr hn) hle
      · omega
    rw [hsub_sum]
    -- Reindex `n ∈ Ioc R K` as `R + j` with `j ∈ Icc 1 (K - R)`
    symm
    apply Finset.sum_nbij (fun j => R + j)
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; dsimp only at h; omega
    · intro n hn
      have hmem := Finset.mem_Ioc.mp (Finset.mem_coe.mp hn)
      exact ⟨n - R, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro j _; rfl
  -- Define single-age factorized coarse contribution for age `R + j`
  let coarseAge : ℕ → ZMod qStar → ℝ := fun j a₀ =>
    ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
      ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
        if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
           qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1 ∧
           earlyBarrier x s_R (List.ofFn w_R) u ∧
           revSuffixRes qStar R (wordAff s_R (List.ofFn w_R)).2.2 = a₀ then
          revPathWt R s_R u_end *
            ∑ s : Fin 5, ∑ w_old : Fin j → Bool,
              if (wordAff s (List.ofFn w_old)).1 = s_R ∧
                 Real.log (z_minus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R) <
                   revSuffixSlope s (List.ofFn w_old) ∧
                 revSuffixSlope s (List.ofFn w_old) ≤
                   Real.log (z_plus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R) then
                revPathWt j s s_R * revTermReward s
              else 0
        else 0
  have hcoarse_eq :
      coarseFactorized x z_minus z_plus Z u =
      fun a₀ => (1 / Z) * ∑ j ∈ Finset.Icc 1 (K - R), coarseAge j a₀ := by
    funext a₀
    unfold coarseFactorized occReward
    dsimp only [coarseAge]
    congr 1
    symm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u_end _
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s_R _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w_R _
    split_ifs
    · rw [← Finset.mul_sum]
    · simp
  -- Bound each age `j ∈ Icc 1 (K - R)` in `L^1(ZMod qStar)`
  have hage_bound : ∀ j ∈ Finset.Icc 1 (K - R),
      l1Dist (idealAgeMeasure qStar x z_minus z_plus (R + j) u) (coarseAge j) ≤
        9 * Real.exp (-(R : ℝ) / 207360000) +
        (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000) := by
    intro j hj
    have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    -- Rewrite `idealAgeMeasure ... (R + j)` in stationary reversed form and split at `(R, j)`
    have hrew_ideal : ∀ a₀ : ZMod qStar,
        idealAgeMeasure qStar x z_minus z_plus (R + j) u a₀ =
        ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
          ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
            if (wordAff s_R (List.ofFn w_R)).1 = u_end then
              revPathWt R s_R u_end *
                ∑ s : Fin 5, ∑ w_old : Fin j → Bool,
                  if (wordAff s (List.ofFn w_old)).1 = s_R ∧
                     idealAdmits x z_minus z_plus s
                       (List.ofFn (finAppendEquiv R j (w_R, w_old))) u then
                    revPathWt j s s_R * revTermReward s *
                      wordResDist qStar (R + j) s
                        (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.1
                        (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.2 a₀
                  else 0
            else 0 := by
      intro a₀
      unfold idealAgeMeasure
      -- Partition by `u_end = (wordAff s (ofFn w)).1`
      have hpart : ∀ s : Fin 5, ∀ w : Fin (R + j) → Bool,
          (if idealAdmits x z_minus z_plus s (List.ofFn w) u then
            ((1 : ℝ) / (5 * (2 : ℝ) ^ (R + j))) *
              wordResDist qStar (R + j) s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a₀
          else 0) =
          ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
            if (wordAff s (List.ofFn w)).1 = u_end then
              revPathWt (R + j) s u_end *
                (if idealAdmits x z_minus z_plus s (List.ofFn w) u then
                  revTermReward s *
                    wordResDist qStar (R + j) s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a₀
                else 0)
            else 0 := by
        intro s w
        rw [Finset.sum_eq_single (wordAff s (List.ofFn w)).1]
        · simp only [↓reduceIte]
          split_ifs
          · unfold revPathWt revTermReward
            have hpu : (piNum (wordAff s (List.ofFn w)).1 : ℝ) ≠ 0 := (piNum_pos_real _).ne'
            have hps : (piNum s : ℝ) ≠ 0 := (piNum_pos_real _).ne'
            field_simp [hpu, hps]
            ring
          · ring
        · intro u_end _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hpart]
      -- Swap `u_end` to outer sum and apply `revWordProb_split R j u_end`
      trans (∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
          ∑ s : Fin 5, ∑ w : Fin (R + j) → Bool,
            if (wordAff s (List.ofFn w)).1 = u_end then
              revPathWt (R + j) s u_end *
                (if idealAdmits x z_minus z_plus s (List.ofFn w) u then
                  revTermReward s *
                    wordResDist qStar (R + j) s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a₀
                else 0)
            else 0)
      · trans (∑ s : Fin 5, ∑ u_end : Fin 5, ∑ w : Fin (R + j) → Bool,
            ((piNum u_end : ℝ) / 15) *
              if (wordAff s (List.ofFn w)).1 = u_end then
                revPathWt (R + j) s u_end *
                  (if idealAdmits x z_minus z_plus s (List.ofFn w) u then
                    revTermReward s *
                      wordResDist qStar (R + j) s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a₀
                  else 0)
              else 0)
        · apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u_end _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum]
      · apply Finset.sum_congr rfl; intro u_end _
        congr 1
        rw [revWordProb_split R j u_end]
        apply Finset.sum_congr rfl; intro s_R _
        apply Finset.sum_congr rfl; intro w_R _
        split_ifs
        · congr 1
          apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr rfl; intro w_old _
          by_cases hs : (wordAff s (List.ofFn w_old)).1 = s_R
          · by_cases ha : idealAdmits x z_minus z_plus s (List.ofFn (finAppendEquiv R j (w_R, w_old))) u
            · simp only [eq_true hs, eq_true ha, and_self, ↓reduceIte]; ring
            · simp only [eq_true hs, eq_false ha, and_false, ↓reduceIte, mul_zero]
          · simp only [eq_false hs, false_and, ↓reduceIte]
        · rfl
    -- Rewrite `coarseAge j a₀` on the exact same nested sum structure using `wordResDist_eq_pointMass_of_dvd_suffix`
    have hrew_coarse : ∀ a₀ : ZMod qStar,
        coarseAge j a₀ =
        ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
          ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
            if (wordAff s_R (List.ofFn w_R)).1 = u_end then
              revPathWt R s_R u_end *
                ∑ s : Fin 5, ∑ w_old : Fin j → Bool,
                  if (wordAff s (List.ofFn w_old)).1 = s_R ∧
                     qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1 ∧
                     earlyBarrier x s_R (List.ofFn w_R) u ∧
                     Real.log (z_minus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R) <
                       revSuffixSlope s (List.ofFn w_old) ∧
                     revSuffixSlope s (List.ofFn w_old) ≤
                       Real.log (z_plus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R) then
                    revPathWt j s s_R * revTermReward s *
                      wordResDist qStar (R + j) s
                        (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.1
                        (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.2 a₀
                  else 0
            else 0 := by
      intro a₀
      dsimp only [coarseAge]
      apply Finset.sum_congr rfl; intro u_end _
      congr 1
      apply Finset.sum_congr rfl; intro s_R _
      apply Finset.sum_congr rfl; intro w_R _
      by_cases hu_end : (wordAff s_R (List.ofFn w_R)).1 = u_end
      · simp only [eq_true hu_end, true_and, ↓reduceIte]
        by_cases hqd : qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1
        · by_cases heb : earlyBarrier x s_R (List.ofFn w_R) u
          · simp only [eq_true hqd, eq_true heb, true_and]
            by_cases hres : revSuffixRes qStar R (wordAff s_R (List.ofFn w_R)).2.2 = a₀
            · simp only [eq_true hres, ↓reduceIte]
              congr 1
              apply Finset.sum_congr rfl; intro s _
              apply Finset.sum_congr rfl; intro w_old _
              by_cases hs : (wordAff s (List.ofFn w_old)).1 = s_R
              · simp only [eq_true hs, true_and]
                split_ifs
                · have hres_eq :
                      wordResDist qStar (R + j) s
                        (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.1
                        (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.2 a₀ = 1 := by
                    rw [list_ofFn_finAppendEquiv,
                      (wordAff_append s (List.ofFn w_R) (List.ofFn w_old)).2,
                      wordAff_append_B s (List.ofFn w_R) (List.ofFn w_old),
                      List.length_ofFn, hs]
                    rw [wordResDist_eq_pointMass_of_dvd_suffix (stageQStar_odd x) h5_qs R j s hqd a₀]
                    dsimp only [qStar] at hres ⊢
                    simp only [eq_true hres, ↓reduceIte]
                  rw [hres_eq, mul_one]
                · rfl
              · simp only [eq_false hs, false_and, ↓reduceIte]
            · simp only [eq_false hres, ↓reduceIte]
              symm
              rw [mul_eq_zero]
              right
              apply Finset.sum_eq_zero; intro s _
              apply Finset.sum_eq_zero; intro w_old _
              by_cases hs : (wordAff s (List.ofFn w_old)).1 = s_R
              · simp only [eq_true hs, true_and]
                split_ifs
                · have hres_eq :
                      wordResDist qStar (R + j) s
                        (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.1
                        (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.2 a₀ = 0 := by
                    rw [list_ofFn_finAppendEquiv,
                      (wordAff_append s (List.ofFn w_R) (List.ofFn w_old)).2,
                      wordAff_append_B s (List.ofFn w_R) (List.ofFn w_old),
                      List.length_ofFn, hs]
                    rw [wordResDist_eq_pointMass_of_dvd_suffix (stageQStar_odd x) h5_qs R j s hqd a₀]
                    dsimp only [qStar] at hres ⊢
                    simp only [eq_false hres, ↓reduceIte]
                  rw [hres_eq, mul_zero]
                · rfl
              · simp only [eq_false hs, false_and, ↓reduceIte]
          · simp only [eq_false heb, false_and, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero]
        · simp only [eq_false hqd, false_and, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      · simp only [eq_false hu_end, false_and, ↓reduceIte]
    -- Compare term-by-term inside `l1Dist` and sum over `a₀ : ZMod qStar` (`∑ wordResDist = 1`)
    unfold l1Dist
    simp_rw [hrew_ideal, hrew_coarse]
    have hdiff_le : ∀ a₀ : ZMod qStar,
        |(∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
            ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
              if (wordAff s_R (List.ofFn w_R)).1 = u_end then
                revPathWt R s_R u_end *
                  ∑ s : Fin 5, ∑ w_old : Fin j → Bool,
                    if (wordAff s (List.ofFn w_old)).1 = s_R ∧
                       idealAdmits x z_minus z_plus s
                         (List.ofFn (finAppendEquiv R j (w_R, w_old))) u then
                      revPathWt j s s_R * revTermReward s *
                        wordResDist qStar (R + j) s
                          (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.1
                          (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.2 a₀
                    else 0
              else 0) -
         (∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
            ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
              if (wordAff s_R (List.ofFn w_R)).1 = u_end then
                revPathWt R s_R u_end *
                  ∑ s : Fin 5, ∑ w_old : Fin j → Bool,
                    if (wordAff s (List.ofFn w_old)).1 = s_R ∧
                       qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1 ∧
                       earlyBarrier x s_R (List.ofFn w_R) u ∧
                       Real.log (z_minus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R) <
                         revSuffixSlope s (List.ofFn w_old) ∧
                       revSuffixSlope s (List.ofFn w_old) ≤
                         Real.log (z_plus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R) then
                      revPathWt j s s_R * revTermReward s *
                        wordResDist qStar (R + j) s
                          (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.1
                          (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.2 a₀
                    else 0
              else 0)| ≤
        ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
          ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
            if (wordAff s_R (List.ofFn w_R)).1 = u_end then
              revPathWt R s_R u_end *
                ∑ s : Fin 5, ∑ w_old : Fin j → Bool,
                  if (wordAff s (List.ofFn w_old)).1 = s_R ∧
                     (¬ (qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1) ∨
                      ∃ i ∈ Finset.Ioc R (R + j),
                        (i : ℝ) * Real.log 2 -
                          Real.log ((wordAff
                            (wordAff s (List.drop i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).1
                            (List.take i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).2.1 : ℝ) ≤
                          Real.log 2) then
                    revPathWt j s s_R * revTermReward s *
                      wordResDist qStar (R + j) s
                        (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.1
                        (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.2 a₀
                  else 0
            else 0 := by
      intro a₀
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u_end _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (by have := piNum_pos_real u_end; positivity)]
      apply mul_le_mul_of_nonneg_left _ (by have := piNum_pos_real u_end; positivity)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s_R _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w_R _ => ?_)
      by_cases hu_end : (wordAff s_R (List.ofFn w_R)).1 = u_end
      · simp only [eq_true hu_end, ↓reduceIte]
        rw [← mul_sub, abs_mul, abs_of_nonneg (revPathWt_nonneg R s_R u_end)]
        apply mul_le_mul_of_nonneg_left _ (revPathWt_nonneg R s_R u_end)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w_old _ => ?_)
        by_cases hs : (wordAff s (List.ofFn w_old)).1 = s_R
        · simp only [eq_true hs, true_and]
          set wt := revPathWt j s s_R * revTermReward s *
            wordResDist qStar (R + j) s
              (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.1
              (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.2 a₀
          have hwt_nn : 0 ≤ wt := mul_nonneg
            (mul_nonneg (revPathWt_nonneg j s s_R) (by linarith [(revTermReward_bounds s).1]))
            (wordResDist_nonneg _ _ _ _ _ _)
          have hsplit_adm := idealAdmits_split_iff x z_minus z_plus u hx_pos hu_pos hzm_pos hzp_pos
            R j s w_R w_old
          dsimp only at hsplit_adm
          rw [hs] at hsplit_adm
          by_cases hbad : ¬ (qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1) ∨
              ∃ i ∈ Finset.Ioc R (R + j),
                (i : ℝ) * Real.log 2 -
                  Real.log ((wordAff
                    (wordAff s (List.drop i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).1
                    (List.take i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).2.1 : ℝ) ≤
                  Real.log 2
          · simp only [eq_true hbad, ↓reduceIte]
            split_ifs
            · rw [sub_self, abs_zero]; exact hwt_nn
            · rw [sub_zero, abs_of_nonneg hwt_nn]
            · rw [zero_sub, abs_neg, abs_of_nonneg hwt_nn]
            · rw [sub_self, abs_zero]; exact hwt_nn
          · simp only [eq_false hbad, ↓reduceIte]
            push Not at hbad
            have hlate : ∀ i ∈ Finset.Ioc R (R + j),
                x < idealVal s (List.ofFn (finAppendEquiv R j (w_R, w_old))) i (x * u) := by
              intro i hi
              have hS := hbad.2 i hi
              unfold idealVal
              set D_i := (wordAff
                (wordAff s (List.drop i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).1
                (List.take i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).2.1
              have hDi_pos : (0 : ℝ) < (D_i : ℝ) := Nat.cast_pos.mpr (wordAff_A_pos _ _)
              have hlt_exp : (2 : ℝ) < (2 : ℝ) ^ i / (D_i : ℝ) := by
                have h1 : Real.log 2 < Real.log ((2 : ℝ) ^ i / (D_i : ℝ)) := by
                  rw [Real.log_div (by positivity) hDi_pos.ne', Real.log_pow]
                  exact hS
                have h2 := Real.exp_lt_exp.mpr h1
                rwa [Real.exp_log (by norm_num), Real.exp_log (by positivity)] at h2
              have hmul : (1 : ℝ) < u * ((2 : ℝ) ^ i / (D_i : ℝ)) := by
                have : (1 : ℝ) = (1 / 2 : ℝ) * 2 := by norm_num
                calc (1 : ℝ) = (1 / 2 : ℝ) * 2 := this
                  _ < u * ((2 : ℝ) ^ i / (D_i : ℝ)) := by nlinarith
              calc x = x * 1 := (mul_one x).symm
                _ < x * (u * ((2 : ℝ) ^ i / (D_i : ℝ))) := mul_lt_mul_of_pos_left hmul hx_pos
                _ = x * u * (2 : ℝ) ^ i / (D_i : ℝ) := by ring
            have heqv :
                idealAdmits x z_minus z_plus s (List.ofFn (finAppendEquiv R j (w_R, w_old))) u ↔
                (qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1 ∧
                 earlyBarrier x s_R (List.ofFn w_R) u ∧
                 Real.log (z_minus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R) <
                   revSuffixSlope s (List.ofFn w_old) ∧
                 revSuffixSlope s (List.ofFn w_old) ≤
                   Real.log (z_plus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R)) := by
              rw [hsplit_adm]
              tauto
            by_cases hcond : qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1 ∧
                earlyBarrier x s_R (List.ofFn w_R) u ∧
                Real.log (z_minus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R) <
                  revSuffixSlope s (List.ofFn w_old) ∧
                revSuffixSlope s (List.ofFn w_old) ≤
                  Real.log (z_plus / (x * u)) - revSuffixSlope s_R (List.ofFn w_R)
            · simp only [eq_true hcond, eq_true (heqv.mpr hcond), ↓reduceIte, sub_self, abs_zero, le_rfl]
            · simp only [eq_false hcond, eq_false (mt heqv.mp hcond), ↓reduceIte, sub_self, abs_zero, le_rfl]
        · simp only [eq_false hs, false_and, ↓reduceIte, sub_self, abs_zero, le_rfl]
      · simp only [eq_false hu_end, ↓reduceIte, sub_self, abs_zero, le_rfl]
    refine (Finset.sum_le_sum (fun a₀ _ => hdiff_le a₀)).trans ?_
    -- Sum `wordResDist` over `a₀ : ZMod qStar` (`= 1`), then bound `revTermReward s ≤ 3`
    have hsum_a :
        (∑ a₀ : ZMod qStar, ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
          ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
            if (wordAff s_R (List.ofFn w_R)).1 = u_end then
              revPathWt R s_R u_end *
                ∑ s : Fin 5, ∑ w_old : Fin j → Bool,
                  if (wordAff s (List.ofFn w_old)).1 = s_R ∧
                     (¬ (qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1) ∨
                      ∃ i ∈ Finset.Ioc R (R + j),
                        (i : ℝ) * Real.log 2 -
                          Real.log ((wordAff
                            (wordAff s (List.drop i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).1
                            (List.take i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).2.1 : ℝ) ≤
                          Real.log 2) then
                    revPathWt j s s_R * revTermReward s *
                      wordResDist qStar (R + j) s
                        (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.1
                        (wordAff s (List.ofFn (finAppendEquiv R j (w_R, w_old)))).2.2 a₀
                  else 0
            else 0) =
        ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
          ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
            if (wordAff s_R (List.ofFn w_R)).1 = u_end then
              revPathWt R s_R u_end *
                ∑ s : Fin 5, ∑ w_old : Fin j → Bool,
                  if (wordAff s (List.ofFn w_old)).1 = s_R ∧
                     (¬ (qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1) ∨
                      ∃ i ∈ Finset.Ioc R (R + j),
                        (i : ℝ) * Real.log 2 -
                          Real.log ((wordAff
                            (wordAff s (List.drop i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).1
                            (List.take i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).2.1 : ℝ) ≤
                          Real.log 2) then
                    revPathWt j s s_R * revTermReward s
                  else 0
            else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u_end _
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s_R _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w_R _
      by_cases hu_end : (wordAff s_R (List.ofFn w_R)).1 = u_end
      · simp only [eq_true hu_end, ↓reduceIte]
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w_old _
        split_ifs
        · rw [← Finset.mul_sum, wordResDist_sum_eq_one h5_qs, mul_one]
        · simp
      · simp only [eq_false hu_end, ↓reduceIte, Finset.sum_const_zero]
    rw [hsum_a]
    -- Bound by `3 * Pr(¬ qStar ∣ D_R) + 3 * Pr(late barrier fails)`
    have hpi1 : (∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15)) = 1 := by
      simp [Fin.sum_univ_five, piNum]; norm_num
    have hper_u : ∀ u_end : Fin 5,
        (∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
          if (wordAff s_R (List.ofFn w_R)).1 = u_end then
            revPathWt R s_R u_end *
              ∑ s : Fin 5, ∑ w_old : Fin j → Bool,
                if (wordAff s (List.ofFn w_old)).1 = s_R ∧
                   (¬ (qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1) ∨
                    ∃ i ∈ Finset.Ioc R (R + j),
                      (i : ℝ) * Real.log 2 -
                        Real.log ((wordAff
                          (wordAff s (List.drop i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).1
                          (List.take i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).2.1 : ℝ) ≤
                        Real.log 2) then
                  revPathWt j s s_R * revTermReward s
                else 0
          else 0) ≤
        9 * Real.exp (-(R : ℝ) / 207360000) +
        (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000) := by
      intro u_end
      have hsplit_or :
          (∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
            if (wordAff s_R (List.ofFn w_R)).1 = u_end then
              revPathWt R s_R u_end *
                ∑ s : Fin 5, ∑ w_old : Fin j → Bool,
                  if (wordAff s (List.ofFn w_old)).1 = s_R ∧
                     (¬ (qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1) ∨
                      ∃ i ∈ Finset.Ioc R (R + j),
                        (i : ℝ) * Real.log 2 -
                          Real.log ((wordAff
                            (wordAff s (List.drop i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).1
                            (List.take i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).2.1 : ℝ) ≤
                          Real.log 2) then
                    revPathWt j s s_R * revTermReward s
                  else 0
            else 0) ≤
          3 * (∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
            if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
               ¬ (qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1) then
              revPathWt R s_R u_end
            else 0) +
          3 * (∑ s : Fin 5, ∑ w : Fin (R + j) → Bool,
            if (wordAff s (List.ofFn w)).1 = u_end ∧
               ∃ i ∈ Finset.Ioc R (R + j),
                 (i : ℝ) * Real.log 2 -
                   Real.log ((wordAff (wordAff s (List.drop i (List.ofFn w))).1
                     (List.take i (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2 then
              revPathWt (R + j) s u_end
            else 0) := by
        -- Rewrite the second term via `revWordProb_split R j u_end`
        have hsec :
            (∑ s : Fin 5, ∑ w : Fin (R + j) → Bool,
              if (wordAff s (List.ofFn w)).1 = u_end ∧
                 ∃ i ∈ Finset.Ioc R (R + j),
                   (i : ℝ) * Real.log 2 -
                     Real.log ((wordAff (wordAff s (List.drop i (List.ofFn w))).1
                       (List.take i (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2 then
                revPathWt (R + j) s u_end
              else 0) =
            ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
              if (wordAff s_R (List.ofFn w_R)).1 = u_end then
                revPathWt R s_R u_end *
                  ∑ s : Fin 5, ∑ w_old : Fin j → Bool,
                    if (wordAff s (List.ofFn w_old)).1 = s_R ∧
                       ∃ i ∈ Finset.Ioc R (R + j),
                         (i : ℝ) * Real.log 2 -
                           Real.log ((wordAff
                             (wordAff s (List.drop i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).1
                             (List.take i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).2.1 : ℝ) ≤
                           Real.log 2 then
                      revPathWt j s s_R
                    else 0
              else 0 := by
          trans (∑ s : Fin 5, ∑ w : Fin (R + j) → Bool,
              if (wordAff s (List.ofFn w)).1 = u_end then
                revPathWt (R + j) s u_end *
                  (if ∃ i ∈ Finset.Ioc R (R + j),
                     (i : ℝ) * Real.log 2 -
                       Real.log ((wordAff (wordAff s (List.drop i (List.ofFn w))).1
                         (List.take i (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2 then (1 : ℝ) else 0)
              else 0)
          · apply Finset.sum_congr rfl; intro s _
            apply Finset.sum_congr rfl; intro w _
            by_cases hu : (wordAff s (List.ofFn w)).1 = u_end
            · simp only [eq_true hu, true_and, ↓reduceIte]; split_ifs <;> ring
            · simp only [eq_false hu, false_and, ↓reduceIte]
          · rw [revWordProb_split R j u_end]
            apply Finset.sum_congr rfl; intro s_R _
            apply Finset.sum_congr rfl; intro w_R _
            split_ifs
            · congr 1
              apply Finset.sum_congr rfl; intro s _
              apply Finset.sum_congr rfl; intro w_old _
              by_cases hs : (wordAff s (List.ofFn w_old)).1 = s_R
              · simp only [eq_true hs, true_and, ↓reduceIte]; split_ifs <;> ring
              · simp only [eq_false hs, false_and, ↓reduceIte]
            · rfl
        -- Rewrite the first term by inserting `revPath_prob_sum_eq_one j s_R`
        have hfir :
            (∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
              if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
                 ¬ (qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1) then
                revPathWt R s_R u_end
              else 0) =
            ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
              if (wordAff s_R (List.ofFn w_R)).1 = u_end then
                revPathWt R s_R u_end *
                  ∑ s : Fin 5, ∑ w_old : Fin j → Bool,
                    if (wordAff s (List.ofFn w_old)).1 = s_R ∧
                       ¬ (qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1) then
                      revPathWt j s s_R
                    else 0
              else 0 := by
          apply Finset.sum_congr rfl; intro s_R _
          apply Finset.sum_congr rfl; intro w_R _
          by_cases hu : (wordAff s_R (List.ofFn w_R)).1 = u_end
          · by_cases hnd : ¬ (qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1)
            · simp only [eq_true hu, eq_true hnd, and_self, and_true, ↓reduceIte]
              rw [revPathWt_sum_eq_one j s_R, mul_one]
            · simp only [eq_true hu, eq_false hnd, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero]
          · simp only [eq_false hu, false_and, ↓reduceIte]
        rw [hfir, hsec, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro s_R _
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro w_R _
        by_cases hu : (wordAff s_R (List.ofFn w_R)).1 = u_end
        · simp only [eq_true hu, ↓reduceIte]
          rw [← mul_assoc, ← mul_assoc, mul_comm (3 : ℝ) (revPathWt R s_R u_end),
            mul_assoc, mul_assoc, ← mul_add]
          apply mul_le_mul_of_nonneg_left _ (revPathWt_nonneg R s_R u_end)
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro s _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro w_old _
          have hwt_nn := revPathWt_nonneg j s s_R
          have htr_le := (revTermReward_bounds s).2
          by_cases hs : (wordAff s (List.ofFn w_old)).1 = s_R
          · simp only [eq_true hs, true_and]
            split_ifs with h1 h2 h3 <;> try (nlinarith)
            · exfalso; exact h1.elim (fun hn => hn h2) h3
          · simp only [eq_false hs, false_and, ↓reduceIte]; linarith
        · simp only [eq_false hu, ↓reduceIte]; linarith
      have hq_tail := rev_qstar_not_dvd_tail x hx u_end
      have hlate_tail := rev_late_barrier_tail (R + j) R hR_ge u_end
      linarith
    calc
      (∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
          ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
            if (wordAff s_R (List.ofFn w_R)).1 = u_end then
              revPathWt R s_R u_end *
                ∑ s : Fin 5, ∑ w_old : Fin j → Bool,
                  if (wordAff s (List.ofFn w_old)).1 = s_R ∧
                     (¬ (qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1) ∨
                      ∃ i ∈ Finset.Ioc R (R + j),
                        (i : ℝ) * Real.log 2 -
                          Real.log ((wordAff
                            (wordAff s (List.drop i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).1
                            (List.take i (List.ofFn (finAppendEquiv R j (w_R, w_old))))).2.1 : ℝ) ≤
                          Real.log 2) then
                    revPathWt j s s_R * revTermReward s
                  else 0
            else 0)
          ≤ ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
              (9 * Real.exp (-(R : ℝ) / 207360000) +
                (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000)) :=
            Finset.sum_le_sum (fun u_end _ =>
              mul_le_mul_of_nonneg_left (hper_u u_end) (by have := piNum_pos_real u_end; positivity))
      _ = (∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15)) *
            (9 * Real.exp (-(R : ℝ) / 207360000) +
              (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000)) := by rw [Finset.sum_mul]
      _ = 9 * Real.exp (-(R : ℝ) / 207360000) +
            (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000) := by rw [hpi1, one_mul]
  -- Combine across ages `j ∈ Icc 1 (K - R)`
  rw [hmarg_eq, hcoarse_eq]
  have hsm := l1Dist_smul (c := 1 / Z) (by positivity)
    (fun a₀ => ∑ j ∈ Finset.Icc 1 (K - R), idealAgeMeasure qStar x z_minus z_plus (R + j) u a₀)
    (fun a₀ => ∑ j ∈ Finset.Icc 1 (K - R), coarseAge j a₀)
  change l1Dist (fun a₀ => (1 / Z) * _) (fun a₀ => (1 / Z) * _) ≤ _
  rw [hsm]
  have hsum_l1 := l1Dist_sum_le (Finset.Icc 1 (K - R))
    (fun j a₀ => idealAgeMeasure qStar x z_minus z_plus (R + j) u a₀) coarseAge
  have hbound_sum :
      (∑ j ∈ Finset.Icc 1 (K - R),
        l1Dist (idealAgeMeasure qStar x z_minus z_plus (R + j) u) (coarseAge j)) ≤
      (K : ℝ) * (9 * Real.exp (-(R : ℝ) / 207360000) +
        (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000)) := by
    calc
      (∑ j ∈ Finset.Icc 1 (K - R),
          l1Dist (idealAgeMeasure qStar x z_minus z_plus (R + j) u) (coarseAge j))
          ≤ ∑ _j ∈ Finset.Icc 1 (K - R),
              (9 * Real.exp (-(R : ℝ) / 207360000) +
                (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000)) :=
            Finset.sum_le_sum hage_bound
      _ = ((K - R : ℕ) : ℝ) * (9 * Real.exp (-(R : ℝ) / 207360000) +
            (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000)) := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (9 * Real.exp (-(R : ℝ) / 207360000) +
            (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le K R) (by positivity)
  have hfinal := mul_le_mul_of_nonneg_left (hsum_l1.trans hbound_sum) (by positivity : (0 : ℝ) ≤ 1 / Z)
  have hrew : (1 / Z) * ((K : ℝ) * (9 * Real.exp (-(R : ℝ) / 207360000) +
      (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000))) =
      (K : ℝ) / Z * (9 * Real.exp (-(R : ℝ) / 207360000) +
      (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000)) := by ring
  linarith

/-! ## 2. Wide-Window Coarse Occupation Stabilization -/

lemma slopeDrift_lt_one : slopeDrift < 1 := by
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold slopeDrift
  have hlt : (2 ^ 30 : ℝ) / (3 ^ 8 * 5 ^ 5 * 7) < (2 : ℝ) ^ (30 : ℕ) := by
    rw [div_lt_iff₀ (by positivity)]
    have hgt : (1 : ℝ) < 3 ^ 8 * 5 ^ 5 * 7 := by norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (30 : ℕ) by positivity]
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- General wide-band occupation approximation for the reversed 5-state chain:
    if `(A / μ, B / μ]` lies strictly inside `[1, M]` with buffer `Δ` (`μ * Δ ≥ 168`), then
    `|occReward A B M s_R - (B - A) / μ| ≤ 12 * Δ + 170 + 6 * M * exp(-(μ Δ / 2)^2 / (32400 * M))`. -/
theorem wide_occReward_approx (A B Δ : ℝ) (M : ℕ) (hM : 1 ≤ M) (s_R : Fin 5)
    (hAB : A ≤ B) (hΔ : 1 ≤ Δ) (hbuf : 168 ≤ slopeDrift * Δ)
    (hlo : Δ + 1 ≤ A / slopeDrift) (hhi : B / slopeDrift + Δ + 1 ≤ (M : ℝ)) :
    |occReward A B M s_R - (B - A) / slopeDrift| ≤
      12 * Δ + 170 + 6 * (M : ℝ) * Real.exp (-((slopeDrift * Δ / 2) ^ 2) / (32400 * (M : ℝ))) := by
  classical
  have hmu_pos : 0 < slopeDrift := lt_trans (by norm_num) slopeDrift_gt_one_sixtieth
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set jLo : ℝ := A / slopeDrift
  set jHi : ℝ := B / slopeDrift
  set ε_tail : ℝ := 6 * Real.exp (-((slopeDrift * Δ / 2) ^ 2) / (32400 * (M : ℝ)))
  -- Single-step occupation term `E_rev[1_{S_j ∈ (A, B]} * h(s_j) | s_R]`
  let term : ℕ → ℝ := fun j =>
    ∑ s : Fin 5, ∑ w : Fin j → Bool,
      if (wordAff s (List.ofFn w)).1 = s_R ∧
         A < revSuffixSlope s (List.ofFn w) ∧ revSuffixSlope s (List.ofFn w) ≤ B then
        revPathWt j s s_R * revTermReward s
      else 0
  let detInd : ℕ → ℝ := fun j =>
    if jLo < (j : ℝ) ∧ (j : ℝ) ≤ jHi then 1 else 0
  -- Bound `term j ∈ [0, 3]` for all `j`
  have hterm_bounds : ∀ j : ℕ, 0 ≤ term j ∧ term j ≤ 3 := by
    intro j
    constructor
    · apply Finset.sum_nonneg; intro s _
      apply Finset.sum_nonneg; intro w _
      split_ifs
      · exact mul_nonneg (revPathWt_nonneg j s s_R) (by linarith [(revTermReward_bounds s).1])
      · exact le_rfl
    · calc
        term j ≤ ∑ s : Fin 5, ∑ w : Fin j → Bool,
            if (wordAff s (List.ofFn w)).1 = s_R then revPathWt j s s_R * 3 else 0 := by
              apply Finset.sum_le_sum; intro s _
              apply Finset.sum_le_sum; intro w _
              by_cases hu : (wordAff s (List.ofFn w)).1 = s_R
              · simp only [eq_true hu, true_and, ↓reduceIte]
                split_ifs
                · exact mul_le_mul_of_nonneg_left (revTermReward_bounds s).2 (revPathWt_nonneg j s s_R)
                · exact mul_nonneg (revPathWt_nonneg j s s_R) (by norm_num)
              · simp only [eq_false hu, false_and, ↓reduceIte, le_rfl]
        _ = (∑ s : Fin 5, ∑ w : Fin j → Bool,
              if (wordAff s (List.ofFn w)).1 = s_R then revPathWt j s s_R else 0) * 3 := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro s _
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro w _
              split_ifs <;> ring
        _ = 3 := by rw [revPathWt_sum_eq_one j s_R, one_mul]
  -- Azuma deviation probability for any `j ∈ Icc 1 M`
  have hdev_tail : ∀ j ∈ Finset.Icc 1 M,
      (∑ s : Fin 5, ∑ w : Fin j → Bool,
        if (wordAff s (List.ofFn w)).1 = s_R ∧
           slopeDrift * Δ ≤ |revSuffixSlope s (List.ofFn w) - (j : ℝ) * slopeDrift| then
          revPathWt j s s_R
        else 0) ≤
      2 * Real.exp (-((slopeDrift * Δ / 2) ^ 2) / (32400 * (M : ℝ))) := by
    intro j hj
    have hj_mem := Finset.mem_Icc.mp hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hj_leM : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj_mem.2
    have hv_nn : 0 ≤ slopeDrift * Δ / 2 := by positivity
    have hts := rev_slope_two_sided_tail j hj_mem.1 s_R hv_nn
    have hmon :
        (∑ s : Fin 5, ∑ w : Fin j → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R ∧
             slopeDrift * Δ ≤ |revSuffixSlope s (List.ofFn w) - (j : ℝ) * slopeDrift| then
            revPathWt j s s_R
          else 0) ≤
        (∑ s : Fin 5, ∑ w : Fin j → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R ∧
             slopeDrift * Δ / 2 + 84 ≤
               |((j : ℝ) * Real.log 2 - Real.log ((wordAff s (List.ofFn w)).2.1 : ℝ)) -
                 (j : ℝ) * slopeDrift| then
            revPathWt j s s_R
          else 0) := by
      apply Finset.sum_le_sum; intro s _
      apply Finset.sum_le_sum; intro w _
      unfold revSuffixSlope
      rw [List.length_ofFn]
      by_cases hu : (wordAff s (List.ofFn w)).1 = s_R
      · by_cases h1 : slopeDrift * Δ ≤
            |((j : ℝ) * Real.log 2 - Real.log ((wordAff s (List.ofFn w)).2.1 : ℝ)) -
              (j : ℝ) * slopeDrift|
        · have h2 : slopeDrift * Δ / 2 + 84 ≤
              |((j : ℝ) * Real.log 2 - Real.log ((wordAff s (List.ofFn w)).2.1 : ℝ)) -
                (j : ℝ) * slopeDrift| := by linarith
          simp only [eq_true hu, eq_true h1, eq_true h2, and_self, ↓reduceIte, le_rfl]
        · simp only [eq_true hu, eq_false h1, and_false, ↓reduceIte]
          split_ifs
          · exact revPathWt_nonneg j s s_R
          · exact le_rfl
      · simp only [eq_false hu, false_and, ↓reduceIte, le_rfl]
    have hexp_mono :
        Real.exp (-((slopeDrift * Δ / 2) ^ 2) / (32400 * (j : ℝ))) ≤
        Real.exp (-((slopeDrift * Δ / 2) ^ 2) / (32400 * (M : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hnum_nn : 0 ≤ (slopeDrift * Δ / 2) ^ 2 := by positivity
      have hdiv : ((slopeDrift * Δ / 2) ^ 2) / (32400 * (M : ℝ)) ≤
          ((slopeDrift * Δ / 2) ^ 2) / (32400 * (j : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nn (by positivity) (by nlinarith)
      rw [neg_div, neg_div]
      linarith
    exact (hmon.trans hts).trans (mul_le_mul_of_nonneg_left hexp_mono (by norm_num))
  -- Pointwise error bound at each `j ∈ Icc 1 M`
  let isBnd : ℕ → Prop := fun j =>
    |(j : ℝ) - jLo| < Δ ∨ |(j : ℝ) - jHi| < Δ
  have hpt : ∀ j ∈ Finset.Icc 1 M,
      |term j - detInd j| ≤
        (if isBnd j then (3 : ℝ) else 0) + 6 * (96 / 100 : ℝ) ^ j + ε_tail := by
    intro j hj
    by_cases hb : isBnd j
    · simp only [eq_true hb, ↓reduceIte]
      have htb := hterm_bounds j
      have hd : 0 ≤ detInd j ∧ detInd j ≤ 1 := by
        dsimp only [detInd]; split_ifs <;> norm_num
      have habs : |term j - detInd j| ≤ 3 := by
        rw [abs_le]; constructor <;> linarith
      have hmix_nn : 0 ≤ 6 * (96 / 100 : ℝ) ^ j := by positivity
      have hε_nn : 0 ≤ ε_tail := by positivity
      linarith
    · simp only [eq_false hb, ↓reduceIte, zero_add]
      have hnb : Δ ≤ |(j : ℝ) - jLo| ∧ Δ ≤ |(j : ℝ) - jHi| := by
        dsimp only [isBnd] at hb
        push Not at hb
        exact hb
      by_cases hint : jLo < (j : ℝ) ∧ (j : ℝ) ≤ jHi
      · -- Interior index: `jLo + Δ ≤ j ≤ jHi - Δ`
        have hj_lo : jLo + Δ ≤ (j : ℝ) := by
          have := hnb.1
          rw [abs_of_nonneg (by linarith)] at this
          linarith
        have hj_hi : (j : ℝ) ≤ jHi - Δ := by
          have := hnb.2
          rw [abs_of_nonpos (by linarith)] at this
          linarith
        have hdet1 : detInd j = 1 := by dsimp only [detInd]; simp [hint]
        rw [hdet1]
        have hdiff_exp : |term j - revStateExpect j s_R revTermReward| ≤ ε_tail := by
          have hsub : revStateExpect j s_R revTermReward - term j =
              ∑ s : Fin 5, ∑ w : Fin j → Bool,
                if (wordAff s (List.ofFn w)).1 = s_R ∧
                   ¬ (A < revSuffixSlope s (List.ofFn w) ∧ revSuffixSlope s (List.ofFn w) ≤ B) then
                  revPathWt j s s_R * revTermReward s
                else 0 := by
            unfold revStateExpect
            dsimp only [term]
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro s _
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro w _
            by_cases hu : (wordAff s (List.ofFn w)).1 = s_R
            · simp only [eq_true hu, true_and, ↓reduceIte]
              split_ifs <;> ring
            · simp only [eq_false hu, false_and, ↓reduceIte, sub_self]
          have hnn : 0 ≤ revStateExpect j s_R revTermReward - term j := by
            rw [hsub]
            apply Finset.sum_nonneg; intro s _
            apply Finset.sum_nonneg; intro w _
            split_ifs
            · exact mul_nonneg (revPathWt_nonneg j s s_R) (by linarith [(revTermReward_bounds s).1])
            · exact le_rfl
          rw [abs_sub_comm, abs_of_nonneg hnn, hsub]
          have hle3 :
              (∑ s : Fin 5, ∑ w : Fin j → Bool,
                if (wordAff s (List.ofFn w)).1 = s_R ∧
                   ¬ (A < revSuffixSlope s (List.ofFn w) ∧ revSuffixSlope s (List.ofFn w) ≤ B) then
                  revPathWt j s s_R * revTermReward s
                else 0) ≤
              3 * (∑ s : Fin 5, ∑ w : Fin j → Bool,
                if (wordAff s (List.ofFn w)).1 = s_R ∧
                   slopeDrift * Δ ≤ |revSuffixSlope s (List.ofFn w) - (j : ℝ) * slopeDrift| then
                  revPathWt j s s_R
                else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro s _
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro w _
            by_cases hu : (wordAff s (List.ofFn w)).1 = s_R
            · by_cases hout : ¬ (A < revSuffixSlope s (List.ofFn w) ∧ revSuffixSlope s (List.ofFn w) ≤ B)
              · have hdev : slopeDrift * Δ ≤
                    |revSuffixSlope s (List.ofFn w) - (j : ℝ) * slopeDrift| := by
                  have hA_le : A + slopeDrift * Δ ≤ (j : ℝ) * slopeDrift := by
                    have h1 := mul_le_mul_of_nonneg_right hj_lo hmu_pos.le
                    have h2 : jLo * slopeDrift = A := div_mul_cancel₀ A hmu_pos.ne'
                    linarith
                  have hB_ge : (j : ℝ) * slopeDrift + slopeDrift * Δ ≤ B := by
                    have h1 := mul_le_mul_of_nonneg_right hj_hi hmu_pos.le
                    have h2 : jHi * slopeDrift = B := div_mul_cancel₀ B hmu_pos.ne'
                    linarith
                  rw [not_and_or, not_lt, not_le] at hout
                  rcases hout with hlo' | hhi'
                  · exact le_trans (by linarith) (neg_le_abs _)
                  · exact le_trans (by linarith) (le_abs_self _)
                simp only [eq_true hu, eq_true hout, eq_true hdev, and_self, ↓reduceIte]
                have htr := (revTermReward_bounds s).2
                have hwt := revPathWt_nonneg j s s_R
                nlinarith
              · simp only [eq_true hu, eq_false hout, and_false, ↓reduceIte]
                split_ifs
                · have hwt := revPathWt_nonneg j s s_R; linarith
                · linarith
            · simp only [eq_false hu, false_and, ↓reduceIte]; linarith
          have ht := hdev_tail j hj
          dsimp only [ε_tail]
          linarith
        have hmix := rev_mixing_terminal_reward j s_R
        have htri := abs_sub_le (term j) (revStateExpect j s_R revTermReward) 1
        linarith
      · -- Exterior index: `j ≤ jLo - Δ` or `jHi + Δ ≤ j`
        have hdet0 : detInd j = 0 := by dsimp only [detInd]; simp [hint]
        rw [hdet0, sub_zero, abs_of_nonneg (hterm_bounds j).1]
        have hout_side : (j : ℝ) ≤ jLo - Δ ∨ jHi + Δ ≤ (j : ℝ) := by
          rw [not_and_or, not_lt, not_le] at hint
          rcases hint with h1 | h2
          · left
            have := hnb.1
            rw [abs_of_nonpos (by linarith)] at this
            linarith
          · right
            have := hnb.2
            rw [abs_of_nonneg (by linarith)] at this
            linarith
        have hle3 : term j ≤
            3 * (∑ s : Fin 5, ∑ w : Fin j → Bool,
              if (wordAff s (List.ofFn w)).1 = s_R ∧
                 slopeDrift * Δ ≤ |revSuffixSlope s (List.ofFn w) - (j : ℝ) * slopeDrift| then
                revPathWt j s s_R
              else 0) := by
          dsimp only [term]
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro s _
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro w _
          by_cases hu : (wordAff s (List.ofFn w)).1 = s_R
          · by_cases hin : A < revSuffixSlope s (List.ofFn w) ∧ revSuffixSlope s (List.ofFn w) ≤ B
            · have hdev : slopeDrift * Δ ≤
                  |revSuffixSlope s (List.ofFn w) - (j : ℝ) * slopeDrift| := by
                rcases hout_side with hlo' | hhi'
                · have h1 := mul_le_mul_of_nonneg_right hlo' hmu_pos.le
                  have h2 : jLo * slopeDrift = A := div_mul_cancel₀ A hmu_pos.ne'
                  exact le_trans (by linarith [hin.1]) (le_abs_self _)
                · have h1 := mul_le_mul_of_nonneg_right hhi' hmu_pos.le
                  have h2 : jHi * slopeDrift = B := div_mul_cancel₀ B hmu_pos.ne'
                  exact le_trans (by linarith [hin.2]) (neg_le_abs _)
              simp only [eq_true hu, eq_true hin, eq_true hdev, and_self, ↓reduceIte]
              have htr := (revTermReward_bounds s).2
              have hwt := revPathWt_nonneg j s s_R
              nlinarith
            · simp only [eq_true hu, eq_false hin, and_false, ↓reduceIte]
              split_ifs
              · have hwt := revPathWt_nonneg j s s_R; linarith
              · linarith
          · simp only [eq_false hu, false_and, ↓reduceIte]; linarith
        have ht := hdev_tail j hj
        have hmix_nn : 0 ≤ 6 * (96 / 100 : ℝ) ^ j := by positivity
        dsimp only [ε_tail]
        linarith
  -- Sum the three error components over `j ∈ Icc 1 M`
  have hcard_ball : ∀ c : ℝ, Δ + 1 ≤ c →
      (((Finset.Icc 1 M).filter (fun j : ℕ => |(j : ℝ) - c| < Δ)).card : ℝ) ≤ 2 * Δ + 1 := by
    intro c hc
    have hfl_le : (Nat.floor (c + Δ) : ℝ) ≤ c + Δ := Nat.floor_le (by linarith)
    have hfl_gt : c - Δ - 1 < (Nat.floor (c - Δ) : ℝ) := Nat.sub_one_lt_floor (c - Δ)
    have hmono : Nat.floor (c - Δ) ≤ Nat.floor (c + Δ) := Nat.floor_mono (by linarith)
    have hsub2 : (Finset.Icc 1 M).filter (fun j : ℕ => |(j : ℝ) - c| < Δ) ⊆
        Finset.Icc (Nat.floor (c - Δ) + 1) (Nat.floor (c + Δ)) := by
      intro j hj
      have hjf := (Finset.mem_filter.mp hj).2
      rw [abs_lt] at hjf
      refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor (by linarith)⟩
      have h1 : (Nat.floor (c - Δ) : ℝ) ≤ c - Δ := Nat.floor_le (by linarith)
      have h2 : (Nat.floor (c - Δ) : ℝ) < (j : ℝ) := by linarith
      have h3 : Nat.floor (c - Δ) < j := by exact_mod_cast h2
      omega
    have hc_le2 : ((Finset.Icc 1 M).filter (fun j : ℕ => |(j : ℝ) - c| < Δ)).card ≤
        Nat.floor (c + Δ) - Nat.floor (c - Δ) := by
      have h1 := Finset.card_le_card hsub2
      rw [Nat.card_Icc] at h1
      omega
    have hcast2 : ((Nat.floor (c + Δ) - Nat.floor (c - Δ) : ℕ) : ℝ) =
        (Nat.floor (c + Δ) : ℝ) - (Nat.floor (c - Δ) : ℝ) := by
      rw [Nat.cast_sub hmono]
    have hcardR2 : (((Finset.Icc 1 M).filter (fun j : ℕ => |(j : ℝ) - c| < Δ)).card : ℝ) ≤
        ((Nat.floor (c + Δ) - Nat.floor (c - Δ) : ℕ) : ℝ) := by exact_mod_cast hc_le2
    linarith
  have hbnd_sum :
      (∑ j ∈ Finset.Icc 1 M, if isBnd j then (3 : ℝ) else 0) ≤ 12 * Δ + 6 := by
    have hsub : (Finset.Icc 1 M).filter isBnd ⊆
        (Finset.Icc 1 M).filter (fun j : ℕ => |(j : ℝ) - jLo| < Δ) ∪
        (Finset.Icc 1 M).filter (fun j : ℕ => |(j : ℝ) - jHi| < Δ) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_union, isBnd] at hj ⊢
      rcases hj.2 with h1 | h2
      · exact Or.inl ⟨hj.1, h1⟩
      · exact Or.inr ⟨hj.1, h2⟩
    have hc : ((Finset.Icc 1 M).filter isBnd).card ≤
        ((Finset.Icc 1 M).filter (fun j : ℕ => |(j : ℝ) - jLo| < Δ)).card +
        ((Finset.Icc 1 M).filter (fun j : ℕ => |(j : ℝ) - jHi| < Δ)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hlo_c := hcard_ball jLo hlo
    have hhi_c := hcard_ball jHi (hlo.trans (div_le_div_of_nonneg_right hAB hmu_pos.le))
    have hcR : (((Finset.Icc 1 M).filter isBnd).card : ℝ) ≤ 4 * Δ + 2 := by
      have : (((Finset.Icc 1 M).filter isBnd).card : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j : ℕ => |(j : ℝ) - jLo| < Δ)).card : ℝ) +
          (((Finset.Icc 1 M).filter (fun j : ℕ => |(j : ℝ) - jHi| < Δ)).card : ℝ) := by exact_mod_cast hc
      linarith
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hmix_sum : (∑ j ∈ Finset.Icc 1 M, 6 * (96 / 100 : ℝ) ^ j) ≤ 150 := by
    rw [← Finset.mul_sum]
    have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := by
      intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    have h1 : (∑ j ∈ Finset.Icc 1 M, (96 / 100 : ℝ) ^ j) ≤
        ∑ j ∈ Finset.range (M + 1), (96 / 100 : ℝ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hgeo := ladder_geom_sum_le (96 / 100 : ℝ) (by norm_num) (by norm_num) (M + 1)
    norm_num at hgeo
    linarith
  -- Deterministic integer count `∑ j ∈ Icc 1 M, detInd j` vs `(B - A) / slopeDrift`
  have hdet_approx : |(∑ j ∈ Finset.Icc 1 M, detInd j) - (B - A) / slopeDrift| ≤ 2 := by
    have hjLo_le_jHi : jLo ≤ jHi := div_le_div_of_nonneg_right hAB hmu_pos.le
    have hset : (Finset.Icc 1 M).filter (fun j : ℕ => jLo < (j : ℝ) ∧ (j : ℝ) ≤ jHi) =
        Finset.Ioc (Nat.floor jLo) (Nat.floor jHi) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      have hjLo_ge1 : (1 : ℝ) ≤ jLo := by linarith
      have hjHi_leM : jHi ≤ (M : ℝ) := by linarith
      constructor
      · rintro ⟨_, h1, h2⟩
        refine ⟨?_, Nat.le_floor h2⟩
        have hfl : (Nat.floor jLo : ℝ) ≤ jLo := Nat.floor_le (by linarith)
        exact_mod_cast (lt_of_le_of_lt hfl h1)
      · rintro ⟨h1, h2⟩
        have hj_gt : jLo < (j : ℝ) := by
          have hfl : jLo < (Nat.floor jLo : ℝ) + 1 := Nat.lt_floor_add_one jLo
          have hj1 : (Nat.floor jLo : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h1
          linarith
        have hj_le : (j : ℝ) ≤ jHi :=
          (show (j : ℝ) ≤ (Nat.floor jHi : ℝ) by exact_mod_cast h2).trans (Nat.floor_le (by linarith))
        refine ⟨⟨?_, ?_⟩, hj_gt, hj_le⟩
        · exact_mod_cast (show (1 : ℝ) ≤ (j : ℝ) by linarith)
        · exact_mod_cast (hj_le.trans hjHi_leM)
    have hsum_det : (∑ j ∈ Finset.Icc 1 M, detInd j) =
        ((Nat.floor jHi - Nat.floor jLo : ℕ) : ℝ) := by
      dsimp only [detInd]
      rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
    rw [hsum_det]
    have hmono : Nat.floor jLo ≤ Nat.floor jHi :=
      Nat.floor_mono (div_le_div_of_nonneg_right hAB hmu_pos.le)
    rw [Nat.cast_sub hmono]
    have hfl_lo1 : (Nat.floor jLo : ℝ) ≤ jLo := Nat.floor_le (by linarith)
    have hfl_lo2 : jLo - 1 < (Nat.floor jLo : ℝ) := Nat.sub_one_lt_floor jLo
    have hfl_hi1 : (Nat.floor jHi : ℝ) ≤ jHi := Nat.floor_le (by linarith)
    have hfl_hi2 : jHi - 1 < (Nat.floor jHi : ℝ) := Nat.sub_one_lt_floor jHi
    have hsub_eq : (B - A) / slopeDrift = jHi - jLo := by dsimp only [jHi, jLo]; ring
    rw [hsub_eq, abs_le]
    constructor <;> linarith
  have hsum_err : |occReward A B M s_R - ∑ j ∈ Finset.Icc 1 M, detInd j| ≤
      12 * Δ + 156 + (M : ℝ) * ε_tail := by
    have hocc : occReward A B M s_R = ∑ j ∈ Finset.Icc 1 M, term j := rfl
    rw [hocc, ← Finset.sum_sub_distrib]
    calc
      |∑ j ∈ Finset.Icc 1 M, (term j - detInd j)|
          ≤ ∑ j ∈ Finset.Icc 1 M, |term j - detInd j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 M, ((if isBnd j then (3 : ℝ) else 0) + 6 * (96 / 100 : ℝ) ^ j + ε_tail) :=
            Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.Icc 1 M, if isBnd j then (3 : ℝ) else 0) +
          (∑ j ∈ Finset.Icc 1 M, 6 * (96 / 100 : ℝ) ^ j) +
          (∑ _j ∈ Finset.Icc 1 M, ε_tail) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ (12 * Δ + 6) + 150 + (M : ℝ) * ε_tail := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            linarith
      _ = 12 * Δ + 156 + (M : ℝ) * ε_tail := by ring
  have htri := abs_sub_le (occReward A B M s_R) (∑ j ∈ Finset.Icc 1 M, detInd j) ((B - A) / slopeDrift)
  have hrew : (M : ℝ) * ε_tail =
      6 * (M : ℝ) * Real.exp (-((slopeDrift * Δ / 2) ^ 2) / (32400 * (M : ℝ))) := by
    dsimp only [ε_tail]; ring
  linarith

/-- Helper: exponential-vs-polynomial decay `exp(-t) ≤ 24 / t^4` for all `t > 0`. -/
lemma exp_neg_le_24_div_pow4 {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) ≤ 24 / t ^ 4 := by
  have h1 := Real.sum_le_exp_of_nonneg ht.le 5
  simp [Finset.sum_range_succ, Nat.factorial] at h1
  have ht4 : t ^ 4 / 24 ≤ Real.exp t := by
    have hnn : 0 ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by positivity
    linarith
  have hprod : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ (pow_pos ht 4)]
  have h2 := mul_le_mul_of_nonneg_left ht4 (Real.exp_pos (-t)).le
  rw [hprod] at h2
  linarith

/-- Helper: uniform approximation of `(1 / Z) * occReward` to `1 / slopeDrift` on wide windows
    for every frozen `R`-suffix `(s_R, w_R)` and `u ∈ (1/2, 1]`. -/
lemma wide_occReward_ratio_approx (x : ℝ) (hx : Real.exp ((10 : ℝ) ^ 50) ≤ x)
    (a b : ℕ) (ha : x ^ stageAlpha ≤ (a : ℝ)) (hb : (b : ℝ) ≤ x ^ (stageAlpha ^ 3))
    (hwidth : Real.log x / 20000 ≤ Real.log ((b : ℝ) / (a : ℝ)))
    {u : ℝ} (hu1 : 1 / 2 < u) (hu2 : u ≤ 1)
    (s_R : Fin 5) (w_R : Fin (stageR x) → Bool) :
    |(1 / harmonicSum (Finset.Ioc a b)) * occReward
        (Real.log ((a : ℝ) / (x * u)) - revSuffixSlope s_R (List.ofFn w_R))
        (Real.log ((b : ℝ) / (x * u)) - revSuffixSlope s_R (List.ofFn w_R))
        (stageK x - stageR x) s_R - 1 / slopeDrift| ≤
      359999 * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
  set L := Real.log x
  set K := stageK x
  let R := stageR x
  set Z := harmonicSum (Finset.Ioc a b)
  have hL_ge : (10 : ℝ) ^ 50 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 50 by norm_num]
  have hx_gt1 : 1 < x := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50)
    have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
    linarith
  have hx_pos : 0 < x := by linarith
  have ha_ge : (10 : ℝ) ^ 10 ≤ (a : ℝ) := by
    have hxa : x ≤ x ^ stageAlpha := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ stageAlpha := Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by unfold stageAlpha; norm_num)
    have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (10 : ℝ) ^ 50 by positivity) 2
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    linarith [show (10 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 50 by norm_num]
  have ha1 : 1 ≤ a := by
    exact_mod_cast (show (1 : ℝ) ≤ (a : ℝ) by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 10 by norm_num])
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 10 by norm_num]
  have hab : a ≤ b := by
    have hlog_pos : 0 < Real.log ((b : ℝ) / (a : ℝ)) := by linarith
    have hgt1 : 1 < (b : ℝ) / (a : ℝ) := by
      by_contra hle
      push Not at hle
      have : Real.log ((b : ℝ) / (a : ℝ)) ≤ 0 := Real.log_nonpos (by positivity) hle
      linarith
    have hlt : (a : ℝ) < (b : ℝ) := (one_lt_div ha_pos).mp hgt1
    exact_mod_cast hlt.le
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le ha_pos (by exact_mod_cast hab)
  set W : ℝ := Real.log ((b : ℝ) / (a : ℝ))
  have hZ_le_W : Z ≤ W := harmonicSum_Ioc_le_log ha1 hab
  have hW_sub_Z : W - Z ≤ 1 / (a : ℝ) := by
    have hZ_ge_log := harmonicSum_Ioc_ge_log ha1 hab
    have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have hdiff : W - Real.log (((b : ℝ) + 1) / ((a : ℝ) + 1)) =
        Real.log (((a : ℝ) + 1) / (a : ℝ)) - Real.log (((b : ℝ) + 1) / (b : ℝ)) := by
      dsimp only [W]
      rw [Real.log_div hb_pos.ne' ha_pos.ne', Real.log_div hb1_pos.ne' ha1_pos.ne',
        Real.log_div ha1_pos.ne' ha_pos.ne', Real.log_div hb1_pos.ne' hb_pos.ne']
      ring
    have hb_nn : 0 ≤ Real.log (((b : ℝ) + 1) / (b : ℝ)) :=
      Real.log_nonneg ((one_le_div hb_pos).mpr (by linarith))
    have ha_le : Real.log (((a : ℝ) + 1) / (a : ℝ)) ≤ 1 / (a : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha1_pos ha_pos)
      have h2 : ((a : ℝ) + 1) / (a : ℝ) - 1 = 1 / (a : ℝ) := by field_simp [ha_pos.ne']; ring
      linarith
    linarith
  have hZ_tight : L / 21000 ≤ Z := by
    have h1a : 1 / (a : ℝ) ≤ 1 := by
      rw [div_le_one ha_pos]; linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 10 by norm_num]
    linarith [show (10 : ℝ) ^ 50 ≥ 10000000 by norm_num]
  have hZ_pos : 0 < Z := by linarith
  set L13 : ℝ := L ^ (1 / 3 : ℝ)
  set Δ : ℝ := L ^ (2 / 3 : ℝ)
  have hL13_pos : 0 < L13 := Real.rpow_pos_of_pos hL_pos _
  have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hL_pos _
  have hL13_ge : (10 : ℝ) ^ 16 ≤ L13 := by
    have h1 : ((10 : ℝ) ^ 16) ^ (3 : ℕ) ≤ L := by
      have : ((10 : ℝ) ^ 16) ^ (3 : ℕ) ≤ (10 : ℝ) ^ 50 := by norm_num
      linarith
    have h2 : (((10 : ℝ) ^ 16) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) ≤ L ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (((10 : ℝ) ^ 16) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = (10 : ℝ) ^ 16 := by
      rw [← Real.rpow_natCast ((10 : ℝ) ^ 16) 3, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hΔ_eq : Δ = L13 * L13 := by
    dsimp only [Δ, L13]; rw [← Real.rpow_add hL_pos]; norm_num
  have hΔ_mul_L13 : Δ * L13 = L := by
    dsimp only [Δ, L13]; rw [← Real.rpow_add hL_pos]; norm_num
  have hL_m13 : L ^ (-(1 / 3 : ℝ)) = 1 / L13 := by
    rw [Real.rpow_neg hL_pos.le, ← one_div]
  have hΔ_ge : (10 : ℝ) ^ 32 ≤ Δ := by
    rw [hΔ_eq]
    have h1 := mul_le_mul hL13_ge hL13_ge (by positivity) (by positivity)
    have h2 : (10 : ℝ) ^ 32 = (10 : ℝ) ^ 16 * (10 : ℝ) ^ 16 := by norm_num
    linarith
  set SR := revSuffixSlope s_R (List.ofFn w_R)
  set Ash := Real.log ((a : ℝ) / (x * u)) - SR
  set Bsh := Real.log ((b : ℝ) / (x * u)) - SR
  have hmu_gt := slopeDrift_gt_one_sixtieth
  have hmu_lt := slopeDrift_lt_one
  have hmu_pos : 0 < slopeDrift := by linarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hSR_bounds : -(R : ℝ) * Real.log (9 / 2 : ℝ) ≤ SR ∧ SR ≤ (R : ℝ) * Real.log 2 := by
    unfold SR revSuffixSlope
    rw [List.length_ofFn]
    have hDR_ge1 : (1 : ℝ) ≤ ((wordAff s_R (List.ofFn w_R)).2.1 : ℝ) := by
      exact_mod_cast wordAff_A_pos s_R (List.ofFn w_R)
    have hDR_le9 : ((wordAff s_R (List.ofFn w_R)).2.1 : ℝ) ≤ (9 : ℝ) ^ R := by
      have hnat := wordAff_A_le_nine_pow s_R (List.ofFn w_R)
      rw [List.length_ofFn] at hnat
      exact_mod_cast hnat
    have hlog_nn : 0 ≤ Real.log ((wordAff s_R (List.ofFn w_R)).2.1 : ℝ) := Real.log_nonneg hDR_ge1
    have hlog_le : Real.log ((wordAff s_R (List.ofFn w_R)).2.1 : ℝ) ≤ (R : ℝ) * Real.log 9 := by
      have h1 := Real.log_le_log (by linarith) hDR_le9
      rwa [Real.log_pow] at h1
    have hlog92 : Real.log (9 / 2 : ℝ) = Real.log 9 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    constructor
    · rw [hlog92]; linarith
    · linarith
  have hR_le : (R : ℝ) ≤ L / 100000 := Nat.floor_le (by linarith)
  have hK_ge : L / 20 - 1 < (K : ℝ) := Nat.sub_one_lt_floor (L / 20)
  have hK_le : (K : ℝ) ≤ L / 20 := Nat.floor_le (by linarith)
  have hKR_ge : (49 / 1000 : ℝ) * L ≤ ((K - R : ℕ) : ℝ) := by
    have hR_le_K : R ≤ K := Nat.floor_mono (by linarith)
    rw [Nat.cast_sub hR_le_K]
    linarith [show (10 : ℝ) ^ 50 ≥ 100000 by norm_num]
  have hKR_pos : 1 ≤ K - R := by
    have : (1 : ℝ) ≤ ((K - R : ℕ) : ℝ) := by linarith [show (10 : ℝ) ^ 50 ≥ 100000 by norm_num]
    exact_mod_cast this
  have hKR_le : ((K - R : ℕ) : ℝ) ≤ L / 20 :=
    (by exact_mod_cast Nat.sub_le K R : ((K - R : ℕ) : ℝ) ≤ (K : ℝ)).trans hK_le
  have hAB_diff : Bsh - Ash = W := by
    dsimp only [Bsh, Ash, W]
    rw [Real.log_div hb_pos.ne' (by positivity), Real.log_div ha_pos.ne' (by positivity),
      Real.log_div hb_pos.ne' ha_pos.ne']
    ring
  have hAB : Ash ≤ Bsh := by linarith [hwidth]
  have hlog_u_ge : 0 ≤ Real.log (1 / u) := Real.log_nonneg ((one_le_div (by linarith)).mpr hu2)
  have hlog_u_le : Real.log (1 / u) ≤ 1 := by
    have h1 : 1 / u ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    exact (Real.log_le_log (by positivity) h1).trans hlog2_le1
  have hAsh_ge : (9 / 100000 : ℝ) * L ≤ Ash := by
    have h1 : (stageAlpha - 1) * L ≤ Real.log ((a : ℝ) / (x * u)) := by
      have hdiv : (a : ℝ) / (x * u) = ((a : ℝ) / x) * (1 / u) := by ring
      rw [hdiv, Real.log_mul (by positivity) (by positivity)]
      have hax : x ^ (stageAlpha - 1) ≤ (a : ℝ) / x := by
        rw [le_div_iff₀ hx_pos, Real.rpow_sub hx_pos, Real.rpow_one, div_mul_cancel₀ _ hx_pos.ne']
        exact ha
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hax
      rw [Real.log_rpow hx_pos] at hlog
      linarith
    have hSR_le : SR ≤ L / 100000 := by
      have : (R : ℝ) * Real.log 2 ≤ (R : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg R)
      linarith [hSR_bounds.2]
    unfold stageAlpha at h1
    dsimp only [Ash]
    linarith
  have hBsh_le : Bsh ≤ (35 / 100000 : ℝ) * L + 1 := by
    have h1 : Real.log ((b : ℝ) / (x * u)) ≤ (stageAlpha ^ 3 - 1) * L + 1 := by
      have hdiv : (b : ℝ) / (x * u) = ((b : ℝ) / x) * (1 / u) := by ring
      rw [hdiv, Real.log_mul (by positivity) (by positivity)]
      have hbx : (b : ℝ) / x ≤ x ^ (stageAlpha ^ 3 - 1) := by
        rw [div_le_iff₀ hx_pos, Real.rpow_sub hx_pos, Real.rpow_one, div_mul_cancel₀ _ hx_pos.ne']
        exact hb
      have hlog := Real.log_le_log (by positivity) hbx
      rw [Real.log_rpow hx_pos] at hlog
      linarith
    have hlog92 : Real.log (9 / 2 : ℝ) ≤ 7 / 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 2)]
    have hSR_ge : -(7 / 200000 : ℝ) * L ≤ SR := by
      have : (R : ℝ) * Real.log (9 / 2 : ℝ) ≤ (L / 100000) * (7 / 2) :=
        mul_le_mul hR_le hlog92 (Real.log_nonneg (by norm_num)) (by positivity)
      linarith [hSR_bounds.1]
    unfold stageAlpha at h1
    dsimp only [Bsh]
    norm_num at h1
    linarith
  have hΔ_le_tiny : Δ ≤ L / (10 : ℝ) ^ 16 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hL13_ge hΔ_pos.le
    linarith [hΔ_mul_L13]
  have hlo_ok : Δ + 1 ≤ Ash / slopeDrift := by
    rw [le_div_iff₀ hmu_pos]
    have h1 : (Δ + 1) * slopeDrift ≤ (Δ + 1) * 1 :=
      mul_le_mul_of_nonneg_left hmu_lt.le (by positivity)
    linarith [show (10 : ℝ) ^ 50 ≥ 10 ^ 12 by norm_num]
  have hhi_ok : Bsh / slopeDrift + Δ + 1 ≤ ((K - R : ℕ) : ℝ) := by
    have hB_div : Bsh / slopeDrift ≤ 60 * ((35 / 100000 : ℝ) * L + 1) := by
      rw [div_le_iff₀ hmu_pos]
      have hposB : 0 ≤ (35 / 100000 : ℝ) * L + 1 := by positivity
      have h1 := mul_le_mul_of_nonneg_left hmu_gt.le hposB
      linarith
    linarith [show (10 : ℝ) ^ 50 ≥ 10 ^ 12 by norm_num]
  have hbuf_ok : 168 ≤ slopeDrift * Δ := by
    have h1 := mul_le_mul hmu_gt.le hΔ_ge (by positivity) hmu_pos.le
    linarith [show (1 / 60 : ℝ) * (10 : ℝ) ^ 32 ≥ 168 by norm_num]
  have hw := wide_occReward_approx Ash Bsh Δ (K - R) hKR_pos s_R hAB
    (by linarith [hΔ_ge]) hbuf_ok hlo_ok hhi_ok
  rw [hAB_diff] at hw
  -- Bound the exponential tail inside `hw` by `Δ`
  have hexp_hw : 6 * ((K - R : ℕ) : ℝ) *
      Real.exp (-((slopeDrift * Δ / 2) ^ 2) / (32400 * ((K - R : ℕ) : ℝ))) ≤ Δ := by
    set t := ((slopeDrift * Δ / 2) ^ 2) / (32400 * ((K - R : ℕ) : ℝ))
    have ht_ge : L13 / (10 : ℝ) ^ 8 ≤ t := by
      dsimp only [t]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnum : Δ ^ 2 / 14400 ≤ (slopeDrift * Δ / 2) ^ 2 := by
        have h1 : Δ / 120 ≤ slopeDrift * Δ / 2 := by
          have := mul_le_mul_of_nonneg_right hmu_gt.le hΔ_pos.le
          linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        linarith [show (Δ / 120) ^ 2 = Δ ^ 2 / 14400 by ring]
      have hden : 32400 * ((K - R : ℕ) : ℝ) ≤ 1620 * L := by linarith
      have hmul1 : L13 * (32400 * ((K - R : ℕ) : ℝ)) ≤ L13 * (1620 * L) :=
        mul_le_mul_of_nonneg_left hden hL13_pos.le
      have hΔ2 : Δ ^ 2 = L13 * L := by
        calc Δ ^ 2 = Δ * Δ := sq Δ
          _ = Δ * (L13 * L13) := by rw [hΔ_eq]
          _ = L13 * (Δ * L13) := by ring
          _ = L13 * L := by rw [hΔ_mul_L13]
      have hmul2 : (Δ ^ 2 / 14400) * (10 : ℝ) ^ 8 ≤ (slopeDrift * Δ / 2) ^ 2 * (10 : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      have hcoef : L13 * (1620 * L) ≤ (L13 * L / 14400) * (10 : ℝ) ^ 8 := by
        have hpos_p : 0 ≤ L13 * L := mul_nonneg hL13_pos.le hL_pos.le
        have hnum_le : (1620 : ℝ) ≤ (10 : ℝ) ^ 8 / 14400 := by norm_num
        have := mul_le_mul_of_nonneg_left hnum_le hpos_p
        linarith
      rw [hΔ2] at hmul2
      linarith
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
    have hexp := exp_neg_le_24_div_pow4 ht_pos
    have hneg : -((slopeDrift * Δ / 2) ^ 2) / (32400 * ((K - R : ℕ) : ℝ)) = -t := by
      dsimp only [t]; ring
    rw [hneg]
    have ht4 : (L13 / (10 : ℝ) ^ 8) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by positivity) ht_ge 4
    have hdiv4 : 24 / t ^ 4 ≤ 24 * (10 : ℝ) ^ 32 / (L13 ^ 4) := by
      calc 24 / t ^ 4 ≤ 24 / (L13 / (10 : ℝ) ^ 8) ^ 4 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) ht4
        _ = 24 * (10 : ℝ) ^ 32 / (L13 ^ 4) := by rw [div_pow, div_div_eq_mul_div]; norm_num
    have hL13_4 : L13 ^ 4 = L * L13 := by
      calc L13 ^ 4 = (L13 * L13) * L13 * L13 := by ring
        _ = (Δ * L13) * L13 := by rw [← hΔ_eq]
        _ = L * L13 := by rw [hΔ_mul_L13]
    calc 6 * ((K - R : ℕ) : ℝ) * Real.exp (-t)
        ≤ L * (24 * (10 : ℝ) ^ 32 / (L13 ^ 4)) := by
          have h6 : 6 * ((K - R : ℕ) : ℝ) ≤ L := by linarith
          exact mul_le_mul h6 (hexp.trans hdiv4) (Real.exp_pos _).le hL_pos.le
      _ = 24 * (10 : ℝ) ^ 32 / L13 := by
          rw [hL13_4]; field_simp [hL_pos.ne', hL13_pos.ne']
      _ ≤ 24 * (10 : ℝ) ^ 16 := by
          rw [div_le_iff₀ hL13_pos]
          have h1 := mul_le_mul_of_nonneg_left hL13_ge (by positivity : (0 : ℝ) ≤ 24 * (10 : ℝ) ^ 16)
          linarith [show 24 * (10 : ℝ) ^ 16 * (10 : ℝ) ^ 16 = 24 * (10 : ℝ) ^ 32 by norm_num]
      _ ≤ Δ := by linarith [hΔ_ge]
  have hocc_W : |occReward Ash Bsh (K - R) s_R - W / slopeDrift| ≤ 14 * Δ := by
    linarith [hΔ_ge]
  have hWZ_err : |(W / Z - 1) / slopeDrift| ≤ 60 / (a : ℝ) / Z := by
    have hdiff : W / Z - 1 = (W - Z) / Z := by field_simp [hZ_pos.ne']
    rw [hdiff, div_div, abs_of_nonneg (by positivity : 0 ≤ (W - Z) / (Z * slopeDrift))]
    rw [div_div, div_le_div_iff₀ (mul_pos hZ_pos hmu_pos) (mul_pos ha_pos hZ_pos)]
    have h2 : (W - Z) * (a : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hW_sub_Z ha_pos.le
      rwa [one_div_mul_cancel ha_pos.ne'] at this
    have h3 : (W - Z) * ((a : ℝ) * Z) ≤ Z := by
      calc (W - Z) * ((a : ℝ) * Z) = ((W - Z) * (a : ℝ)) * Z := by ring
        _ ≤ 1 * Z := mul_le_mul_of_nonneg_right h2 hZ_pos.le
        _ = Z := one_mul Z
    have h4 : Z ≤ 60 * (Z * slopeDrift) := by
      have := mul_le_mul_of_nonneg_left hmu_gt.le hZ_pos.le
      linarith
    linarith
  have hdecomp :
      (1 / Z) * occReward Ash Bsh (K - R) s_R - 1 / slopeDrift =
      (1 / Z) * (occReward Ash Bsh (K - R) s_R - W / slopeDrift) +
      (W / Z - 1) / slopeDrift := by
    field_simp [hZ_pos.ne', hmu_pos.ne']
    ring
  change |(1 / Z) * occReward Ash Bsh (K - R) s_R - 1 / slopeDrift| ≤ 359999 * L ^ (-(1 / 3 : ℝ))
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Z)]
  have hterm1_tight : (1 / Z) * |occReward Ash Bsh (K - R) s_R - W / slopeDrift| ≤
      294000 * L ^ (-(1 / 3 : ℝ)) := by
    have h1Z : 1 / Z ≤ 21000 / L := by
      rw [div_le_div_iff₀ hZ_pos hL_pos]; linarith
    have hm := mul_le_mul h1Z hocc_W (abs_nonneg _) (by positivity)
    have heq : (21000 / L) * (14 * Δ) = 294000 * L ^ (-(1 / 3 : ℝ)) := by
      rw [hL_m13, ← hΔ_mul_L13]
      field_simp [hΔ_pos.ne', hL13_pos.ne']
      ring
    linarith
  have hterm2_tight : 60 / (a : ℝ) / Z ≤ 1 * L ^ (-(1 / 3 : ℝ)) := by
    rw [hL_m13, one_mul, div_div, div_le_div_iff₀ (mul_pos ha_pos hZ_pos) hL13_pos]
    have h1 : 60 * L13 ≤ 60 * L := by
      have hL13_le_L : L13 ≤ L := by
        have := mul_le_mul_of_nonneg_right (by linarith [hΔ_ge] : (1 : ℝ) ≤ Δ) hL13_pos.le
        linarith [hΔ_mul_L13]
      linarith
    have h2 : (10 : ℝ) ^ 10 * (L / 21000) ≤ (a : ℝ) * Z :=
      mul_le_mul ha_ge hZ_tight (by positivity) ha_pos.le
    have h3 : 60 * L ≤ (10 : ℝ) ^ 10 * (L / 21000) := by
      have := mul_le_mul_of_nonneg_right (by norm_num : (60 : ℝ) ≤ (10 : ℝ) ^ 10 / 21000) hL_pos.le
      linarith
    linarith
  have hLm13_nn : 0 ≤ L ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hL_pos.le _
  linarith

/-- **Section 3 Wide-Window Coarse Stabilization:**
    For `x ≥ exp(10^50)`, any integer window `(a, b]` inside `[x^α, x^{α^3}]` with
    `log(b / a) ≥ (Real.log x) / 20000`, `Z = harmonicSum (Finset.Ioc a b)`, and every
    `u ∈ (1/2, 1]`, the `stageQStar x`-marginal of `idealMeasure x a b Z u` approximates
    `(1 / slopeDrift) * revBarrierMeasure x u` in `L^1(ZMod (stageQStar x))` up to
    `360000 * (Real.log x)^(-(1/3 : ℝ))`. -/
theorem wide_coarse_marginal_approx (x : ℝ) (hx : Real.exp ((10 : ℝ) ^ 50) ≤ x)
    (a b : ℕ) (ha : x ^ stageAlpha ≤ (a : ℝ)) (hb : (b : ℝ) ≤ x ^ (stageAlpha ^ 3))
    (hwidth : Real.log x / 20000 ≤ Real.log ((b : ℝ) / (a : ℝ)))
    {u : ℝ} (hu1 : 1 / 2 < u) (hu2 : u ≤ 1) :
    let Z := harmonicSum (Finset.Ioc a b)
    l1Dist (modMarginal (stageQStar_dvd_stageQ x) (idealMeasure x (a : ℝ) (b : ℝ) Z u))
           (fun a₀ => (1 / slopeDrift) * revBarrierMeasure x u a₀) ≤
      (360000 : ℝ) * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
  classical
  dsimp only
  set L := Real.log x
  set K := stageK x
  set R := stageR x
  let qStar := stageQStar x
  set Z := harmonicSum (Finset.Ioc a b)
  have hL_ge : (10 : ℝ) ^ 50 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 50 by norm_num]
  have hx_gt1 : 1 < x := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50)
    have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
    linarith
  have hx_pos : 0 < x := by linarith
  have ha_ge : (10 : ℝ) ^ 10 ≤ (a : ℝ) := by
    have hxa : x ≤ x ^ stageAlpha := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ stageAlpha := Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by unfold stageAlpha; norm_num)
    have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (10 : ℝ) ^ 50 by positivity) 2
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    linarith [show (10 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 50 by norm_num]
  have ha1 : 1 ≤ a := by
    exact_mod_cast (show (1 : ℝ) ≤ (a : ℝ) by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 10 by norm_num])
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 10 by norm_num]
  have hab : a ≤ b := by
    have hlog_pos : 0 < Real.log ((b : ℝ) / (a : ℝ)) := by linarith
    have hgt1 : 1 < (b : ℝ) / (a : ℝ) := by
      by_contra hle
      push Not at hle
      have : Real.log ((b : ℝ) / (a : ℝ)) ≤ 0 := Real.log_nonpos (by positivity) hle
      linarith
    have hlt : (a : ℝ) < (b : ℝ) := (one_lt_div ha_pos).mp hgt1
    exact_mod_cast hlt.le
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le ha_pos (by exact_mod_cast hab)
  have hZ_ge : L / 30000 ≤ Z := by
    have hZ_ge_log := harmonicSum_Ioc_ge_log ha1 hab
    have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have hdiff : Real.log ((b : ℝ) / (a : ℝ)) - Real.log (((b : ℝ) + 1) / ((a : ℝ) + 1)) =
        Real.log (((a : ℝ) + 1) / (a : ℝ)) - Real.log (((b : ℝ) + 1) / (b : ℝ)) := by
      rw [Real.log_div hb_pos.ne' ha_pos.ne', Real.log_div hb1_pos.ne' ha1_pos.ne',
        Real.log_div ha1_pos.ne' ha_pos.ne', Real.log_div hb1_pos.ne' hb_pos.ne']
      ring
    have hb_nn : 0 ≤ Real.log (((b : ℝ) + 1) / (b : ℝ)) :=
      Real.log_nonneg ((one_le_div hb_pos).mpr (by linarith))
    have ha_le : Real.log (((a : ℝ) + 1) / (a : ℝ)) ≤ 1 / (a : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha1_pos ha_pos)
      have h2 : ((a : ℝ) + 1) / (a : ℝ) - 1 = 1 / (a : ℝ) := by field_simp [ha_pos.ne']; ring
      linarith
    have h1a : 1 / (a : ℝ) ≤ 1 := by
      rw [div_le_one ha_pos]; linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 10 by norm_num]
    linarith [show (10 : ℝ) ^ 50 ≥ 1000000 by norm_num]
  have hZ_pos : 0 < Z := by linarith
  -- Step 1: `l1Dist (modMarginal idealMeasure) coarseFactorized ≤ L^(-1/3)`
  have hstep1 :
      l1Dist (modMarginal (stageQStar_dvd_stageQ x) (idealMeasure x (a : ℝ) (b : ℝ) Z u))
             (coarseFactorized x (a : ℝ) (b : ℝ) Z u) ≤ L ^ (-(1 / 3 : ℝ)) := by
    have hcf := modMarginal_idealMeasure_l1_coarseFactorized x (a : ℝ) (b : ℝ) Z hx ha
      (by exact_mod_cast hab) hZ_pos hu1 hu2
    have hR_ge : L / 200000 ≤ (R : ℝ) := by
      have h1 : L / 100000 - 1 < (R : ℝ) := Nat.sub_one_lt_floor (L / 100000)
      linarith [show (10 : ℝ) ^ 50 ≥ 1000000 by norm_num]
    have hK_le : (K : ℝ) ≤ L / 20 := Nat.floor_le (by linarith)
    have ht1 : L / (10 : ℝ) ^ 14 ≤ (R : ℝ) / 466560000 := by
      linarith [show (200000 * 466560000 : ℝ) ≤ (10 : ℝ) ^ 14 by norm_num]
    have hexp2 : Real.exp (-(R : ℝ) / 207360000) ≤ Real.exp (-(R : ℝ) / 466560000) :=
      Real.exp_le_exp.mpr (by have : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R; linarith)
    have hexp1 : Real.exp (-(R : ℝ) / 466560000) ≤ 24 * ((10 : ℝ) ^ 14) ^ 4 / L ^ 4 := by
      have hpos : 0 < (R : ℝ) / 466560000 := by linarith [show (0 : ℝ) < L / (10 : ℝ) ^ 14 by positivity]
      have h1 : Real.exp (-(R : ℝ) / 466560000) = Real.exp (-((R : ℝ) / 466560000)) := by ring_nf
      rw [h1]
      refine (exp_neg_le_24_div_pow4 hpos).trans ?_
      have hpow : (L / (10 : ℝ) ^ 14) ^ 4 ≤ ((R : ℝ) / 466560000) ^ 4 :=
        pow_le_pow_left₀ (by positivity) ht1 4
      calc 24 / ((R : ℝ) / 466560000) ^ 4
          ≤ 24 / (L / (10 : ℝ) ^ 14) ^ 4 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
        _ = 24 * ((10 : ℝ) ^ 14) ^ 4 / L ^ 4 := by rw [div_pow, div_div_eq_mul_div]
    have hKZ : (K : ℝ) / Z ≤ 1500 := by
      rw [div_le_iff₀ hZ_pos]; linarith
    have hbound : (K : ℝ) / Z *
        (9 * Real.exp (-(R : ℝ) / 207360000) +
          (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000)) ≤ 1 / L := by
      have hsum_e : 9 * Real.exp (-(R : ℝ) / 207360000) +
          (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000) ≤
          (1400000000 : ℝ) * (24 * ((10 : ℝ) ^ 14) ^ 4 / L ^ 4) := by
        linarith [hexp1, hexp2, Real.exp_pos (-(R : ℝ) / 466560000)]
      have hmul := mul_le_mul hKZ hsum_e (by positivity) (by positivity)
      have hnum : (1500 : ℝ) * ((1400000000 : ℝ) * (24 * ((10 : ℝ) ^ 14) ^ 4 / L ^ 4)) ≤ 1 / L := by
        rw [show (1500 : ℝ) * ((1400000000 : ℝ) * (24 * ((10 : ℝ) ^ 14) ^ 4 / L ^ 4)) =
            (1500 * 1400000000 * 24 * ((10 : ℝ) ^ 14) ^ 4) / L ^ 4 by ring]
        rw [div_le_div_iff₀ (pow_pos hL_pos 4) hL_pos]
        have hL3 : (10 : ℝ) ^ 150 ≤ L ^ 3 := by
          have := pow_le_pow_left₀ (by positivity) hL_ge 3
          have h150 : ((10 : ℝ) ^ 50) ^ (3 : ℕ) = (10 : ℝ) ^ 150 := by norm_num
          linarith
        have hcoef : (1500 * 1400000000 * 24 * ((10 : ℝ) ^ 14) ^ 4 : ℝ) ≤ (10 : ℝ) ^ 150 := by norm_num
        have hmulL := mul_le_mul_of_nonneg_left (hcoef.trans hL3) hL_pos.le
        have hL4 : L * L ^ 3 = L ^ 4 := by ring
        linarith
      exact hmul.trans hnum
    have h1L_le : 1 / L ≤ L ^ (-(1 / 3 : ℝ)) := by
      rw [Real.rpow_neg hL_pos.le, ← one_div]
      apply div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hL_pos _)
      have hL1 : (1 : ℝ) ≤ L := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num]
      calc L ^ (1 / 3 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = L := Real.rpow_one L
    exact (hcf.trans hbound).trans h1L_le
  -- Step 2: Uniform approximation of `(1 / Z) * occReward` to `1 / slopeDrift` for every `(s_R, w_R)`
  have hocc_unif : ∀ (s_R : Fin 5) (w_R : Fin R → Bool),
      |(1 / Z) * occReward
        (Real.log ((a : ℝ) / (x * u)) - revSuffixSlope s_R (List.ofFn w_R))
        (Real.log ((b : ℝ) / (x * u)) - revSuffixSlope s_R (List.ofFn w_R))
        (K - R) s_R - 1 / slopeDrift| ≤
      359999 * L ^ (-(1 / 3 : ℝ)) :=
    fun s_R w_R => wide_occReward_ratio_approx x hx a b ha hb hwidth hu1 hu2 s_R w_R
  -- Step 3: Multiply uniform error by `revBarrierMeasure` (`∑ revBarrierMeasure ≤ 1`)
  have hstep2 :
      l1Dist (coarseFactorized x (a : ℝ) (b : ℝ) Z u)
             (fun a₀ => (1 / slopeDrift) * revBarrierMeasure x u a₀) ≤
      359999 * L ^ (-(1 / 3 : ℝ)) := by
    unfold l1Dist coarseFactorized revBarrierMeasure
    dsimp only
    have hpt_a : ∀ a₀ : ZMod qStar,
        |(1 / Z) *
          (∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
            ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
              if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
                 qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1 ∧
                 earlyBarrier x s_R (List.ofFn w_R) u ∧
                 revSuffixRes qStar R (wordAff s_R (List.ofFn w_R)).2.2 = a₀ then
                revPathWt R s_R u_end *
                  occReward
                    (Real.log ((a : ℝ) / (x * u)) - revSuffixSlope s_R (List.ofFn w_R))
                    (Real.log ((b : ℝ) / (x * u)) - revSuffixSlope s_R (List.ofFn w_R))
                    (K - R) s_R
              else 0) -
         (1 / slopeDrift) *
          (∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
            ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
              if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
                 qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1 ∧
                 earlyBarrier x s_R (List.ofFn w_R) u ∧
                 revSuffixRes qStar R (wordAff s_R (List.ofFn w_R)).2.2 = a₀ then
                revPathWt R s_R u_end
              else 0)| ≤
        (359999 * L ^ (-(1 / 3 : ℝ))) * revBarrierMeasure x u a₀ := by
      intro a₀
      unfold revBarrierMeasure; dsimp only
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u_end _ => ?_)
      have hpu_nn : 0 ≤ (piNum u_end : ℝ) / 15 := by have := piNum_pos_real u_end; positivity
      rw [mul_left_comm (1 / Z), mul_left_comm (1 / slopeDrift), ← mul_sub]
      rw [abs_mul, abs_of_nonneg hpu_nn, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hpu_nn
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s_R _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w_R _ => ?_)
      split_ifs
      · set Ash := Real.log ((a : ℝ) / (x * u)) - revSuffixSlope s_R (List.ofFn w_R)
        set Bsh := Real.log ((b : ℝ) / (x * u)) - revSuffixSlope s_R (List.ofFn w_R)
        rw [show (1 / Z) * (revPathWt R s_R u_end * occReward Ash Bsh (K - R) s_R) -
              (1 / slopeDrift) * revPathWt R s_R u_end =
              revPathWt R s_R u_end * ((1 / Z) * occReward Ash Bsh (K - R) s_R - 1 / slopeDrift) by ring]
        rw [abs_mul, abs_of_nonneg (revPathWt_nonneg R s_R u_end), mul_comm (359999 * L ^ (-(1 / 3 : ℝ)))]
        exact mul_le_mul_of_nonneg_left (hocc_unif s_R w_R) (revPathWt_nonneg R s_R u_end)
      · simp
    calc
      (∑ a₀ : ZMod qStar, _)
          ≤ ∑ a₀ : ZMod qStar, (359999 * L ^ (-(1 / 3 : ℝ))) * revBarrierMeasure x u a₀ :=
            Finset.sum_le_sum (fun a₀ _ => hpt_a a₀)
      _ = (359999 * L ^ (-(1 / 3 : ℝ))) * ∑ a₀ : ZMod qStar, revBarrierMeasure x u a₀ := by
            rw [← Finset.mul_sum]
      _ ≤ (359999 * L ^ (-(1 / 3 : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left (revBarrierMeasure_sum_le_one x u) (by positivity)
      _ = 359999 * L ^ (-(1 / 3 : ℝ)) := mul_one _
  exact (l1Dist_triangle _ (coarseFactorized x (a : ℝ) (b : ℝ) Z u) _).trans (by linarith)

/-! ## 3. Narrow-Shell Coarse Upper Bound via Strong-Markov First-Hit Decomposition -/

/-- Single-step Markov bound from `Stage1Expectation.reversed_fractional_moment_le`:
    `Pr_rev(1/2 ≤ A_m / 2^m | s) ≤ 2^(11/100) * (15 * 1000000 / 837748) * (996423 / 1000000)^m`. -/
lemma rev_slope_le_log2_frac_bound (m : ℕ) (u : Fin 5) :
    (∑ s : Fin 5, ∑ w : Fin m → Bool,
      if (wordAff s (List.ofFn w)).1 = u ∧
         (1 / 2 : ℝ) ≤ ((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ m then
        revPathWt m s u
      else 0) ≤
    (2 : ℝ) ^ (11 / 100 : ℝ) * (15 * (1000000 / 837748 : ℝ)) * (996423 / 1000000 : ℝ) ^ m := by
  have hhalf_rpow : (1 / 2 : ℝ) ^ (11 / 100 : ℝ) * (2 : ℝ) ^ (11 / 100 : ℝ) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hmarkov :
      (∑ s : Fin 5, ∑ w : Fin m → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
           (1 / 2 : ℝ) ≤ ((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ m then
          revPathWt m s u
        else 0) ≤
      (2 : ℝ) ^ (11 / 100 : ℝ) * revFractionalMoment m u := by
    unfold revFractionalMoment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro w _
    by_cases hu : (wordAff s (List.ofFn w)).1 = u
    · by_cases hge : (1 / 2 : ℝ) ≤ ((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ m
      · simp only [eq_true hu, eq_true hge, and_self, ↓reduceIte]
        have hrp : (1 / 2 : ℝ) ^ (11 / 100 : ℝ) ≤
            (((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ m) ^ (11 / 100 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hge (by norm_num)
        have h1 : 1 ≤ (2 : ℝ) ^ (11 / 100 : ℝ) *
            (((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ m) ^ (11 / 100 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hrp (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (11 / 100 : ℝ))
          linarith
        have hwt : 0 ≤ revPathWt m s u := revPathWt_nonneg m s u
        have hstep : revPathWt m s u ≤ revPathWt m s u *
            ((2 : ℝ) ^ (11 / 100 : ℝ) *
              (((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ m) ^ (11 / 100 : ℝ)) := by
          calc revPathWt m s u = revPathWt m s u * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 hwt
        unfold revPathWt at hstep ⊢
        linarith only [hstep, show
          1 / (2 : ℝ) ^ m * ((piNum s : ℝ) / (piNum u : ℝ)) *
            ((2 : ℝ) ^ (11 / 100 : ℝ) *
              (((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ m) ^ (11 / 100 : ℝ)) =
          (2 : ℝ) ^ (11 / 100 : ℝ) *
            (1 / (2 : ℝ) ^ m * ((piNum s : ℝ) / (piNum u : ℝ)) *
              (((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ m) ^ (11 / 100 : ℝ)) by ring]
      · simp only [eq_true hu, eq_false hge, and_false, ↓reduceIte]
        have hpu := piNum_pos_real u
        have hps := piNum_pos_real s
        positivity
    · simp only [eq_false hu, false_and, ↓reduceIte, mul_zero, le_rfl]
  have hrev := reversed_fractional_moment_le m u
  calc
    _ ≤ (2 : ℝ) ^ (11 / 100 : ℝ) * revFractionalMoment m u := hmarkov
    _ ≤ (2 : ℝ) ^ (11 / 100 : ℝ) *
          ((15 * (1000000 / 837748 : ℝ)) * (996423 / 1000000 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hrev (by positivity)
    _ = (2 : ℝ) ^ (11 / 100 : ℝ) * (15 * (1000000 / 837748 : ℝ)) * (996423 / 1000000 : ℝ) ^ m := by
        ring

/-- **Section 3 Strong-Markov Narrow Occupation Bound:**
    For EVERY `A : ℝ`, EVERY horizon `M : ℕ`, and EVERY starting state `s_R : Fin 5`,
    the rewarded occupation of any narrow band `(A, A + log 2]` is uniformly bounded by `16230`. -/
theorem narrow_occReward_le (A : ℝ) (M : ℕ) (s_R : Fin 5) :
    occReward A (A + Real.log 2) M s_R ≤ 16230 := by
  classical
  -- Step 1: bound `revTermReward s ≤ 3` and lift every `j ∈ Icc 1 M` to length-`M` words
  let hitPref : Fin 5 → List Bool → ℕ → Prop := fun s l j =>
    let S := revSuffixSlope (wordAff s (List.drop j l)).1 (List.take j l)
    A < S ∧ S ≤ A + Real.log 2
  let isFirstHit : Fin 5 → List Bool → ℕ → Prop := fun s l τ =>
    hitPref s l τ ∧ ∀ i ∈ Finset.Ico 1 τ, ¬ hitPref s l i
  have hstep1 :
      occReward A (A + Real.log 2) M s_R ≤
      3 * ∑ s : Fin 5, ∑ w : Fin M → Bool,
        if (wordAff s (List.ofFn w)).1 = s_R then
          revPathWt M s s_R *
            (∑ j ∈ Finset.Icc 1 M, if hitPref s (List.ofFn w) j then (1 : ℝ) else 0)
        else 0 := by
    have hle3 : occReward A (A + Real.log 2) M s_R ≤
        3 * ∑ j ∈ Finset.Icc 1 M, ∑ s : Fin 5, ∑ w : Fin j → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R ∧
             A < revSuffixSlope s (List.ofFn w) ∧ revSuffixSlope s (List.ofFn w) ≤ A + Real.log 2 then
            revPathWt j s s_R
          else 0 := by
      unfold occReward
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro w _
      split_ifs
      · have hwt := revPathWt_nonneg j s s_R
        have htr := (revTermReward_bounds s).2
        nlinarith
      · linarith
    refine hle3.trans_eq ?_
    congr 1
    have hlift : ∀ j ∈ Finset.Icc 1 M,
        (∑ s : Fin 5, ∑ w : Fin j → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R ∧
             A < revSuffixSlope s (List.ofFn w) ∧ revSuffixSlope s (List.ofFn w) ≤ A + Real.log 2 then
            revPathWt j s s_R
          else 0) =
        ∑ s : Fin 5, ∑ w : Fin M → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R then
            revPathWt M s s_R * (if hitPref s (List.ofFn w) j then (1 : ℝ) else 0)
          else 0 := by
      intro j hj
      have hjM : j ≤ M := (Finset.mem_Icc.mp hj).2
      have hm := revWordProb_prefix_marginal_le j M hjM s_R
        (fun s_mid l => if A < revSuffixSlope s_mid l ∧ revSuffixSlope s_mid l ≤ A + Real.log 2
          then (1 : ℝ) else 0)
      trans (∑ s_mid : Fin 5, ∑ w_new : Fin j → Bool,
          if (wordAff s_mid (List.ofFn w_new)).1 = s_R then
            revPathWt j s_mid s_R *
              (if A < revSuffixSlope s_mid (List.ofFn w_new) ∧
                  revSuffixSlope s_mid (List.ofFn w_new) ≤ A + Real.log 2 then (1 : ℝ) else 0)
          else 0)
      · apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro w _
        by_cases hu : (wordAff s (List.ofFn w)).1 = s_R
        · simp only [eq_true hu, true_and, ↓reduceIte]; split_ifs <;> ring
        · simp only [eq_false hu, false_and, ↓reduceIte]
      · rw [← hm]
    rw [Finset.sum_congr rfl hlift]
    -- Swap `j` inside `s, w`
    trans (∑ s : Fin 5, ∑ j ∈ Finset.Icc 1 M, ∑ w : Fin M → Bool,
        if (wordAff s (List.ofFn w)).1 = s_R then
          revPathWt M s s_R * (if hitPref s (List.ofFn w) j then (1 : ℝ) else 0)
        else 0)
    · rw [Finset.sum_comm]
    · apply Finset.sum_congr rfl; intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      by_cases hu : (wordAff s (List.ofFn w)).1 = s_R
      · simp only [eq_true hu, ↓reduceIte, Finset.mul_sum]
      · simp only [eq_false hu, ↓reduceIte, Finset.sum_const_zero]
  -- Step 2: Pointwise deterministic first-hit bound on every length-`M` word
  have hpt_firstHit : ∀ (s : Fin 5) (w : Fin M → Bool),
      (∑ j ∈ Finset.Icc 1 M, if hitPref s (List.ofFn w) j then (1 : ℝ) else 0) ≤
      ∑ τ ∈ Finset.Icc 1 M,
        if isFirstHit s (List.ofFn w) τ then
          1 + ∑ m ∈ Finset.Icc 1 (M - τ),
            if (1 / 2 : ℝ) ≤
                ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                  (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
              (1 : ℝ)
            else 0
        else 0 := by
    intro s w
    set Hset := (Finset.Icc 1 M).filter (fun j => hitPref s (List.ofFn w) j)
    by_cases hne : Hset.Nonempty
    · set τ₀ := Hset.min' hne
      have hτ₀_mem : τ₀ ∈ Hset := Finset.min'_mem Hset hne
      have hτ₀_Icc : τ₀ ∈ Finset.Icc 1 M := (Finset.mem_filter.mp hτ₀_mem).1
      have hτ₀_hit : hitPref s (List.ofFn w) τ₀ := (Finset.mem_filter.mp hτ₀_mem).2
      have hτ₀_first : isFirstHit s (List.ofFn w) τ₀ := by
        refine ⟨hτ₀_hit, fun i hi hhit => ?_⟩
        have hi_mem := Finset.mem_Ico.mp hi
        have hτ₀_M := (Finset.mem_Icc.mp hτ₀_Icc).2
        have hi_H : i ∈ Hset := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi_mem.1, by omega⟩, hhit⟩
        have hle := Finset.min'_le Hset i hi_H
        omega
      have hsingle_le :
          (1 + ∑ m ∈ Finset.Icc 1 (M - τ₀),
            if (1 / 2 : ℝ) ≤
                ((wordAff (wordAff s (List.drop (τ₀ + m) (List.ofFn w))).1
                  (List.take m (List.drop τ₀ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
              (1 : ℝ) else 0) ≤
          ∑ τ ∈ Finset.Icc 1 M,
            if isFirstHit s (List.ofFn w) τ then
              1 + ∑ m ∈ Finset.Icc 1 (M - τ),
                if (1 / 2 : ℝ) ≤
                    ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                      (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
                  (1 : ℝ) else 0
            else 0 := by
        have hle := Finset.single_le_sum (f := fun τ =>
          if isFirstHit s (List.ofFn w) τ then
            1 + ∑ m ∈ Finset.Icc 1 (M - τ),
              if (1 / 2 : ℝ) ≤
                  ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                    (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
                (1 : ℝ) else 0
          else 0) (fun τ _ => by
            split_ifs
            · exact add_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
            · exact le_rfl) hτ₀_Icc
        simpa [hτ₀_first] using hle
      -- Show every `j ∈ Hset` with `j > τ₀` has `m = j - τ₀` satisfying `1/2 ≤ D_{τ₀, m} / 2^m`
      have hcount :
          (∑ j ∈ Finset.Icc 1 M, if hitPref s (List.ofFn w) j then (1 : ℝ) else 0) ≤
          1 + ∑ m ∈ Finset.Icc 1 (M - τ₀),
            if (1 / 2 : ℝ) ≤
                ((wordAff (wordAff s (List.drop (τ₀ + m) (List.ofFn w))).1
                  (List.take m (List.drop τ₀ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
              (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter]
        change (∑ _j ∈ Hset, (1 : ℝ)) ≤ _
        rw [← Finset.add_sum_erase Hset (fun _ => (1 : ℝ)) hτ₀_mem]
        apply add_le_add le_rfl
        have hmap : ∀ j ∈ Hset.erase τ₀,
            j - τ₀ ∈ (Finset.Icc 1 (M - τ₀)).filter (fun m =>
              (1 / 2 : ℝ) ≤
                ((wordAff (wordAff s (List.drop (τ₀ + m) (List.ofFn w))).1
                  (List.take m (List.drop τ₀ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m) := by
          intro j hj
          have hjH : j ∈ Hset := Finset.mem_of_mem_erase hj
          have hj_ne : j ≠ τ₀ := Finset.ne_of_mem_erase hj
          have hτ₀_le_j : τ₀ ≤ j := Finset.min'_le Hset j hjH
          have hj_gt : τ₀ < j := lt_of_le_of_ne hτ₀_le_j hj_ne.symm
          have hj_Icc := (Finset.mem_filter.mp hjH).1
          have hj_hit := (Finset.mem_filter.mp hjH).2
          have hj_M := (Finset.mem_Icc.mp hj_Icc).2
          set m := j - τ₀
          have hτm : τ₀ + m = j := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          -- Decompose `take (τ₀ + m) l = take τ₀ l ++ take m (drop τ₀ l)`
          set l := List.ofFn w
          have hl_len : l.length = M := List.length_ofFn
          have htake_split : List.take (τ₀ + m) l = List.take τ₀ l ++ List.take m (List.drop τ₀ l) := by
            apply List.ext_getElem
            · simp [hl_len]; omega
            · intro idx h1 h2
              rw [List.getElem_take, List.getElem_append]
              by_cases hlt : idx < (List.take τ₀ l).length
              · simp only [eq_true hlt, ↓reduceDIte, List.getElem_take]
              · simp only [eq_false hlt, ↓reduceDIte, List.getElem_take, List.getElem_drop]
                have htl : (List.take τ₀ l).length = τ₀ := by simp [hl_len]; omega
                congr 1; omega
          have hdrop_split : List.drop τ₀ l = List.take m (List.drop τ₀ l) ++ List.drop (τ₀ + m) l := by
            rw [← List.drop_drop, List.take_append_drop]
          have hst_mid :
              (wordAff (wordAff s (List.drop (τ₀ + m) l)).1 (List.take m (List.drop τ₀ l))).1 =
              (wordAff s (List.drop τ₀ l)).1 := by
            have happ := (wordAff_append s (List.take m (List.drop τ₀ l)) (List.drop (τ₀ + m) l)).1
            rw [← hdrop_split] at happ
            exact happ.symm
          have hprod :
              (wordAff (wordAff s (List.drop (τ₀ + m) l)).1 (List.take (τ₀ + m) l)).2.1 =
              (wordAff (wordAff s (List.drop τ₀ l)).1 (List.take τ₀ l)).2.1 *
              (wordAff (wordAff s (List.drop (τ₀ + m) l)).1 (List.take m (List.drop τ₀ l))).2.1 := by
            rw [htake_split, (wordAff_append _ _ _).2, hst_mid]
          -- Compare `revSuffixSlope` at `j = τ₀ + m` vs `τ₀`
          have hS_τ := hτ₀_hit.1
          have hS_j := hj_hit.2
          rw [← hτm] at hS_j
          unfold revSuffixSlope at hS_τ hS_j
          have hlen1 : (List.take τ₀ l).length = τ₀ := by simp [hl_len]; omega
          have hlen2 : (List.take (τ₀ + m) l).length = τ₀ + m := by simp [hl_len]; omega
          rw [hlen1] at hS_τ
          rw [hlen2, hprod] at hS_j
          set D_τ := (wordAff (wordAff s (List.drop τ₀ l)).1 (List.take τ₀ l)).2.1
          set D_m := (wordAff (wordAff s (List.drop (τ₀ + m) l)).1 (List.take m (List.drop τ₀ l))).2.1
          have hDτ_pos : (0 : ℝ) < (D_τ : ℝ) := Nat.cast_pos.mpr (wordAff_A_pos _ _)
          have hDm_pos : (0 : ℝ) < (D_m : ℝ) := Nat.cast_pos.mpr (wordAff_A_pos _ _)
          rw [Nat.cast_mul, Real.log_mul hDτ_pos.ne' hDm_pos.ne', Nat.cast_add] at hS_j
          have hlog_le : (m : ℝ) * Real.log 2 - Real.log (D_m : ℝ) ≤ Real.log 2 := by linarith
          have hlog_div : Real.log ((2 : ℝ) ^ m / (D_m : ℝ)) ≤ Real.log 2 := by
            rw [Real.log_div (by positivity) hDm_pos.ne', Real.log_pow]
            exact hlog_le
          have hdiv_le : (2 : ℝ) ^ m / (D_m : ℝ) ≤ 2 := by
            have h1 := Real.exp_le_exp.mpr hlog_div
            rwa [Real.exp_log (by positivity), Real.exp_log (by norm_num)] at h1
          rw [div_le_iff₀ hDm_pos] at hdiv_le
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        have hcard_le : (Hset.erase τ₀).card ≤
            ((Finset.Icc 1 (M - τ₀)).filter (fun m =>
              (1 / 2 : ℝ) ≤
                ((wordAff (wordAff s (List.drop (τ₀ + m) (List.ofFn w))).1
                  (List.take m (List.drop τ₀ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m)).card := by
          apply Finset.card_le_card_of_injOn (fun j => j - τ₀)
          · intro j hj; exact hmap j hj
          · intro j₁ hj₁ j₂ hj₂ heq
            dsimp only at heq
            have h1 : τ₀ ≤ j₁ := Finset.min'_le Hset j₁ (Finset.mem_of_mem_erase hj₁)
            have h2 : τ₀ ≤ j₂ := Finset.min'_le Hset j₂ (Finset.mem_of_mem_erase hj₂)
            omega
        rw [← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          mul_one, mul_one]
        exact_mod_cast hcard_le
      exact hcount.trans hsingle_le
    · have hemp : Hset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hlhs0 : (∑ j ∈ Finset.Icc 1 M, if hitPref s (List.ofFn w) j then (1 : ℝ) else 0) = 0 := by
        rw [← Finset.sum_filter]; change (∑ _j ∈ Hset, (1 : ℝ)) = 0; rw [hemp, Finset.sum_empty]
      rw [hlhs0]
      apply Finset.sum_nonneg; intro τ _
      split_ifs
      · exact add_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
      · exact le_rfl
  -- Step 3: Split expectation at `(τ, m)` using `revWordProb_prefix_marginal_le` + `revWordProb_split`
  set C0 : ℝ := 15 * (1000000 / 837748 : ℝ)
  set lam : ℝ := 996423 / 1000000
  have hfirst_disj : ∀ (s : Fin 5) (w : Fin M → Bool),
      (∑ τ ∈ Finset.Icc 1 M, if isFirstHit s (List.ofFn w) τ then (1 : ℝ) else 0) ≤ 1 := by
    intro s w
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.Icc 1 M).filter (fun τ => isFirstHit s (List.ofFn w) τ)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro τ₁ h₁ τ₂ h₂
      have hf1 := (Finset.mem_filter.mp h₁).2
      have hf2 := (Finset.mem_filter.mp h₂).2
      have hI1 := Finset.mem_Icc.mp (Finset.mem_filter.mp h₁).1
      have hI2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h₂).1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hf2.2 τ₁ (Finset.mem_Ico.mpr ⟨hI1.1, hlt⟩) hf1.1
      · exact hf1.2 τ₂ (Finset.mem_Ico.mpr ⟨hI2.1, hgt⟩) hf2.1
    exact_mod_cast hcard
  have hsum_first_le1 :
      (∑ τ ∈ Finset.Icc 1 M, ∑ s : Fin 5, ∑ w : Fin M → Bool,
        if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ then
          revPathWt M s s_R
        else 0) ≤ 1 := by
    trans (∑ s : Fin 5, ∑ w : Fin M → Bool,
        if (wordAff s (List.ofFn w)).1 = s_R then
          revPathWt M s s_R *
            (∑ τ ∈ Finset.Icc 1 M, if isFirstHit s (List.ofFn w) τ then (1 : ℝ) else 0)
        else 0)
    · apply le_of_eq
      trans (∑ s : Fin 5, ∑ τ ∈ Finset.Icc 1 M, ∑ w : Fin M → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ then
            revPathWt M s s_R else 0)
      · rw [Finset.sum_comm]
      · apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w _
        by_cases hu : (wordAff s (List.ofFn w)).1 = s_R
        · simp only [eq_true hu, true_and, ↓reduceIte, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro τ _; split_ifs <;> ring
        · simp only [eq_false hu, false_and, ↓reduceIte, Finset.sum_const_zero]
    · calc
        (∑ s : Fin 5, ∑ w : Fin M → Bool,
            if (wordAff s (List.ofFn w)).1 = s_R then
              revPathWt M s s_R *
                (∑ τ ∈ Finset.Icc 1 M, if isFirstHit s (List.ofFn w) τ then (1 : ℝ) else 0)
            else 0)
            ≤ ∑ s : Fin 5, ∑ w : Fin M → Bool,
                if (wordAff s (List.ofFn w)).1 = s_R then revPathWt M s s_R else 0 := by
              apply Finset.sum_le_sum; intro s _
              apply Finset.sum_le_sum; intro w _
              split_ifs
              · have := hfirst_disj s w; have := revPathWt_nonneg M s s_R; nlinarith
              · exact le_rfl
        _ = 1 := revPath_prob_sum_eq_one M s_R
  -- Strong-Markov bound for each pair `(τ, m)`
  have hpair_bound : ∀ τ ∈ Finset.Icc 1 M, ∀ m ∈ Finset.Icc 1 (M - τ),
      (∑ s : Fin 5, ∑ w : Fin M → Bool,
        if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ ∧
           (1 / 2 : ℝ) ≤
             ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
               (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
          revPathWt M s s_R
        else 0) ≤
      ((2 : ℝ) ^ (11 / 100 : ℝ) * C0 * lam ^ m) *
        (∑ s : Fin 5, ∑ w : Fin M → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ then
            revPathWt M s s_R
          else 0) := by
    intro τ hτ m hm
    have hτ_Icc := Finset.mem_Icc.mp hτ
    have hm_Icc := Finset.mem_Icc.mp hm
    have hτm_le : τ + m ≤ M := by omega
    -- Project LHS from `M` to `τ + m` via `revWordProb_prefix_marginal_le`
    have hlhs_proj :
        (∑ s : Fin 5, ∑ w : Fin M → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ ∧
             (1 / 2 : ℝ) ≤
               ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                 (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
            revPathWt M s s_R
          else 0) =
        ∑ s : Fin 5, ∑ w : Fin (τ + m) → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ ∧
             (1 / 2 : ℝ) ≤
               ((wordAff s (List.drop τ (List.ofFn w))).2.1 : ℝ) / (2 : ℝ) ^ m then
            revPathWt (τ + m) s s_R
          else 0 := by
      have hm_eq := revWordProb_prefix_marginal_le (τ + m) M hτm_le s_R
        (fun s_mid l => if isFirstHit s_mid l τ ∧
            (1 / 2 : ℝ) ≤ ((wordAff s_mid (List.drop τ l)).2.1 : ℝ) / (2 : ℝ) ^ m then (1 : ℝ) else 0)
      have hhit_inv : ∀ (s : Fin 5) (w : Fin M → Bool) (i : ℕ), i ≤ τ + m →
          (hitPref (wordAff s (List.drop (τ + m) (List.ofFn w))).1
            (List.take (τ + m) (List.ofFn w)) i ↔
          hitPref s (List.ofFn w) i) := by
        intro s w i hi
        dsimp only [hitPref]
        have htk : List.take i (List.take (τ + m) (List.ofFn w)) = List.take i (List.ofFn w) := by
          rw [List.take_take, Nat.min_eq_left hi]
        have hdr :
            (wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
              (List.drop i (List.take (τ + m) (List.ofFn w)))).1 =
            (wordAff s (List.drop i (List.ofFn w))).1 := by
          have happ := (wordAff_append s (List.drop i (List.take (τ + m) (List.ofFn w)))
            (List.drop (τ + m) (List.ofFn w))).1
          have hcat : List.drop i (List.take (τ + m) (List.ofFn w)) ++ List.drop (τ + m) (List.ofFn w) =
              List.drop i (List.ofFn w) := by
            rw [← List.drop_append_of_le_length (by simp; omega), List.take_append_drop]
          rw [hcat] at happ
          exact happ.symm
        rw [htk, hdr]
      have hdrop_take : ∀ (w : Fin M → Bool),
          List.drop τ (List.take (τ + m) (List.ofFn w)) = List.take m (List.drop τ (List.ofFn w)) := by
        intro w
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2
          rw [List.getElem_drop, List.getElem_take, List.getElem_take, List.getElem_drop]
      trans (∑ s : Fin 5, ∑ w : Fin M → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R then
            revPathWt M s s_R *
              (if isFirstHit (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                    (List.take (τ + m) (List.ofFn w)) τ ∧
                  (1 / 2 : ℝ) ≤
                    ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                      (List.drop τ (List.take (τ + m) (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m
               then (1 : ℝ) else 0)
          else 0)
      · apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro w _
        have hfh_iff :
            isFirstHit (wordAff s (List.drop (τ + m) (List.ofFn w))).1
              (List.take (τ + m) (List.ofFn w)) τ ↔
            isFirstHit s (List.ofFn w) τ := by
          dsimp only [isFirstHit]
          rw [hhit_inv s w τ (by omega)]
          constructor
          · rintro ⟨h1, h2⟩; refine ⟨h1, fun i hi => ?_⟩
            have hi_le : i ≤ τ + m := by have := Finset.mem_Ico.mp hi; omega
            rw [← hhit_inv s w i hi_le]; exact h2 i hi
          · rintro ⟨h1, h2⟩; refine ⟨h1, fun i hi => ?_⟩
            have hi_le : i ≤ τ + m := by have := Finset.mem_Ico.mp hi; omega
            rw [hhit_inv s w i hi_le]; exact h2 i hi
        have hd_eq := hdrop_take w
        by_cases hu : (wordAff s (List.ofFn w)).1 = s_R
        · simp only [eq_true hu, true_and, ↓reduceIte, hfh_iff, hd_eq]; split_ifs <;> ring
        · simp only [eq_false hu, false_and, ↓reduceIte]
      · rw [hm_eq]
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro w _
        by_cases hu : (wordAff s (List.ofFn w)).1 = s_R
        · simp only [eq_true hu, true_and, ↓reduceIte]; split_ifs <;> ring
        · simp only [eq_false hu, false_and, ↓reduceIte]
    -- Project RHS from `M` to `τ` via `revWordProb_prefix_marginal_le`
    have hrhs_proj :
        (∑ s : Fin 5, ∑ w : Fin M → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ then
            revPathWt M s s_R
          else 0) =
        ∑ s_τ : Fin 5, ∑ w_τ : Fin τ → Bool,
          if (wordAff s_τ (List.ofFn w_τ)).1 = s_R ∧ isFirstHit s_τ (List.ofFn w_τ) τ then
            revPathWt τ s_τ s_R
          else 0 := by
      have hm_eq := revWordProb_prefix_marginal_le τ M hτ_Icc.2 s_R
        (fun s_mid l => if isFirstHit s_mid l τ then (1 : ℝ) else 0)
      have hhit_inv : ∀ (s : Fin 5) (w : Fin M → Bool) (i : ℕ), i ≤ τ →
          (hitPref (wordAff s (List.drop τ (List.ofFn w))).1 (List.take τ (List.ofFn w)) i ↔
          hitPref s (List.ofFn w) i) := by
        intro s w i hi
        dsimp only [hitPref]
        have htk : List.take i (List.take τ (List.ofFn w)) = List.take i (List.ofFn w) := by
          rw [List.take_take, Nat.min_eq_left hi]
        have hdr :
            (wordAff (wordAff s (List.drop τ (List.ofFn w))).1
              (List.drop i (List.take τ (List.ofFn w)))).1 =
            (wordAff s (List.drop i (List.ofFn w))).1 := by
          have happ := (wordAff_append s (List.drop i (List.take τ (List.ofFn w)))
            (List.drop τ (List.ofFn w))).1
          have hcat : List.drop i (List.take τ (List.ofFn w)) ++ List.drop τ (List.ofFn w) =
              List.drop i (List.ofFn w) := by
            rw [← List.drop_append_of_le_length (by simp; omega), List.take_append_drop]
          rw [hcat] at happ
          exact happ.symm
        rw [htk, hdr]
      trans (∑ s : Fin 5, ∑ w : Fin M → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R then
            revPathWt M s s_R *
              (if isFirstHit (wordAff s (List.drop τ (List.ofFn w))).1 (List.take τ (List.ofFn w)) τ
               then (1 : ℝ) else 0)
          else 0)
      · apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro w _
        have hfh_iff :
            isFirstHit (wordAff s (List.drop τ (List.ofFn w))).1 (List.take τ (List.ofFn w)) τ ↔
            isFirstHit s (List.ofFn w) τ := by
          dsimp only [isFirstHit]
          rw [hhit_inv s w τ le_rfl]
          constructor
          · rintro ⟨h1, h2⟩; refine ⟨h1, fun i hi => ?_⟩
            have hi_le : i ≤ τ := by have := Finset.mem_Ico.mp hi; omega
            rw [← hhit_inv s w i hi_le]; exact h2 i hi
          · rintro ⟨h1, h2⟩; refine ⟨h1, fun i hi => ?_⟩
            have hi_le : i ≤ τ := by have := Finset.mem_Ico.mp hi; omega
            rw [hhit_inv s w i hi_le]; exact h2 i hi
        by_cases hu : (wordAff s (List.ofFn w)).1 = s_R
        · simp only [eq_true hu, true_and, ↓reduceIte, hfh_iff]; split_ifs <;> ring
        · simp only [eq_false hu, false_and, ↓reduceIte]
      · rw [hm_eq]
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro w _
        by_cases hu : (wordAff s (List.ofFn w)).1 = s_R
        · simp only [eq_true hu, true_and, ↓reduceIte]; split_ifs <;> ring
        · simp only [eq_false hu, false_and, ↓reduceIte]
    rw [hlhs_proj, hrhs_proj]
    -- Split `τ + m` via `revWordProb_split τ m s_R`
    have hsp :
        (∑ s : Fin 5, ∑ w : Fin (τ + m) → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ ∧
             (1 / 2 : ℝ) ≤ ((wordAff s (List.drop τ (List.ofFn w))).2.1 : ℝ) / (2 : ℝ) ^ m then
            revPathWt (τ + m) s s_R
          else 0) =
        ∑ s_τ : Fin 5, ∑ w_τ : Fin τ → Bool,
          if (wordAff s_τ (List.ofFn w_τ)).1 = s_R ∧ isFirstHit s_τ (List.ofFn w_τ) τ then
            revPathWt τ s_τ s_R *
              ∑ s : Fin 5, ∑ w_old : Fin m → Bool,
                if (wordAff s (List.ofFn w_old)).1 = s_τ ∧
                   (1 / 2 : ℝ) ≤ ((wordAff s (List.ofFn w_old)).2.1 : ℝ) / (2 : ℝ) ^ m then
                  revPathWt m s s_τ
                else 0
          else 0 := by
      trans (∑ s : Fin 5, ∑ w : Fin (τ + m) → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R then
            revPathWt (τ + m) s s_R *
              (if isFirstHit s (List.ofFn w) τ ∧
                  (1 / 2 : ℝ) ≤ ((wordAff s (List.drop τ (List.ofFn w))).2.1 : ℝ) / (2 : ℝ) ^ m
               then (1 : ℝ) else 0)
          else 0)
      · apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro w _
        by_cases hu : (wordAff s (List.ofFn w)).1 = s_R
        · simp only [eq_true hu, true_and, ↓reduceIte]; split_ifs <;> ring
        · simp only [eq_false hu, false_and, ↓reduceIte]
      · rw [revWordProb_split τ m s_R]
        apply Finset.sum_congr rfl; intro s_τ _
        apply Finset.sum_congr rfl; intro w_τ _
        by_cases hu : (wordAff s_τ (List.ofFn w_τ)).1 = s_R
        · simp only [eq_true hu, true_and, ↓reduceIte]
          have hfh_split : ∀ (s : Fin 5) (w_old : Fin m → Bool),
              (wordAff s (List.ofFn w_old)).1 = s_τ →
              (isFirstHit s (List.ofFn (finAppendEquiv τ m (w_τ, w_old))) τ ↔
                isFirstHit s_τ (List.ofFn w_τ) τ) := by
            intro s w_old hs
            have hhit_sp : ∀ i ≤ τ,
                hitPref s (List.ofFn (finAppendEquiv τ m (w_τ, w_old))) i ↔
                hitPref s_τ (List.ofFn w_τ) i := by
              intro i hi
              dsimp only [hitPref]
              rw [list_ofFn_finAppendEquiv,
                List.take_append_of_le_length (by rw [List.length_ofFn]; exact hi),
                List.drop_append_of_le_length (by rw [List.length_ofFn]; exact hi),
                (wordAff_append s (List.drop i (List.ofFn w_τ)) (List.ofFn w_old)).1, hs]
            dsimp only [isFirstHit]
            rw [hhit_sp τ le_rfl]
            constructor
            · rintro ⟨h1, h2⟩; refine ⟨h1, fun i hi => ?_⟩
              have hi_le : i ≤ τ := by have := Finset.mem_Ico.mp hi; omega
              rw [← hhit_sp i hi_le]; exact h2 i hi
            · rintro ⟨h1, h2⟩; refine ⟨h1, fun i hi => ?_⟩
              have hi_le : i ≤ τ := by have := Finset.mem_Ico.mp hi; omega
              rw [hhit_sp i hi_le]; exact h2 i hi
          by_cases hfh : isFirstHit s_τ (List.ofFn w_τ) τ
          · simp only [eq_true hfh, ↓reduceIte]
            congr 1
            apply Finset.sum_congr rfl; intro s _
            apply Finset.sum_congr rfl; intro w_old _
            by_cases hs : (wordAff s (List.ofFn w_old)).1 = s_τ
            · have hdrop_eq : List.drop τ (List.ofFn (finAppendEquiv τ m (w_τ, w_old))) = List.ofFn w_old := by
                rw [list_ofFn_finAppendEquiv, List.drop_append_of_le_length (by simp),
                  List.drop_of_length_le (by simp), List.nil_append]
              simp only [eq_true hs, eq_true ((hfh_split s w_old hs).mpr hfh), hdrop_eq,
                true_and, ↓reduceIte]
              split_ifs <;> ring
            · simp only [eq_false hs, false_and, ↓reduceIte]
          · simp only [eq_false hfh, ↓reduceIte]
            rw [mul_eq_zero]; right
            apply Finset.sum_eq_zero; intro s _
            apply Finset.sum_eq_zero; intro w_old _
            by_cases hs : (wordAff s (List.ofFn w_old)).1 = s_τ
            · have hnfh : ¬ isFirstHit s (List.ofFn (finAppendEquiv τ m (w_τ, w_old))) τ :=
                mt (hfh_split s w_old hs).mp hfh
              simp only [eq_true hs, eq_false hnfh, false_and, ↓reduceIte, mul_zero]
            · simp only [eq_false hs, ↓reduceIte]
        · simp only [eq_false hu, false_and, ↓reduceIte]
    rw [hsp]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro s_τ _
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro w_τ _
    split_ifs
    · rw [mul_comm ((2 : ℝ) ^ (11 / 100 : ℝ) * C0 * lam ^ m)]
      exact mul_le_mul_of_nonneg_left (rev_slope_le_log2_frac_bound m s_τ)
        (revPathWt_nonneg τ s_τ s_R)
    · linarith
  -- Step 4: Assemble total bound using geometric series + `param_stage4_C1_lt_16230`
  have hgeom : ∀ k : ℕ, (∑ m ∈ Finset.Icc 1 k, lam ^ m) ≤ 996423 / 3577 := by
    intro k
    have hshift : (∑ m ∈ Finset.Icc 1 k, lam ^ m) = lam * ∑ i ∈ Finset.range k, lam ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_nbij (fun m => m - 1)
      · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
      · intro m₁ h₁ m₂ h₂ heq
        have hm1 := Finset.mem_Icc.mp (Finset.mem_coe.mp h₁)
        have hm2 := Finset.mem_Icc.mp (Finset.mem_coe.mp h₂)
        dsimp only at heq; omega
      · intro i hi
        have hmem := Finset.mem_range.mp (Finset.mem_coe.mp hi)
        exact ⟨i + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [← pow_succ', Nat.sub_add_cancel hm1]
    rw [hshift]
    have hgeo := ladder_geom_sum_le lam (by unfold lam; norm_num) (by unfold lam; norm_num) k
    have hmul := mul_le_mul_of_nonneg_left hgeo (by unfold lam; norm_num : 0 ≤ lam)
    dsimp only [lam] at hmul
    norm_num at hmul
    exact hmul
  have hinner_le :
      (∑ s : Fin 5, ∑ w : Fin M → Bool,
        if (wordAff s (List.ofFn w)).1 = s_R then
          revPathWt M s s_R *
            (∑ j ∈ Finset.Icc 1 M, if hitPref s (List.ofFn w) j then (1 : ℝ) else 0)
        else 0) ≤
      1 + (2 : ℝ) ^ (11 / 100 : ℝ) * C0 * (996423 / 3577 : ℝ) := by
    have h1 :
        (∑ s : Fin 5, ∑ w : Fin M → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R then
            revPathWt M s s_R *
              (∑ j ∈ Finset.Icc 1 M, if hitPref s (List.ofFn w) j then (1 : ℝ) else 0)
          else 0) ≤
        ∑ τ ∈ Finset.Icc 1 M,
          ((∑ s : Fin 5, ∑ w : Fin M → Bool,
              if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ then
                revPathWt M s s_R else 0) +
           ∑ m ∈ Finset.Icc 1 (M - τ),
             ∑ s : Fin 5, ∑ w : Fin M → Bool,
               if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ ∧
                  (1 / 2 : ℝ) ≤
                    ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                      (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
                 revPathWt M s s_R else 0) := by
      have hle_pt :
          (∑ s : Fin 5, ∑ w : Fin M → Bool,
            if (wordAff s (List.ofFn w)).1 = s_R then
              revPathWt M s s_R *
                (∑ j ∈ Finset.Icc 1 M, if hitPref s (List.ofFn w) j then (1 : ℝ) else 0)
            else 0) ≤
          ∑ s : Fin 5, ∑ w : Fin M → Bool,
            if (wordAff s (List.ofFn w)).1 = s_R then
              revPathWt M s s_R *
                (∑ τ ∈ Finset.Icc 1 M,
                  if isFirstHit s (List.ofFn w) τ then
                    1 + ∑ m ∈ Finset.Icc 1 (M - τ),
                      if (1 / 2 : ℝ) ≤
                          ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                            (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
                        (1 : ℝ) else 0
                  else 0)
            else 0 := by
        apply Finset.sum_le_sum; intro s _
        apply Finset.sum_le_sum; intro w _
        split_ifs
        · exact mul_le_mul_of_nonneg_left (hpt_firstHit s w) (revPathWt_nonneg M s s_R)
        · exact le_rfl
      refine hle_pt.trans_eq ?_
      -- Interchange `τ` to outer sum and split `1 + ∑ m`
      trans (∑ τ ∈ Finset.Icc 1 M, ∑ s : Fin 5, ∑ w : Fin M → Bool,
          if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ then
            revPathWt M s s_R +
              ∑ m ∈ Finset.Icc 1 (M - τ),
                if (1 / 2 : ℝ) ≤
                    ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                      (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
                  revPathWt M s s_R else 0
          else 0)
      · trans (∑ s : Fin 5, ∑ τ ∈ Finset.Icc 1 M, ∑ w : Fin M → Bool,
            if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ then
              revPathWt M s s_R +
                ∑ m ∈ Finset.Icc 1 (M - τ),
                  if (1 / 2 : ℝ) ≤
                      ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                        (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
                    revPathWt M s s_R else 0
            else 0)
        · apply Finset.sum_congr rfl; intro s _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w _
          by_cases hu : (wordAff s (List.ofFn w)).1 = s_R
          · simp only [eq_true hu, true_and, ↓reduceIte, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro τ _
            split_ifs
            · rw [mul_add, mul_one, Finset.mul_sum]
              congr 1; apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
            · ring
          · simp only [eq_false hu, false_and, ↓reduceIte, Finset.sum_const_zero]
        · rw [Finset.sum_comm]
      · apply Finset.sum_congr rfl; intro τ _
        have hsplit_add :
            (∑ s : Fin 5, ∑ w : Fin M → Bool,
              if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ then
                revPathWt M s s_R +
                  ∑ m ∈ Finset.Icc 1 (M - τ),
                    if (1 / 2 : ℝ) ≤
                        ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                          (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
                      revPathWt M s s_R else 0
              else 0) =
            (∑ s : Fin 5, ∑ w : Fin M → Bool,
              if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ then
                revPathWt M s s_R else 0) +
            (∑ s : Fin 5, ∑ w : Fin M → Bool, ∑ m ∈ Finset.Icc 1 (M - τ),
              if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ ∧
                 (1 / 2 : ℝ) ≤
                   ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                     (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
                revPathWt M s s_R else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro s _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro w _
          by_cases h1 : (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ
          · simp only [eq_true h1, ↓reduceIte]
            congr 1; apply Finset.sum_congr rfl; intro m _
            have h1' : (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ := h1
            simp only [eq_true h1'.1, eq_true h1'.2, true_and]
          · simp only [eq_false h1, ↓reduceIte, zero_add]
            symm; apply Finset.sum_eq_zero; intro m _
            have : ¬ ((wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ ∧
              (1 / 2 : ℝ) ≤
                ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                  (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m) := by tauto
            simp only [eq_false this, ↓reduceIte]
        rw [hsplit_add]
        congr 1
        trans (∑ s : Fin 5, ∑ m ∈ Finset.Icc 1 (M - τ), ∑ w : Fin M → Bool,
            if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ ∧
               (1 / 2 : ℝ) ≤
                 ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                   (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
              revPathWt M s s_R else 0)
        · apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
    refine h1.trans ?_
    have h2 :
        (∑ τ ∈ Finset.Icc 1 M,
          ((∑ s : Fin 5, ∑ w : Fin M → Bool,
              if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ then
                revPathWt M s s_R else 0) +
           ∑ m ∈ Finset.Icc 1 (M - τ),
             ∑ s : Fin 5, ∑ w : Fin M → Bool,
               if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ ∧
                  (1 / 2 : ℝ) ≤
                    ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                      (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
                 revPathWt M s s_R else 0)) ≤
        (1 + (2 : ℝ) ^ (11 / 100 : ℝ) * C0 * (996423 / 3577 : ℝ)) *
          (∑ τ ∈ Finset.Icc 1 M, ∑ s : Fin 5, ∑ w : Fin M → Bool,
            if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ then
              revPathWt M s s_R else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro τ hτ
      set pτ := ∑ s : Fin 5, ∑ w : Fin M → Bool,
        if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ then
          revPathWt M s s_R else 0
      have hpτ_nn : 0 ≤ pτ := Finset.sum_nonneg (fun s _ => Finset.sum_nonneg (fun w _ => by
        split_ifs
        · exact revPathWt_nonneg M s s_R
        · exact le_rfl))
      have hm_sum :
          (∑ m ∈ Finset.Icc 1 (M - τ),
            ∑ s : Fin 5, ∑ w : Fin M → Bool,
              if (wordAff s (List.ofFn w)).1 = s_R ∧ isFirstHit s (List.ofFn w) τ ∧
                 (1 / 2 : ℝ) ≤
                   ((wordAff (wordAff s (List.drop (τ + m) (List.ofFn w))).1
                     (List.take m (List.drop τ (List.ofFn w)))).2.1 : ℝ) / (2 : ℝ) ^ m then
                revPathWt M s s_R else 0) ≤
          ((2 : ℝ) ^ (11 / 100 : ℝ) * C0 * (996423 / 3577 : ℝ)) * pτ := by
        calc
          _ ≤ ∑ m ∈ Finset.Icc 1 (M - τ), ((2 : ℝ) ^ (11 / 100 : ℝ) * C0 * lam ^ m) * pτ :=
                Finset.sum_le_sum (fun m hm => hpair_bound τ hτ m hm)
          _ = ((2 : ℝ) ^ (11 / 100 : ℝ) * C0) * (∑ m ∈ Finset.Icc 1 (M - τ), lam ^ m) * pτ := by
                rw [mul_right_comm _ (∑ m ∈ Finset.Icc 1 (M - τ), lam ^ m) pτ, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro m _; ring
          _ ≤ ((2 : ℝ) ^ (11 / 100 : ℝ) * C0) * (996423 / 3577 : ℝ) * pτ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hgeom (M - τ)) (by positivity)) hpτ_nn
          _ = ((2 : ℝ) ^ (11 / 100 : ℝ) * C0 * (996423 / 3577 : ℝ)) * pτ := by ring
      linarith
    exact h2.trans (by
      have hc_nn : 0 ≤ 1 + (2 : ℝ) ^ (11 / 100 : ℝ) * C0 * (996423 / 3577 : ℝ) := by positivity
      calc _ ≤ (1 + (2 : ℝ) ^ (11 / 100 : ℝ) * C0 * (996423 / 3577 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hsum_first_le1 hc_nn
        _ = _ := mul_one _)
  have hC1 := param_stage4_C1_lt_16230
  have hC1' : 3 * (1 + (2 : ℝ) ^ (11 / 100 : ℝ) * C0 * (996423 / 3577 : ℝ)) < 16230 := by
    dsimp only [C0]
    convert hC1 using 3; ring
  linarith

/-- **Section 3 Narrow-Shell Coarse Upper Bound:**
    For `x ≥ exp(10^50)`, any dyadic shell `I = Finset.Ioc X (2 * X)` inside `[x^α, x^{α^3}]`,
    `Z_I = harmonicSum I`, and every `u ∈ (1/2, 1]`, the positive excess of the
    `stageQStar x`-marginal of `idealMeasure` over `32460 * (1 / slopeDrift) * revBarrierMeasure`
    is at most `(Real.log x)^(-(1/3 : ℝ))`. -/
theorem narrow_coarse_upper_bound (x : ℝ) (hx : Real.exp ((10 : ℝ) ^ 50) ≤ x)
    (X : ℕ) (hX_lo : x ^ stageAlpha ≤ (X : ℝ))
    {u : ℝ} (hu1 : 1 / 2 < u) (hu2 : u ≤ 1) :
    let Z := harmonicSum (Finset.Ioc X (2 * X))
    (∑ a₀ : ZMod (stageQStar x),
      max (modMarginal (stageQStar_dvd_stageQ x) (idealMeasure x (X : ℝ) (2 * (X : ℝ)) Z u) a₀ -
           32460 * ((1 / slopeDrift) * revBarrierMeasure x u a₀)) 0) ≤
    (Real.log x) ^ (-(1 / 3 : ℝ)) := by
  classical
  dsimp only
  set L := Real.log x
  set K := stageK x
  set R := stageR x
  let qStar := stageQStar x
  set Z := harmonicSum (Finset.Ioc X (2 * X))
  have hL_ge : (10 : ℝ) ^ 50 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 50 by norm_num]
  have hx_gt1 : 1 < x := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50)
    have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
    linarith
  have hx_pos : 0 < x := by linarith
  have hX1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ x ^ stageAlpha := Real.one_le_rpow hx_gt1.le (by unfold stageAlpha; norm_num)
    exact_mod_cast (h1.trans hX_lo)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hZ_ge : (1 / 2 : ℝ) ≤ Z := harmonicSum_Ioc_ge_half hX1 le_rfl
  have hZ_pos : 0 < Z := by linarith
  -- Pointwise domination: `coarseFactorized ≤ 32460 * (1 / slopeDrift) * revBarrierMeasure`
  have hdom : ∀ a₀ : ZMod qStar,
      coarseFactorized x (X : ℝ) (2 * (X : ℝ)) Z u a₀ ≤
        32460 * ((1 / slopeDrift) * revBarrierMeasure x u a₀) := by
    intro a₀
    unfold coarseFactorized revBarrierMeasure
    dsimp only
    have hmu_pos : 0 < slopeDrift := lt_trans (by norm_num) slopeDrift_gt_one_sixtieth
    have hmu_lt1 : slopeDrift < 1 := slopeDrift_lt_one
    have h32460 : (1 / Z) * 16230 ≤ 32460 * (1 / slopeDrift) := by
      have h1Z : (1 / Z) * 16230 ≤ 32460 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hZ_pos]; linarith
      have h1mu : (1 : ℝ) ≤ 1 / slopeDrift := (one_le_div hmu_pos).mpr hmu_lt1.le
      nlinarith
    have hmul_sum :
        32460 * ((1 / slopeDrift) *
          ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
            ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
              if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
                 qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1 ∧
                 earlyBarrier x s_R (List.ofFn w_R) u ∧
                 revSuffixRes qStar R (wordAff s_R (List.ofFn w_R)).2.2 = a₀ then
                revPathWt R s_R u_end
              else 0) =
        ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
          ∑ s_R : Fin 5, ∑ w_R : Fin R → Bool,
            if (wordAff s_R (List.ofFn w_R)).1 = u_end ∧
               qStar ∣ (wordAff s_R (List.ofFn w_R)).2.1 ∧
               earlyBarrier x s_R (List.ofFn w_R) u ∧
               revSuffixRes qStar R (wordAff s_R (List.ofFn w_R)).2.2 = a₀ then
              revPathWt R s_R u_end * (32460 * (1 / slopeDrift))
            else 0 := by
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u_end _
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro s_R _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w_R _
      split_ifs <;> ring
    rw [hmul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro u_end _
    rw [mul_left_comm, Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by have := piNum_pos_real u_end; positivity)
    apply Finset.sum_le_sum; intro s_R _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro w_R _
    split_ifs
    · have hlog2 :
          Real.log (2 * (X : ℝ) / (x * u)) - revSuffixSlope s_R (List.ofFn w_R) =
          (Real.log ((X : ℝ) / (x * u)) - revSuffixSlope s_R (List.ofFn w_R)) + Real.log 2 := by
        have hrew : 2 * (X : ℝ) / (x * u) = 2 * ((X : ℝ) / (x * u)) := by ring
        rw [hrew, Real.log_mul (by norm_num) (by positivity)]
        ring
      rw [hlog2]
      set Ash := Real.log ((X : ℝ) / (x * u)) - revSuffixSlope s_R (List.ofFn w_R)
      have hocc_le := narrow_occReward_le Ash (K - R) s_R
      have hrew_lhs : (1 / Z) * (revPathWt R s_R u_end * occReward Ash (Ash + Real.log 2) (K - R) s_R) =
          revPathWt R s_R u_end * ((1 / Z) * occReward Ash (Ash + Real.log 2) (K - R) s_R) := by ring
      rw [hrew_lhs]
      apply mul_le_mul_of_nonneg_left _ (revPathWt_nonneg R s_R u_end)
      exact (mul_le_mul_of_nonneg_left hocc_le (by positivity)).trans h32460
    · simp
  -- Bound positive excess by `l1Dist (modMarginal idealMeasure) coarseFactorized`
  have hpos_le_l1 :
      (∑ a₀ : ZMod qStar,
        max (modMarginal (stageQStar_dvd_stageQ x) (idealMeasure x (X : ℝ) (2 * (X : ℝ)) Z u) a₀ -
             32460 * ((1 / slopeDrift) * revBarrierMeasure x u a₀)) 0) ≤
      l1Dist (modMarginal (stageQStar_dvd_stageQ x) (idealMeasure x (X : ℝ) (2 * (X : ℝ)) Z u))
             (coarseFactorized x (X : ℝ) (2 * (X : ℝ)) Z u) := by
    unfold l1Dist
    apply Finset.sum_le_sum; intro a₀ _
    have hd := hdom a₀
    rw [max_le_iff]
    exact ⟨le_trans (by linarith) (le_abs_self _), abs_nonneg _⟩
  -- Bound `l1Dist` via `modMarginal_idealMeasure_l1_coarseFactorized` and `exp_neg_le_24_div_pow4`
  have hcf := modMarginal_idealMeasure_l1_coarseFactorized x (X : ℝ) (2 * (X : ℝ)) Z hx hX_lo
    (by linarith) hZ_pos hu1 hu2
  have hR_ge : L / 200000 ≤ (R : ℝ) := by
    have h1 : L / 100000 - 1 < (R : ℝ) := Nat.sub_one_lt_floor (L / 100000)
    linarith [show (10 : ℝ) ^ 50 ≥ 1000000 by norm_num]
  have hK_le : (K : ℝ) ≤ L / 20 := Nat.floor_le (by linarith)
  have ht1 : L / (10 : ℝ) ^ 14 ≤ (R : ℝ) / 466560000 := by
    linarith [show (200000 * 466560000 : ℝ) ≤ (10 : ℝ) ^ 14 by norm_num]
  have hexp2 : Real.exp (-(R : ℝ) / 207360000) ≤ Real.exp (-(R : ℝ) / 466560000) :=
    Real.exp_le_exp.mpr (by have : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R; linarith)
  have hexp1 : Real.exp (-(R : ℝ) / 466560000) ≤ 24 * ((10 : ℝ) ^ 14) ^ 4 / L ^ 4 := by
    have hpos : 0 < (R : ℝ) / 466560000 := by linarith [show (0 : ℝ) < L / (10 : ℝ) ^ 14 by positivity]
    have h1 : Real.exp (-(R : ℝ) / 466560000) = Real.exp (-((R : ℝ) / 466560000)) := by ring_nf
    rw [h1]
    refine (exp_neg_le_24_div_pow4 hpos).trans ?_
    have hpow : (L / (10 : ℝ) ^ 14) ^ 4 ≤ ((R : ℝ) / 466560000) ^ 4 :=
      pow_le_pow_left₀ (by positivity) ht1 4
    calc 24 / ((R : ℝ) / 466560000) ^ 4
        ≤ 24 / (L / (10 : ℝ) ^ 14) ^ 4 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      _ = 24 * ((10 : ℝ) ^ 14) ^ 4 / L ^ 4 := by rw [div_pow, div_div_eq_mul_div]
  have hKZ : (K : ℝ) / Z ≤ L / 10 := by
    rw [div_le_iff₀ hZ_pos]
    have h1 := mul_le_mul_of_nonneg_left hZ_ge (by positivity : (0 : ℝ) ≤ L / 10)
    linarith
  have hbound : (K : ℝ) / Z *
      (9 * Real.exp (-(R : ℝ) / 207360000) +
        (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000)) ≤ 1 / L := by
    have hsum_e : 9 * Real.exp (-(R : ℝ) / 207360000) +
        (1399680003 : ℝ) * Real.exp (-(R : ℝ) / 466560000) ≤
        (1400000000 : ℝ) * (24 * ((10 : ℝ) ^ 14) ^ 4 / L ^ 4) := by
      linarith [hexp1, hexp2, Real.exp_pos (-(R : ℝ) / 466560000)]
    have hmul := mul_le_mul hKZ hsum_e (by positivity) (by positivity)
    have hnum : (L / 10) * ((1400000000 : ℝ) * (24 * ((10 : ℝ) ^ 14) ^ 4 / L ^ 4)) ≤ 1 / L := by
      rw [show (L / 10) * ((1400000000 : ℝ) * (24 * ((10 : ℝ) ^ 14) ^ 4 / L ^ 4)) =
          (140000000 * 24 * ((10 : ℝ) ^ 14) ^ 4) / L ^ 3 by field_simp [hL_pos.ne']; ring]
      rw [div_le_div_iff₀ (pow_pos hL_pos 3) hL_pos]
      have hL2 : (10 : ℝ) ^ 100 ≤ L ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hL_ge 2
        have h100 : ((10 : ℝ) ^ 50) ^ (2 : ℕ) = (10 : ℝ) ^ 100 := by norm_num
        linarith
      have hcoef : (140000000 * 24 * ((10 : ℝ) ^ 14) ^ 4 : ℝ) ≤ (10 : ℝ) ^ 100 := by norm_num
      have hmulL := mul_le_mul_of_nonneg_left (hcoef.trans hL2) hL_pos.le
      have hL3 : L * L ^ 2 = L ^ 3 := by ring
      linarith
    exact hmul.trans hnum
  have h1L_le : 1 / L ≤ L ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hL_pos.le, ← one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hL_pos _)
    have hL1 : (1 : ℝ) ≤ L := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num]
    calc L ^ (1 / 3 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  exact hpos_le_l1.trans ((hcf.trans hbound).trans h1L_le)

/-! ## 4. Lifted Ideal Comparisons on `ZMod (stageQ x)` (Coarse + Proposition 2.1) -/

/-- Exact positive-part isometry under `uniformLift`: for any `c : ℝ`,
    `∑_{a : ZMod q} max (uniformLift μ a - c * uniformLift ν a) 0 = ∑_{a₀ : ZMod q₀} max (μ a₀ - c * ν a₀) 0`. -/
theorem posPartDist_uniformLift {q₀ q : ℕ} [NeZero q₀] [NeZero q] (hdvd : q₀ ∣ q)
    (c : ℝ) (μ ν : ZMod q₀ → ℝ) :
    (∑ a : ZMod q, max (uniformLift hdvd μ a - c * uniformLift hdvd ν a) 0) =
      ∑ a₀ : ZMod q₀, max (μ a₀ - c * ν a₀) 0 := by
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₀))
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hratio_pos : (0 : ℝ) < (q₀ : ℝ) / (q : ℝ) := div_pos hq₀_pos hq_pos
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun a : ZMod q => ZMod.castHom hdvd (ZMod q₀) a)
    (fun _ _ => Finset.mem_univ _)
    (fun a : ZMod q => max (uniformLift hdvd μ a - c * uniformLift hdvd ν a) 0)
  rw [← hfib]
  apply Finset.sum_congr rfl; intro a₀ _
  have hconst : ∀ a ∈ Finset.univ.filter (fun a : ZMod q => ZMod.castHom hdvd (ZMod q₀) a = a₀),
      max (uniformLift hdvd μ a - c * uniformLift hdvd ν a) 0 =
      ((q₀ : ℝ) / (q : ℝ)) * max (μ a₀ - c * ν a₀) 0 := by
    intro a ha
    have heq : ZMod.castHom hdvd (ZMod q₀) a = a₀ := (Finset.mem_filter.mp ha).2
    unfold uniformLift
    rw [heq, show ((q₀ : ℝ) / (q : ℝ)) * μ a₀ - c * (((q₀ : ℝ) / (q : ℝ)) * ν a₀) =
        ((q₀ : ℝ) / (q : ℝ)) * (μ a₀ - c * ν a₀) by ring]
    symm
    rw [mul_max_of_nonneg _ _ hratio_pos.le, mul_zero]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_zmod_castHom_fiber hdvd a₀]
  have hq_div : ((q / q₀ : ℕ) : ℝ) * ((q₀ : ℝ) / (q : ℝ)) = 1 := by
    rcases hdvd with ⟨m, rfl⟩
    have hm_pos : 0 < m := by
      have hq := Nat.pos_of_ne_zero (NeZero.ne (q₀ * m))
      exact Nat.pos_of_mul_pos_left hq
    rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero (NeZero.ne q₀))]
    push_cast
    field_simp [hq₀_pos.ne', (Nat.cast_pos.mpr hm_pos).ne']
  rw [← mul_assoc, hq_div, one_mul]

/-- **Section 3 Ideal Narrow-to-Wide One-Sided `L^1` Comparison on `ZMod (stageQ x)`:**
    Combining `narrow_coarse_upper_bound`, `wide_coarse_marginal_approx`, `posPartDist_uniformLift`,
    `l1Dist_uniformLift`, and Proposition 2.1 (`stage3_fine_residue_elimination`) gives a uniform
    `O((Real.log x)^(-1/3))` one-sided `L^1` bound pointwise in `u ∈ (1/2, 1]`. -/
theorem ideal_narrow_to_wide_l1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ x₀ : ℝ, Real.exp ((10 : ℝ) ^ 50) ≤ x₀ ∧
      ∀ (x : ℝ), x₀ ≤ x →
        ∀ (X a b : ℕ),
          x ^ stageAlpha ≤ (X : ℝ) → (2 * X : ℝ) ≤ x ^ (stageAlpha ^ 3) →
          x ^ stageAlpha ≤ (a : ℝ) → 2 * a ≤ b → (b : ℝ) ≤ x ^ (stageAlpha ^ 3) →
          Real.log x / 20000 ≤ Real.log ((b : ℝ) / (a : ℝ)) →
          ∀ (u : ℝ), 1 / 2 < u → u ≤ 1 →
            let Z_I := harmonicSum (Finset.Ioc X (2 * X))
            let Z_0 := harmonicSum (Finset.Ioc a b)
            (∑ r : ZMod (stageQ x),
              max (idealMeasure x (X : ℝ) (2 * (X : ℝ)) Z_I u r -
                   32460 * idealMeasure x (a : ℝ) (b : ℝ) Z_0 u r) 0) ≤
            C * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
  rcases stage3_fine_residue_elimination with ⟨C_p21, hC_p21_nn, x₀_p21, _, hP21⟩
  refine ⟨1 + 32460 * 360000 + (1 + 32460) * C_p21, by positivity,
    max x₀_p21 (Real.exp ((10 : ℝ) ^ 50)), le_max_right _ _, ?_⟩
  intro x hx X a b hX_lo hX_hi ha h2a hb hwidth u hu1 hu2
  dsimp only
  have hx_p21 : x₀_p21 ≤ x := le_trans (le_max_left _ _) hx
  have hx_exp : Real.exp ((10 : ℝ) ^ 50) ≤ x := le_trans (le_max_right _ _) hx
  set L := Real.log x
  have hL_ge : (10 : ℝ) ^ 50 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx_exp
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 50 by norm_num]
  set Z_I := harmonicSum (Finset.Ioc X (2 * X))
  set Z_0 := harmonicSum (Finset.Ioc a b)
  let μ_I := idealMeasure x (X : ℝ) (2 * (X : ℝ)) Z_I u
  let μ_0 := idealMeasure x (a : ℝ) (b : ℝ) Z_0 u
  let hdvd := stageQStar_dvd_stageQ x
  let lift_I := uniformLift hdvd (modMarginal hdvd μ_I)
  let lift_0 := uniformLift hdvd (modMarginal hdvd μ_0)
  let lift_ref := uniformLift hdvd (fun a₀ => (1 / slopeDrift) * revBarrierMeasure x u a₀)
  -- Apply Proposition 2.1 to both `I` and `I_0`
  have hP21_I : l1Dist μ_I lift_I ≤ C_p21 / L ^ 2 := by
    have h := hP21 x (X : ℝ) (2 * (X : ℝ)) hx_p21 hX_lo (by linarith)
      (by exact_mod_cast hX_hi) u hu1 hu2
    have hfl1 : Nat.floor (X : ℝ) = X := Nat.floor_natCast X
    have hfl2 : Nat.floor (2 * (X : ℝ)) = 2 * X := by
      rw [show (2 * (X : ℝ)) = ((2 * X : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    simpa only [hfl1, hfl2, Z_I, μ_I, lift_I] using h
  have hP21_0 : l1Dist μ_0 lift_0 ≤ C_p21 / L ^ 2 := by
    have h := hP21 x (a : ℝ) (b : ℝ) hx_p21 ha (by exact_mod_cast h2a) hb u hu1 hu2
    have hfl1 : Nat.floor (a : ℝ) = a := Nat.floor_natCast a
    have hfl2 : Nat.floor (b : ℝ) = b := Nat.floor_natCast b
    simpa only [hfl1, hfl2, Z_0, μ_0, lift_0] using h
  -- Coarse bounds lifted to `ZMod (stageQ x)`
  have hwide := wide_coarse_marginal_approx x hx_exp a b ha hb hwidth hu1 hu2
  have hnarrow := narrow_coarse_upper_bound x hx_exp X hX_lo hu1 hu2
  have hlift_wide : l1Dist lift_0 lift_ref ≤ 360000 * L ^ (-(1 / 3 : ℝ)) := by
    dsimp only [lift_0, lift_ref]
    rw [l1Dist_uniformLift hdvd]
    exact hwide
  have hlift_narrow : (∑ r : ZMod (stageQ x), max (lift_I r - 32460 * lift_ref r) 0) ≤
      L ^ (-(1 / 3 : ℝ)) := by
    dsimp only [lift_I, lift_ref]
    rw [posPartDist_uniformLift hdvd 32460]
    exact hnarrow
  -- Pointwise triangle inequality for `max (· - 32460 * ·) 0`
  have htri :
      (∑ r : ZMod (stageQ x), max (μ_I r - 32460 * μ_0 r) 0) ≤
      (∑ r : ZMod (stageQ x), max (lift_I r - 32460 * lift_ref r) 0) +
      l1Dist μ_I lift_I + 32460 * l1Dist lift_0 lift_ref + 32460 * l1Dist μ_0 lift_0 := by
    unfold l1Dist
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro r _
    have h1 : μ_I r - lift_I r ≤ |μ_I r - lift_I r| := le_abs_self _
    have h2 : lift_ref r - lift_0 r ≤ |lift_0 r - lift_ref r| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h3 : lift_0 r - μ_0 r ≤ |μ_0 r - lift_0 r| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hm1 : lift_I r - 32460 * lift_ref r ≤ max (lift_I r - 32460 * lift_ref r) 0 := le_max_left _ _
    have hm0 : 0 ≤ max (lift_I r - 32460 * lift_ref r) 0 := le_max_right _ _
    rw [max_le_iff]
    constructor
    · linarith
    · linarith [abs_nonneg (μ_I r - lift_I r), abs_nonneg (lift_0 r - lift_ref r),
        abs_nonneg (μ_0 r - lift_0 r)]
  -- Compare `1 / L^2 ≤ L^(-1/3)` since `L ≥ 1`
  have hL2_le : 1 / L ^ 2 ≤ L ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hL_pos.le, ← one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hL_pos _)
    have hL1 : (1 : ℝ) ≤ L := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num]
    calc L ^ (1 / 3 : ℝ) ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hP21_scale : C_p21 / L ^ 2 ≤ C_p21 * L ^ (-(1 / 3 : ℝ)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hL2_le hC_p21_nn
  linarith

/-- **Section 3 Ideal Wide-vs-Wide `L^1` Stabilization on `ZMod (stageQ x)`:**
    Any two wide windows `(a₁, b₁]` and `(a₂, b₂]` inside `[x^α, x^{α^3}]` with
    `log(b_i / a_i) ≥ (Real.log x) / 20000` have `l1Dist (idealMeasure_1 u) (idealMeasure_2 u) ≤ C * (Real.log x)^(-1/3)`
    uniformly in `u ∈ (1/2, 1]`. -/
theorem ideal_wide_to_wide_l1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ x₀ : ℝ, Real.exp ((10 : ℝ) ^ 50) ≤ x₀ ∧
      ∀ (x : ℝ), x₀ ≤ x →
        ∀ (a₁ b₁ a₂ b₂ : ℕ),
          x ^ stageAlpha ≤ (a₁ : ℝ) → 2 * a₁ ≤ b₁ → (b₁ : ℝ) ≤ x ^ (stageAlpha ^ 3) →
          Real.log x / 20000 ≤ Real.log ((b₁ : ℝ) / (a₁ : ℝ)) →
          x ^ stageAlpha ≤ (a₂ : ℝ) → 2 * a₂ ≤ b₂ → (b₂ : ℝ) ≤ x ^ (stageAlpha ^ 3) →
          Real.log x / 20000 ≤ Real.log ((b₂ : ℝ) / (a₂ : ℝ)) →
          ∀ (u : ℝ), 1 / 2 < u → u ≤ 1 →
            let Z₁ := harmonicSum (Finset.Ioc a₁ b₁)
            let Z₂ := harmonicSum (Finset.Ioc a₂ b₂)
            l1Dist (idealMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ u)
                   (idealMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ u) ≤
            C * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
  rcases stage3_fine_residue_elimination with ⟨C_p21, hC_p21_nn, x₀_p21, _, hP21⟩
  refine ⟨720000 + 2 * C_p21, by positivity,
    max x₀_p21 (Real.exp ((10 : ℝ) ^ 50)), le_max_right _ _, ?_⟩
  intro x hx a₁ b₁ a₂ b₂ ha₁ h2a₁ hb₁ hw₁ ha₂ h2a₂ hb₂ hw₂ u hu1 hu2
  dsimp only
  have hx_p21 : x₀_p21 ≤ x := le_trans (le_max_left _ _) hx
  have hx_exp : Real.exp ((10 : ℝ) ^ 50) ≤ x := le_trans (le_max_right _ _) hx
  set L := Real.log x
  have hL_ge : (10 : ℝ) ^ 50 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx_exp
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 50 by norm_num]
  set Z₁ := harmonicSum (Finset.Ioc a₁ b₁)
  set Z₂ := harmonicSum (Finset.Ioc a₂ b₂)
  let μ₁ := idealMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ u
  let μ₂ := idealMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ u
  let hdvd := stageQStar_dvd_stageQ x
  let lift₁ := uniformLift hdvd (modMarginal hdvd μ₁)
  let lift₂ := uniformLift hdvd (modMarginal hdvd μ₂)
  let lift_ref := uniformLift hdvd (fun a₀ => (1 / slopeDrift) * revBarrierMeasure x u a₀)
  have hP21_1 : l1Dist μ₁ lift₁ ≤ C_p21 / L ^ 2 := by
    have h := hP21 x (a₁ : ℝ) (b₁ : ℝ) hx_p21 ha₁ (by exact_mod_cast h2a₁) hb₁ u hu1 hu2
    simpa only [Nat.floor_natCast, Z₁, μ₁, lift₁] using h
  have hP21_2 : l1Dist μ₂ lift₂ ≤ C_p21 / L ^ 2 := by
    have h := hP21 x (a₂ : ℝ) (b₂ : ℝ) hx_p21 ha₂ (by exact_mod_cast h2a₂) hb₂ u hu1 hu2
    simpa only [Nat.floor_natCast, Z₂, μ₂, lift₂] using h
  have h1 := wide_coarse_marginal_approx x hx_exp a₁ b₁ ha₁ hb₁ hw₁ hu1 hu2
  have h2 := wide_coarse_marginal_approx x hx_exp a₂ b₂ ha₂ hb₂ hw₂ hu1 hu2
  have hl1 : l1Dist lift₁ lift_ref ≤ 360000 * L ^ (-(1 / 3 : ℝ)) := by
    dsimp only [lift₁, lift_ref]; rw [l1Dist_uniformLift hdvd]; exact h1
  have hl2 : l1Dist lift₂ lift_ref ≤ 360000 * L ^ (-(1 / 3 : ℝ)) := by
    dsimp only [lift₂, lift_ref]; rw [l1Dist_uniformLift hdvd]; exact h2
  have hL2_le : 1 / L ^ 2 ≤ L ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hL_pos.le, ← one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hL_pos _)
    have hL1 : (1 : ℝ) ≤ L := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num]
    calc L ^ (1 / 3 : ℝ) ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hP21_scale : C_p21 / L ^ 2 ≤ C_p21 * L ^ (-(1 / 3 : ℝ)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hL2_le hC_p21_nn
  have htri1 := l1Dist_triangle μ₁ lift₁ μ₂
  have htri2 := l1Dist_triangle lift₁ lift_ref μ₂
  have htri3 := l1Dist_triangle lift_ref lift₂ μ₂
  rw [l1Dist_comm lift_ref lift₂, l1Dist_comm lift₂ μ₂] at htri3
  linarith

end OuroborosNaturalDensity
