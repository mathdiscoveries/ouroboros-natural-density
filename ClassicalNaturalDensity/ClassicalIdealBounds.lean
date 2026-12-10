/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalFrozenR

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 3 Section 3A (Part 3): Full Ideal Wide & Narrow Bounds

Pure-kernel Lean 4 formalization (standard Lean axioms only) assembling Proposition 2.1
(`cl_prop21_iterated_cut`) + Section 3 frozen-`R` comparison (`ClassicalFrozenR`) into:
1. `harmZ_Ioc_sub_log_le`: `|harmZ (Finset.Ioc a b) - log (b / a)| ≤ 1 / a`.
2. `cl_ideal_total_unifLift_l1`: `‖clIdealTotalMeas - unifLift (3^a_*) (3^K) clIdealTotalMeas‖₁ ≤ C / L²`.
3. `cl_ideal_wide_vs_frozen_l1`: `‖clIdealTotalMeas (wide) - (1 / clMu) * clFrozenRModK‖₁ ≤ C_w * L⁻¹/³`.
4. `cl_ideal_narrow_vs_frozen_pos`: `∑ v, max 0 (clIdealTotalMeas (narrow) v - 16 * (1 / clMu) * clFrozenRModK v) ≤ C_err * L⁻¹/³`.
-/

/-! ## 1. Harmonic Normalizer Asymptotic & Exponential-to-Polynomial Helpers -/

/-- Exact telescoping bound `|harmZ (Finset.Ioc a b) - log (b / a)| ≤ 1 / a` for `1 ≤ a ≤ b`. -/
theorem harmZ_Ioc_sub_log_le (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    |harmZ (Finset.Ioc a b) - Real.log ((b : ℝ) / (a : ℝ))| ≤ 1 / (a : ℝ) := by
  have hstep_hi : ∀ n : ℕ, 2 ≤ n →
      (1 : ℝ) / (n : ℝ) ≤ Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hnm_pos hn_pos)
    have hinv : Real.log (((n - 1 : ℕ) : ℝ) / (n : ℝ)) = -Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at h1 hinv ⊢
    have hdiff : ((n : ℝ) - 1) / (n : ℝ) - 1 = -((1 : ℝ) / (n : ℝ)) := by field_simp [hn_pos.ne']; ring
    linarith
  have hstep_lo : ∀ n : ℕ, 1 ≤ n →
      Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnp_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hnp_pos hn_pos)
    have hdiff : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (1 : ℝ) / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']; ring
    linarith
  have htele_hi : ∀ m : ℕ, a ≤ m →
      harmZ (Finset.Ioc a m) ≤ Real.log ((m : ℝ) / (a : ℝ)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hlt : a ≤ m
      · have hsplit : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        unfold harmZ at ih ⊢
        rw [hsplit, Finset.sum_insert (by simp)]
        have h1 := ih hlt
        have h2 := hstep_hi (m + 1) (by omega)
        simp only [Nat.add_sub_cancel] at h2
        have hlog_add :
            Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) + Real.log ((m : ℝ) / (a : ℝ)) =
            Real.log (((m + 1 : ℕ) : ℝ) / (a : ℝ)) := by
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          rw [← Real.log_mul (div_pos (by positivity) hm_pos).ne' (div_pos hm_pos ha_pos).ne']
          congr 1
          field_simp [hm_pos.ne']
        linarith
      · have heq : a = m + 1 := by omega
        subst heq
        unfold harmZ
        simp
  have htele_lo : ∀ m : ℕ, a ≤ m →
      Real.log (((m + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤ harmZ (Finset.Ioc a m) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hlt : a ≤ m
      · have hsplit : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        unfold harmZ at ih ⊢
        rw [hsplit, Finset.sum_insert (by simp)]
        have h1 := ih hlt
        have h2 := hstep_lo (m + 1) (by omega)
        have hlog_add :
            Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) +
              Real.log (((m + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) =
            Real.log (((m + 2 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) := by
          rw [← Real.log_mul (by positivity) (by positivity)]
          congr 1
          have hmR : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hmR]
        linarith
      · have heq : a = m + 1 := by omega
        subst heq
        unfold harmZ
        simp
  have hhi := htele_hi b hab
  have hlo := htele_lo b hab
  have hgap : Real.log ((b : ℝ) / (a : ℝ)) - Real.log (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤
      1 / (a : ℝ) := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hlog_sub :
        Real.log ((b : ℝ) / (a : ℝ)) - Real.log (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) =
        Real.log (((a + 1 : ℕ) : ℝ) / (a : ℝ)) - Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
      rw [Real.log_div hb_pos.ne' ha_pos.ne',
        Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) ha_pos.ne',
        Real.log_div (by positivity) hb_pos.ne']
      ring
    rw [hlog_sub]
    have h1 := hstep_lo a ha
    have h2 : 0 ≤ Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) :=
      Real.log_nonneg ((one_le_div hb_pos).mpr (by push_cast; linarith))
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Elementary exponential-to-polynomial bound: `(966 / 1000)^m ≤ (24 * 10^8 : ℝ) / m^4` for `m ≥ 1`. -/
lemma lam_pow_le_poly4 (m : ℕ) (hm : 1 ≤ m) :
    (966 / 1000 : ℝ) ^ m ≤ (24 * 10 ^ 8 : ℝ) / (m : ℝ) ^ 4 := by
  have hbase : (966 / 1000 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ)) := by
    have h1 := Real.add_one_le_exp (-(1 / 100 : ℝ))
    linarith
  have hpow : (966 / 1000 : ℝ) ^ m ≤ Real.exp (-(m : ℝ) / 100) := by
    calc
      (966 / 1000 : ℝ) ^ m ≤ (Real.exp (-(1 / 100 : ℝ))) ^ m :=
        pow_le_pow_left₀ (by norm_num) hbase m
      _ = Real.exp ((m : ℝ) * -(1 / 100 : ℝ)) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(m : ℝ) / 100) := by congr 1; ring
  have hy : (0 : ℝ) ≤ (m : ℝ) / 100 := by positivity
  have hexp4 := Real.sum_le_exp_of_nonneg hy 5
  simp [Finset.sum_range_succ, Nat.factorial] at hexp4
  have h4 : ((m : ℝ) / 100) ^ 4 / 24 ≤ Real.exp ((m : ℝ) / 100) := by
    have h0 : 0 ≤ (m : ℝ) / 100 := hy
    have h2 : 0 ≤ ((m : ℝ) / 100) ^ 2 / 2 := by positivity
    have h3 : 0 ≤ ((m : ℝ) / 100) ^ 3 / 6 := by positivity
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hexp_inv : Real.exp (-(m : ℝ) / 100) = (Real.exp ((m : ℝ) / 100))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp_inv] at hpow
  refine le_trans hpow ?_
  rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have hpow4 : ((m : ℝ) / 100) ^ 4 / 24 = (m : ℝ) ^ 4 / (24 * (10 ^ 8 : ℝ)) := by ring
  rw [hpow4] at h4
  have := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 24 * (10 ^ 8 : ℝ))
  have hcancel : (m : ℝ) ^ 4 / (24 * (10 ^ 8 : ℝ)) * (24 * (10 ^ 8 : ℝ)) = (m : ℝ) ^ 4 := by
    field_simp
  linarith

/-- Elementary exponential-to-polynomial bound for `(3/4)^R * 2^(R/4) ≤ (24 * 10^8 : ℝ) / R^4` (`R ≥ 1`). -/
lemma ones_lower_tail_poly4 (R : ℕ) (hR : 1 ≤ R) :
    (3 / 4 : ℝ) ^ R * (2 : ℝ) ^ ((R : ℝ) / 4) ≤ (24 * 10 ^ 8 : ℝ) / (R : ℝ) ^ 4 := by
  -- `(3/4)^4 * 2 = 162 / 256 ≤ (966 / 1000)^4`!
  have hbase : (3 / 4 : ℝ) ^ R * (2 : ℝ) ^ ((R : ℝ) / 4) ≤ (966 / 1000 : ℝ) ^ R := by
    have h4 : ((3 / 4 : ℝ) ^ R * (2 : ℝ) ^ ((R : ℝ) / 4)) ^ 4 ≤ ((966 / 1000 : ℝ) ^ R) ^ 4 := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ ((R : ℝ) / 4)) 4,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← pow_mul]
      have hdiv : ((R : ℝ) / 4) * (4 : ℕ) = (R : ℝ) := by push_cast; ring
      rw [hdiv, Real.rpow_natCast]
      have h1 : (3 / 4 : ℝ) ^ (R * 4) * (2 : ℝ) ^ R = ((3 / 4 : ℝ) ^ 4 * 2) ^ R := by
        rw [mul_comm R 4, pow_mul, ← mul_pow]
      have h2 : (966 / 1000 : ℝ) ^ (R * 4) = ((966 / 1000 : ℝ) ^ 4) ^ R := by
        rw [mul_comm R 4, pow_mul]
      rw [h1, h2]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) R
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4
  exact le_trans hbase (lam_pow_le_poly4 R hR)

/-! ## 2. Zero Contribution for `n ≤ R` and Proposition 2.1 Summed over `1 ≤ n ≤ K` -/

/-- For `x ≥ exp 10000`, `u ≤ 1`, `x^α / 2 ≤ z_lo`, and `n ≤ clR x`, `clIdealStepMeas n` is identically `0`. -/
lemma clIdealStepMeas_eq_zero_of_le_R (n K : ℕ) (x u z_lo z_hi : ℝ)
    (hx : Real.exp 10000 ≤ x) (hu : u ≤ 1) (hz : x ^ clAlpha / 2 ≤ z_lo) (hn : n ≤ clR x)
    (v : Fin (3 ^ K)) :
    clIdealStepMeas n K x u z_lo z_hi n n v = 0 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 10000) hx
  have hlogx : 10000 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 10000) hx; rwa [Real.log_exp] at this
  have hno_band : ∀ w : Fin n → Bool, ¬ clIdealBand x u z_lo z_hi w := by
    intro w hband
    have h1 := hband.1
    have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ listOnes (List.ofFn w) := one_le_pow₀ (by norm_num)
    have h2n_le : (2 : ℝ) ^ n ≤ x ^ (7 / 10000 : ℝ) := by
      have hnR : (n : ℝ) ≤ Real.log x / 1000 :=
        le_trans (by exact_mod_cast hn) (Nat.floor_le (by linarith))
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n),
        Real.rpow_def_of_pos hx_pos, Real.log_pow]
      apply Real.exp_le_exp.mpr
      have hlog2 := log_two_le_seven_tenths
      nlinarith [log_two_pos]
    have hprod_lt : x * u * (2 : ℝ) ^ n < x ^ clAlpha / 2 := by
      have hxu : x * u ≤ x := by nlinarith [hx_pos, hu]
      have hle : x * u * (2 : ℝ) ^ n ≤ x * x ^ (7 / 10000 : ℝ) :=
        mul_le_mul hxu h2n_le (by positivity) hx_pos.le
      have hmerge : x * x ^ (7 / 10000 : ℝ) = x ^ (1 + 7 / 10000 : ℝ) := by
        rw [Real.rpow_add hx_pos, Real.rpow_one]
      have h2lt : (2 : ℝ) < x ^ (3 / 10000 : ℝ) := by
        rw [Real.rpow_def_of_pos hx_pos]
        have h3 : (3 : ℝ) ≤ Real.log x * (3 / 10000 : ℝ) := by linarith
        linarith [Real.add_one_le_exp (Real.log x * (3 / 10000 : ℝ))]
      have hsplit : x ^ clAlpha = x ^ (1 + 7 / 10000 : ℝ) * x ^ (3 / 10000 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; congr 1; unfold clAlpha; norm_num
      have hlt : 2 * x ^ (1 + 7 / 10000 : ℝ) < x ^ clAlpha := by
        rw [hsplit]
        nlinarith [Real.rpow_pos_of_pos hx_pos (1 + 7 / 10000 : ℝ), h2lt]
      linarith
    have hz_pos : 0 < z_lo := lt_of_lt_of_le (by positivity) hz
    nlinarith
  unfold clIdealStepMeas clWordResMeas
  rw [Finset.sum_eq_zero (fun w _ => by simp [hno_band w])]
  simp

/-- **Proposition 2.1 summed over `1 ≤ n ≤ K`:**
    Conditional on `hFourier : ClAllOrdersTaggedFourierDecay`, for all `x ≥ exp (10^9)`,
    `u ∈ [1/2, 1]`, `x^α ≤ z_lo`, and `1/2 ≤ Z`, replacing `clIdealTotalMeas` by its
    `3^(clAStar x)`-uniform lift incurs `L¹` error at most `C_p21 / (log x)^2`. -/
theorem cl_ideal_total_unifLift_l1 (hFourier : ClAllOrdersTaggedFourierDecay) :
    ∃ C_p21 : ℝ, 0 < C_p21 ∧
      ∀ (x u z_lo z_hi Z : ℝ),
        Real.exp (10 ^ 9) ≤ x → 1 / 2 ≤ u → u ≤ 1 →
        x ^ clAlpha / 2 ≤ z_lo → 1 / 2 ≤ Z →
        ∑ v : Fin (3 ^ clK x),
          |clIdealTotalMeas (clK x) x u z_lo z_hi Z v -
            unifLift (3 ^ clAStar x) (3 ^ clK x) (clIdealTotalMeas (clK x) x u z_lo z_hi Z) v| ≤
          C_p21 / (Real.log x) ^ 2 := by
  obtain ⟨C_step, hCs_pos, hp21⟩ := cl_prop21_iterated_cut hFourier
  -- Crude safe constant (since `a_* ≥ L / 400000`, `n ≥ R ≥ L / 2000`):
  refine ⟨2 * ((400000 : ℝ) ^ 4 * C_step + 2 * ((24 * 10 ^ 28 : ℝ) * (2000 : ℝ) ^ 4 +
    Real.sqrt 2 * (1000 / 34 : ℝ) * (24 * 10 ^ 8 : ℝ) * (400000 : ℝ) ^ 4)) + 1, by positivity, ?_⟩
  intro x u z_lo z_hi Z hx hu_lo hu_hi hz hZ
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : (10 ^ 9 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  set K := clK x
  set R := clR x
  set a_star := clAStar x
  have hK_le : (K : ℝ) ≤ Real.log x / 4 := Nat.floor_le (by linarith)
  have hK_gt : Real.log x / 4 - 1 < (K : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.log x / 4)
    change Real.log x / 4 < (K : ℝ) + 1 at h
    linarith
  have hR_le : (R : ℝ) ≤ Real.log x / 1000 := Nat.floor_le (by linarith)
  have hR_gt : Real.log x / 1000 - 1 < (R : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.log x / 1000)
    change Real.log x / 1000 < (R : ℝ) + 1 at h
    linarith
  have ha_le : (a_star : ℝ) ≤ Real.log x / 200000 := Nat.floor_le (by linarith)
  have ha_gt : Real.log x / 200000 - 1 < (a_star : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.log x / 200000)
    change Real.log x / 200000 < (a_star : ℝ) + 1 at h
    linarith
  have ha_ge_2000 : 2000 ≤ a_star := by
    have hR : (2000 : ℝ) < (a_star : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hR)
  have ha_ge_L : Real.log x / 400000 ≤ (a_star : ℝ) := by linarith
  have hR_ge_L : Real.log x / 2000 ≤ (R : ℝ) := by linarith
  have hR_lt_K : R ≤ K := by
    have hR : (R : ℝ) < (K : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hR)
  -- Express `clIdealTotalMeas - unifLift clIdealTotalMeas` as `(1 / Z) * ∑_{n ∈ Ioc R K} (step n - unifLift (step n))`!
  have hsum_eq : ∀ v : Fin (3 ^ K),
      clIdealTotalMeas K x u z_lo z_hi Z v -
        unifLift (3 ^ a_star) (3 ^ K) (clIdealTotalMeas K x u z_lo z_hi Z) v =
      (1 / Z) * ∑ n ∈ Finset.Ioc R K,
        (clIdealStepMeas n K x u z_lo z_hi n n v -
          unifLift (3 ^ a_star) (3 ^ K) (clIdealStepMeas n K x u z_lo z_hi n n) v) := by
    intro v
    have hdrop : ∑ n ∈ Finset.Icc 1 K, clIdealStepMeas n K x u z_lo z_hi n n v =
        ∑ n ∈ Finset.Ioc R K, clIdealStepMeas n K x u z_lo z_hi n n v := by
      symm
      apply Finset.sum_subset (fun n hn => Finset.mem_Icc.mpr ⟨by
        have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩)
      intro n hn hnot
      have hnR : n ≤ R := by
        simp only [Finset.mem_Ioc, not_and] at hnot
        by_contra hlt
        push Not at hlt
        exact hnot hlt (Finset.mem_Icc.mp hn).2
      exact clIdealStepMeas_eq_zero_of_le_R n K x u z_lo z_hi
        (le_trans (Real.exp_le_exp.mpr (by norm_num)) hx) hu_hi hz hnR v
    have hlift_lin :
        unifLift (3 ^ a_star) (3 ^ K) (clIdealTotalMeas K x u z_lo z_hi Z) v =
        (1 / Z) * ∑ n ∈ Finset.Ioc R K,
          unifLift (3 ^ a_star) (3 ^ K) (clIdealStepMeas n K x u z_lo z_hi n n) v := by
      unfold unifLift clIdealTotalMeas
      have hdrop_all : ∀ w : Fin (3 ^ K),
          (1 / Z) * ∑ n ∈ Finset.Icc 1 K, clIdealStepMeas n K x u z_lo z_hi n n w =
          (1 / Z) * ∑ n ∈ Finset.Ioc R K, clIdealStepMeas n K x u z_lo z_hi n n w := by
        intro w
        congr 1
        symm
        apply Finset.sum_subset (fun n hn => Finset.mem_Icc.mpr ⟨by
          have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩)
        intro n hn hnot
        have hnR : n ≤ R := by
          simp only [Finset.mem_Ioc, not_and] at hnot
          by_contra hlt
          push Not at hlt
          exact hnot hlt (Finset.mem_Icc.mp hn).2
        exact clIdealStepMeas_eq_zero_of_le_R n K x u z_lo z_hi
          (le_trans (Real.exp_le_exp.mpr (by norm_num)) hx) hu_hi hz hnR w
      simp_rw [hdrop_all]
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      ring
    unfold clIdealTotalMeas at *
    rw [hdrop, hlift_lin, ← mul_sub, ← Finset.sum_sub_distrib]
  -- Bound each `n ∈ Ioc R K` via `hp21`!
  have hterm_n : ∀ n ∈ Finset.Ioc R K,
      ∑ v : Fin (3 ^ K),
        |clIdealStepMeas n K x u z_lo z_hi n n v -
          unifLift (3 ^ a_star) (3 ^ K) (clIdealStepMeas n K x u z_lo z_hi n n) v| ≤
        ((400000 : ℝ) ^ 4 * C_step + 2 * ((24 * 10 ^ 28 : ℝ) * (2000 : ℝ) ^ 4 +
          Real.sqrt 2 * (1000 / 34 : ℝ) * (24 * 10 ^ 8 : ℝ) * (400000 : ℝ) ^ 4)) / (Real.log x) ^ 3 := by
    intro n hn
    rcases Finset.mem_Ioc.mp hn with ⟨hnR, hnK⟩
    set a_init := (501 * n + 999) / 1000
    have hn_ge_L : Real.log x / 2000 ≤ (n : ℝ) :=
      le_trans hR_ge_L (by exact_mod_cast hnR.le)
    have ha_star_le_init : a_star ≤ a_init := by
      have h1 : (a_star : ℝ) ≤ (R : ℝ) / 2 := by linarith
      have h1N : 2 * a_star ≤ R := by
        have hR2 : ((2 * a_star : ℕ) : ℝ) ≤ (R : ℝ) := by push_cast; linarith
        exact_mod_cast hR2
      omega
    have ha_init_le_K : a_init ≤ K := by omega
    have h3init : 3 ^ a_init ≤ 2 ^ n := by
      have h3_100 : 3 ^ 100 < 2 ^ 159 := by decide
      have hexp : 159 * a_init ≤ 100 * n := by
        have hn1000 : 1000 ≤ n := by
          have hR : (1000 : ℝ) < (n : ℝ) := by linarith
          exact le_of_lt (by exact_mod_cast hR)
        omega
      have hpow100 : (3 ^ a_init) ^ 100 ≤ (2 ^ n) ^ 100 := by
        calc
          (3 ^ a_init) ^ 100 = (3 ^ 100) ^ a_init := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (2 ^ 159) ^ a_init := Nat.pow_le_pow_left h3_100.le _
          _ = 2 ^ (159 * a_init) := by rw [← pow_mul]
          _ ≤ 2 ^ (100 * n) := Nat.pow_le_pow_right (by norm_num) hexp
          _ = (2 ^ n) ^ 100 := by rw [mul_comm, pow_mul]
      exact le_of_pow_le_pow_left₀ (by norm_num : 100 ≠ 0) (Nat.zero_le _) hpow100
    have hbd := hp21 n K a_star a_star x u z_lo z_hi hu_lo (by omega) hnK
      ha_ge_2000 ha_star_le_init ha_init_le_K h3init le_rfl
    -- Bound each of the three terms in `hbd` by `const / L^3` (using `a_init ≤ L`, `a_star ≥ L / 400000`, `n ≥ L / 2000`):
    have h1 : ((a_init - a_star : ℕ) : ℝ) * C_step / (a_star : ℝ) ^ 4 ≤
        (400000 : ℝ) ^ 4 * C_step / (Real.log x) ^ 3 := by
      have hnum : ((a_init - a_star : ℕ) : ℝ) ≤ Real.log x := by
        have hle1 : ((a_init - a_star : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : a_init - a_star ≤ K)
        linarith
      have hden : (Real.log x / 400000) ^ 4 ≤ (a_star : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) ha_ge_L 4
      calc
        ((a_init - a_star : ℕ) : ℝ) * C_step / (a_star : ℝ) ^ 4
            ≤ (Real.log x * C_step) / (Real.log x / 400000) ^ 4 :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum hCs_pos.le) (by positivity) hden
        _ = (400000 : ℝ) ^ 4 * C_step / (Real.log x) ^ 3 := by
              have hLne : Real.log x ≠ 0 := by linarith
              field_simp [hLne]
    have h2 : (24 * 10 ^ 28 : ℝ) / (n : ℝ) ^ 4 ≤ (24 * 10 ^ 28 : ℝ) * (2000 : ℝ) ^ 4 / (Real.log x) ^ 3 := by
      have hden : (Real.log x / 2000) ^ 4 ≤ (n : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hn_ge_L 4
      calc
        (24 * 10 ^ 28 : ℝ) / (n : ℝ) ^ 4
            ≤ (24 * 10 ^ 28 : ℝ) / (Real.log x / 2000) ^ 4 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (24 * 10 ^ 28 : ℝ) * (2000 : ℝ) ^ 4 / (Real.log x) ^ 4 := by
              have hLne : Real.log x ≠ 0 := by linarith
              field_simp [hLne]
        _ ≤ (24 * 10 ^ 28 : ℝ) * (2000 : ℝ) ^ 4 / (Real.log x) ^ 3 := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity)
              have hL1 : 1 ≤ Real.log x := by linarith
              calc (Real.log x) ^ 3 = (Real.log x) ^ 3 * 1 := (mul_one _).symm
                _ ≤ (Real.log x) ^ 3 * Real.log x := mul_le_mul_of_nonneg_left hL1 (by positivity)
                _ = (Real.log x) ^ 4 := by ring
    have h3 : Real.sqrt 2 * (1000 / 34 : ℝ) * (966 / 1000 : ℝ) ^ a_star ≤
        Real.sqrt 2 * (1000 / 34 : ℝ) * (24 * 10 ^ 8 : ℝ) * (400000 : ℝ) ^ 4 / (Real.log x) ^ 3 := by
      have hlam := lam_pow_le_poly4 a_star (by omega)
      have hden : (Real.log x / 400000) ^ 4 ≤ (a_star : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) ha_ge_L 4
      have hstep : (966 / 1000 : ℝ) ^ a_star ≤ (24 * 10 ^ 8 : ℝ) * (400000 : ℝ) ^ 4 / (Real.log x) ^ 3 := by
        calc
          (966 / 1000 : ℝ) ^ a_star
              ≤ (24 * 10 ^ 8 : ℝ) / (a_star : ℝ) ^ 4 := hlam
          _ ≤ (24 * 10 ^ 8 : ℝ) / (Real.log x / 400000) ^ 4 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (24 * 10 ^ 8 : ℝ) * (400000 : ℝ) ^ 4 / (Real.log x) ^ 4 := by
                have hLne : Real.log x ≠ 0 := by linarith
                field_simp [hLne]
          _ ≤ (24 * 10 ^ 8 : ℝ) * (400000 : ℝ) ^ 4 / (Real.log x) ^ 3 := by
                apply div_le_div_of_nonneg_left (by positivity) (by positivity)
                have hL1 : 1 ≤ Real.log x := by linarith
                calc (Real.log x) ^ 3 = (Real.log x) ^ 3 * 1 := (mul_one _).symm
                  _ ≤ (Real.log x) ^ 3 * Real.log x := mul_le_mul_of_nonneg_left hL1 (by positivity)
                  _ = (Real.log x) ^ 4 := by ring
      have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ Real.sqrt 2 * (1000 / 34 : ℝ))
      have heq : Real.sqrt 2 * (1000 / 34 : ℝ) * ((24 * 10 ^ 8 : ℝ) * (400000 : ℝ) ^ 4 / (Real.log x) ^ 3) =
          Real.sqrt 2 * (1000 / 34 : ℝ) * (24 * 10 ^ 8 : ℝ) * (400000 : ℝ) ^ 4 / (Real.log x) ^ 3 := by ring
      linarith
    have hcomb :
        (400000 : ℝ) ^ 4 * C_step / (Real.log x) ^ 3 +
          2 * ((24 * 10 ^ 28 : ℝ) * (2000 : ℝ) ^ 4 / (Real.log x) ^ 3 +
            Real.sqrt 2 * (1000 / 34 : ℝ) * (24 * 10 ^ 8 : ℝ) * (400000 : ℝ) ^ 4 / (Real.log x) ^ 3) =
        ((400000 : ℝ) ^ 4 * C_step + 2 * ((24 * 10 ^ 28 : ℝ) * (2000 : ℝ) ^ 4 +
          Real.sqrt 2 * (1000 / 34 : ℝ) * (24 * 10 ^ 8 : ℝ) * (400000 : ℝ) ^ 4)) / (Real.log x) ^ 3 := by
      ring
    linarith [hbd, h1, h2, h3, hcomb]
  -- Sum over `n ∈ Ioc R K` (`card ≤ K ≤ L`) and multiply by `1 / Z ≤ 2`!
  set M_const : ℝ := (400000 : ℝ) ^ 4 * C_step + 2 * ((24 * 10 ^ 28 : ℝ) * (2000 : ℝ) ^ 4 +
    Real.sqrt 2 * (1000 / 34 : ℝ) * (24 * 10 ^ 8 : ℝ) * (400000 : ℝ) ^ 4)
  have hinvZ : 1 / Z ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hcard : ((Finset.Ioc R K).card : ℝ) ≤ Real.log x := by
    rw [Nat.card_Ioc]
    have hle1 : ((K - R : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K R
    linarith
  calc
    ∑ v : Fin (3 ^ K),
        |clIdealTotalMeas K x u z_lo z_hi Z v -
          unifLift (3 ^ a_star) (3 ^ K) (clIdealTotalMeas K x u z_lo z_hi Z) v|
        = ∑ v : Fin (3 ^ K),
            |(1 / Z) * ∑ n ∈ Finset.Ioc R K,
              (clIdealStepMeas n K x u z_lo z_hi n n v -
                unifLift (3 ^ a_star) (3 ^ K) (clIdealStepMeas n K x u z_lo z_hi n n) v)| :=
          Finset.sum_congr rfl (fun v _ => by rw [hsum_eq v])
    _ ≤ (1 / Z) * ∑ n ∈ Finset.Ioc R K, ∑ v : Fin (3 ^ K),
          |clIdealStepMeas n K x u z_lo z_hi n n v -
            unifLift (3 ^ a_star) (3 ^ K) (clIdealStepMeas n K x u z_lo z_hi n n) v| := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_le_sum (fun v _ => ?_)
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Z)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / Z) * ∑ _n ∈ Finset.Ioc R K, (M_const / (Real.log x) ^ 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_n) (by positivity)
    _ = (1 / Z) * (((Finset.Ioc R K).card : ℝ) * (M_const / (Real.log x) ^ 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (Real.log x * (M_const / (Real.log x) ^ 3)) :=
          mul_le_mul hinvZ (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity) (by norm_num)
    _ = (2 * M_const) / (Real.log x) ^ 2 := by
          have hLne : Real.log x ≠ 0 := by linarith
          field_simp [hLne]
    _ ≤ (2 * M_const + 1) / (Real.log x) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)

end ClassicalNaturalDensity
