/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalBlockApprox

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stages 3–4 Assembly: Natural Density One Conditional on Tagged Fourier Decay

Pure-kernel Lean 4 formalization (standard Lean axioms only) completing Message 89 Milestone 1:
1. `cl_wide_tv_of_tagged_decay`: discharges `hWideTV` of `ClassicalLadder` from
   `cl_exact_firstPassage_approx_ideal` + `cl_ideal_wide_vs_frozen_l1` + `cl_cemetery_tail_interval`.
2. `cl_narrow_dom_of_tagged_decay`: discharges `hNarrow` of `ClassicalLadder` from
   `cl_exact_firstPassage_approx_ideal` + `cl_ideal_narrow_vs_frozen_pos` + `cl_ideal_wide_vs_frozen_l1`.
3. **`classical_collatz_natural_density_one_of_tagged_decay`:**
   For EVERY `f : ℕ → ℝ` with `Filter.Tendsto f Filter.atTop Filter.atTop`, conditional on
   `hFourier : ClAllOrdersTaggedFourierDecay`, the natural density of `{n ∈ [1, N] | f n ≤ colMin n}`
   tends to `0` as `N → ∞` along ALL `N : ℕ` (the natural-density upgrade discussed in Tao (2022)
   Remark 1.16, upgrading Tao's logarithmic-density Theorem 1.3; as noted in Tao's Remark 1.4,
   almost-boundedness for divergent `f(n) → ∞` does not resolve the Collatz conjecture, which
   requires a fixed constant in place of `f`).
-/

/-- Helper: `x^(-1/250) ≤ (log x)^(-1/3)` for all `x ≥ exp (10^9)`. -/
lemma rpow_neg_250_le_log_rpow_neg_third {x : ℝ} (hx : Real.exp (10 ^ 9) ≤ x) :
    x ^ (-(1 / 250 : ℝ)) ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : (10 ^ 9 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  have h1 : (Real.log x) ^ (1 / 3 : ℝ) ≤ x ^ (1 / 250 : ℝ) := by
    have hL : (Real.log x) ^ (1 / 3 : ℝ) ≤ Real.log x := by
      conv_rhs => rw [← Real.rpow_one (Real.log x)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hE : Real.log x ≤ x ^ (1 / 250 : ℝ) := by
      rw [Real.rpow_def_of_pos hx_pos]
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ Real.log x * (1 / 250 : ℝ)) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      nlinarith
    linarith
  rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (by linarith)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) h1

/-- Helper: sum of block harmonic weights `∑_{m < M_blk} Q / (y₀ + m * Q) ≤ 3` for `x ≥ exp (10^9)`. -/
lemma sum_block_weights_le_three {x : ℝ} (hx : Real.exp (10 ^ 9) ≤ x) :
    let Q := 3 ^ clK x
    let y₀ := Nat.floor x / 2
    let M_blk := (Nat.floor x - y₀) / Q
    ∑ m ∈ Finset.range M_blk, (Q : ℝ) / ((y₀ + m * Q : ℕ) : ℝ) ≤ 3 := by
  intro Q y₀ M_blk
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx_big : (10 ^ 9 : ℝ) ≤ x := by linarith [Real.add_one_le_exp (10 ^ 9 : ℝ)]
  have hx_nat_ge : x / 2 ≤ (Nat.floor x : ℝ) := by have := Nat.lt_floor_add_one x; linarith
  have hx_nat_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hy₀_ge : x / 5 ≤ (y₀ : ℝ) := by
    have h1 : Nat.floor x ≤ 2 * y₀ + 1 := by omega
    have h1R : (Nat.floor x : ℝ) ≤ 2 * (y₀ : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hMQ_le : ((M_blk * Q : ℕ) : ℝ) ≤ x / 2 + 1 := by
    have h1 : M_blk * Q ≤ Nat.floor x - y₀ := Nat.div_mul_le_self (Nat.floor x - y₀) Q
    have h2 : Nat.floor x - y₀ ≤ y₀ + 1 := by omega
    have h3 : 2 * y₀ ≤ Nat.floor x := by omega
    have h4 : (M_blk * Q : ℕ) ≤ y₀ + 1 := le_trans h1 h2
    have h3R : 2 * (y₀ : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast h3
    have h4R : ((M_blk * Q : ℕ) : ℝ) ≤ (y₀ : ℝ) + 1 := by exact_mod_cast h4
    linarith
  calc
    ∑ m ∈ Finset.range M_blk, (Q : ℝ) / ((y₀ + m * Q : ℕ) : ℝ)
        ≤ ∑ _m ∈ Finset.range M_blk, (Q : ℝ) / (y₀ : ℝ) := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by exact_mod_cast (by omega : y₀ ≤ y₀ + m * Q))
    _ = ((M_blk * Q : ℕ) : ℝ) / (y₀ : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (x / 2 + 1) / (x / 5) := div_le_div₀ (by positivity) hMQ_le (by positivity) hy₀_ge
    _ ≤ 3 := by rw [div_le_iff₀ (by positivity)]; linarith

/-- Helper: `u_m = (y₀ + m * Q) / x` lies in `[1/2, 1]` for every `m ∈ Ico 1 M_blk` when `x ≥ exp (10^9)`. -/
lemma block_u_mem {x : ℝ} (hx : Real.exp (10 ^ 9) ≤ x) :
    let Q := 3 ^ clK x
    let y₀ := Nat.floor x / 2
    let M_blk := (Nat.floor x - y₀) / Q
    ∀ m ∈ Finset.Ico 1 M_blk,
      1 / 2 ≤ ((y₀ + m * Q : ℕ) : ℝ) / x ∧ ((y₀ + m * Q : ℕ) : ℝ) / x ≤ 1 := by
  intro Q y₀ M_blk m hm
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : (10 ^ 9 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  have hK_ge1 : 1 ≤ clK x := by
    have h1 : Real.log x / 4 - 1 < (clK x : ℝ) := by
      have h := Nat.lt_floor_add_one (Real.log x / 4)
      change Real.log x / 4 < (clK x : ℝ) + 1 at h
      linarith
    have h2 : (1 : ℝ) < (clK x : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast h2)
  have hQ_ge3 : 3 ≤ Q := le_trans (by norm_num : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) hK_ge1)
  have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
  have hm_lt : m < M_blk := (Finset.mem_Ico.mp hm).2
  have hMQ : M_blk * Q ≤ Nat.floor x - y₀ := Nat.div_mul_le_self _ _
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hx_pos, one_mul]
    have hfl : x - 1 < (Nat.floor x : ℝ) := by have := Nat.lt_floor_add_one x; linarith
    have h2y₀ : Nat.floor x ≤ 2 * y₀ + 1 := by omega
    have h2y₀R : (Nat.floor x : ℝ) ≤ 2 * (y₀ : ℝ) + 1 := by exact_mod_cast h2y₀
    have hmQ : 3 ≤ m * Q := by nlinarith
    have hmQR : (3 : ℝ) ≤ ((m * Q : ℕ) : ℝ) := by exact_mod_cast hmQ
    push_cast at hmQR ⊢; linarith
  · rw [div_le_one hx_pos]
    have hle : y₀ + m * Q ≤ Nat.floor x := by
      have : m * Q ≤ M_blk * Q := Nat.mul_le_mul_right Q hm_lt.le
      omega
    exact le_trans (by exact_mod_cast hle) (Nat.floor_le hx_pos.le)

/-- Helper: the single `m = 0` block contributes at most `x^(-1/250)`! -/
lemma block_zero_le {x : ℝ} (hx : Real.exp (10 ^ 9) ≤ x) (a b : ℕ)
    (hZ : 1 / 2 ≤ harmZ (Finset.Ioc a b)) (B : Finset ℕ) :
    let K := clK x
    let Q := 3 ^ K
    let y₀ := Nat.floor x / 2
    (1 / (y₀ : ℝ)) *
      ∑ r : Fin Q,
        (if (y₀ + 0 * Q + 1 + r.1) ∈ B then
          ((Q : ℝ) * clIdealTotalMeas K x ((y₀ : ℝ) / x) (a : ℝ) (b : ℝ) (harmZ (Finset.Ioc a b))
            (modFin (by positivity : 0 < Q) ((y₀ + 0 * Q + 1 + r.1 : ℕ) : ℤ)))
        else 0) ≤ x ^ (-(1 / 250 : ℝ)) := by
  intro K Q y₀
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : (10 ^ 9 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  have hx_big : (10 ^ 9 : ℝ) ≤ x := by linarith [Real.add_one_le_exp (10 ^ 9 : ℝ)]
  obtain ⟨h2K_le, h3K_le, hK_le⟩ := cl_scale_pow_bounds hx
  have hQ_pos : 0 < Q := by positivity
  have hy₀_ge : x / 5 ≤ (y₀ : ℝ) := by
    have hfl : x - 1 < (Nat.floor x : ℝ) := by have := Nat.lt_floor_add_one x; linarith
    have h1 : Nat.floor x ≤ 2 * y₀ + 1 := by omega
    have h1R : (Nat.floor x : ℝ) ≤ 2 * (y₀ : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hZ_pos : 0 < harmZ (Finset.Ioc a b) := by linarith
  have hpt : ∀ r : Fin Q,
      (if (y₀ + 0 * Q + 1 + r.1) ∈ B then
        ((Q : ℝ) * clIdealTotalMeas K x ((y₀ : ℝ) / x) (a : ℝ) (b : ℝ) (harmZ (Finset.Ioc a b))
          (modFin hQ_pos ((y₀ + 0 * Q + 1 + r.1 : ℕ) : ℤ)))
      else 0) ≤ 4 * (2 : ℝ) ^ K := by
    intro r
    split_ifs
    · unfold clIdealTotalMeas
      rw [← mul_assoc, mul_comm (Q : ℝ), mul_assoc, Finset.mul_sum]
      have hn_le : ∀ n ∈ Finset.Icc 1 K,
          (Q : ℝ) * clIdealStepMeas n K x ((y₀ : ℝ) / x) (a : ℝ) (b : ℝ) n n
            (modFin hQ_pos ((y₀ + 0 * Q + 1 + r.1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ n := by
        intro n hn
        have hrew := cl_Q_mul_clIdealStepMeas_eq n K (Finset.mem_Icc.mp hn).2 x ((y₀ : ℝ) / x)
          (a : ℝ) (b : ℝ) (y₀ + 0 * Q + 1 + r.1)
        simp only [Q] at hrew ⊢
        rw [hrew]
        calc
          _ ≤ ∑ w : Fin n → Bool, ((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ n :=
                Finset.sum_le_sum (fun _ _ => by split_ifs <;> first | exact le_rfl | positivity)
          _ = (2 : ℝ) ^ n := sum_word_slope_eq_two_pow n
      have hsum_2K : ∑ n ∈ Finset.Icc 1 K, (2 : ℝ) ^ n ≤ 2 * (2 : ℝ) ^ K := by
        have h1 : ∑ n ∈ Finset.Icc 1 K, (2 : ℝ) ^ n ≤ ∑ n ∈ Finset.range (K + 1), (2 : ℝ) ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega))
            (fun _ _ _ => by positivity)
        have hgeom : ∑ n ∈ Finset.range (K + 1), (2 : ℝ) ^ n = (2 : ℝ) ^ (K + 1) - 1 := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
        rw [hgeom, pow_succ] at h1; linarith
      have hinvZ : 1 / harmZ (Finset.Ioc a b) ≤ 2 := by rw [div_le_iff₀ hZ_pos]; linarith
      calc
        _ ≤ (1 / harmZ (Finset.Ioc a b)) * (2 * (2 : ℝ) ^ K) :=
              mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum hn_le) hsum_2K) (by positivity)
        _ ≤ 2 * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_right hinvZ (by positivity)
        _ = 4 * (2 : ℝ) ^ K := by ring
    · positivity
  have h6K : (Q : ℝ) * (2 : ℝ) ^ K ≤ x ^ (11 / 20 : ℝ) := by
    have hmul := mul_le_mul h3K_le h2K_le (by positivity) (by positivity)
    rw [← Real.rpow_add hx_pos] at hmul; norm_num at hmul; simpa [Q] using hmul
  have hx_exp : 20 * x ^ (11 / 20 : ℝ) / x ≤ x ^ (-(1 / 250 : ℝ)) := by
    have hpow : x ^ (11 / 20 : ℝ) / x = x ^ (-(9 / 20 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_sub hx_pos]; norm_num
    rw [mul_div_assoc, hpow]
    have hratio : (20 : ℝ) ≤ x ^ (-(1 / 250 : ℝ) - -(9 / 20 : ℝ)) := by
      rw [Real.rpow_def_of_pos hx_pos]
      have : (20 : ℝ) ≤ Real.log x * (-(1 / 250 : ℝ) - -(9 / 20 : ℝ)) + 1 := by linarith
      exact le_trans this (Real.add_one_le_exp _)
    have hsp : x ^ (-(1 / 250 : ℝ)) = x ^ (-(9 / 20 : ℝ)) * x ^ (-(1 / 250 : ℝ) - -(9 / 20 : ℝ)) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    rw [hsp]; nlinarith [Real.rpow_pos_of_pos hx_pos (-(9 / 20 : ℝ))]
  have h20 : 20 * (Q : ℝ) * (2 : ℝ) ^ K / x ≤ 20 * x ^ (11 / 20 : ℝ) / x := by
    have hrew1 : 20 * (Q : ℝ) * (2 : ℝ) ^ K / x = 20 * ((Q : ℝ) * (2 : ℝ) ^ K / x) := by ring
    have hrew2 : 20 * x ^ (11 / 20 : ℝ) / x = 20 * (x ^ (11 / 20 : ℝ) / x) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h6K hx_pos.le) (by norm_num)
  calc
    (1 / (y₀ : ℝ)) * ∑ r : Fin Q, _
        ≤ (1 / (y₀ : ℝ)) * ∑ _r : Fin Q, (4 * (2 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => hpt r)) (by positivity)
    _ = ((Q : ℝ) * (4 * (2 : ℝ) ^ K)) / (y₀ : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ ((Q : ℝ) * (4 * (2 : ℝ) ^ K)) / (x / 5) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hy₀_ge
    _ = 20 * (Q : ℝ) * (2 : ℝ) ^ K / x := by ring
    _ ≤ x ^ (-(1 / 250 : ℝ)) := le_trans h20 hx_exp

/-- Helper: on a single block `m`, the map `r : Fin Q ↦ modFin hQ_pos (y_m + 1 + r.1)` is a bijection `Fin Q ≃ Fin Q`! -/
lemma modFin_shift_equiv {Q : ℕ} (hQ : 0 < Q) (base : ℕ) :
    Function.Bijective (fun r : Fin Q => modFin hQ ((base + r.1 : ℕ) : ℤ)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro r₁ r₂ heq
  dsimp only at heq
  have h1a := modFin_val_modEq hQ ((base + r₁.1 : ℕ) : ℤ)
  have h1b := modFin_val_modEq hQ ((base + r₂.1 : ℕ) : ℤ)
  rw [heq] at h1a
  have h1 : ((base + r₁.1 : ℕ) : ℤ) ≡ ((base + r₂.1 : ℕ) : ℤ) [ZMOD (Q : ℤ)] := h1a.symm.trans h1b
  have h1N : base + r₁.1 ≡ base + r₂.1 [MOD Q] := Int.natCast_modEq_iff.mp h1
  have h2N : r₁.1 ≡ r₂.1 [MOD Q] := Nat.ModEq.add_left_cancel' base h1N
  rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at h2N
  exact Fin.ext h2N

/-- Helper: wide-window `log(b/a) ≥ L/2000` and `2 * a ≤ b` for `wideWin1 x` and `wideWin2 x`. -/
lemma wideWin_params {x : ℝ} (hx : Real.exp (10 ^ 9) ≤ x) :
    let a₁ := Nat.floor (x ^ clAlpha)
    let a₂ := Nat.floor (x ^ (clAlpha ^ 2))
    let a₃ := Nat.floor (x ^ (clAlpha ^ 3))
    2 * a₁ ≤ a₂ ∧ 2 * a₂ ≤ a₃ ∧
    Real.log x / 2000 ≤ Real.log ((a₂ : ℝ) / (a₁ : ℝ)) ∧
    Real.log x / 2000 ≤ Real.log ((a₃ : ℝ) / (a₂ : ℝ)) := by
  intro a₁ a₂ a₃
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : (10 ^ 9 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  have hgap : ∀ p q : ℝ, 1 ≤ p → 1 / 1000 ≤ q - p →
      2 * Nat.floor (x ^ p) ≤ Nat.floor (x ^ q) ∧
      Real.log x / 2000 ≤ Real.log ((Nat.floor (x ^ q) : ℝ) / (Nat.floor (x ^ p) : ℝ)) := by
    intro p q hp hqp
    have hxp_ge : (10 ^ 6 : ℝ) ≤ x ^ p := by
      rw [Real.rpow_def_of_pos hx_pos]
      have : (10 ^ 6 : ℝ) ≤ Real.log x * p + 1 := by nlinarith
      exact le_trans this (Real.add_one_le_exp _)
    have hxq_ge : (10 ^ 6 : ℝ) ≤ x ^ q := by
      rw [Real.rpow_def_of_pos hx_pos]
      have : (10 ^ 6 : ℝ) ≤ Real.log x * q + 1 := by nlinarith
      exact le_trans this (Real.add_one_le_exp _)
    have hrat : (4 : ℝ) ≤ x ^ (q - p) := by
      rw [Real.rpow_def_of_pos hx_pos]
      have : (4 : ℝ) ≤ Real.log x * (q - p) + 1 := by nlinarith
      exact le_trans this (Real.add_one_le_exp _)
    have hsp : x ^ q = x ^ p * x ^ (q - p) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hflp_le : (Nat.floor (x ^ p) : ℝ) ≤ x ^ p := Nat.floor_le (by positivity)
    have hflp_gt : x ^ p / 2 ≤ (Nat.floor (x ^ p) : ℝ) := by
      have := Nat.lt_floor_add_one (x ^ p); linarith
    have hflq_gt : x ^ q / 2 ≤ (Nat.floor (x ^ q) : ℝ) := by
      have := Nat.lt_floor_add_one (x ^ q); linarith
    constructor
    · have hR : ((2 * Nat.floor (x ^ p) : ℕ) : ℝ) ≤ (Nat.floor (x ^ q) : ℝ) := by
        push_cast; nlinarith [hsp, hrat, hflp_le, hflq_gt]
      exact_mod_cast hR
    · have hdiv : x ^ (q - p) / 2 ≤ (Nat.floor (x ^ q) : ℝ) / (Nat.floor (x ^ p) : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith [hsp, hflp_le, hflq_gt, Real.rpow_pos_of_pos hx_pos (q - p)]
      have hlg := Real.log_le_log (by positivity) hdiv
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx_pos] at hlg
      have hlog2 := log_two_le_seven_tenths
      nlinarith
  have h12 := hgap clAlpha (clAlpha ^ 2) (by unfold clAlpha; norm_num) (by unfold clAlpha; norm_num)
  have h23 := hgap (clAlpha ^ 2) (clAlpha ^ 3) (by unfold clAlpha; norm_num) (by unfold clAlpha; norm_num)
  exact ⟨h12.1, h23.1, h12.2, h23.2⟩

/-- **Discharges `hWideTV` of `ClassicalLadder` conditional on `hFourier`:** -/
theorem cl_wide_tv_of_tagged_decay (hFourier : ClAllOrdersTaggedFourierDecay) :
    ∃ C_w : ℝ, 0 < C_w ∧ ∃ x₀ : ℝ, 4 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ B : Finset ℕ,
        |harmFirstPassageProb (Nat.floor x) (wideWin1 x) B -
          harmFirstPassageProb (Nat.floor x) (wideWin2 x) B| +
        |harmCemeteryProb (Nat.floor x) (wideWin1 x) -
          harmCemeteryProb (Nat.floor x) (wideWin2 x)| ≤
          C_w * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨C_id, hCid_pos, hid⟩ := cl_ideal_wide_vs_frozen_l1 hFourier
  obtain ⟨x₀_c, hx₀_c, hcem⟩ := cl_cemetery_tail_interval
  set x₀ : ℝ := max (Real.exp (10 ^ 9)) x₀_c
  refine ⟨6 * C_id + 100, by positivity, x₀, le_trans (by linarith [Real.add_one_le_exp (10 ^ 9 : ℝ)]) (le_max_left _ _), ?_⟩
  intro x hx B
  have hx_e : Real.exp (10 ^ 9) ≤ x := le_trans (le_max_left _ _) hx
  have hx_c : x₀_c ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_e
  have hlogx : (10 ^ 9 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_e; rwa [Real.log_exp] at this
  set a₁ := Nat.floor (x ^ clAlpha)
  set a₂ := Nat.floor (x ^ (clAlpha ^ 2))
  set a₃ := Nat.floor (x ^ (clAlpha ^ 3))
  obtain ⟨h2a1, h2a2, hlog12, hlog23⟩ := wideWin_params hx_e
  have ha1_le_a2 : a₁ ≤ a₂ := by omega
  have ha2_le_a3 : a₂ ≤ a₃ := by omega
  -- Cemetery difference: `≤ 20 * x^(-1/250) ≤ 20 * L^(-1/3)`!
  have hcem1 := hcem x hx_c a₁ a₂ le_rfl h2a1 ha2_le_a3
  have hcem2 := hcem x hx_c a₂ a₃ ha1_le_a2 h2a2 le_rfl
  have hcem_diff : |harmCemeteryProb (Nat.floor x) (wideWin1 x) - harmCemeteryProb (Nat.floor x) (wideWin2 x)| ≤
      20 * x ^ (-(1 / 250 : ℝ)) := by
    have hnn1 : 0 ≤ harmCemeteryProb (Nat.floor x) (wideWin1 x) := harmProb_nonneg _ _
    have hnn2 : 0 ≤ harmCemeteryProb (Nat.floor x) (wideWin2 x) := harmProb_nonneg _ _
    unfold wideWin1 at hnn1 ⊢
    unfold wideWin2 at hnn2 ⊢
    rw [abs_le]; constructor <;> linarith
  -- Exact-to-ideal `Q`-block approximations for `wideWin1 x` and `wideWin2 x`:
  have happ1 := cl_exact_firstPassage_approx_ideal x hx_e a₁ a₂ le_rfl h2a1 ha2_le_a3 B
  have happ2 := cl_exact_firstPassage_approx_ideal x hx_e a₂ a₃ ha1_le_a2 h2a2 le_rfl B
  set K := clK x
  set Q := 3 ^ K
  set y₀ := Nat.floor x / 2
  set M_blk := (Nat.floor x - y₀) / Q
  have hQ_pos : 0 < Q := by positivity
  -- Compare the `Q`-block sums for `wideWin1` and `wideWin2`:
  have hblk_diff :
      |(∑ m ∈ Finset.range M_blk, (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
          ∑ r : Fin Q, if (y₀ + m * Q + 1 + r.1) ∈ B then
            ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
              (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0) -
       (∑ m ∈ Finset.range M_blk, (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
          ∑ r : Fin Q, if (y₀ + m * Q + 1 + r.1) ∈ B then
            ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃))
              (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0)| ≤
      2 * x ^ (-(1 / 250 : ℝ)) + 6 * C_id * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    by_cases hM0 : M_blk = 0
    · simp [hM0]; positivity
    · have hM_pos : 0 < M_blk := Nat.pos_of_ne_zero hM0
      have hsplit : Finset.range M_blk = insert 0 (Finset.Ico 1 M_blk) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      -- `m = 0` term: `≤ 2 * x^(-1/250)` by `block_zero_le`!
      have hZ1 : 1 / 2 ≤ harmZ (Finset.Ioc a₁ a₂) := by
        have h1 := harmZ_Ioc_sub_log_le a₁ a₂ (by
          have : (1 : ℝ) < (a₁ : ℝ) := by
            have hxα : (10 ^ 6 : ℝ) ≤ x ^ clAlpha := by
              rw [Real.rpow_def_of_pos hx_pos]
              have : (10 ^ 6 : ℝ) ≤ Real.log x * clAlpha + 1 := by unfold clAlpha; linarith
              exact le_trans this (Real.add_one_le_exp _)
            have := Nat.lt_floor_add_one (x ^ clAlpha); linarith
          exact le_of_lt (by exact_mod_cast this)) ha1_le_a2
        have ha1_pos : (1 : ℝ) ≤ (a₁ : ℝ) := by
          have : (1 : ℝ) < (a₁ : ℝ) := by
            have hxα : (10 ^ 6 : ℝ) ≤ x ^ clAlpha := by
              rw [Real.rpow_def_of_pos hx_pos]
              have : (10 ^ 6 : ℝ) ≤ Real.log x * clAlpha + 1 := by unfold clAlpha; linarith
              exact le_trans this (Real.add_one_le_exp _)
            have := Nat.lt_floor_add_one (x ^ clAlpha); linarith
          linarith
        have h1a : 1 / (a₁ : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr ha1_pos
        rw [abs_le] at h1; linarith
      have hZ2 : 1 / 2 ≤ harmZ (Finset.Ioc a₂ a₃) := by
        have h1 := harmZ_Ioc_sub_log_le a₂ a₃ (by
          have : 1 ≤ a₁ := by
            have : (1 : ℝ) < (a₁ : ℝ) := by
              have hxα : (10 ^ 6 : ℝ) ≤ x ^ clAlpha := by
                rw [Real.rpow_def_of_pos hx_pos]
                have : (10 ^ 6 : ℝ) ≤ Real.log x * clAlpha + 1 := by unfold clAlpha; linarith
                exact le_trans this (Real.add_one_le_exp _)
              have := Nat.lt_floor_add_one (x ^ clAlpha); linarith
            exact le_of_lt (by exact_mod_cast this)
          omega) ha2_le_a3
        have ha2_pos : (1 : ℝ) ≤ (a₂ : ℝ) := by
          have : 1 ≤ a₁ := by
            have : (1 : ℝ) < (a₁ : ℝ) := by
              have hxα : (10 ^ 6 : ℝ) ≤ x ^ clAlpha := by
                rw [Real.rpow_def_of_pos hx_pos]
                have : (10 ^ 6 : ℝ) ≤ Real.log x * clAlpha + 1 := by unfold clAlpha; linarith
                exact le_trans this (Real.add_one_le_exp _)
              have := Nat.lt_floor_add_one (x ^ clAlpha); linarith
            exact le_of_lt (by exact_mod_cast this)
          exact_mod_cast (by omega : 1 ≤ a₂)
        have h1a : 1 / (a₂ : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr ha2_pos
        rw [abs_le] at h1; linarith
      have hm0 :
          |(1 / ((y₀ + 0 * Q : ℕ) : ℝ)) *
              (∑ r : Fin Q, if (y₀ + 0 * Q + 1 + r.1) ∈ B then
                ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + 0 * Q : ℕ) : ℝ) / x) (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                  (modFin hQ_pos ((y₀ + 0 * Q + 1 + r.1 : ℕ) : ℤ))) else 0) -
           (1 / ((y₀ + 0 * Q : ℕ) : ℝ)) *
              (∑ r : Fin Q, if (y₀ + 0 * Q + 1 + r.1) ∈ B then
                ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + 0 * Q : ℕ) : ℝ) / x) (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃))
                  (modFin hQ_pos ((y₀ + 0 * Q + 1 + r.1 : ℕ) : ℤ))) else 0)| ≤
          2 * x ^ (-(1 / 250 : ℝ)) := by
        have hb1 := block_zero_le hx_e a₁ a₂ hZ1 B
        have hb2 := block_zero_le hx_e a₂ a₃ hZ2 B
        have hnn1 : 0 ≤ (1 / ((y₀ + 0 * Q : ℕ) : ℝ)) * ∑ r : Fin Q,
            if (y₀ + 0 * Q + 1 + r.1) ∈ B then
              ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + 0 * Q : ℕ) : ℝ) / x) (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                (modFin hQ_pos ((y₀ + 0 * Q + 1 + r.1 : ℕ) : ℤ))) else 0 := by
          refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => ?_))
          have hZ12_nn : 0 ≤ harmZ (Finset.Ioc a₁ a₂) := Finset.sum_nonneg (fun _ _ => by positivity)
          split_ifs
          · refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg (fun n _ => ?_)))
            exact clWordResMeas_nonneg _ _ _ _ _
          · exact le_rfl
        have hnn2 : 0 ≤ (1 / ((y₀ + 0 * Q : ℕ) : ℝ)) * ∑ r : Fin Q,
            if (y₀ + 0 * Q + 1 + r.1) ∈ B then
              ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + 0 * Q : ℕ) : ℝ) / x) (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃))
                (modFin hQ_pos ((y₀ + 0 * Q + 1 + r.1 : ℕ) : ℤ))) else 0 := by
          refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => ?_))
          have hZ12_nn : 0 ≤ harmZ (Finset.Ioc a₁ a₂) := Finset.sum_nonneg (fun _ _ => by positivity)
          split_ifs
          · refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg (fun n _ => ?_)))
            exact clWordResMeas_nonneg _ _ _ _ _
          · exact le_rfl
        simp only [zero_mul, add_zero] at hb1 hb2 hnn1 hnn2 ⊢
        rw [abs_le]; constructor <;> linarith
      -- `m ∈ Ico 1 M_blk` terms: each is `≤ (Q / (y₀ + m * Q)) * (2 * C_id * L^(-1/3))`!
      have hm_ge1 : ∀ m ∈ Finset.Ico 1 M_blk,
          |(1 / ((y₀ + m * Q : ℕ) : ℝ)) *
              (∑ r : Fin Q, if (y₀ + m * Q + 1 + r.1) ∈ B then
                ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                  (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0) -
           (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
              (∑ r : Fin Q, if (y₀ + m * Q + 1 + r.1) ∈ B then
                ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃))
                  (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0)| ≤
          ((Q : ℝ) / ((y₀ + m * Q : ℕ) : ℝ)) * (2 * C_id * (Real.log x) ^ (-(1 / 3 : ℝ))) := by
        intro m hm
        obtain ⟨hu_lo, hu_hi⟩ := block_u_mem hx_e m hm
        set u_m : ℝ := ((y₀ + m * Q : ℕ) : ℝ) / x
        have h1 := hid x u_m a₁ a₂ hx_e hu_lo hu_hi le_rfl ha2_le_a3 hlog12
        have h2 := hid x u_m a₂ a₃ hx_e hu_lo hu_hi ha1_le_a2 le_rfl hlog23
        have hdiff_l1 :
            ∑ v : Fin Q,
              |clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂)) v -
               clIdealTotalMeas K x u_m (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃)) v| ≤
            2 * C_id * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
          have htri :
              ∑ v : Fin Q,
                |clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂)) v -
                 clIdealTotalMeas K x u_m (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃)) v| ≤
              (∑ v : Fin Q, |clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂)) v -
                (1 / clMu) * clFrozenRModK K (clR x) (clAStar x) u_m v|) +
              (∑ v : Fin Q, |clIdealTotalMeas K x u_m (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃)) v -
                (1 / clMu) * clFrozenRModK K (clR x) (clAStar x) u_m v|) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum (fun v _ => by
              have hsp : clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂)) v -
                  clIdealTotalMeas K x u_m (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃)) v =
                  (clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂)) v -
                    (1 / clMu) * clFrozenRModK K (clR x) (clAStar x) u_m v) -
                  (clIdealTotalMeas K x u_m (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃)) v -
                    (1 / clMu) * clFrozenRModK K (clR x) (clAStar x) u_m v) := by ring
              rw [hsp]; exact abs_sub _ _)
          linarith
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
        have hsum_r :
            |∑ r : Fin Q,
              ((if (y₀ + m * Q + 1 + r.1) ∈ B then
                  ((Q : ℝ) * clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0) -
               (if (y₀ + m * Q + 1 + r.1) ∈ B then
                  ((Q : ℝ) * clIdealTotalMeas K x u_m (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0))| ≤
            (Q : ℝ) * ∑ v : Fin Q,
              |clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂)) v -
               clIdealTotalMeas K x u_m (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃)) v| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          have hpt_r : ∀ r : Fin Q,
              |(if (y₀ + m * Q + 1 + r.1) ∈ B then
                  ((Q : ℝ) * clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0) -
               (if (y₀ + m * Q + 1 + r.1) ∈ B then
                  ((Q : ℝ) * clIdealTotalMeas K x u_m (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0)| ≤
              (Q : ℝ) *
                |clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ)) -
                 clIdealTotalMeas K x u_m (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))| := by
            intro r
            by_cases hrB : y₀ + m * Q + 1 + r.1 ∈ B
            · simp only [hrB, ↓reduceIte, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (Q : ℝ)), le_rfl]
            · simp [hrB]; positivity
          refine le_trans (Finset.sum_le_sum (fun r _ => hpt_r r)) ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          let e := Equiv.ofBijective _ (modFin_shift_equiv hQ_pos (y₀ + m * Q + 1))
          exact le_of_eq (Fintype.sum_equiv e _ _ (fun _ => rfl))
        have h1' := mul_le_mul_of_nonneg_left (le_trans hsum_r (mul_le_mul_of_nonneg_left hdiff_l1 (by positivity)))
          (by positivity : (0 : ℝ) ≤ 1 / ((y₀ + m * Q : ℕ) : ℝ))
        have hrew : (1 / ((y₀ + m * Q : ℕ) : ℝ)) * ((Q : ℝ) * (2 * C_id * (Real.log x) ^ (-(1 / 3 : ℝ)))) =
            ((Q : ℝ) / ((y₀ + m * Q : ℕ) : ℝ)) * (2 * C_id * (Real.log x) ^ (-(1 / 3 : ℝ))) := by ring
        linarith
      have hsum_ge1 :
          ∑ m ∈ Finset.Ico 1 M_blk, ((Q : ℝ) / ((y₀ + m * Q : ℕ) : ℝ)) * (2 * C_id * (Real.log x) ^ (-(1 / 3 : ℝ))) ≤
            6 * C_id * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
        rw [← Finset.sum_mul]
        have hsub : ∑ m ∈ Finset.Ico 1 M_blk, (Q : ℝ) / ((y₀ + m * Q : ℕ) : ℝ) ≤ 3 :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm => Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2) (fun _ _ _ => by positivity))
            (sum_block_weights_le_three hx_e)
        have hmul := mul_le_mul_of_nonneg_right hsub (by positivity : (0 : ℝ) ≤ 2 * C_id * (Real.log x) ^ (-(1 / 3 : ℝ)))
        linarith
      have := add_le_add hm0 (le_trans (Finset.sum_le_sum hm_ge1) hsum_ge1)
      linarith
  have hpow_le := rpow_neg_250_le_log_rpow_neg_third hx_e
  have hfp_diff : |harmFirstPassageProb (Nat.floor x) (wideWin1 x) B -
      harmFirstPassageProb (Nat.floor x) (wideWin2 x) B| ≤
      42 * x ^ (-(1 / 250 : ℝ)) + 6 * C_id * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    unfold wideWin1 wideWin2
    have htri : |harmFirstPassageProb (Nat.floor x) (Finset.Ioc a₁ a₂) B -
        harmFirstPassageProb (Nat.floor x) (Finset.Ioc a₂ a₃) B| ≤
        |harmFirstPassageProb (Nat.floor x) (Finset.Ioc a₁ a₂) B -
          ∑ m ∈ Finset.range M_blk, (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
            ∑ r : Fin Q, if (y₀ + m * Q + 1 + r.1) ∈ B then
              ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0| +
        |(∑ m ∈ Finset.range M_blk, (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
            ∑ r : Fin Q, if (y₀ + m * Q + 1 + r.1) ∈ B then
              ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0) -
         (∑ m ∈ Finset.range M_blk, (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
            ∑ r : Fin Q, if (y₀ + m * Q + 1 + r.1) ∈ B then
              ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃))
                (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0)| +
        |harmFirstPassageProb (Nat.floor x) (Finset.Ioc a₂ a₃) B -
          ∑ m ∈ Finset.range M_blk, (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
            ∑ r : Fin Q, if (y₀ + m * Q + 1 + r.1) ∈ B then
              ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃))
                (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0| := by
      have hsp : ∀ u v s t : ℝ, u - v = (u - s) + (s - t) + (t - v) := fun _ _ _ _ => by ring
      rw [hsp _ _ (∑ m ∈ Finset.range M_blk, (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
            ∑ r : Fin Q, if (y₀ + m * Q + 1 + r.1) ∈ B then
              ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0)
          (∑ m ∈ Finset.range M_blk, (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
            ∑ r : Fin Q, if (y₀ + m * Q + 1 + r.1) ∈ B then
              ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a₂ : ℝ) (a₃ : ℝ) (harmZ (Finset.Ioc a₂ a₃))
                (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0)]
      exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) (abs_sub_comm _ _).le)
    linarith [htri, happ1, happ2, hblk_diff]
  have hLpos := Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) (-(1 / 3 : ℝ))
  nlinarith [hfp_diff, hcem_diff, hpow_le, hLpos]

/-- **Discharges `hNarrow` of `ClassicalLadder` conditional on `hFourier`:** -/
theorem cl_narrow_dom_of_tagged_decay (hFourier : ClAllOrdersTaggedFourierDecay) :
    ∃ C_n : ℝ, 0 < C_n ∧ ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 4 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ B : Finset ℕ,
        harmFirstPassageProb (Nat.floor x) (Finset.Ioc (Nat.floor (x ^ clAlpha)) (2 * Nat.floor (x ^ clAlpha))) B ≤
          C_n * harmFirstPassageProb (Nat.floor x) (wideWin1 x) B +
          C_err * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨C_id, hCid_pos, hid⟩ := cl_ideal_wide_vs_frozen_l1 hFourier
  obtain ⟨C_nar, hCnar_pos, hnar⟩ := cl_ideal_narrow_vs_frozen_pos hFourier
  refine ⟨16, by norm_num, 3 * (C_nar + 16 * C_id) + 500, by positivity,
    Real.exp (10 ^ 9), by linarith [Real.add_one_le_exp (10 ^ 9 : ℝ)], ?_⟩
  intro x hx B
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : (10 ^ 9 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  set a₁ := Nat.floor (x ^ clAlpha)
  set a₂ := Nat.floor (x ^ (clAlpha ^ 2))
  set a₃ := Nat.floor (x ^ (clAlpha ^ 3))
  obtain ⟨h2a1, h2a2, hlog12, _⟩ := wideWin_params hx
  have ha2_le_a3 : a₂ ≤ a₃ := by omega
  have happ_nar := cl_exact_firstPassage_approx_ideal x hx a₁ (2 * a₁) le_rfl le_rfl (le_trans h2a1 ha2_le_a3) B
  have happ_wide := cl_exact_firstPassage_approx_ideal x hx a₁ a₂ le_rfl h2a1 ha2_le_a3 B
  set K := clK x
  set Q := 3 ^ K
  set y₀ := Nat.floor x / 2
  set M_blk := (Nat.floor x - y₀) / Q
  have hQ_pos : 0 < Q := by positivity
  -- Compare `S_nar - 16 * S_wide` block by block!
  have hblk_dom :
      (∑ m ∈ Finset.range M_blk, (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
          ∑ r : Fin Q, if (y₀ + m * Q + 1 + r.1) ∈ B then
            ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ)
              (harmZ (Finset.Ioc a₁ (2 * a₁))) (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0) -
      16 * (∑ m ∈ Finset.range M_blk, (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
          ∑ r : Fin Q, if (y₀ + m * Q + 1 + r.1) ∈ B then
            ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a₁ : ℝ) (a₂ : ℝ)
              (harmZ (Finset.Ioc a₁ a₂)) (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0) ≤
      x ^ (-(1 / 250 : ℝ)) + 3 * (C_nar + 16 * C_id) * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    by_cases hM0 : M_blk = 0
    · simp [hM0]; positivity
    · have hM_pos : 0 < M_blk := Nat.pos_of_ne_zero hM0
      have hsplit : Finset.range M_blk = insert 0 (Finset.Ico 1 M_blk) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hZ_nar : 1 / 2 ≤ harmZ (Finset.Ioc a₁ (2 * a₁)) := by
        have ha1_pos : 0 < a₁ := by
          have : (1 : ℝ) < (a₁ : ℝ) := by
            have hxα : (10 ^ 6 : ℝ) ≤ x ^ clAlpha := by
              rw [Real.rpow_def_of_pos hx_pos]
              have : (10 ^ 6 : ℝ) ≤ Real.log x * clAlpha + 1 := by unfold clAlpha; linarith
              exact le_trans this (Real.add_one_le_exp _)
            have := Nat.lt_floor_add_one (x ^ clAlpha); linarith
          exact_mod_cast (by linarith : (0 : ℝ) < (a₁ : ℝ))
        unfold harmZ
        have hterm : ∀ n ∈ Finset.Ioc a₁ (2 * a₁), (1 : ℝ) / ((2 * a₁ : ℕ) : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
          intro n hn
          have hn1 := (Finset.mem_Ioc.mp hn).1
          exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (Finset.mem_Ioc.mp hn).2)
        calc
          (1 / 2 : ℝ) = (a₁ : ℝ) * ((1 : ℝ) / ((2 * a₁ : ℕ) : ℝ)) := by
                push_cast; have haR : (a₁ : ℝ) ≠ 0 := by exact_mod_cast ha1_pos.ne'
                field_simp [haR]
          _ = ∑ _n ∈ Finset.Ioc a₁ (2 * a₁), (1 : ℝ) / ((2 * a₁ : ℕ) : ℝ) := by
                rw [Finset.sum_const, Nat.card_Ioc, show 2 * a₁ - a₁ = a₁ by omega, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum hterm
      have hm0 :
          (1 / ((y₀ + 0 * Q : ℕ) : ℝ)) *
              (∑ r : Fin Q, if (y₀ + 0 * Q + 1 + r.1) ∈ B then
                ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + 0 * Q : ℕ) : ℝ) / x) (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ)
                  (harmZ (Finset.Ioc a₁ (2 * a₁))) (modFin hQ_pos ((y₀ + 0 * Q + 1 + r.1 : ℕ) : ℤ))) else 0) -
          16 * ((1 / ((y₀ + 0 * Q : ℕ) : ℝ)) *
              (∑ r : Fin Q, if (y₀ + 0 * Q + 1 + r.1) ∈ B then
                ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + 0 * Q : ℕ) : ℝ) / x) (a₁ : ℝ) (a₂ : ℝ)
                  (harmZ (Finset.Ioc a₁ a₂)) (modFin hQ_pos ((y₀ + 0 * Q + 1 + r.1 : ℕ) : ℤ))) else 0)) ≤ x ^ (-(1 / 250 : ℝ)) := by
        have hb := block_zero_le hx a₁ (2 * a₁) hZ_nar B
        have hnn_w : 0 ≤ (1 / ((y₀ + 0 * Q : ℕ) : ℝ)) * ∑ r : Fin Q,
            if (y₀ + 0 * Q + 1 + r.1) ∈ B then
              ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + 0 * Q : ℕ) : ℝ) / x) (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                (modFin hQ_pos ((y₀ + 0 * Q + 1 + r.1 : ℕ) : ℤ))) else 0 := by
          refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => ?_))
          have hZ12_nn : 0 ≤ harmZ (Finset.Ioc a₁ a₂) := Finset.sum_nonneg (fun _ _ => by positivity)
          split_ifs
          · refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg (fun n _ => ?_)))
            exact clWordResMeas_nonneg _ _ _ _ _
          · exact le_rfl
        simp only [zero_mul, add_zero] at hb hnn_w ⊢
        linarith
      have hm_ge1 : ∀ m ∈ Finset.Ico 1 M_blk,
          (1 / ((y₀ + m * Q : ℕ) : ℝ)) *
              (∑ r : Fin Q, if (y₀ + m * Q + 1 + r.1) ∈ B then
                ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ)
                  (harmZ (Finset.Ioc a₁ (2 * a₁))) (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0) -
          16 * ((1 / ((y₀ + m * Q : ℕ) : ℝ)) *
              (∑ r : Fin Q, if (y₀ + m * Q + 1 + r.1) ∈ B then
                ((Q : ℝ) * clIdealTotalMeas K x (((y₀ + m * Q : ℕ) : ℝ) / x) (a₁ : ℝ) (a₂ : ℝ)
                  (harmZ (Finset.Ioc a₁ a₂)) (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0)) ≤
          ((Q : ℝ) / ((y₀ + m * Q : ℕ) : ℝ)) * ((C_nar + 16 * C_id) * (Real.log x) ^ (-(1 / 3 : ℝ))) := by
        intro m hm
        obtain ⟨hu_lo, hu_hi⟩ := block_u_mem hx m hm
        set u_m : ℝ := ((y₀ + m * Q : ℕ) : ℝ) / x
        have h1 := hnar x u_m hx hu_lo hu_hi
        have h2 := hid x u_m a₁ a₂ hx hu_lo hu_hi le_rfl ha2_le_a3 hlog12
        have hpos_l1 :
            ∑ v : Fin Q,
              max 0 (clIdealTotalMeas K x u_m (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ) (harmZ (Finset.Ioc a₁ (2 * a₁))) v -
                16 * clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂)) v) ≤
            (C_nar + 16 * C_id) * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
          have htri :
              ∑ v : Fin Q,
                max 0 (clIdealTotalMeas K x u_m (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ) (harmZ (Finset.Ioc a₁ (2 * a₁))) v -
                  16 * clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂)) v) ≤
              (∑ v : Fin Q, max 0 (clIdealTotalMeas K x u_m (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ) (harmZ (Finset.Ioc a₁ (2 * a₁))) v -
                16 * (1 / clMu) * clFrozenRModK K (clR x) (clAStar x) u_m v)) +
              16 * (∑ v : Fin Q, |clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂)) v -
                (1 / clMu) * clFrozenRModK K (clR x) (clAStar x) u_m v|) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum (fun v _ => by
              have hnn1 : 0 ≤ max 0 (clIdealTotalMeas K x u_m (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ) (harmZ (Finset.Ioc a₁ (2 * a₁))) v -
                16 * (1 / clMu) * clFrozenRModK K (clR x) (clAStar x) u_m v) := le_max_left _ _
              have hle1 : clIdealTotalMeas K x u_m (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ) (harmZ (Finset.Ioc a₁ (2 * a₁))) v -
                16 * (1 / clMu) * clFrozenRModK K (clR x) (clAStar x) u_m v ≤
                max 0 (clIdealTotalMeas K x u_m (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ) (harmZ (Finset.Ioc a₁ (2 * a₁))) v -
                  16 * (1 / clMu) * clFrozenRModK K (clR x) (clAStar x) u_m v) := le_max_right _ _
              have hle2 : (1 / clMu) * clFrozenRModK K (clR x) (clAStar x) u_m v -
                clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂)) v ≤
                |clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂)) v -
                  (1 / clMu) * clFrozenRModK K (clR x) (clAStar x) u_m v| := by
                rw [abs_sub_comm]; exact le_abs_self _
              have hnn2 : 0 ≤ |clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂)) v -
                (1 / clMu) * clFrozenRModK K (clR x) (clAStar x) u_m v| := abs_nonneg _
              exact max_le (by linarith) (by linarith))
          linarith
        rw [mul_left_comm 16, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hsum_r :
            ∑ r : Fin Q,
              ((if (y₀ + m * Q + 1 + r.1) ∈ B then
                  ((Q : ℝ) * clIdealTotalMeas K x u_m (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ) (harmZ (Finset.Ioc a₁ (2 * a₁)))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0) -
               16 * (if (y₀ + m * Q + 1 + r.1) ∈ B then
                  ((Q : ℝ) * clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0)) ≤
            (Q : ℝ) * ∑ v : Fin Q,
              max 0 (clIdealTotalMeas K x u_m (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ) (harmZ (Finset.Ioc a₁ (2 * a₁))) v -
                16 * clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂)) v) := by
          have hpt_r : ∀ r : Fin Q,
              ((if (y₀ + m * Q + 1 + r.1) ∈ B then
                  ((Q : ℝ) * clIdealTotalMeas K x u_m (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ) (harmZ (Finset.Ioc a₁ (2 * a₁)))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0) -
               16 * (if (y₀ + m * Q + 1 + r.1) ∈ B then
                  ((Q : ℝ) * clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) else 0)) ≤
              (Q : ℝ) *
                max 0 (clIdealTotalMeas K x u_m (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ) (harmZ (Finset.Ioc a₁ (2 * a₁)))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ)) -
                 16 * clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) := by
            intro r
            by_cases hrB : y₀ + m * Q + 1 + r.1 ∈ B
            · simp only [hrB, ↓reduceIte]
              have hfac : (Q : ℝ) * clIdealTotalMeas K x u_m (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ) (harmZ (Finset.Ioc a₁ (2 * a₁)))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ)) -
                  16 * ((Q : ℝ) * clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) =
                  (Q : ℝ) * (clIdealTotalMeas K x u_m (a₁ : ℝ) ((2 * a₁ : ℕ) : ℝ) (harmZ (Finset.Ioc a₁ (2 * a₁)))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ)) -
                  16 * clIdealTotalMeas K x u_m (a₁ : ℝ) (a₂ : ℝ) (harmZ (Finset.Ioc a₁ a₂))
                    (modFin hQ_pos ((y₀ + m * Q + 1 + r.1 : ℕ) : ℤ))) := by ring
              rw [hfac]
              exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
            · simp [hrB]; exact mul_nonneg (by positivity) (le_max_left _ _)
          refine le_trans (Finset.sum_le_sum (fun r _ => hpt_r r)) ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          let e := Equiv.ofBijective _ (modFin_shift_equiv hQ_pos (y₀ + m * Q + 1))
          exact le_of_eq (Fintype.sum_equiv e _ _ (fun _ => rfl))
        have h1' := mul_le_mul_of_nonneg_left (le_trans hsum_r (mul_le_mul_of_nonneg_left hpos_l1 (by positivity)))
          (by positivity : (0 : ℝ) ≤ 1 / ((y₀ + m * Q : ℕ) : ℝ))
        have hrew : (1 / ((y₀ + m * Q : ℕ) : ℝ)) * ((Q : ℝ) * ((C_nar + 16 * C_id) * (Real.log x) ^ (-(1 / 3 : ℝ)))) =
            ((Q : ℝ) / ((y₀ + m * Q : ℕ) : ℝ)) * ((C_nar + 16 * C_id) * (Real.log x) ^ (-(1 / 3 : ℝ))) := by ring
        linarith
      have hsum_ge1 :
          ∑ m ∈ Finset.Ico 1 M_blk, ((Q : ℝ) / ((y₀ + m * Q : ℕ) : ℝ)) * ((C_nar + 16 * C_id) * (Real.log x) ^ (-(1 / 3 : ℝ))) ≤
            3 * (C_nar + 16 * C_id) * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
        rw [← Finset.sum_mul]
        have hsub : ∑ m ∈ Finset.Ico 1 M_blk, (Q : ℝ) / ((y₀ + m * Q : ℕ) : ℝ) ≤ 3 :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm => Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2) (fun _ _ _ => by positivity))
            (sum_block_weights_le_three hx)
        have hmul := mul_le_mul_of_nonneg_right hsub (by positivity : (0 : ℝ) ≤ (C_nar + 16 * C_id) * (Real.log x) ^ (-(1 / 3 : ℝ)))
        linarith
      have := add_le_add hm0 (le_trans (Finset.sum_le_sum hm_ge1) hsum_ge1)
      linarith
  have hpow_le := rpow_neg_250_le_log_rpow_neg_third hx
  unfold wideWin1
  rw [abs_le] at happ_nar happ_wide
  have hLpos := Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) (-(1 / 3 : ℝ))
  nlinarith [happ_nar.2, happ_wide.1, hblk_dom, hpow_le, hLpos]

/-- **HEADLINE CONDITIONAL THEOREM (Message 89 Milestone 1 — Classical Collatz Natural Density 1):**
    Conditional on `hFourier : ClAllOrdersTaggedFourierDecay` (Proposition 1 of Stages 1–2),
    for EVERY `f : ℕ → ℝ` with `f → ∞` (`Filter.Tendsto f Filter.atTop Filter.atTop`),
    the natural density of `{n ∈ [1, N] | f n ≤ colMin n}` vanishes as `N → ∞` along ALL `N : ℕ`
    (where `colMin n := sInf {y | ∃ k, Tcl^[k] n = y}` includes `k = 0`). -/
theorem classical_collatz_natural_density_one_of_tagged_decay
    (hFourier : ClAllOrdersTaggedFourierDecay)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∀ ε > 0, ∃ N₀ ≥ 1, ∀ N ≥ N₀,
      letI := Classical.decPred (fun n : ℕ => f n ≤ (colMin n : ℝ))
      (((Finset.Icc 1 N).filter (fun n => f n ≤ (colMin n : ℝ))).card : ℝ) / (N : ℝ) ≤ ε :=
  cl_natural_density_of_wide_narrow_comparison
    cl_cemetery_hypothesis
    (cl_wide_tv_of_tagged_decay hFourier)
    (cl_narrow_dom_of_tagged_decay hFourier)
    f hf

end ClassicalNaturalDensity
