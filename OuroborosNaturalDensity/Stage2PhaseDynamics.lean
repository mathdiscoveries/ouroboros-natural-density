/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosNaturalDensity.Stage1Expectation
public import OuroborosNaturalDensity.Stage2Loops
public import OuroborosNaturalDensity.Stage2AntiConc
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.ModEq

@[expose] public section

namespace OuroborosNaturalDensity

/-!
# Stage 2 Section 3: Carry Dynamics, Gap Elimination, Block Contraction, and Window Slope Bound

This module formalizes the core algebraic and analytic engine of Section 3 of
`stages-1-2-fourier.md` in pure-kernel Lean 4 (standard Lean axioms only):

1. **Carry dynamics eq. (2.1) & forced dyadic exit (`L = 9`, `E_INV := 4 * 9^9 + 1`):**
   - `small_run_zero_carry`: consecutive small phases (`|a_i| * E_INV < Q`, `|a_next| * E_INV < Q`)
     force `j_i = 0` and exact multiplication `2^9 * a_next = A * a_i`.
   - `small_run_two_pow_dvd`: iterating `r` carry-free odd-multiplier steps forces
     `2^(9 * r) ∣ a_0`.
   - `forced_dyadic_exit`: a small phase with `¬ (2^9 ∣ a_i)` forces `j_i ≠ 0`, exact
     2-adic valuation matching `∀ k ≤ 9, (2^k ∣ j_i ↔ 2^k ∣ a_i)`, and a forced large next phase
     `|a_next| * E_INV ≥ Q`.
2. **Gap elimination & `{3, 5, 7}`-smooth feasible-product cardinality bound:**
   - `gap_carry_bound` & `gap_carry_nonzero`: iterating `g` carry steps yields
     `2^(9*g) * a_g = F * a_0 + Q * J` with `F ≤ 9^(9*g)` and `2 * |J| ≤ 2^(9*g) + 9^(9*g)`
     (and `J ≠ 0` when `a_0 = b * D` with `¬ (2^9 ∣ b)` and odd `F * D`).
   - `gap_elimination_exact_ratio`: two feasible products `D, D' ≤ 9^(9*d)` sharing a gap word
     with `2^(9*(H - 1)) ∣ a', a''` and `2 * 9^(9*(g + d)) < 2^(9*(H - 1))` satisfy exact
     equality `J * D' = J' * D`.
   - `smooth357_feasible_card_le`: at most `(36 * g + 1)^3` `{3, 5, 7}`-smooth products `D'`
     can satisfy `J * D' = J' * D` with `0 < |J|, |J'| ≤ 9^(9*g)`.
3. **Single-block complex-exponential `1 - κ` contraction from `Stage2Loops.offsetLoopA/B`:**
   - `distToInt_mul_nat_le`, `norm_eChar_add_le`, `offset_pair_phase_sep`,
     `offset_pair_avg_contraction`, `block_offset_pair_contraction` (forward conditioned-fiber
     and full 512-word averages), and `rev_block_offset_pair_contraction` (stationary reversed
     conditioned-fiber average).
4. **Stage 2 window slope-product inequality & Markov exceedance bound:**
   - `stage2_window_slope_neg` and `rev_window_prod_exceed_le` (explicit `18 * 2^(-39/10000 * M)`
     bound connecting `Stage1Expectation.reversed_fractional_moment_le` and
     `stage1_gamma_gt_005_real`).
-/

/-! ## 1. Exact `ℤ` Carry Dynamics Eq. (2.1) & Forced Dyadic Exit (`L = 9`) -/

/-- Inverse small-phase threshold `E_INV := 4 * 9^9 + 1 = 1549681957` (`ε = 1 / E_INV`),
    satisfying `4 * 9^9 < E_INV`, `2^9 + 9^9 < E_INV`, and `2^11 < E_INV`. -/
def E_INV : ℕ := 4 * 9 ^ 9 + 1

/-- Pure `ℤ` cancellation: if `c` is odd and `2^m ∣ c * x`, then `2^m ∣ x`. -/
lemma two_pow_dvd_of_mul_odd (m : ℕ) {c x : ℤ} (hc : Odd c) (h : (2 ^ m : ℤ) ∣ c * x) :
    (2 ^ m : ℤ) ∣ x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have h2 : (2 : ℤ) ∣ c * x := dvd_trans (by rw [pow_succ']; exact dvd_mul_right 2 _) h
    have h2x : (2 : ℤ) ∣ x := by
      rcases hc with ⟨k, rfl⟩
      rcases h2 with ⟨q, hq⟩
      refine ⟨q - k * x, ?_⟩
      linarith
    rcases h2x with ⟨x', rfl⟩
    rcases h with ⟨q, hq⟩
    have hmul : (2 : ℤ) * (c * x') = (2 : ℤ) * ((2 ^ m : ℤ) * q) := by
      calc
        (2 : ℤ) * (c * x') = c * (2 * x') := by ring
        _ = (2 ^ (m + 1) : ℤ) * q := hq
        _ = (2 : ℤ) * ((2 ^ m : ℤ) * q) := by rw [pow_succ']; ring
    have hstep : (2 ^ m : ℤ) ∣ c * x' := ⟨q, mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hmul⟩
    rcases ih hstep with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [hr, pow_succ']; ring

/-- **Zero-carry lemma for consecutive small phases (eq. (2.1)):**
    If `2^9 * a_next = A * a_i + Q * j_i` with `A ≤ 9^9`, `|a_i| * E_INV < Q`,
    and `|a_next| * E_INV < Q`, then `j_i = 0` and `2^9 * a_next = A * a_i`. -/
theorem small_run_zero_carry (Q A : ℕ) (a_i a_next j_i : ℤ)
    (hA : A ≤ 9 ^ 9)
    (heq : 2 ^ 9 * a_next = (A : ℤ) * a_i + (Q : ℤ) * j_i)
    (hi : |a_i| * (E_INV : ℤ) < (Q : ℤ))
    (hnext : |a_next| * (E_INV : ℤ) < (Q : ℤ)) :
    j_i = 0 ∧ 2 ^ 9 * a_next = (A : ℤ) * a_i := by
  have hE_pos : (0 : ℤ) < (E_INV : ℤ) := by norm_num [E_INV]
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := lt_of_le_of_lt (mul_nonneg (abs_nonneg a_i) hE_pos.le) hi
  have hQj : (Q : ℤ) * j_i = 2 ^ 9 * a_next - (A : ℤ) * a_i := by linarith
  have habs : |(Q : ℤ) * j_i| ≤ 2 ^ 9 * |a_next| + 9 ^ 9 * |a_i| := by
    rw [hQj]
    have htri := abs_sub (2 ^ 9 * a_next) ((A : ℤ) * a_i)
    have h1 : |2 ^ 9 * a_next| = 2 ^ 9 * |a_next| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2 ^ 9)]
    have h2 : |(A : ℤ) * a_i| = (A : ℤ) * |a_i| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg A)]
    have hA_Z : (A : ℤ) ≤ 9 ^ 9 := by exact_mod_cast hA
    have h3 : (A : ℤ) * |a_i| ≤ 9 ^ 9 * |a_i| := mul_le_mul_of_nonneg_right hA_Z (abs_nonneg a_i)
    linarith
  have habs_lhs : |(Q : ℤ) * j_i| = (Q : ℤ) * |j_i| := by
    rw [abs_mul, abs_of_nonneg hQ_pos.le]
  rw [habs_lhs] at habs
  have hmul : (Q : ℤ) * |j_i| * (E_INV : ℤ) < (Q : ℤ) * (E_INV : ℤ) := by
    have hsum : (2 ^ 9 + 9 ^ 9 : ℤ) < (E_INV : ℤ) := by norm_num [E_INV]
    have h1 : (Q : ℤ) * |j_i| * (E_INV : ℤ) ≤
        2 ^ 9 * (|a_next| * (E_INV : ℤ)) + 9 ^ 9 * (|a_i| * (E_INV : ℤ)) := by
      nlinarith
    have h2 : 2 ^ 9 * (|a_next| * (E_INV : ℤ)) + 9 ^ 9 * (|a_i| * (E_INV : ℤ)) <
        (2 ^ 9 + 9 ^ 9 : ℤ) * (Q : ℤ) := by
      nlinarith
    have h3 : (2 ^ 9 + 9 ^ 9 : ℤ) * (Q : ℤ) < (Q : ℤ) * (E_INV : ℤ) := by
      nlinarith
    linarith
  have hj_lt : |j_i| < 1 := by
    nlinarith [mul_pos hQ_pos hE_pos]
  have hj0 : j_i = 0 := by
    have := abs_lt.mp hj_lt
    omega
  refine ⟨hj0, ?_⟩
  rw [hj0, mul_zero, add_zero] at heq
  exact heq

/-- **Carry-free small-run divisibility:**
    Iterating `r` carry-free steps `2^9 * a_{k+1} = A_k * a_k` with odd `A_k`
    yields `2^(9 * r) * a_r = (∏_{k < r} A_k) * a_0` and `2^(9 * r) ∣ a_0`. -/
theorem small_run_two_pow_dvd (r : ℕ) (A : ℕ → ℕ) (a : ℕ → ℤ)
    (hOdd : ∀ k < r, Odd (A k))
    (hstep : ∀ k < r, 2 ^ 9 * a (k + 1) = (A k : ℤ) * a k) :
    2 ^ (9 * r) * a r = (∏ k ∈ Finset.range r, (A k : ℤ)) * a 0 ∧
    (2 ^ (9 * r) : ℤ) ∣ a 0 := by
  have hprod :
      2 ^ (9 * r) * a r = (∏ k ∈ Finset.range r, (A k : ℤ)) * a 0 ∧
      Odd (∏ k ∈ Finset.range r, (A k : ℤ)) := by
    induction r with
    | zero =>
      simp
    | succ r ih =>
      rcases ih (fun k hk => hOdd k (Nat.lt_succ_of_lt hk))
        (fun k hk => hstep k (Nat.lt_succ_of_lt hk)) with ⟨heq_r, hodd_r⟩
      have hAr : Odd ((A r : ℤ)) := by
        rcases hOdd r (Nat.lt_succ_self r) with ⟨m, hm⟩
        exact ⟨m, by exact_mod_cast hm⟩
      refine ⟨?_, ?_⟩
      · rw [Finset.prod_range_succ]
        calc
          2 ^ (9 * (r + 1)) * a (r + 1)
              = 2 ^ (9 * r) * (2 ^ 9 * a (r + 1)) := by rw [Nat.mul_succ, pow_add]; ring
          _ = 2 ^ (9 * r) * ((A r : ℤ) * a r) := by rw [hstep r (Nat.lt_succ_self r)]
          _ = (A r : ℤ) * (2 ^ (9 * r) * a r) := by ring
          _ = (A r : ℤ) * ((∏ k ∈ Finset.range r, (A k : ℤ)) * a 0) := by rw [heq_r]
          _ = (∏ k ∈ Finset.range r, (A k : ℤ)) * (A r : ℤ) * a 0 := by ring
      · rw [Finset.prod_range_succ]
        exact hodd_r.mul hAr
  refine ⟨hprod.1, ?_⟩
  have hdvd : (2 ^ (9 * r) : ℤ) ∣ (∏ k ∈ Finset.range r, (A k : ℤ)) * a 0 :=
    ⟨a r, hprod.1.symm⟩
  exact two_pow_dvd_of_mul_odd (9 * r) hprod.2 hdvd

/-- **Forced dyadic exit (`stages-1-2-fourier.md`, Section 3):**
    If `2^9 * a_next = A * a_i + Q * j_i` with `Odd Q`, `Odd A`, `A ≤ 9^9`,
    `|a_i| * E_INV < Q`, and `¬ (2^9 ∣ a_i)`, then:
    1. `j_i ≠ 0`,
    2. `∀ k ≤ 9, (2^k ∣ j_i ↔ 2^k ∣ a_i)` (exact 2-adic valuation match `v_2(j_i) = v_2(a_i) < 9`),
    3. `|a_next| * E_INV ≥ Q` (forced large phase at the next block). -/
theorem forced_dyadic_exit (Q A : ℕ) (a_i a_next j_i : ℤ)
    (hQ : Odd Q) (hA : Odd A) (hA_le : A ≤ 9 ^ 9)
    (heq : 2 ^ 9 * a_next = (A : ℤ) * a_i + (Q : ℤ) * j_i)
    (hi : |a_i| * (E_INV : ℤ) < (Q : ℤ))
    (hndvd : ¬ ((2 ^ 9 : ℤ) ∣ a_i)) :
    j_i ≠ 0 ∧
    (∀ k ≤ 9, ((2 ^ k : ℤ) ∣ j_i ↔ (2 ^ k : ℤ) ∣ a_i)) ∧
    (Q : ℤ) ≤ |a_next| * (E_INV : ℤ) := by
  have hQ_Z : Odd (Q : ℤ) := by rcases hQ with ⟨m, hm⟩; exact ⟨m, by exact_mod_cast hm⟩
  have hA_Z : Odd (A : ℤ) := by rcases hA with ⟨m, hm⟩; exact ⟨m, by exact_mod_cast hm⟩
  have hv2 : ∀ k ≤ 9, ((2 ^ k : ℤ) ∣ j_i ↔ (2 ^ k : ℤ) ∣ a_i) := by
    intro k hk
    have hk_dvd : (2 ^ k : ℤ) ∣ 2 ^ 9 * a_next :=
      dvd_trans (pow_dvd_pow (2 : ℤ) hk) (dvd_mul_right _ _)
    constructor
    · intro hj
      have hQj : (2 ^ k : ℤ) ∣ (Q : ℤ) * j_i := dvd_mul_of_dvd_right hj _
      have hAa : (2 ^ k : ℤ) ∣ (A : ℤ) * a_i := by
        have hsub : (A : ℤ) * a_i = 2 ^ 9 * a_next - (Q : ℤ) * j_i := by linarith
        rw [hsub]
        exact dvd_sub hk_dvd hQj
      exact two_pow_dvd_of_mul_odd k hA_Z hAa
    · intro ha
      have hAa : (2 ^ k : ℤ) ∣ (A : ℤ) * a_i := dvd_mul_of_dvd_right ha _
      have hQj : (2 ^ k : ℤ) ∣ (Q : ℤ) * j_i := by
        have hsub : (Q : ℤ) * j_i = 2 ^ 9 * a_next - (A : ℤ) * a_i := by linarith
        rw [hsub]
        exact dvd_sub hk_dvd hAa
      exact two_pow_dvd_of_mul_odd k hQ_Z hQj
  have hj_ne : j_i ≠ 0 := by
    intro hj0
    apply hndvd
    rw [← hv2 9 le_rfl, hj0]
    exact dvd_zero _
  have hlarge : (Q : ℤ) ≤ |a_next| * (E_INV : ℤ) := by
    by_contra hlt
    exact hj_ne (small_run_zero_carry Q A a_i a_next j_i hA_le heq hi (lt_of_not_ge hlt)).1
  exact ⟨hj_ne, hv2, hlarge⟩

/-! ## 2. Gap Elimination & `{3, 5, 7}`-Smooth Feasible-Product Cardinality Bound -/

/-- **Iterated carry equation across a gap of `g` blocks:**
    Given `2^9 * a_{k+1} = A_k * a_k + Q * j_k` for `k < g` with `0 < Q`, `A_k ≤ 9^9`,
    `2 * |a_0| ≤ Q`, and `2 * |a_g| ≤ Q`, there exists `J : ℤ` with
    `2^(9*g) * a_g = (∏ A_k) * a_0 + Q * J`, `∏ A_k ≤ 9^(9*g)`, and
    `2 * |J| ≤ 2^(9*g) + 9^(9*g)`. -/
theorem gap_carry_bound (g Q : ℕ) (A : ℕ → ℕ) (a j : ℕ → ℤ)
    (hQ : 0 < Q)
    (hA : ∀ k < g, A k ≤ 9 ^ 9)
    (hstep : ∀ k < g, 2 ^ 9 * a (k + 1) = (A k : ℤ) * a k + (Q : ℤ) * j k)
    (ha0 : 2 * |a 0| ≤ (Q : ℤ))
    (hag : 2 * |a g| ≤ (Q : ℤ)) :
    ∃ J : ℤ,
      2 ^ (9 * g) * a g = (∏ k ∈ Finset.range g, (A k : ℤ)) * a 0 + (Q : ℤ) * J ∧
      (∏ k ∈ Finset.range g, A k) ≤ 9 ^ (9 * g) ∧
      2 * |J| ≤ (2 ^ (9 * g) + 9 ^ (9 * g) : ℤ) := by
  have hex : ∃ J : ℤ,
      2 ^ (9 * g) * a g = (∏ k ∈ Finset.range g, (A k : ℤ)) * a 0 + (Q : ℤ) * J := by
    clear ha0 hag hA hQ
    induction g with
    | zero =>
      exact ⟨0, by simp⟩
    | succ g ih =>
      rcases ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk)) with ⟨Jg, hJg⟩
      refine ⟨(A g : ℤ) * Jg + 2 ^ (9 * g) * j g, ?_⟩
      rw [Finset.prod_range_succ]
      calc
        2 ^ (9 * (g + 1)) * a (g + 1)
            = 2 ^ (9 * g) * (2 ^ 9 * a (g + 1)) := by rw [Nat.mul_succ, pow_add]; ring
        _ = 2 ^ (9 * g) * ((A g : ℤ) * a g + (Q : ℤ) * j g) := by
              rw [hstep g (Nat.lt_succ_self g)]
        _ = (A g : ℤ) * (2 ^ (9 * g) * a g) + (Q : ℤ) * (2 ^ (9 * g) * j g) := by ring
        _ = (A g : ℤ) * ((∏ k ∈ Finset.range g, (A k : ℤ)) * a 0 + (Q : ℤ) * Jg) +
              (Q : ℤ) * (2 ^ (9 * g) * j g) := by rw [hJg]
        _ = (∏ k ∈ Finset.range g, (A k : ℤ)) * (A g : ℤ) * a 0 +
              (Q : ℤ) * ((A g : ℤ) * Jg + 2 ^ (9 * g) * j g) := by ring
  have hF_le : (∏ k ∈ Finset.range g, A k) ≤ 9 ^ (9 * g) := by
    calc
      (∏ k ∈ Finset.range g, A k) ≤ ∏ _k ∈ Finset.range g, 9 ^ 9 :=
        Finset.prod_le_prod (fun k hk => hA k (Finset.mem_range.mp hk))
      _ = (9 ^ 9) ^ g := by simp
      _ = 9 ^ (9 * g) := by rw [← pow_mul]
  rcases hex with ⟨J, hJeq⟩
  refine ⟨J, hJeq, hF_le, ?_⟩
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ
  have hF_cast : (∏ k ∈ Finset.range g, (A k : ℤ)) = ((∏ k ∈ Finset.range g, A k : ℕ) : ℤ) := by
    simp
  have hF_Z_le : (∏ k ∈ Finset.range g, (A k : ℤ)) ≤ (9 ^ (9 * g) : ℤ) := by
    rw [hF_cast]; exact_mod_cast hF_le
  have hF_Z_nn : (0 : ℤ) ≤ ∏ k ∈ Finset.range g, (A k : ℤ) := by
    rw [hF_cast]; exact Int.natCast_nonneg _
  have hQJ : (Q : ℤ) * J = 2 ^ (9 * g) * a g - (∏ k ∈ Finset.range g, (A k : ℤ)) * a 0 := by
    linarith
  have habs : (Q : ℤ) * |J| ≤ 2 ^ (9 * g) * |a g| + (9 ^ (9 * g) : ℤ) * |a 0| := by
    have h1 : (Q : ℤ) * |J| = |(Q : ℤ) * J| := by
      rw [abs_mul, abs_of_nonneg hQ_pos.le]
    rw [h1, hQJ]
    have htri := abs_sub (2 ^ (9 * g) * a g) ((∏ k ∈ Finset.range g, (A k : ℤ)) * a 0)
    have h2 : |2 ^ (9 * g) * a g| = 2 ^ (9 * g) * |a g| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    have h3 : |(∏ k ∈ Finset.range g, (A k : ℤ)) * a 0| =
        (∏ k ∈ Finset.range g, (A k : ℤ)) * |a 0| := by
      rw [abs_mul, abs_of_nonneg hF_Z_nn]
    have h4 : (∏ k ∈ Finset.range g, (A k : ℤ)) * |a 0| ≤ (9 ^ (9 * g) : ℤ) * |a 0| :=
      mul_le_mul_of_nonneg_right hF_Z_le (abs_nonneg _)
    linarith
  have hmul : (Q : ℤ) * (2 * |J|) ≤ (Q : ℤ) * (2 ^ (9 * g) + 9 ^ (9 * g) : ℤ) := by
    have h2g_nn : (0 : ℤ) ≤ 2 ^ (9 * g) := by positivity
    have h9g_nn : (0 : ℤ) ≤ 9 ^ (9 * g) := by positivity
    nlinarith
  exact le_of_mul_le_mul_left hmul hQ_pos

/-- **Nonzero gap carry:** If `g ≥ 1`, `Odd (F * D)`, `2^(9*g) * a' = F * b * D + Q * J`,
    and `¬ (2^9 ∣ b)`, then `J ≠ 0`. -/
theorem gap_carry_nonzero (g Q F D : ℕ) (b a' J : ℤ)
    (hg : 1 ≤ g) (hFD : Odd (F * D))
    (heq : 2 ^ (9 * g) * a' = (F : ℤ) * b * (D : ℤ) + (Q : ℤ) * J)
    (hndvd : ¬ ((2 ^ 9 : ℤ) ∣ b)) :
    J ≠ 0 := by
  intro hJ0
  rw [hJ0, mul_zero, add_zero] at heq
  have hFD_Z : Odd ((F * D : ℕ) : ℤ) := by
    rcases hFD with ⟨m, hm⟩
    exact ⟨m, by exact_mod_cast hm⟩
  have hmul_eq : ((F * D : ℕ) : ℤ) * b = 2 ^ (9 * g) * a' := by
    push_cast; linarith
  have hdvd : (2 ^ 9 : ℤ) ∣ ((F * D : ℕ) : ℤ) * b := by
    rw [hmul_eq]
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 9 ≤ 9 * g)) (dvd_mul_right _ _)
  exact hndvd (two_pow_dvd_of_mul_odd 9 hFD_Z hdvd)

/-- **Exact gap-elimination ratio identity (`stages-1-2-fourier.md`, lines 83–85):**
    For two feasible products `D, D' ≤ 9^(9*d)` sharing `(F, b)` across a gap of length `g`,
    divisibility by `2^(9*(H - 1))` together with `2 * 9^(9*(g + d)) < 2^(9*(H - 1))`
    forces exact equality `J * D' = J' * D`. -/
theorem gap_elimination_exact_ratio (g d H Q D D' : ℕ) (F b a' a'' J J' : ℤ)
    (hQ : Odd Q)
    (hD : D ≤ 9 ^ (9 * d)) (hD' : D' ≤ 9 ^ (9 * d))
    (heq1 : 2 ^ (9 * g) * a' = F * b * (D : ℤ) + (Q : ℤ) * J)
    (heq2 : 2 ^ (9 * g) * a'' = F * b * (D' : ℤ) + (Q : ℤ) * J')
    (hJ : 2 * |J| ≤ (2 ^ (9 * g) + 9 ^ (9 * g) : ℤ))
    (hJ' : 2 * |J'| ≤ (2 ^ (9 * g) + 9 ^ (9 * g) : ℤ))
    (hdvd' : (2 ^ (9 * (H - 1)) : ℤ) ∣ a')
    (hdvd'' : (2 ^ (9 * (H - 1)) : ℤ) ∣ a'')
    (hH : 2 * 9 ^ (9 * (g + d)) < 2 ^ (9 * (H - 1))) :
    J * (D' : ℤ) = J' * (D : ℤ) := by
  have helim :
      (Q : ℤ) * (J * (D' : ℤ) - J' * (D : ℤ)) =
        2 ^ (9 * g) * (a' * (D' : ℤ) - a'' * (D : ℤ)) := by
    calc
      (Q : ℤ) * (J * (D' : ℤ) - J' * (D : ℤ))
          = (F * b * (D : ℤ) + (Q : ℤ) * J) * (D' : ℤ) -
              (F * b * (D' : ℤ) + (Q : ℤ) * J') * (D : ℤ) := by ring
      _ = (2 ^ (9 * g) * a') * (D' : ℤ) - (2 ^ (9 * g) * a'') * (D : ℤ) := by rw [← heq1, ← heq2]
      _ = 2 ^ (9 * g) * (a' * (D' : ℤ) - a'' * (D : ℤ)) := by ring
  have hQ_Z : Odd (Q : ℤ) := by rcases hQ with ⟨m, hm⟩; exact ⟨m, by exact_mod_cast hm⟩
  have hdvd_rhs : (2 ^ (9 * (H - 1)) : ℤ) ∣ (Q : ℤ) * (J * (D' : ℤ) - J' * (D : ℤ)) := by
    rw [helim]
    exact dvd_mul_of_dvd_right
      (dvd_sub (dvd_mul_of_dvd_left hdvd' _) (dvd_mul_of_dvd_left hdvd'' _)) _
  have hdvd_diff : (2 ^ (9 * (H - 1)) : ℤ) ∣ (J * (D' : ℤ) - J' * (D : ℤ)) :=
    two_pow_dvd_of_mul_odd (9 * (H - 1)) hQ_Z hdvd_rhs
  have h2le9 : (2 ^ (9 * g) : ℤ) ≤ (9 ^ (9 * g) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : 2 ≤ 9) (9 * g)
  have hJ_le : |J| ≤ (9 ^ (9 * g) : ℤ) := by linarith
  have hJ'_le : |J'| ≤ (9 ^ (9 * g) : ℤ) := by linarith
  have hD_le : (D : ℤ) ≤ (9 ^ (9 * d) : ℤ) := by exact_mod_cast hD
  have hD'_le : (D' : ℤ) ≤ (9 ^ (9 * d) : ℤ) := by exact_mod_cast hD'
  have habs_lt : |J * (D' : ℤ) - J' * (D : ℤ)| < (2 ^ (9 * (H - 1)) : ℤ) := by
    have htri := abs_sub (J * (D' : ℤ)) (J' * (D : ℤ))
    have h1 : |J * (D' : ℤ)| ≤ (9 ^ (9 * g) : ℤ) * (9 ^ (9 * d) : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg D')]
      exact mul_le_mul hJ_le hD'_le (Int.natCast_nonneg D') (by positivity)
    have h2 : |J' * (D : ℤ)| ≤ (9 ^ (9 * g) : ℤ) * (9 ^ (9 * d) : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg D)]
      exact mul_le_mul hJ'_le hD_le (Int.natCast_nonneg D) (by positivity)
    have hpow : (9 ^ (9 * g) : ℤ) * (9 ^ (9 * d) : ℤ) = (9 ^ (9 * (g + d)) : ℤ) := by
      rw [← pow_add, ← Nat.mul_add]
    have hH_Z : (2 * 9 ^ (9 * (g + d)) : ℤ) < (2 ^ (9 * (H - 1)) : ℤ) := by
      exact_mod_cast hH
    linarith
  rcases hdvd_diff with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hqne
    have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
    have h2 : (2 ^ (9 * (H - 1)) : ℤ) ≤ |J * (D' : ℤ) - J' * (D : ℤ)| := by
      rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ (9 * (H - 1)))]
      exact le_mul_of_one_le_right (by positivity) h1
    linarith
  rw [hq0, mul_zero] at hq
  linarith

/-- Positive `{3, 5, 7}`-smooth integers. -/
def IsSmooth357 (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p = 3 ∨ p = 5 ∨ p = 7

/-- Every `{3, 5, 7}`-smooth integer equals `3^(v_3 n) * 5^(v_5 n) * 7^(v_7 n)`. -/
lemma isSmooth357_eq_pow_prod {n : ℕ} (hn : IsSmooth357 n) :
    n = 3 ^ n.factorization 3 * 5 ^ n.factorization 5 * 7 ^ n.factorization 7 := by
  have hsub : n.factorization.support ⊆ ({3, 5, 7} : Finset ℕ) := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    rcases hn.2 p hpr hdvd with rfl | rfl | rfl <;> simp
  have hprod := Nat.prod_factorization_pow_eq_self hn.1.ne'
  conv_lhs => rw [← hprod, Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _)]
  simp only [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7} : Finset ℕ)),
    Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7} : Finset ℕ)), Finset.prod_singleton]
  ring

/-- Any prime `p ≥ 3` divides a positive integer `m ≤ 9^(9*g)` to exponent at most `18 * g`. -/
lemma factorization_le_of_le_pow_nine {m g p : ℕ}
    (hm0 : 0 < m) (hm : m ≤ 9 ^ (9 * g)) (hp : 3 ≤ p) :
    m.factorization p ≤ 18 * g := by
  have hdvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
  have hle : p ^ m.factorization p ≤ m := Nat.le_of_dvd hm0 hdvd
  have h3pow : 3 ^ m.factorization p ≤ 3 ^ (18 * g) := by
    calc
      3 ^ m.factorization p ≤ p ^ m.factorization p := Nat.pow_le_pow_left hp _
      _ ≤ m := hle
      _ ≤ 9 ^ (9 * g) := hm
      _ = (3 ^ 2) ^ (9 * g) := by norm_num
      _ = 3 ^ (18 * g) := by rw [← pow_mul]; congr 1; ring
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 3)).mp h3pow

/-- **Feasible-product cardinality bound (`stages-1-2-fourier.md`, Section 3):**
    For fixed `g : ℕ` and fixed `{3, 5, 7}`-smooth `D`, any finite set `S` of
    `{3, 5, 7}`-smooth integers `D'` admitting nonzero carries `|J|, |J'| ≤ 9^(9*g)` with
    `J * D' = J' * D` has cardinality at most `(36 * g + 1)^3`. -/
theorem smooth357_feasible_card_le (g D : ℕ) (hD : IsSmooth357 D) (S : Finset ℕ)
    (hSmooth : ∀ D' ∈ S, IsSmooth357 D')
    (hRatio : ∀ D' ∈ S, ∃ J J' : ℤ,
      J ≠ 0 ∧ J' ≠ 0 ∧ |J| ≤ (9 ^ (9 * g) : ℤ) ∧ |J'| ≤ (9 ^ (9 * g) : ℤ) ∧
      J * (D' : ℤ) = J' * (D : ℤ)) :
    S.card ≤ (36 * g + 1) ^ 3 := by
  have hval_bounds : ∀ D' ∈ S, ∀ p : ℕ, 3 ≤ p →
      D.factorization p ≤ D'.factorization p + 18 * g ∧
      D'.factorization p + 18 * g - D.factorization p < 36 * g + 1 := by
    intro D' hD'mem p hp
    have hD's := hSmooth D' hD'mem
    rcases hRatio D' hD'mem with ⟨J, J', hJne, hJ'ne, hJle, hJ'le, heq⟩
    set j1 := J.natAbs
    set j2 := J'.natAbs
    have hj1_pos : 0 < j1 := Int.natAbs_pos.mpr hJne
    have hj2_pos : 0 < j2 := Int.natAbs_pos.mpr hJ'ne
    have hj1_le : j1 ≤ 9 ^ (9 * g) := by
      have h1 : (j1 : ℤ) = |J| := Int.natCast_natAbs J
      exact_mod_cast h1.le.trans hJle
    have hj2_le : j2 ≤ 9 ^ (9 * g) := by
      have h2 : (j2 : ℤ) = |J'| := Int.natCast_natAbs J'
      exact_mod_cast h2.le.trans hJ'le
    have hnat_eq : j1 * D' = j2 * D := by
      have h := congrArg Int.natAbs heq
      simpa [j1, j2, Int.natAbs_mul] using h
    have hfac_eq :
        j1.factorization p + D'.factorization p = j2.factorization p + D.factorization p := by
      have h := congrArg (fun n => n.factorization p) hnat_eq
      rw [Nat.factorization_mul hj1_pos.ne' hD's.1.ne',
        Nat.factorization_mul hj2_pos.ne' hD.1.ne'] at h
      simpa [Finsupp.add_apply] using h
    have hv1 : j1.factorization p ≤ 18 * g := factorization_le_of_le_pow_nine hj1_pos hj1_le hp
    have hv2 : j2.factorization p ≤ 18 * g := factorization_le_of_le_pow_nine hj2_pos hj2_le hp
    omega
  let f : {x // x ∈ S} → Fin (36 * g + 1) × Fin (36 * g + 1) × Fin (36 * g + 1) :=
    fun x =>
      (⟨x.1.factorization 3 + 18 * g - D.factorization 3, (hval_bounds x.1 x.2 3 (by omega)).2⟩,
       ⟨x.1.factorization 5 + 18 * g - D.factorization 5, (hval_bounds x.1 x.2 5 (by omega)).2⟩,
       ⟨x.1.factorization 7 + 18 * g - D.factorization 7, (hval_bounds x.1 x.2 7 (by omega)).2⟩)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h3 : x.1.factorization 3 + 18 * g - D.factorization 3 =
        y.1.factorization 3 + 18 * g - D.factorization 3 :=
      congrArg (fun t => t.1.1) hxy
    have h5 : x.1.factorization 5 + 18 * g - D.factorization 5 =
        y.1.factorization 5 + 18 * g - D.factorization 5 :=
      congrArg (fun t => t.2.1.1) hxy
    have h7 : x.1.factorization 7 + 18 * g - D.factorization 7 =
        y.1.factorization 7 + 18 * g - D.factorization 7 :=
      congrArg (fun t => t.2.2.1) hxy
    have hx3 := (hval_bounds x.1 x.2 3 (by omega)).1
    have hy3 := (hval_bounds y.1 y.2 3 (by omega)).1
    have hx5 := (hval_bounds x.1 x.2 5 (by omega)).1
    have hy5 := (hval_bounds y.1 y.2 5 (by omega)).1
    have hx7 := (hval_bounds x.1 x.2 7 (by omega)).1
    have hy7 := (hval_bounds y.1 y.2 7 (by omega)).1
    have heq3 : x.1.factorization 3 = y.1.factorization 3 := by omega
    have heq5 : x.1.factorization 5 = y.1.factorization 5 := by omega
    have heq7 : x.1.factorization 7 = y.1.factorization 7 := by omega
    apply Subtype.ext
    rw [isSmooth357_eq_pow_prod (hSmooth x.1 x.2), isSmooth357_eq_pow_prod (hSmooth y.1 y.2),
      heq3, heq5, heq7]
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hcard
  calc
    S.card ≤ (36 * g + 1) * ((36 * g + 1) * (36 * g + 1)) := hcard
    _ = (36 * g + 1) ^ 3 := by ring

/-! ## 3. Single-Block Complex-Exponential `1 - κ` Contraction from `Stage2Loops.offsetLoopA/B` -/

/-- Additive circle character `e(t) = exp(2π i t)`. -/
noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- Distance `‖t‖ := |t - round t|` to the nearest integer. -/
noncomputable def distToInt (t : ℝ) : ℝ :=
  abs (t - (round t : ℝ))

lemma norm_eChar (t : ℝ) : ‖eChar t‖ = 1 := by
  unfold eChar
  have hrew : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

lemma eChar_add_int (t : ℝ) (k : ℤ) : eChar (t + (k : ℝ)) = eChar t := by
  unfold eChar
  have hrew :
      2 * Real.pi * Complex.I * ((t + (k : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (t : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hrew, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma distToInt_le_abs_sub_int (t : ℝ) (k : ℤ) : distToInt t ≤ |t - (k : ℝ)| := by
  unfold distToInt
  by_cases hk : k = round t
  · rw [hk]
  · have hdiff : (1 : ℝ) ≤ |(round t : ℝ) - (k : ℝ)| := by
      have hne : round t - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
      have h1 : (1 : ℤ) ≤ |round t - k| := Int.one_le_abs hne
      have h1R : (1 : ℝ) ≤ ((|round t - k| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs, Int.cast_sub] using h1R
    have htri : |(round t : ℝ) - (k : ℝ)| ≤ |t - (round t : ℝ)| + |t - (k : ℝ)| := by
      have hsub : (round t : ℝ) - (k : ℝ) = (t - (k : ℝ)) - (t - (round t : ℝ)) := by ring
      rw [hsub]
      linarith [abs_sub (t - (k : ℝ)) (t - (round t : ℝ))]
    have hhalf := abs_sub_round t
    linarith

lemma distToInt_add_int (t : ℝ) (k : ℤ) : distToInt (t + (k : ℝ)) = distToInt t := by
  apply le_antisymm
  · have h := distToInt_le_abs_sub_int (t + (k : ℝ)) (round t + k)
    have hsimp : t + (k : ℝ) - ((round t + k : ℤ) : ℝ) = t - (round t : ℝ) := by
      push_cast; ring
    rwa [hsimp] at h
  · have h := distToInt_le_abs_sub_int t (round (t + (k : ℝ)) - k)
    have hsimp : t - ((round (t + (k : ℝ)) - k : ℤ) : ℝ) =
        (t + (k : ℝ)) - (round (t + (k : ℝ)) : ℝ) := by
      push_cast; ring
    rwa [hsimp] at h

/-- Submultiplicativity of distance to `ℤ` under `ℕ` scaling: `‖m y‖ ≤ m ‖y‖`. -/
theorem distToInt_mul_nat_le (m : ℕ) (y : ℝ) :
    distToInt ((m : ℝ) * y) ≤ (m : ℝ) * distToInt y := by
  have h := distToInt_le_abs_sub_int ((m : ℝ) * y) ((m : ℤ) * round y)
  have hrew : (m : ℝ) * y - (((m : ℤ) * round y : ℤ) : ℝ) = (m : ℝ) * (y - (round y : ℝ)) := by
    push_cast; ring
  rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at h
  exact h

/-- **Exact quadratic pair-cancellation inequality:**
    `‖e(α) + e(β)‖ ≤ 2 - 2 * distToInt (α - β)^2` for all `α, β : ℝ`. -/
theorem norm_eChar_add_le (α β : ℝ) :
    ‖eChar α + eChar β‖ ≤ 2 - 2 * (distToInt (α - β)) ^ 2 := by
  set u : ℝ := (α - β) - (round (α - β) : ℝ)
  have hu_abs : |u| = distToInt (α - β) := rfl
  have hu_half : |u| ≤ 1 / 2 := abs_sub_round (α - β)
  have heq_sum : eChar α + eChar β = eChar β * (eChar u + 1) := by
    have hα : eChar α = eChar β * eChar (α - β) := by
      unfold eChar
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hu_eq : eChar (α - β) = eChar u := by
      have hdecomp : α - β = u + (round (α - β) : ℝ) := by dsimp [u]; ring
      rw [hdecomp, eChar_add_int]
    rw [hα, hu_eq]; ring
  have hnorm_eq : ‖eChar α + eChar β‖ = ‖eChar u + 1‖ := by
    rw [heq_sum, norm_mul, norm_eChar, one_mul]
  rw [hnorm_eq]
  have hsq : ‖eChar u + 1‖ ^ 2 = (2 * Real.cos (Real.pi * u)) ^ 2 := by
    have hexp : eChar u + 1 =
        ((Real.cos (2 * Real.pi * u) + 1 : ℝ) : ℂ) +
          ((Real.sin (2 * Real.pi * u) : ℝ) : ℂ) * Complex.I := by
      unfold eChar
      have hrew : 2 * Real.pi * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew, Complex.exp_mul_I]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_add, Complex.ofReal_one]
      ring
    rw [hexp, ← Complex.normSq_eq_norm_sq]
    have hre : (((Real.cos (2 * Real.pi * u) + 1 : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * u) : ℝ) : ℂ) * Complex.I).re =
        Real.cos (2 * Real.pi * u) + 1 := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him : (((Real.cos (2 * Real.pi * u) + 1 : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * u) : ℝ) : ℂ) * Complex.I).im =
        Real.sin (2 * Real.pi * u) := by
      rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    have h2m : Real.cos (2 * Real.pi * u) = 2 * Real.cos (Real.pi * u) ^ 2 - 1 := by
      have hrew : 2 * Real.pi * u = 2 * (Real.pi * u) := by ring
      rw [hrew, Real.cos_two_mul]
    nlinarith
  have hcos_nn : 0 ≤ Real.cos (Real.pi * u) := by
    have hpi_u : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg (abs_nonneg u))
      (by linarith [Real.pi_pos]) hpi_u
    rw [Real.cos_pi_div_two] at hle
    have habs_eq : Real.cos (Real.pi * |u|) = Real.cos (Real.pi * u) := by
      rw [← Real.cos_abs (Real.pi * u), abs_mul, abs_of_nonneg Real.pi_nonneg]
    rwa [habs_eq] at hle
  have hnorm_cos : ‖eChar u + 1‖ = 2 * Real.cos (Real.pi * u) := by
    have h1 := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by linarith)] at h1
    exact h1
  rw [hnorm_cos]
  -- Bound `cos (π u) ≤ cos (2 |u|) ≤ 1 - u^2` using `2 ≤ π` and `Real.cos_bound`
  have hcos_mono : Real.cos (Real.pi * u) ≤ Real.cos (2 * |u|) := by
    have habs_eq : Real.cos (Real.pi * u) = Real.cos (Real.pi * |u|) := by
      rw [← Real.cos_abs (Real.pi * u), abs_mul, abs_of_nonneg Real.pi_nonneg]
    rw [habs_eq]
    have h2pi : 2 * |u| ≤ Real.pi * |u| := mul_le_mul_of_nonneg_right Real.two_le_pi (abs_nonneg u)
    have hle_pi : Real.pi * |u| ≤ Real.pi := by nlinarith [Real.pi_pos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hle_pi h2pi
  set x : ℝ := 2 * |u|
  have hx_nn : 0 ≤ x := by positivity
  have hx_le1 : x ≤ 1 := by dsimp [x]; linarith
  have hx_abs_le1 : |x| ≤ 1 := by rw [abs_of_nonneg hx_nn]; exact hx_le1
  have hcb := Real.cos_bound hx_abs_le1
  rw [abs_of_nonneg hx_nn] at hcb
  have hcos_upper : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96) := by
    linarith [(abs_le.mp hcb).2]
  have hx4_le : x ^ 4 ≤ x ^ 2 := by
    have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hx2_eq : x ^ 2 = 4 * (distToInt (α - β)) ^ 2 := by
    dsimp [x]; rw [hu_abs]; ring
  nlinarith

/-- Newest-first length-9 offset loop A (`offsetLoopA s` reversed), equal to `coinLoop1 s`. -/
def offsetLoopA_fn (s : Fin 5) : Fin 9 → Bool :=
  coinLoop1 s

/-- Newest-first length-9 offset loop B (`offsetLoopB s` reversed). -/
def offsetLoopB_fn (s : Fin 5) : Fin 9 → Bool :=
  fun i => (offsetLoopB s).reverse.get
    (Fin.cast (by rw [List.length_reverse, (offsetLoop_lengths s).2]) i)

lemma list_ofFn_offsetLoopB (s : Fin 5) :
    List.ofFn (offsetLoopB_fn s) = (offsetLoopB s).reverse := by
  apply List.ext_getElem
  · simp [(offsetLoop_lengths s).2]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, offsetLoopB_fn, List.get_eq_getElem, Fin.val_cast]

/-- Exact properties of the length-9 offset-difference loop pair at every state `s : Fin 5`. -/
theorem offsetLoop_fn_properties (s : Fin 5) :
    (wordAff s (List.ofFn (offsetLoopA_fn s))).1 = s ∧
    (wordAff s (List.ofFn (offsetLoopB_fn s))).1 = s ∧
    (wordAff s (List.ofFn (offsetLoopA_fn s))).2.1 = offsetCommonA s ∧
    (wordAff s (List.ofFn (offsetLoopB_fn s))).2.1 = offsetCommonA s ∧
    (wordAff s (List.ofFn (offsetLoopA_fn s))).2.2 =
      (wordAff s (List.ofFn (offsetLoopB_fn s))).2.2 + offsetDelta s ∧
    offsetLoopA_fn s ≠ offsetLoopB_fn s ∧
    (1600 / offsetDelta s) * offsetDelta s = 1600 ∧
    1600 / offsetDelta s ≤ 16 := by
  have hA : wordAff s (List.ofFn (offsetLoopA_fn s)) = wordAffFwd s (offsetLoopA s) := by
    unfold offsetLoopA_fn; rw [list_ofFn_coinLoop1]; rfl
  have hB : wordAff s (List.ofFn (offsetLoopB_fn s)) = wordAffFwd s (offsetLoopB s) := by
    rw [list_ofFn_offsetLoopB]; rfl
  have hret := offsetLoop_returns_to_state s
  have hprod := offsetLoop_common_product s
  have hdiff := offsetLoop_exact_diff s
  have hdelta_pos : 0 < offsetDelta s := by fin_cases s <;> decide
  have hne : offsetLoopA_fn s ≠ offsetLoopB_fn s := by
    intro heq
    have hB_eq : (wordAff s (List.ofFn (offsetLoopA_fn s))).2.2 =
        (wordAff s (List.ofFn (offsetLoopB_fn s))).2.2 := by rw [heq]
    rw [hA, hB] at hB_eq
    omega
  have hdiv_mul : (1600 / offsetDelta s) * offsetDelta s = 1600 := by fin_cases s <;> decide
  have hdiv_le : 1600 / offsetDelta s ≤ 16 := by fin_cases s <;> decide
  exact ⟨by rw [hA]; exact hret.1, by rw [hB]; exact hret.2,
    by rw [hA]; exact hprod.1, by rw [hB]; exact hprod.2,
    by rw [hA, hB]; exact hdiff, hne, hdiv_mul, hdiv_le⟩

/-- Character phase `θ(b) = ξ * P * inv2 * B(s, b) / (5 * q)` contributed by a length-9 block `b`. -/
noncomputable def blockPhase (q : ℕ) (ξ : ℤ) (P : ℕ) (inv2 : ℤ) (s : Fin 5) (b : Fin 9 → Bool) :
    ℝ :=
  ((ξ * (P : ℤ) * inv2 * ((wordAff s (List.ofFn b)).2.2 : ℤ) : ℤ) : ℝ) / (5 * (q : ℝ))

/-- Explicit pair-average contraction gap `cPair := 1 / (8192 * E_INV)^2`. -/
noncomputable def cPair : ℝ :=
  1 / ((8192 * (E_INV : ℝ)) ^ 2)

/-- Explicit single-block expected-modulus contraction gap `kappaBlock := cPair / 256`. -/
noncomputable def kappaBlock : ℝ :=
  cPair / 256

lemma kappaBlock_pos_and_lt_one : 0 < kappaBlock ∧ kappaBlock < 1 := by
  unfold kappaBlock cPair
  have hE : (1 : ℝ) ≤ (E_INV : ℝ) := by norm_num [E_INV]
  refine ⟨by positivity, ?_⟩
  have hden : (1 : ℝ) < (8192 * (E_INV : ℝ)) ^ 2 * 256 := by nlinarith
  rw [div_div, div_lt_one (by positivity)]
  exact hden

/-- **Exact prephase-to-pair-separation bound (`stages-1-2-fourier.md`, Section 3):**
    Since `(1600 / Δ_s) * 2^9 * (θ(b_A) - θ(b_B)) ≡ (1600 * ξ * P) / (5 * q) (mod 1)`
    and `(1600 / Δ_s) * 2^9 ≤ 8192`, the pair phase separation satisfies
    `distToInt ((1600 * ξ * P) / (5 * q)) ≤ 8192 * distToInt (θ(b_A) - θ(b_B))`. -/
theorem offset_pair_phase_sep (s : Fin 5) (q : ℕ) (hq : 0 < q) (ξ : ℤ) (P : ℕ) (inv2 : ℤ)
    (hinv : 2 ^ 9 * inv2 ≡ 1 [ZMOD (5 * q : ℤ)]) :
    distToInt ((1600 * (ξ : ℝ) * (P : ℝ)) / (5 * (q : ℝ))) ≤
      8192 * distToInt
        (blockPhase q ξ P inv2 s (offsetLoopA_fn s) -
          blockPhase q ξ P inv2 s (offsetLoopB_fn s)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h5q_ne : (5 * (q : ℝ)) ≠ 0 := by positivity
  have hprops := offsetLoop_fn_properties s
  set m : ℕ := (1600 / offsetDelta s) * 2 ^ 9
  have hm_le : m ≤ 8192 := by
    have h1 := hprops.2.2.2.2.2.2.2
    dsimp [m]; omega
  -- `2^9 * inv2 = 1 + k * (5 * q)` for some `k : ℤ`
  rcases Int.modEq_iff_dvd.mp hinv.symm with ⟨k, hk⟩
  have hinv_eq : (2 ^ 9 : ℤ) * inv2 = 1 + (5 * (q : ℤ)) * k := by linarith
  have hBdiff :
      ((wordAff s (List.ofFn (offsetLoopA_fn s))).2.2 : ℤ) -
        ((wordAff s (List.ofFn (offsetLoopB_fn s))).2.2 : ℤ) = (offsetDelta s : ℤ) := by
    have h := hprops.2.2.2.2.1
    omega
  have hscaled :
      (m : ℝ) * (blockPhase q ξ P inv2 s (offsetLoopA_fn s) -
          blockPhase q ξ P inv2 s (offsetLoopB_fn s)) =
        (1600 * (ξ : ℝ) * (P : ℝ)) / (5 * (q : ℝ)) + ((1600 * ξ * (P : ℤ) * k : ℤ) : ℝ) := by
    unfold blockPhase
    have hmul_delta : ((1600 / offsetDelta s : ℕ) : ℝ) * (offsetDelta s : ℝ) = 1600 := by
      exact_mod_cast hprops.2.2.2.2.2.2.1
    have hBdiffR :
        ((wordAff s (List.ofFn (offsetLoopA_fn s))).2.2 : ℝ) -
          ((wordAff s (List.ofFn (offsetLoopB_fn s))).2.2 : ℝ) = (offsetDelta s : ℝ) := by
      exact_mod_cast hBdiff
    have hinv_eqR : (512 : ℝ) * (inv2 : ℝ) = 1 + 5 * (q : ℝ) * (k : ℝ) := by
      have h : (((2 ^ 9 : ℤ) * inv2 : ℤ) : ℝ) = ((1 + (5 * (q : ℤ)) * k : ℤ) : ℝ) := by
        exact_mod_cast hinv_eq
      push_cast at h
      linarith
    have hmR : (m : ℝ) = ((1600 / offsetDelta s : ℕ) : ℝ) * 512 := by
      dsimp [m]; push_cast; ring
    rw [← sub_div, hmR]
    field_simp [h5q_ne]
    push_cast
    calc
      ((1600 / offsetDelta s : ℕ) : ℝ) * 512 *
          ((ξ : ℝ) * (P : ℝ) * (inv2 : ℝ) *
              ((wordAff s (List.ofFn (offsetLoopA_fn s))).2.2 : ℝ) -
            (ξ : ℝ) * (P : ℝ) * (inv2 : ℝ) *
              ((wordAff s (List.ofFn (offsetLoopB_fn s))).2.2 : ℝ))
          = ((1600 / offsetDelta s : ℕ) : ℝ) *
              (((wordAff s (List.ofFn (offsetLoopA_fn s))).2.2 : ℝ) -
                ((wordAff s (List.ofFn (offsetLoopB_fn s))).2.2 : ℝ)) *
              ((512 : ℝ) * (inv2 : ℝ)) * ((ξ : ℝ) * (P : ℝ)) := by ring
      _ = (((1600 / offsetDelta s : ℕ) : ℝ) * (offsetDelta s : ℝ)) *
            (1 + 5 * (q : ℝ) * (k : ℝ)) * ((ξ : ℝ) * (P : ℝ)) := by rw [hBdiffR, hinv_eqR]
      _ = 1600 * (1 + 5 * (q : ℝ) * (k : ℝ)) * ((ξ : ℝ) * (P : ℝ)) := by rw [hmul_delta]
      _ = 1600 * (ξ : ℝ) * (P : ℝ) + 5 * (q : ℝ) * (1600 * (ξ : ℝ) * (P : ℝ) * (k : ℝ)) := by
            ring
  have h1 :
      distToInt ((1600 * (ξ : ℝ) * (P : ℝ)) / (5 * (q : ℝ))) =
        distToInt ((m : ℝ) * (blockPhase q ξ P inv2 s (offsetLoopA_fn s) -
          blockPhase q ξ P inv2 s (offsetLoopB_fn s))) := by
    rw [hscaled, distToInt_add_int]
  rw [h1]
  have h2 := distToInt_mul_nat_le m
    (blockPhase q ξ P inv2 s (offsetLoopA_fn s) - blockPhase q ξ P inv2 s (offsetLoopB_fn s))
  have hmR_le : (m : ℝ) ≤ 8192 := by exact_mod_cast hm_le
  have hnn : 0 ≤ distToInt
      (blockPhase q ξ P inv2 s (offsetLoopA_fn s) - blockPhase q ξ P inv2 s (offsetLoopB_fn s)) :=
    abs_nonneg _
  exact h2.trans (mul_le_mul_of_nonneg_right hmR_le hnn)

/-- **Conditioned offset-pair average contraction:**
    Whenever the prephase satisfies `distToInt ((1600 * ξ * P) / (5 * q)) ≥ 1 / E_INV`,
    the equal-weight average of `offsetLoopA_fn s` and `offsetLoopB_fn s` contracts by `cPair`. -/
theorem offset_pair_avg_contraction (s : Fin 5) (q : ℕ) (hq : 0 < q) (ξ : ℤ) (P : ℕ) (inv2 : ℤ)
    (hinv : 2 ^ 9 * inv2 ≡ 1 [ZMOD (5 * q : ℤ)])
    (hlarge : 1 / (E_INV : ℝ) ≤ distToInt ((1600 * (ξ : ℝ) * (P : ℝ)) / (5 * (q : ℝ)))) :
    ‖(eChar (blockPhase q ξ P inv2 s (offsetLoopA_fn s)) +
        eChar (blockPhase q ξ P inv2 s (offsetLoopB_fn s))) / 2‖ ≤ 1 - cPair := by
  have hsep := hlarge.trans (offset_pair_phase_sep s q hq ξ P inv2 hinv)
  set δ := distToInt
    (blockPhase q ξ P inv2 s (offsetLoopA_fn s) - blockPhase q ξ P inv2 s (offsetLoopB_fn s))
  have hδ_ge : 1 / (8192 * (E_INV : ℝ)) ≤ δ := by
    have hE_pos : (0 : ℝ) < (E_INV : ℝ) := by norm_num [E_INV]
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ 8192 * (E_INV : ℝ) * δ := by
      have h2 := (div_le_iff₀ hE_pos).mp hsep
      linarith
    linarith
  have hδ_sq : cPair ≤ δ ^ 2 := by
    unfold cPair
    have hrew : (1 : ℝ) / (8192 * (E_INV : ℝ)) ^ 2 = (1 / (8192 * (E_INV : ℝ))) ^ 2 := by
      rw [div_pow, one_pow]
    rw [hrew]
    exact pow_le_pow_left₀ (by positivity) hδ_ge 2
  have hpair := norm_eChar_add_le
    (blockPhase q ξ P inv2 s (offsetLoopA_fn s))
    (blockPhase q ξ P inv2 s (offsetLoopB_fn s))
  rw [norm_div, Complex.norm_ofNat]
  linarith

/-- Generic fiber saving lemma: if a finite set `F` contains two distinct elements `bA, bB`
    with `‖e(f bA) + e(f bB)‖ ≤ 2 - 2 * c`, then `‖∑ b ∈ F, e(f b)‖ ≤ F.card - 2 * c`. -/
lemma norm_sum_eChar_pair_saving {α : Type*} [DecidableEq α]
    (F : Finset α) (f : α → ℝ) {bA bB : α} {c : ℝ}
    (hA : bA ∈ F) (hB : bB ∈ F) (hne : bA ≠ bB)
    (hpair : ‖eChar (f bA) + eChar (f bB)‖ ≤ 2 - 2 * c) :
    ‖∑ b ∈ F, eChar (f b)‖ ≤ (F.card : ℝ) - 2 * c := by
  have hsub : ({bA, bB} : Finset α) ⊆ F := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hunion : F = {bA, bB} ∪ (F \ {bA, bB}) := (Finset.union_sdiff_of_subset hsub).symm
  have hdisj : Disjoint ({bA, bB} : Finset α) (F \ {bA, bB}) := Finset.disjoint_sdiff
  have hsum : ∑ b ∈ F, eChar (f b) =
      (eChar (f bA) + eChar (f bB)) + ∑ b ∈ F \ {bA, bB}, eChar (f b) := by
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj, Finset.sum_pair hne]
  have hrest : ‖∑ b ∈ F \ {bA, bB}, eChar (f b)‖ ≤ ((F \ {bA, bB}).card : ℝ) := by
    calc
      ‖∑ b ∈ F \ {bA, bB}, eChar (f b)‖ ≤ ∑ b ∈ F \ {bA, bB}, ‖eChar (f b)‖ :=
        norm_sum_le _ _
      _ = ∑ _b ∈ F \ {bA, bB}, (1 : ℝ) := by
            apply Finset.sum_congr rfl; intro b _; exact norm_eChar _
      _ = ((F \ {bA, bB}).card : ℝ) := by simp
  have hcard_sdiff : (F \ {bA, bB}).card + 2 = F.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rwa [Finset.card_pair hne] at h1
  have hcardR : ((F \ {bA, bB}).card : ℝ) + 2 = (F.card : ℝ) := by exact_mod_cast hcard_sdiff
  rw [hsum]
  exact (norm_add_le _ _).trans (by linarith)

/-- **Forward single-block offset-pair contraction (`stages-1-2-fourier.md`, Section 3):**
    Under large prephase `distToInt ((1600 * ξ * P) / (5 * q)) ≥ 1 / E_INV`:
    1. The conditioned-by-`(end_state, product)` expected block-factor modulus over all
       `512` length-9 blocks is `≤ 1 - kappaBlock`,
    2. Consequently, the unconditioned 512-word block average also satisfies
       `‖(1 / 512) * ∑ b, eChar (blockPhase ... b)‖ ≤ 1 - kappaBlock`. -/
theorem block_offset_pair_contraction (s : Fin 5) (q : ℕ) (hq : 0 < q) (ξ : ℤ) (P : ℕ) (inv2 : ℤ)
    (hinv : 2 ^ 9 * inv2 ≡ 1 [ZMOD (5 * q : ℤ)])
    (hlarge : 1 / (E_INV : ℝ) ≤ distToInt ((1600 * (ξ : ℝ) * (P : ℝ)) / (5 * (q : ℝ)))) :
    ((1 : ℝ) / 512) *
        (∑ p ∈ Finset.univ.image (fun b : Fin 9 → Bool =>
            ((wordAff s (List.ofFn b)).1, (wordAff s (List.ofFn b)).2.1)),
          ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool =>
              ((wordAff s (List.ofFn b)).1, (wordAff s (List.ofFn b)).2.1) = p),
            eChar (blockPhase q ξ P inv2 s b)‖) ≤ 1 - kappaBlock ∧
    ‖((1 : ℂ) / 512) * ∑ b : Fin 9 → Bool, eChar (blockPhase q ξ P inv2 s b)‖ ≤ 1 - kappaBlock := by
  set key : (Fin 9 → Bool) → Fin 5 × ℕ :=
    fun b => ((wordAff s (List.ofFn b)).1, (wordAff s (List.ofFn b)).2.1)
  set img : Finset (Fin 5 × ℕ) := Finset.univ.image key
  set p0 : Fin 5 × ℕ := (s, offsetCommonA s)
  have hprops := offsetLoop_fn_properties s
  have hkeyA : key (offsetLoopA_fn s) = p0 := Prod.ext hprops.1 hprops.2.2.1
  have hkeyB : key (offsetLoopB_fn s) = p0 := Prod.ext hprops.2.1 hprops.2.2.2.1
  have hp0_mem : p0 ∈ img := Finset.mem_image.mpr ⟨offsetLoopA_fn s, Finset.mem_univ _, hkeyA⟩
  have hpair2 :
      ‖eChar (blockPhase q ξ P inv2 s (offsetLoopA_fn s)) +
        eChar (blockPhase q ξ P inv2 s (offsetLoopB_fn s))‖ ≤ 2 - 2 * cPair := by
    have h := offset_pair_avg_contraction s q hq ξ P inv2 hinv hlarge
    rw [norm_div, Complex.norm_ofNat] at h
    linarith
  have hfib_le : ∀ p ∈ img,
      ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool => key b = p),
          eChar (blockPhase q ξ P inv2 s b)‖ ≤
        ((Finset.univ.filter (fun b : Fin 9 → Bool => key b = p)).card : ℝ) -
          if p = p0 then 2 * cPair else 0 := by
    intro p _
    by_cases hp : p = p0
    · subst hp
      simp only [↓reduceIte]
      exact norm_sum_eChar_pair_saving
        (Finset.univ.filter (fun b : Fin 9 → Bool => key b = p0))
        (blockPhase q ξ P inv2 s)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkeyA⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkeyB⟩)
        hprops.2.2.2.2.2.1 hpair2
    · simp only [hp, ↓reduceIte, sub_zero]
      calc
        ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool => key b = p),
            eChar (blockPhase q ξ P inv2 s b)‖
            ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool => key b = p),
                ‖eChar (blockPhase q ξ P inv2 s b)‖ := norm_sum_le _ _
        _ = ((Finset.univ.filter (fun b : Fin 9 → Bool => key b = p)).card : ℝ) := by
              simp [norm_eChar]
  have hsum_cards :
      ∑ p ∈ img, ((Finset.univ.filter (fun b : Fin 9 → Bool => key b = p)).card : ℝ) = 512 := by
    have hnat : ∑ p ∈ img, (Finset.univ.filter (fun b : Fin 9 → Bool => key b = p)).card = 512 := by
      have h := Finset.card_eq_sum_card_fiberwise (f := key) (s := Finset.univ) (t := img)
        (fun b _ => Finset.mem_image_of_mem key (Finset.mem_univ b))
      simpa using h.symm
    exact_mod_cast hnat
  have hsum_bound :
      ∑ p ∈ img, ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool => key b = p),
          eChar (blockPhase q ξ P inv2 s b)‖ ≤ 512 - 2 * cPair := by
    calc
      ∑ p ∈ img, ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool => key b = p),
          eChar (blockPhase q ξ P inv2 s b)‖
          ≤ ∑ p ∈ img, (((Finset.univ.filter (fun b : Fin 9 → Bool => key b = p)).card : ℝ) -
              if p = p0 then 2 * cPair else 0) := Finset.sum_le_sum hfib_le
      _ = (∑ p ∈ img, ((Finset.univ.filter (fun b : Fin 9 → Bool => key b = p)).card : ℝ)) -
            ∑ p ∈ img, (if p = p0 then 2 * cPair else 0) := Finset.sum_sub_distrib _ _
      _ = 512 - 2 * cPair := by
            rw [hsum_cards, Finset.sum_ite_eq' img p0]
            simp only [hp0_mem, ↓reduceIte]
  have hcond :
      ((1 : ℝ) / 512) * ∑ p ∈ img, ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool => key b = p),
          eChar (blockPhase q ξ P inv2 s b)‖ ≤ 1 - kappaBlock := by
    unfold kappaBlock
    linarith
  have huncond :
      ‖((1 : ℂ) / 512) * ∑ b : Fin 9 → Bool, eChar (blockPhase q ξ P inv2 s b)‖ ≤ 1 - kappaBlock := by
    have hpart :
        ∑ b : Fin 9 → Bool, eChar (blockPhase q ξ P inv2 s b) =
          ∑ p ∈ img, ∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool => key b = p),
            eChar (blockPhase q ξ P inv2 s b) :=
      (Finset.sum_fiberwise_of_maps_to
        (fun b _ => Finset.mem_image_of_mem key (Finset.mem_univ b)) _).symm
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, hpart]
    have htri := norm_sum_le img (fun p =>
      ∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool => key b = p),
        eChar (blockPhase q ξ P inv2 s b))
    exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans hcond
  exact ⟨hcond, huncond⟩

/-- **Stationary reversed single-block offset-pair contraction (`stages-1-2-fourier.md`, Section 3):**
    From any newest chart `u : Fin 5`, under large prephase
    `distToInt ((1600 * ξ * P) / (5 * q)) ≥ 1 / E_INV`, the stationary reversed expectation of
    the conditional block-factor modulus (conditioned on oldest state `s_old` and block product `a`)
    is at most `1 - kappaBlock`. -/
theorem rev_block_offset_pair_contraction (u : Fin 5) (q : ℕ) (hq : 0 < q) (ξ : ℤ) (P : ℕ)
    (inv2 : ℤ)
    (hinv : 2 ^ 9 * inv2 ≡ 1 [ZMOD (5 * q : ℤ)])
    (hlarge : 1 / (E_INV : ℝ) ≤ distToInt ((1600 * (ξ : ℝ) * (P : ℝ)) / (5 * (q : ℝ)))) :
    ∑ s_old : Fin 5,
      ∑ a ∈ Finset.univ.image (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1),
        ((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) *
          ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool =>
              (wordAff s_old (List.ofFn b)).1 = u ∧ (wordAff s_old (List.ofFn b)).2.1 = a),
            eChar (blockPhase q ξ P inv2 s_old b)‖ ≤ 1 - kappaBlock := by
  have hpi_pos : ∀ s : Fin 5, (0 : ℝ) < (piNum s : ℝ) := by
    intro s; fin_cases s <;> norm_num [piNum]
  have hprops := offsetLoop_fn_properties u
  have hpair2 :
      ‖eChar (blockPhase q ξ P inv2 u (offsetLoopA_fn u)) +
        eChar (blockPhase q ξ P inv2 u (offsetLoopB_fn u))‖ ≤ 2 - 2 * cPair := by
    have h := offset_pair_avg_contraction u q hq ξ P inv2 hinv hlarge
    rw [norm_div, Complex.norm_ofNat] at h
    linarith
  have houter : ∀ s_old : Fin 5,
      (∑ a ∈ Finset.univ.image (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1),
        ((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) *
          ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool =>
              (wordAff s_old (List.ofFn b)).1 = u ∧ (wordAff s_old (List.ofFn b)).2.1 = a),
            eChar (blockPhase q ξ P inv2 s_old b)‖) ≤
      (∑ b : Fin 9 → Bool,
        if (wordAff s_old (List.ofFn b)).1 = u then
          ((1 : ℝ) / 2 ^ 9) * ((piNum s_old : ℝ) / (piNum u : ℝ))
        else 0) -
      if s_old = u then kappaBlock else 0 := by
    intro s_old
    set img := Finset.univ.image (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1)
    set wt : ℝ := ((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ))
    have hwt_nn : 0 ≤ wt := by dsimp [wt]; positivity
    have hsum_card :
        ∑ a ∈ img, ((Finset.univ.filter (fun b : Fin 9 → Bool =>
          (wordAff s_old (List.ofFn b)).1 = u ∧ (wordAff s_old (List.ofFn b)).2.1 = a)).card : ℝ) =
        ((Finset.univ.filter (fun b : Fin 9 → Bool =>
          (wordAff s_old (List.ofFn b)).1 = u)).card : ℝ) := by
      have hnat :
          ∑ a ∈ img, (Finset.univ.filter (fun b : Fin 9 → Bool =>
            (wordAff s_old (List.ofFn b)).1 = u ∧ (wordAff s_old (List.ofFn b)).2.1 = a)).card =
          (Finset.univ.filter (fun b : Fin 9 → Bool =>
            (wordAff s_old (List.ofFn b)).1 = u)).card := by
        have h := Finset.card_eq_sum_card_fiberwise
          (f := fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1)
          (s := Finset.univ.filter (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).1 = u))
          (t := img)
          (fun b _ => Finset.mem_image_of_mem _ (Finset.mem_univ b))
        rw [h]
        apply Finset.sum_congr rfl
        intro a _
        congr 1; ext b; simp
      exact_mod_cast hnat
    have hprob_eq :
        wt * ((Finset.univ.filter (fun b : Fin 9 → Bool =>
          (wordAff s_old (List.ofFn b)).1 = u)).card : ℝ) =
        ∑ b : Fin 9 → Bool,
          if (wordAff s_old (List.ofFn b)).1 = u then
            ((1 : ℝ) / 2 ^ 9) * ((piNum s_old : ℝ) / (piNum u : ℝ))
          else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      dsimp [wt]; norm_num; ring
    by_cases hs : s_old = u
    · subst s_old
      simp only [↓reduceIte]
      have hwt_u : wt = (1 : ℝ) / 512 := by
        dsimp [wt]
        rw [div_self (hpi_pos u).ne', mul_one]
      have ha0_mem : offsetCommonA u ∈ img :=
        Finset.mem_image.mpr ⟨offsetLoopA_fn u, Finset.mem_univ _, hprops.2.2.1⟩
      have hfib_le : ∀ a ∈ img,
          ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool =>
              (wordAff u (List.ofFn b)).1 = u ∧ (wordAff u (List.ofFn b)).2.1 = a),
            eChar (blockPhase q ξ P inv2 u b)‖ ≤
          ((Finset.univ.filter (fun b : Fin 9 → Bool =>
              (wordAff u (List.ofFn b)).1 = u ∧ (wordAff u (List.ofFn b)).2.1 = a)).card : ℝ) -
            if a = offsetCommonA u then 2 * cPair else 0 := by
        intro a _
        by_cases ha : a = offsetCommonA u
        · subst ha
          simp only [↓reduceIte]
          exact norm_sum_eChar_pair_saving
            (Finset.univ.filter (fun b : Fin 9 → Bool =>
              (wordAff u (List.ofFn b)).1 = u ∧ (wordAff u (List.ofFn b)).2.1 = offsetCommonA u))
            (blockPhase q ξ P inv2 u)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprops.1, hprops.2.2.1⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprops.2.1, hprops.2.2.2.1⟩)
            hprops.2.2.2.2.2.1 hpair2
        · simp only [ha, ↓reduceIte, sub_zero]
          calc
            ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool =>
                (wordAff u (List.ofFn b)).1 = u ∧ (wordAff u (List.ofFn b)).2.1 = a),
              eChar (blockPhase q ξ P inv2 u b)‖
                ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool =>
                    (wordAff u (List.ofFn b)).1 = u ∧ (wordAff u (List.ofFn b)).2.1 = a),
                  ‖eChar (blockPhase q ξ P inv2 u b)‖ := norm_sum_le _ _
            _ = ((Finset.univ.filter (fun b : Fin 9 → Bool =>
                    (wordAff u (List.ofFn b)).1 = u ∧ (wordAff u (List.ofFn b)).2.1 = a)).card : ℝ) := by
                  simp [norm_eChar]
      calc
        ∑ a ∈ img, wt *
            ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool =>
                (wordAff u (List.ofFn b)).1 = u ∧ (wordAff u (List.ofFn b)).2.1 = a),
              eChar (blockPhase q ξ P inv2 u b)‖
            = wt * ∑ a ∈ img,
                ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool =>
                    (wordAff u (List.ofFn b)).1 = u ∧ (wordAff u (List.ofFn b)).2.1 = a),
                  eChar (blockPhase q ξ P inv2 u b)‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ wt * ∑ a ∈ img,
              (((Finset.univ.filter (fun b : Fin 9 → Bool =>
                  (wordAff u (List.ofFn b)).1 = u ∧ (wordAff u (List.ofFn b)).2.1 = a)).card : ℝ) -
                if a = offsetCommonA u then 2 * cPair else 0) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfib_le) hwt_nn
        _ = wt * (((Finset.univ.filter (fun b : Fin 9 → Bool =>
                (wordAff u (List.ofFn b)).1 = u)).card : ℝ) - 2 * cPair) := by
              rw [Finset.sum_sub_distrib, hsum_card, Finset.sum_ite_eq' img (offsetCommonA u)]
              simp only [ha0_mem, ↓reduceIte]
        _ = wt * ((Finset.univ.filter (fun b : Fin 9 → Bool =>
                (wordAff u (List.ofFn b)).1 = u)).card : ℝ) - wt * (2 * cPair) := by ring
        _ = (∑ b : Fin 9 → Bool,
              if (wordAff u (List.ofFn b)).1 = u then
                ((1 : ℝ) / 2 ^ 9) * ((piNum u : ℝ) / (piNum u : ℝ))
              else 0) - kappaBlock := by
              rw [hprob_eq, hwt_u]; unfold kappaBlock; ring
    · simp only [hs, ↓reduceIte, sub_zero]
      have hfib_le : ∀ a ∈ img,
          ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool =>
              (wordAff s_old (List.ofFn b)).1 = u ∧ (wordAff s_old (List.ofFn b)).2.1 = a),
            eChar (blockPhase q ξ P inv2 s_old b)‖ ≤
          ((Finset.univ.filter (fun b : Fin 9 → Bool =>
              (wordAff s_old (List.ofFn b)).1 = u ∧ (wordAff s_old (List.ofFn b)).2.1 = a)).card : ℝ) := by
        intro a _
        calc
          ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool =>
              (wordAff s_old (List.ofFn b)).1 = u ∧ (wordAff s_old (List.ofFn b)).2.1 = a),
            eChar (blockPhase q ξ P inv2 s_old b)‖
              ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool =>
                  (wordAff s_old (List.ofFn b)).1 = u ∧ (wordAff s_old (List.ofFn b)).2.1 = a),
                ‖eChar (blockPhase q ξ P inv2 s_old b)‖ := norm_sum_le _ _
          _ = ((Finset.univ.filter (fun b : Fin 9 → Bool =>
                  (wordAff s_old (List.ofFn b)).1 = u ∧ (wordAff s_old (List.ofFn b)).2.1 = a)).card : ℝ) := by
                simp [norm_eChar]
      calc
        ∑ a ∈ img, wt *
            ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool =>
                (wordAff s_old (List.ofFn b)).1 = u ∧ (wordAff s_old (List.ofFn b)).2.1 = a),
              eChar (blockPhase q ξ P inv2 s_old b)‖
            = wt * ∑ a ∈ img,
                ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool =>
                    (wordAff s_old (List.ofFn b)).1 = u ∧ (wordAff s_old (List.ofFn b)).2.1 = a),
                  eChar (blockPhase q ξ P inv2 s_old b)‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ wt * ∑ a ∈ img,
              ((Finset.univ.filter (fun b : Fin 9 → Bool =>
                (wordAff s_old (List.ofFn b)).1 = u ∧ (wordAff s_old (List.ofFn b)).2.1 = a)).card : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfib_le) hwt_nn
        _ = wt * ((Finset.univ.filter (fun b : Fin 9 → Bool =>
                (wordAff s_old (List.ofFn b)).1 = u)).card : ℝ) := by rw [hsum_card]
        _ = ∑ b : Fin 9 → Bool,
              if (wordAff s_old (List.ofFn b)).1 = u then
                ((1 : ℝ) / 2 ^ 9) * ((piNum s_old : ℝ) / (piNum u : ℝ))
              else 0 := hprob_eq
  calc
    ∑ s_old : Fin 5,
        ∑ a ∈ Finset.univ.image (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1),
          ((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) *
            ‖∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool =>
                (wordAff s_old (List.ofFn b)).1 = u ∧ (wordAff s_old (List.ofFn b)).2.1 = a),
              eChar (blockPhase q ξ P inv2 s_old b)‖
        ≤ ∑ s_old : Fin 5,
            ((∑ b : Fin 9 → Bool,
              if (wordAff s_old (List.ofFn b)).1 = u then
                ((1 : ℝ) / 2 ^ 9) * ((piNum s_old : ℝ) / (piNum u : ℝ))
              else 0) - if s_old = u then kappaBlock else 0) :=
          Finset.sum_le_sum (fun s_old _ => houter s_old)
    _ = (∑ s_old : Fin 5, ∑ b : Fin 9 → Bool,
            if (wordAff s_old (List.ofFn b)).1 = u then
              ((1 : ℝ) / 2 ^ 9) * ((piNum s_old : ℝ) / (piNum u : ℝ))
            else 0) -
          ∑ s_old : Fin 5, (if s_old = u then kappaBlock else 0) := Finset.sum_sub_distrib _ _
    _ = 1 - kappaBlock := by
          rw [revPath_prob_sum_eq_one 9 u, Finset.sum_ite_eq' Finset.univ u]
          simp only [Finset.mem_univ, ↓reduceIte]

/-! ## 4. Stage 2 Window Slope-Product Inequality & Markov Exceedance Bound -/

/-- **Stage 2 window slope-product parameter inequality (`stages-1-2-fourier.md`, Section 3):**
    `t * (1.005 - 0.995) < 0.005 < γ` at `t = 11 / 100`. -/
theorem stage2_window_slope_neg :
    (11 / 100 : ℝ) * ((1005 : ℝ) / 1000 - 995 / 1000) < 5 / 1000 := by
  norm_num

/-- **Stationary reversed window-product exceedance bound (`stages-1-2-fourier.md`, Section 3):**
    For every `k : ℕ`, `u : Fin 5`, and `M : ℝ` with `(k : ℝ) ≤ (1005 / 1000) * M`,
    the stationary reversed probability that `A_k ≥ 2^(0.995 * M)` is at most
    `18 * 2^(-(39 / 10000) * M)`. -/
theorem rev_window_prod_exceed_le (k : ℕ) (u : Fin 5) (M : ℝ)
    (hk_le : (k : ℝ) ≤ (1005 / 1000 : ℝ) * M) :
    (∑ s : Fin 5, ∑ w : Fin k → Bool,
      if (wordAff s (List.ofFn w)).1 = u ∧
          (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ ((wordAff s (List.ofFn w)).2.1 : ℝ) then
        ((1 : ℝ) / 2 ^ k) * ((piNum s : ℝ) / (piNum u : ℝ))
      else 0) ≤
      18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * M) := by
  have hM_nn : 0 ≤ M := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  set t : ℝ := 11 / 100
  set thresh : ℝ := (2 : ℝ) ^ (t * ((995 / 1000 : ℝ) * M - (k : ℝ)))
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (by norm_num) _
  -- Markov inequality on `(A_k / 2^k)^t`
  have hmarkov :
      thresh * (∑ s : Fin 5, ∑ w : Fin k → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
            (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ ((wordAff s (List.ofFn w)).2.1 : ℝ) then
          ((1 : ℝ) / 2 ^ k) * ((piNum s : ℝ) / (piNum u : ℝ))
        else 0) ≤
      revFractionalMoment k u := by
    unfold revFractionalMoment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    split_ifs with h1 h2
    · have hA_ge : (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ ((wordAff s (List.ofFn w)).2.1 : ℝ) := h1.2
      have hdiv_ge : (2 : ℝ) ^ ((995 / 1000 : ℝ) * M - (k : ℝ)) ≤
          ((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ k := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_natCast]
        exact div_le_div_of_nonneg_right hA_ge (by positivity)
      have hrpow_ge : thresh ≤
          (((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ k) ^ t := by
        dsimp [thresh]
        rw [mul_comm, Real.rpow_mul (by norm_num)]
        exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hdiv_ge (by norm_num [t])
      have hwt_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2 ^ k) * ((piNum s : ℝ) / (piNum u : ℝ)) := by positivity
      calc
        thresh * (((1 : ℝ) / 2 ^ k) * ((piNum s : ℝ) / (piNum u : ℝ)))
            = ((1 : ℝ) / 2 ^ k) * ((piNum s : ℝ) / (piNum u : ℝ)) * thresh := by ring
        _ ≤ ((1 : ℝ) / 2 ^ k) * ((piNum s : ℝ) / (piNum u : ℝ)) *
              (((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ k) ^ t :=
              mul_le_mul_of_nonneg_left hrpow_ge hwt_nn
    · exact False.elim (h2 h1.1)
    · rw [mul_zero]; positivity
    · rw [mul_zero]
  have hmom := reversed_fractional_moment_le k u
  have hlam : (996423 / 1000000 : ℝ) ^ k ≤ (2 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)) := by
    calc
      (996423 / 1000000 : ℝ) ^ k ≤ ((2 : ℝ) ^ (-(5 / 1000 : ℝ))) ^ k :=
        pow_le_pow_left₀ (by norm_num) stage1_gamma_gt_005_real.le k
      _ = (2 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)) := by
            rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
  have hC18 : (15 : ℝ) * (1000000 / 837748 : ℝ) ≤ 18 := by norm_num
  have hmom18 : revFractionalMoment k u ≤ 18 * (2 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)) := by
    calc
      revFractionalMoment k u
          ≤ 15 * (1000000 / 837748 : ℝ) * (996423 / 1000000 : ℝ) ^ k := hmom
      _ ≤ 18 * (2 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)) :=
            mul_le_mul hC18 hlam (by positivity) (by norm_num)
  have hcomb := hmarkov.trans hmom18
  have hexp_le :
      -(5 / 1000 : ℝ) * (k : ℝ) - t * ((995 / 1000 : ℝ) * M - (k : ℝ)) ≤
        -(39 / 10000 : ℝ) * M := by
    have hslope := stage2_window_slope_neg
    dsimp [t]
    nlinarith
  have hpow_le :
      (2 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ) - t * ((995 / 1000 : ℝ) * M - (k : ℝ))) ≤
        (2 : ℝ) ^ (-(39 / 10000 : ℝ) * M) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hdiv :
      (∑ s : Fin 5, ∑ w : Fin k → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧
            (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ ((wordAff s (List.ofFn w)).2.1 : ℝ) then
          ((1 : ℝ) / 2 ^ k) * ((piNum s : ℝ) / (piNum u : ℝ))
        else 0) ≤
      18 * ((2 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)) / thresh) := by
    have h1 := (le_div_iff₀' hthresh_pos).mpr hcomb
    rwa [mul_div_assoc] at h1
  have hquot :
      (2 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)) / thresh =
        (2 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ) - t * ((995 / 1000 : ℝ) * M - (k : ℝ))) := by
    dsimp [thresh]
    rw [← Real.rpow_sub (by norm_num)]
  rw [hquot] at hdiv
  exact hdiv.trans (mul_le_mul_of_nonneg_left hpow_le (by norm_num))

end OuroborosNaturalDensity
