/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalExpectation
public import OuroborosNaturalDensity.Stage2PhaseDynamics

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 2: Carry Dynamics, Gap Elimination, and Block Contraction

Pure-kernel Lean 4 formalization (standard Lean axioms only) of:
1. Lemma 2.2 (dyadic descent & forced exit for `4 * a_{i+1} = A_i * a_i + Q * j_i` at `ε = 1 / 64`).
2. Equations (2.3)–(2.5) (gap carry bound, nonzero carry, exact ratio elimination, and
   `4 * g + 1` feasible `3`-power cardinality bound).
3. Lemma 1.3 eq. (1.3) (single-block `1 - κ` contraction from the length-2 offset pair `01`/`10`).
-/

/-! ## 1. Carry Dynamics & Forced Dyadic Exit (Lemma 2.2) -/

/-- Inverse small-phase threshold `CL_E_INV := 64` (`ε = 1 / 64`), satisfying `4 + 9 < 64`. -/
def CL_E_INV : ℕ := 64

/-- **Lemma 2.2(1) — Zero-carry lemma for consecutive small prephases:**
    If `4 * a_next = A * a_i + Q * j_i` with `A ≤ 9`, `|a_i| * 64 < Q`, and `|a_next| * 64 < Q`,
    then `j_i = 0` and `4 * a_next = A * a_i`. -/
theorem cl_small_run_zero_carry (Q A : ℕ) (a_i a_next j_i : ℤ)
    (hA : A ≤ 9)
    (heq : 4 * a_next = (A : ℤ) * a_i + (Q : ℤ) * j_i)
    (hi : |a_i| * (CL_E_INV : ℤ) < (Q : ℤ))
    (hnext : |a_next| * (CL_E_INV : ℤ) < (Q : ℤ)) :
    j_i = 0 ∧ 4 * a_next = (A : ℤ) * a_i := by
  have hE_pos : (0 : ℤ) < (CL_E_INV : ℤ) := by norm_num [CL_E_INV]
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := lt_of_le_of_lt (mul_nonneg (abs_nonneg a_i) hE_pos.le) hi
  have hQj : (Q : ℤ) * j_i = 4 * a_next - (A : ℤ) * a_i := by linarith
  have habs : (Q : ℤ) * |j_i| ≤ 4 * |a_next| + 9 * |a_i| := by
    have h1 : |(Q : ℤ) * j_i| = (Q : ℤ) * |j_i| := by
      rw [abs_mul, abs_of_nonneg hQ_pos.le]
    rw [← h1, hQj]
    have htri := abs_sub (4 * a_next) ((A : ℤ) * a_i)
    have h2 : |4 * a_next| = 4 * |a_next| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)]
    have h3 : |(A : ℤ) * a_i| = (A : ℤ) * |a_i| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg A)]
    have hAZ : (A : ℤ) ≤ 9 := by exact_mod_cast hA
    have h4 : (A : ℤ) * |a_i| ≤ 9 * |a_i| := mul_le_mul_of_nonneg_right hAZ (abs_nonneg a_i)
    linarith
  have hmul : (Q : ℤ) * |j_i| * (CL_E_INV : ℤ) < (Q : ℤ) * (CL_E_INV : ℤ) := by
    have hsum : (4 + 9 : ℤ) < (CL_E_INV : ℤ) := by norm_num [CL_E_INV]
    nlinarith
  have hj_lt : |j_i| < 1 := by nlinarith [mul_pos hQ_pos hE_pos]
  have hj0 : j_i = 0 := by
    have := abs_lt.mp hj_lt
    omega
  refine ⟨hj0, ?_⟩
  rw [hj0, mul_zero, add_zero] at heq
  exact heq

/-- **Carry-free small-run divisibility:**
    Iterating `r` carry-free steps `4 * a_{k+1} = A_k * a_k` with odd `A_k` yields
    `4^r * a_r = (∏_{k < r} A_k) * a_0` and `(4^r : ℤ) ∣ a_0`. -/
theorem cl_small_run_four_pow_dvd (r : ℕ) (a : ℕ → ℤ) (A : ℕ → ℕ)
    (hodd : ∀ k < r, Odd (A k))
    (hstep : ∀ k < r, 4 * a (k + 1) = (A k : ℤ) * a k) :
    (4 : ℤ) ^ r * a r = ((∏ k ∈ Finset.range r, A k : ℕ) : ℤ) * a 0 ∧
      ((4 : ℤ) ^ r) ∣ a 0 := by
  have heq : (4 : ℤ) ^ r * a r = ((∏ k ∈ Finset.range r, A k : ℕ) : ℤ) * a 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      have ih' := ih (fun k hk => hodd k (by omega)) (fun k hk => hstep k (by omega))
      have hs := hstep r (by omega)
      rw [Finset.prod_range_succ, Nat.cast_mul]
      calc
        (4 : ℤ) ^ (r + 1) * a (r + 1)
            = (4 : ℤ) ^ r * (4 * a (r + 1)) := by rw [pow_succ]; ring
        _ = (4 : ℤ) ^ r * ((A r : ℤ) * a r) := by rw [hs]
        _ = (A r : ℤ) * ((4 : ℤ) ^ r * a r) := by ring
        _ = (A r : ℤ) * (((∏ k ∈ Finset.range r, A k : ℕ) : ℤ) * a 0) := by rw [ih']
        _ = ((∏ k ∈ Finset.range r, A k : ℕ) : ℤ) * (A r : ℤ) * a 0 := by ring
  have hprod_odd : Odd ((∏ k ∈ Finset.range r, A k : ℕ) : ℤ) := by
    have hnat : ∀ m ≤ r, Odd (∏ k ∈ Finset.range m, A k) := by
      intro m hm
      induction m with
      | zero => exact ⟨0, rfl⟩
      | succ m ih =>
        rw [Finset.prod_range_succ]
        exact (ih (by omega)).mul (hodd m (by omega))
    rcases hnat r le_rfl with ⟨m, hm⟩
    exact ⟨(m : ℤ), by exact_mod_cast hm⟩
  have h2pow : ((2 : ℤ) ^ (2 * r)) ∣ ((∏ k ∈ Finset.range r, A k : ℕ) : ℤ) * a 0 := by
    refine ⟨a r, ?_⟩
    rw [← heq]
    have h42 : (4 : ℤ) ^ r = (2 : ℤ) ^ (2 * r) := by
      rw [show (4 : ℤ) = (2 : ℤ) ^ (2 : ℕ) by norm_num, ← pow_mul]
    rw [h42]
  have hdvd2 := two_pow_dvd_of_mul_odd (2 * r) hprod_odd h2pow
  have h42 : (4 : ℤ) ^ r = (2 : ℤ) ^ (2 * r) := by
    rw [show (4 : ℤ) = (2 : ℤ) ^ (2 : ℕ) by norm_num, ← pow_mul]
  rw [← h42] at hdvd2
  exact ⟨heq, hdvd2⟩

/-- **Lemma 2.2(2) — Carry-free step when `4 ∣ a_i` (with odd `Q`):**
    If `Odd Q`, `A ≤ 9`, `|a_i| * 64 < Q`, `2 * |a_next| < Q`, `4 ∣ a_i`, and
    `4 * a_next = A * a_i + Q * j_i`, then `j_i = 0` and `4 * a_next = A * a_i`. -/
theorem cl_small_step_of_four_dvd (Q A : ℕ) (a_i a_next j_i : ℤ)
    (hQ_odd : Odd Q) (hA : A ≤ 9)
    (heq : 4 * a_next = (A : ℤ) * a_i + (Q : ℤ) * j_i)
    (hi : |a_i| * (CL_E_INV : ℤ) < (Q : ℤ))
    (hnext_cent : 2 * |a_next| < (Q : ℤ))
    (hdvd : (4 : ℤ) ∣ a_i) :
    j_i = 0 ∧ 4 * a_next = (A : ℤ) * a_i := by
  have hE_pos : (0 : ℤ) < (CL_E_INV : ℤ) := by norm_num [CL_E_INV]
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := lt_of_le_of_lt (mul_nonneg (abs_nonneg a_i) hE_pos.le) hi
  rcases hdvd with ⟨q, rfl⟩
  have h4Q : (2 ^ 2 : ℤ) ∣ (Q : ℤ) * j_i := by
    refine ⟨a_next - (A : ℤ) * q, ?_⟩
    linarith
  have hQZ_odd : Odd (Q : ℤ) := by
    rcases hQ_odd with ⟨m, hm⟩
    exact ⟨(m : ℤ), by exact_mod_cast hm⟩
  have h4j : (4 : ℤ) ∣ j_i := by
    have h := two_pow_dvd_of_mul_odd 2 hQZ_odd h4Q
    simpa using h
  have hQj_lt : (Q : ℤ) * |j_i| < 4 * (Q : ℤ) := by
    have h1 : |(Q : ℤ) * j_i| = (Q : ℤ) * |j_i| := by
      rw [abs_mul, abs_of_nonneg hQ_pos.le]
    have hQj : (Q : ℤ) * j_i = 4 * a_next - (A : ℤ) * (4 * q) := by linarith
    rw [← h1, hQj]
    have htri := abs_sub (4 * a_next) ((A : ℤ) * (4 * q))
    have h2 : |4 * a_next| = 4 * |a_next| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)]
    have h3 : |(A : ℤ) * (4 * q)| = (A : ℤ) * |4 * q| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg A)]
    have hAZ : (A : ℤ) ≤ 9 := by exact_mod_cast hA
    have h4 : (A : ℤ) * |4 * q| ≤ 9 * |4 * q| := mul_le_mul_of_nonneg_right hAZ (abs_nonneg _)
    have h5 : 9 * |4 * q| < (Q : ℤ) := by
      have : (CL_E_INV : ℤ) = 64 := rfl
      nlinarith [abs_nonneg (4 * q)]
    linarith
  have hj_lt : |j_i| < 4 := by nlinarith
  rcases h4j with ⟨k, rfl⟩
  have hk0 : k = 0 := by
    have := abs_lt.mp hj_lt
    omega
  have hj0 : 4 * k = 0 := by omega
  refine ⟨hj0, ?_⟩
  rw [hj0, mul_zero, add_zero] at heq
  exact heq

/-- **Lemma 2.2(3) — Forced dyadic exit:**
    If `Odd Q`, `Odd A`, `A ≤ 9`, `|a_i| * 64 < Q`, `¬ (4 ∣ a_i)`, and
    `4 * a_next = A * a_i + Q * j_i`, then `j_i ≠ 0`, `¬ (4 ∣ j_i)`, and `|a_next| * 64 ≥ Q`. -/
theorem cl_forced_dyadic_exit (Q A : ℕ) (a_i a_next j_i : ℤ)
    (hQ_odd : Odd Q) (hA_odd : Odd A) (hA : A ≤ 9)
    (heq : 4 * a_next = (A : ℤ) * a_i + (Q : ℤ) * j_i)
    (hi : |a_i| * (CL_E_INV : ℤ) < (Q : ℤ))
    (hndvd : ¬ ((4 : ℤ) ∣ a_i)) :
    j_i ≠ 0 ∧ ¬ ((4 : ℤ) ∣ j_i) ∧ (Q : ℤ) ≤ |a_next| * (CL_E_INV : ℤ) := by
  have hE_pos : (0 : ℤ) < (CL_E_INV : ℤ) := by norm_num [CL_E_INV]
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := lt_of_le_of_lt (mul_nonneg (abs_nonneg a_i) hE_pos.le) hi
  have hAZ_odd : Odd (A : ℤ) := by
    rcases hA_odd with ⟨m, hm⟩; exact ⟨(m : ℤ), by exact_mod_cast hm⟩
  have hndvd_j : ¬ ((4 : ℤ) ∣ j_i) := by
    intro h4j
    rcases h4j with ⟨k, rfl⟩
    have h4Aa : (2 ^ 2 : ℤ) ∣ (A : ℤ) * a_i := by
      refine ⟨a_next - (Q : ℤ) * k, ?_⟩
      linarith
    have h4a := two_pow_dvd_of_mul_odd 2 hAZ_odd h4Aa
    exact hndvd (by simpa using h4a)
  have hj_ne : j_i ≠ 0 := by
    intro h0; exact hndvd_j (by rw [h0]; exact dvd_zero 4)
  have hj_ge : 1 ≤ |j_i| := Int.one_le_abs hj_ne
  have h4anext_ge : 55 * (Q : ℤ) ≤ 256 * |a_next| := by
    have htri := abs_sub (4 * a_next) ((A : ℤ) * a_i)
    have hdiff : 4 * a_next - (A : ℤ) * a_i = (Q : ℤ) * j_i := by linarith
    rw [hdiff] at htri
    have hQj : (Q : ℤ) ≤ |(Q : ℤ) * j_i| := by
      rw [abs_mul, abs_of_nonneg hQ_pos.le]
      nlinarith
    have h4a : |4 * a_next| = 4 * |a_next| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)]
    have hAa : |(A : ℤ) * a_i| ≤ 9 * |a_i| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg A)]
      have hAZ : (A : ℤ) ≤ 9 := by exact_mod_cast hA
      exact mul_le_mul_of_nonneg_right hAZ (abs_nonneg a_i)
    have h64 : (CL_E_INV : ℤ) = 64 := rfl
    rw [h64] at hi
    linarith
  have hlarge : (Q : ℤ) ≤ |a_next| * (CL_E_INV : ℤ) := by
    have h64 : (CL_E_INV : ℤ) = 64 := rfl
    nlinarith
  exact ⟨hj_ne, hndvd_j, hlarge⟩

/-! ## 2. Gap Elimination & `3`-Power Feasible Cardinality (eqs. (2.3)–(2.5)) -/

/-- **Gap carry iteration eqs. (2.3)–(2.4):**
    Iterating `g ≥ 1` steps `4 * a_{k+1} = A_k * a_k + Q * j_k` with `A_k ≤ 9`, `2 * |a_0| < Q`,
    and `2 * |a_g| < Q` yields `J : ℤ` with `4^g * a_g = F * a_0 + Q * J`, `F ≤ 9^g`,
    and `|J| < 9^g`. -/
theorem cl_gap_carry_bound (Q g : ℕ) (hg : 1 ≤ g) (a j : ℕ → ℤ) (A : ℕ → ℕ)
    (hQ_pos : 0 < Q)
    (hA : ∀ k < g, A k ≤ 9)
    (hstep : ∀ k < g, 4 * a (k + 1) = (A k : ℤ) * a k + (Q : ℤ) * j k)
    (ha0 : 2 * |a 0| < (Q : ℤ)) (hag : 2 * |a g| < (Q : ℤ)) :
    ∃ J : ℤ,
      (4 : ℤ) ^ g * a g = ((∏ k ∈ Finset.range g, A k : ℕ) : ℤ) * a 0 + (Q : ℤ) * J ∧
      (∏ k ∈ Finset.range g, A k) ≤ 9 ^ g ∧
      |J| < (9 : ℤ) ^ g := by
  have hex : ∀ r ≤ g, ∃ J : ℤ,
      (4 : ℤ) ^ r * a r = ((∏ k ∈ Finset.range r, A k : ℕ) : ℤ) * a 0 + (Q : ℤ) * J := by
    intro r hr
    induction r with
    | zero => exact ⟨0, by simp⟩
    | succ r ih =>
      obtain ⟨Jr, hJr⟩ := ih (by omega)
      have hs := hstep r (by omega)
      refine ⟨(A r : ℤ) * Jr + (4 : ℤ) ^ r * j r, ?_⟩
      rw [Finset.prod_range_succ, Nat.cast_mul]
      calc
        (4 : ℤ) ^ (r + 1) * a (r + 1)
            = (4 : ℤ) ^ r * (4 * a (r + 1)) := by rw [pow_succ]; ring
        _ = (4 : ℤ) ^ r * ((A r : ℤ) * a r + (Q : ℤ) * j r) := by rw [hs]
        _ = (A r : ℤ) * ((4 : ℤ) ^ r * a r) + (Q : ℤ) * ((4 : ℤ) ^ r * j r) := by ring
        _ = (A r : ℤ) * (((∏ k ∈ Finset.range r, A k : ℕ) : ℤ) * a 0 + (Q : ℤ) * Jr) +
              (Q : ℤ) * ((4 : ℤ) ^ r * j r) := by rw [hJr]
        _ = ((∏ k ∈ Finset.range r, A k : ℕ) : ℤ) * (A r : ℤ) * a 0 +
              (Q : ℤ) * ((A r : ℤ) * Jr + (4 : ℤ) ^ r * j r) := by ring
  obtain ⟨J, hJ⟩ := hex g le_rfl
  have hF_le : (∏ k ∈ Finset.range g, A k) ≤ 9 ^ g := by
    have h := Finset.prod_le_pow_card (Finset.range g) A 9 (fun k hk => hA k (Finset.mem_range.mp hk))
    simpa using h
  have hJ_lt : |J| < (9 : ℤ) ^ g := by
    have hQZ : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
    have hQJ : (Q : ℤ) * J = (4 : ℤ) ^ g * a g - ((∏ k ∈ Finset.range g, A k : ℕ) : ℤ) * a 0 := by
      linarith
    have h1 : 2 * ((Q : ℤ) * |J|) = 2 * |(Q : ℤ) * J| := by
      rw [abs_mul, abs_of_nonneg hQZ.le]
    have h2 : 2 * |(Q : ℤ) * J| < ((4 : ℤ) ^ g + (9 : ℤ) ^ g) * (Q : ℤ) := by
      rw [hQJ]
      have htri := abs_sub ((4 : ℤ) ^ g * a g) (((∏ k ∈ Finset.range g, A k : ℕ) : ℤ) * a 0)
      have ha : |(4 : ℤ) ^ g * a g| = (4 : ℤ) ^ g * |a g| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      have hb : |((∏ k ∈ Finset.range g, A k : ℕ) : ℤ) * a 0| ≤ (9 : ℤ) ^ g * |a 0| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        have hFZ : ((∏ k ∈ Finset.range g, A k : ℕ) : ℤ) ≤ (9 : ℤ) ^ g := by exact_mod_cast hF_le
        exact mul_le_mul_of_nonneg_right hFZ (abs_nonneg _)
      have h4p : (0 : ℤ) < (4 : ℤ) ^ g := by positivity
      have h9p : (0 : ℤ) < (9 : ℤ) ^ g := by positivity
      nlinarith
    have h4lt9 : (4 : ℤ) ^ g < (9 : ℤ) ^ g := by
      have : (4 : ℕ) ^ g < (9 : ℕ) ^ g := Nat.pow_lt_pow_left (by norm_num) (by omega)
      exact_mod_cast this
    nlinarith
  exact ⟨J, hJ, hF_le, hJ_lt⟩

/-- **Nonzero gap carry:** when `g ≥ 1`, `Odd F`, `Odd D`, `Odd Q`, and `¬ (4 ∣ b)`,
    `4^g * a_g = F * (b * D) + Q * J` forces `J ≠ 0`. -/
theorem cl_gap_carry_nonzero (Q g F D : ℕ) (hg : 1 ≤ g) (b a_g J : ℤ)
    (hF_odd : Odd F) (hD_odd : Odd D) (hndvd : ¬ ((4 : ℤ) ∣ b))
    (heq : (4 : ℤ) ^ g * a_g = (F : ℤ) * (b * (D : ℤ)) + (Q : ℤ) * J) :
    J ≠ 0 := by
  intro hJ0
  rw [hJ0, mul_zero, add_zero] at heq
  have h4_dvd : (2 ^ 2 : ℤ) ∣ ((F * D : ℕ) : ℤ) * b := by
    have h4g : (4 : ℤ) ∣ (4 : ℤ) ^ g := dvd_pow_self 4 (by omega)
    rcases h4g with ⟨m, hm⟩
    refine ⟨m * a_g, ?_⟩
    push_cast
    have : (F : ℤ) * (D : ℤ) * b = (4 : ℤ) ^ g * a_g := by linarith
    rw [this, hm]; ring
  have hFD_odd : Odd ((F * D : ℕ) : ℤ) := by
    rcases hF_odd.mul hD_odd with ⟨m, hm⟩
    exact ⟨(m : ℤ), by exact_mod_cast hm⟩
  have h4b := two_pow_dvd_of_mul_odd 2 hFD_odd h4_dvd
  exact hndvd (by simpa using h4b)

/-- **Exact gap elimination:** two feasible products `D, D' ≤ 9^d` sharing `(F, b, g)` with
    `|J|, |J'| < 9^g`, `4^(H - 1) ∣ a', a''`, and `2 * 9^(g + d) < 4^(H - 1)` satisfy
    exact equality `J * D' = J' * D`. -/
theorem cl_gap_elimination_exact_ratio (Q g d H F D D' : ℕ) (b a' a'' J J' : ℤ)
    (hQ_odd : Odd Q)
    (hD : D ≤ 9 ^ d) (hD' : D' ≤ 9 ^ d)
    (hJ : |J| < (9 : ℤ) ^ g) (hJ' : |J'| < (9 : ℤ) ^ g)
    (heq1 : (4 : ℤ) ^ g * a' = (F : ℤ) * (b * (D : ℤ)) + (Q : ℤ) * J)
    (heq2 : (4 : ℤ) ^ g * a'' = (F : ℤ) * (b * (D' : ℤ)) + (Q : ℤ) * J')
    (ha' : ((4 : ℤ) ^ (H - 1)) ∣ a') (ha'' : ((4 : ℤ) ^ (H - 1)) ∣ a'')
    (hsize : 2 * 9 ^ (g + d) < 4 ^ (H - 1)) :
    J * (D' : ℤ) = J' * (D : ℤ) := by
  have helim : (4 : ℤ) ^ g * (a' * (D' : ℤ) - a'' * (D : ℤ)) =
      (Q : ℤ) * (J * (D' : ℤ) - J' * (D : ℤ)) := by
    calc
      (4 : ℤ) ^ g * (a' * (D' : ℤ) - a'' * (D : ℤ))
          = ((4 : ℤ) ^ g * a') * (D' : ℤ) - ((4 : ℤ) ^ g * a'') * (D : ℤ) := by ring
      _ = ((F : ℤ) * (b * (D : ℤ)) + (Q : ℤ) * J) * (D' : ℤ) -
            ((F : ℤ) * (b * (D' : ℤ)) + (Q : ℤ) * J') * (D : ℤ) := by rw [heq1, heq2]
      _ = (Q : ℤ) * (J * (D' : ℤ) - J' * (D : ℤ)) := by ring
  have hdvd_Q : ((2 : ℤ) ^ (2 * (H - 1))) ∣ (Q : ℤ) * (J * (D' : ℤ) - J' * (D : ℤ)) := by
    rcases ha' with ⟨q1, rfl⟩
    rcases ha'' with ⟨q2, rfl⟩
    refine ⟨(4 : ℤ) ^ g * (q1 * (D' : ℤ) - q2 * (D : ℤ)), ?_⟩
    rw [← helim]
    have h42 : (4 : ℤ) ^ (H - 1) = (2 : ℤ) ^ (2 * (H - 1)) := by
      rw [show (4 : ℤ) = (2 : ℤ) ^ (2 : ℕ) by norm_num, ← pow_mul]
    rw [h42]; ring
  have hQZ_odd : Odd (Q : ℤ) := by
    rcases hQ_odd with ⟨m, hm⟩; exact ⟨(m : ℤ), by exact_mod_cast hm⟩
  have hdvd_diff : ((4 : ℤ) ^ (H - 1)) ∣ (J * (D' : ℤ) - J' * (D : ℤ)) := by
    have h := two_pow_dvd_of_mul_odd (2 * (H - 1)) hQZ_odd hdvd_Q
    have h42 : (4 : ℤ) ^ (H - 1) = (2 : ℤ) ^ (2 * (H - 1)) := by
      rw [show (4 : ℤ) = (2 : ℤ) ^ (2 : ℕ) by norm_num, ← pow_mul]
    rwa [← h42] at h
  have habs_lt : |J * (D' : ℤ) - J' * (D : ℤ)| < (4 : ℤ) ^ (H - 1) := by
    have htri := abs_sub (J * (D' : ℤ)) (J' * (D : ℤ))
    have h1 : |J * (D' : ℤ)| ≤ (9 : ℤ) ^ g * (9 : ℤ) ^ d := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg D')]
      have hD'Z : (D' : ℤ) ≤ (9 : ℤ) ^ d := by exact_mod_cast hD'
      exact mul_le_mul hJ.le hD'Z (Int.natCast_nonneg D') (by positivity)
    have h2 : |J' * (D : ℤ)| ≤ (9 : ℤ) ^ g * (9 : ℤ) ^ d := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg D)]
      have hDZ : (D : ℤ) ≤ (9 : ℤ) ^ d := by exact_mod_cast hD
      exact mul_le_mul hJ'.le hDZ (Int.natCast_nonneg D) (by positivity)
    have hsizeZ : 2 * ((9 : ℤ) ^ g * (9 : ℤ) ^ d) < (4 : ℤ) ^ (H - 1) := by
      rw [← pow_add]
      exact_mod_cast hsize
    linarith
  rcases hdvd_diff with ⟨k, hk⟩
  have hk0 : k = 0 := by
    rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (4 : ℤ) ^ (H - 1))] at habs_lt
    have hpos : (0 : ℤ) < (4 : ℤ) ^ (H - 1) := by positivity
    have hk_lt : |k| < 1 := by nlinarith
    have := abs_lt.mp hk_lt
    omega
  rw [hk0, mul_zero] at hk
  linarith

/-- **3-power feasible cardinality bound:**
    Given fixed `J₀ ≠ 0` with `|J₀| < 9^g` and `e₀ : ℕ`, every `e : ℕ` for which there exists
    `J : ℤ` with `J ≠ 0`, `|J| < 9^g`, and `J₀ * 3^e = J * 3^e₀` satisfies
    `e ∈ [e₀ - 2*g, e₀ + 2*g]`, so at most `4 * g + 1` powers of `3` are feasible. -/
theorem cl_pow3_feasible_exponent_mem (g e₀ e : ℕ) (J₀ J : ℤ)
    (hJ₀_ne : J₀ ≠ 0) (hJ_ne : J ≠ 0)
    (hJ₀ : |J₀| < (9 : ℤ) ^ g) (hJ : |J| < (9 : ℤ) ^ g)
    (hratio : J₀ * (3 ^ e : ℤ) = J * (3 ^ e₀ : ℤ)) :
    e ∈ Finset.Icc (e₀ - 2 * g) (e₀ + 2 * g) := by
  have hnat : J₀.natAbs * 3 ^ e = J.natAbs * 3 ^ e₀ := by
    have h := congrArg Int.natAbs hratio
    simpa [Int.natAbs_mul] using h
  have hJ₀_pos : J₀.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hJ₀_ne
  have hJ_pos : J.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hJ_ne
  have hfac := congrArg (fun n : ℕ => n.factorization 3) hnat
  rw [Nat.factorization_mul hJ₀_pos (by positivity), Nat.factorization_mul hJ_pos (by positivity)] at hfac
  simp only [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_three,
    Finsupp.single_eq_same] at hfac
  have hv_le : ∀ x : ℤ, x ≠ 0 → |x| < (9 : ℤ) ^ g → x.natAbs.factorization 3 ≤ 2 * g := by
    intro x hx_ne hx_lt
    have hx_pos : 0 < x.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hx_ne)
    have hdvd : 3 ^ (x.natAbs.factorization 3) ∣ x.natAbs := Nat.ordProj_dvd x.natAbs 3
    have hle : 3 ^ (x.natAbs.factorization 3) ≤ x.natAbs := Nat.le_of_dvd hx_pos hdvd
    have hlt9 : x.natAbs < 3 ^ (2 * g) := by
      have h1 : (x.natAbs : ℤ) < (9 : ℤ) ^ g := by
        rw [← Int.abs_eq_natAbs]; exact hx_lt
      have h2 : x.natAbs < 9 ^ g := by exact_mod_cast h1
      have h93 : 9 ^ g = 3 ^ (2 * g) := by
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
      omega
    have hpow_lt : 3 ^ (x.natAbs.factorization 3) < 3 ^ (2 * g) := lt_of_le_of_lt hle hlt9
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp hpow_lt)
  have hv0 : J₀.natAbs.factorization 3 ≤ 2 * g := hv_le J₀ hJ₀_ne hJ₀
  have hv1 : J.natAbs.factorization 3 ≤ 2 * g := hv_le J hJ_ne hJ
  simp only [Finset.mem_Icc]
  omega

theorem cl_pow3_feasible_card_le (g e₀ : ℕ) (S : Finset ℕ)
    (hS : ∀ e ∈ S, e ∈ Finset.Icc (e₀ - 2 * g) (e₀ + 2 * g)) :
    S.card ≤ 4 * g + 1 := by
  calc
    S.card ≤ (Finset.Icc (e₀ - 2 * g) (e₀ + 2 * g)).card := Finset.card_le_card hS
    _ = e₀ + 2 * g + 1 - (e₀ - 2 * g) := Nat.card_Icc _ _
    _ ≤ 4 * g + 1 := by omega

/-! ## 3. Single-Block Offset-Pair `1 - κ` Contraction (Lemma 1.3, eq. (1.3)) -/

/-- Exact single-block phase-averaging factor `φ(x, A)`:
    `‖(eChar (x / 4) + eChar (2 * (x / 4))) / 2‖` when `A = 3` (the `01`/`10` pair),
    and `1` when `A ∈ {1, 9}`. -/
noncomputable def clPhi (x : ℝ) (A : ℕ) : ℝ :=
  if A = 3 then ‖(eChar (x / 4) + eChar (2 * (x / 4))) / 2‖ else 1

lemma clPhi_nonneg (x : ℝ) (A : ℕ) : 0 ≤ clPhi x A := by
  unfold clPhi
  split_ifs
  · exact norm_nonneg _
  · norm_num

lemma clPhi_le_one (x : ℝ) (A : ℕ) : clPhi x A ≤ 1 := by
  unfold clPhi
  split_ifs
  · rw [norm_div, Complex.norm_ofNat]
    have htri := norm_add_le (eChar (x / 4)) (eChar (2 * (x / 4)))
    rw [norm_eChar, norm_eChar] at htri
    linarith
  · norm_num

/-- Explicit positive contraction constant `clKappa := 1 / 131072` (`= (1/2) * (1/256)^2`). -/
noncomputable def clKappa : ℝ := 1 / 131072

lemma clKappa_pos : 0 < clKappa := by
  unfold clKappa; norm_num

lemma clKappa_lt_one : clKappa < 1 := by
  unfold clKappa; norm_num

/-- **Lemma 1.3 eq. (1.3) — Single-block `1 - κ` contraction:**
    Whenever `distToInt x ≥ 1 / 64`, averaging `clPhi x (clBlockA b)` over all 4 length-2 blocks
    gives at most `1 - clKappa`. -/
theorem cl_block_offset_pair_contraction (x : ℝ) (hx : (1 / 64 : ℝ) ≤ distToInt x) :
    (1 / 4 : ℝ) * ∑ b : ClBlock, clPhi x (clBlockA b) ≤ 1 - clKappa := by
  have hy_sep : (1 / 256 : ℝ) ≤ distToInt (x / 4) := by
    have h4 := distToInt_mul_nat_le 4 (x / 4)
    have h4x : (4 : ℕ) * (x / 4) = x := by push_cast; ring
    rw [h4x] at h4
    linarith
  have hpair : ‖(eChar (x / 4) + eChar (2 * (x / 4))) / 2‖ ≤ 1 - (1 / 256 : ℝ) ^ 2 := by
    rw [norm_div, Complex.norm_ofNat, add_comm]
    have h := norm_eChar_add_le (2 * (x / 4)) (x / 4)
    have hdiff : 2 * (x / 4) - x / 4 = x / 4 := by ring
    rw [hdiff] at h
    have hsq : (1 / 256 : ℝ) ^ 2 ≤ (distToInt (x / 4)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hy_sep 2
    linarith
  have hsum :
      (1 / 4 : ℝ) * ∑ b : ClBlock, clPhi x (clBlockA b) =
        1 / 2 + (1 / 2) * ‖(eChar (x / 4) + eChar (2 * (x / 4))) / 2‖ := by
    rw [sum_clBlock (fun b => clPhi x (clBlockA b))]
    have h00 : clBlockA (mkClBlock false false) = 1 := by
      rw [clBlockA_eq_pow_three]; decide
    have h01 : clBlockA (mkClBlock false true) = 3 := by
      rw [clBlockA_eq_pow_three]; decide
    have h10 : clBlockA (mkClBlock true false) = 3 := by
      rw [clBlockA_eq_pow_three]; decide
    have h11 : clBlockA (mkClBlock true true) = 9 := by
      rw [clBlockA_eq_pow_three]; decide
    rw [h00, h01, h10, h11]
    simp only [clPhi, show (1 : ℕ) ≠ 3 by decide, show (9 : ℕ) ≠ 3 by decide, ↓reduceIte]
    ring
  rw [hsum]
  unfold clKappa
  linarith

end ClassicalNaturalDensity
