/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalExpectation
public import ClassicalNaturalDensity.ClassicalAntiConc
public import ClassicalNaturalDensity.ClassicalPhaseDynamics
public import OuroborosNaturalDensity.Stage2Window

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity
open Classical

/-!
# Classical Collatz (`3x + 1`) Stage 2: Window Phase Trajectory, Lemma 2.4, and Corollary 3.1

Pure-kernel Lean 4 formalization (standard Lean axioms only) of:
1. Centered phase sequence `clPhaseSeq` (`4 * a_{i+1} ≡ A_i * a_i [ZMOD Q]`),
   non-vanishing on `P_W < Q`, and max small-run length `≤ ⌊log₂ Q / 2⌋ + 1`.
2. **Lemma 2.4 (`cl_many_large_prephases`):** for every `B : ℕ` and `δ > 0`,
   `Pr(≤ B large prephases in [0, W)) ≤ δ` for all sufficiently large odd `3`-power conductors `Q`.
3. **Corollary 3.1 (`cl_single_window_contraction`):** for every `η > 0`,
   `E[∏_{i < W} clPhi (x_i) (A_i)] ≤ η` for all sufficiently large odd `3`-power conductors `Q`.
-/

/-! ## 1. Centered Phase Trajectory `clPhaseSeq` -/

/-- Explicit Bézout modular inverse of `4` modulo any odd `Q : ℕ`. -/
def inv4Mod (Q : ℕ) : ℤ :=
  Nat.gcdA 4 Q

lemma four_mul_inv4Mod_modEq {Q : ℕ} (hQ : Odd Q) :
    (4 : ℤ) * inv4Mod Q ≡ 1 [ZMOD (Q : ℤ)] := by
  have hcop : Nat.Coprime 4 Q := by
    have h2 : Nat.Coprime 2 Q := Nat.coprime_two_left.mpr hQ
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_left 2
  have hbez := Nat.gcd_eq_gcd_ab 4 Q
  rw [hcop.gcd_eq_one] at hbez
  rw [Int.modEq_iff_dvd]
  refine ⟨Nat.gcdB 4 Q, ?_⟩
  unfold inv4Mod
  push_cast at hbez
  linarith

/-- Centered phase trajectory `a_i ∈ (-Q/2, Q/2)` evolving by `a_{i+1} = centerMod Q (A_i * a_i * 4⁻¹)`. -/
def clPhaseSeq (Q : ℕ) (inv4Q : ℤ) (a₀ : ℤ) (A : ℕ → ℕ) : ℕ → ℤ
  | 0 => centerMod Q a₀
  | i + 1 => centerMod Q ((A i : ℤ) * clPhaseSeq Q inv4Q a₀ A i * inv4Q)

/-- Large-prephase predicate `|a| / Q ≥ 1 / 64`. -/
def clIsLarge (Q : ℕ) (a : ℤ) : Bool :=
  decide ((Q : ℤ) ≤ |a| * (CL_E_INV : ℤ))

/-- Number of large prephases in `{0, ..., W - 1}`. -/
def clLargeCount (W Q : ℕ) (inv4Q : ℤ) (a₀ : ℤ) (A : ℕ → ℕ) : ℕ :=
  ((Finset.range W).filter (fun i => clIsLarge Q (clPhaseSeq Q inv4Q a₀ A i) = true)).card

/-- Block multiplier sequence `i ↦ clBlockA (ws i)` padded by `1` beyond `W`. -/
def clBlockAFn {W : ℕ} (ws : Fin W → ClBlock) (i : ℕ) : ℕ :=
  if h : i < W then clBlockA (ws ⟨i, h⟩) else 1

lemma clBlockAFn_odd {W : ℕ} (ws : Fin W → ClBlock) (i : ℕ) : Odd (clBlockAFn ws i) := by
  unfold clBlockAFn
  split_ifs
  · exact clBlockA_odd _
  · exact ⟨0, rfl⟩

lemma clBlockAFn_pos {W : ℕ} (ws : Fin W → ClBlock) (i : ℕ) : 0 < clBlockAFn ws i := by
  unfold clBlockAFn
  split_ifs
  · exact clBlockA_pos _
  · omega

lemma clBlockAFn_le_nine {W : ℕ} (ws : Fin W → ClBlock) (i : ℕ) : clBlockAFn ws i ≤ 9 := by
  unfold clBlockAFn
  split_ifs
  · exact clBlockA_le_nine _
  · omega

lemma clPhaseSeq_congr {Q : ℕ} (inv4Q a₀ : ℤ) {A₁ A₂ : ℕ → ℕ} (t : ℕ)
    (h : ∀ k < t, A₁ k = A₂ k) :
    clPhaseSeq Q inv4Q a₀ A₁ t = clPhaseSeq Q inv4Q a₀ A₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [clPhaseSeq, h t (by omega), ih (fun k hk => h k (by omega))]

lemma clPhaseSeq_centered {Q : ℕ} (hQ : Odd Q) (inv4Q a₀ : ℤ) (A : ℕ → ℕ) (i : ℕ) :
    2 * |clPhaseSeq Q inv4Q a₀ A i| < (Q : ℤ) := by
  cases i <;> exact two_mul_abs_centerMod_lt hQ _

lemma clPhaseSeq_step {Q : ℕ} (hQ : Odd Q) (a₀ : ℤ) (A : ℕ → ℕ) (i : ℕ) :
    ∃ j : ℤ,
      4 * clPhaseSeq Q (inv4Mod Q) a₀ A (i + 1) =
        (A i : ℤ) * clPhaseSeq Q (inv4Mod Q) a₀ A i + (Q : ℤ) * j := by
  have h1 : clPhaseSeq Q (inv4Mod Q) a₀ A (i + 1) ≡
      (A i : ℤ) * clPhaseSeq Q (inv4Mod Q) a₀ A i * inv4Mod Q [ZMOD (Q : ℤ)] :=
    centerMod_modEq Q _
  have h2 : 4 * clPhaseSeq Q (inv4Mod Q) a₀ A (i + 1) ≡
      (A i : ℤ) * clPhaseSeq Q (inv4Mod Q) a₀ A i * (4 * inv4Mod Q) [ZMOD (Q : ℤ)] := by
    have hm := (Int.ModEq.refl (4 : ℤ)).mul h1
    simpa [mul_assoc, mul_left_comm, mul_comm] using hm
  have h3 : (A i : ℤ) * clPhaseSeq Q (inv4Mod Q) a₀ A i * (4 * inv4Mod Q) ≡
      (A i : ℤ) * clPhaseSeq Q (inv4Mod Q) a₀ A i * 1 [ZMOD (Q : ℤ)] :=
    (Int.ModEq.refl _).mul (four_mul_inv4Mod_modEq hQ)
  have h4 := h2.trans h3
  rw [mul_one] at h4
  rcases Int.modEq_iff_dvd.mp h4.symm with ⟨j, hj⟩
  exact ⟨j, by linarith⟩

lemma clPhaseSeq_modEq_prod {Q : ℕ} (hQ : Odd Q) (a₀ : ℤ) (A : ℕ → ℕ) (i : ℕ) :
    (4 : ℤ) ^ i * clPhaseSeq Q (inv4Mod Q) a₀ A i ≡
      ((∏ k ∈ Finset.range i, A k : ℕ) : ℤ) * a₀ [ZMOD (Q : ℤ)] := by
  induction i with
  | zero =>
    simpa [clPhaseSeq] using centerMod_modEq Q a₀
  | succ i ih =>
    obtain ⟨j, hj⟩ := clPhaseSeq_step hQ a₀ A i
    have hstep : 4 * clPhaseSeq Q (inv4Mod Q) a₀ A (i + 1) ≡
        (A i : ℤ) * clPhaseSeq Q (inv4Mod Q) a₀ A i [ZMOD (Q : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-j, by linarith⟩
    have hmul : (4 : ℤ) ^ (i + 1) * clPhaseSeq Q (inv4Mod Q) a₀ A (i + 1) ≡
        (A i : ℤ) * ((4 : ℤ) ^ i * clPhaseSeq Q (inv4Mod Q) a₀ A i) [ZMOD (Q : ℤ)] := by
      rw [pow_succ, mul_assoc]
      have := (Int.ModEq.refl ((4 : ℤ) ^ i)).mul hstep
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    have hmul2 := hmul.trans ((Int.ModEq.refl (A i : ℤ)).mul ih)
    rw [Finset.prod_range_succ, Nat.cast_mul]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul2

/-- Non-vanishing of `clPhaseSeq` whenever `gcd(a₀, Q) = 1` and `0 < P_i < Q`. -/
theorem clPhaseSeq_ne_zero_of_prod_lt {Q : ℕ} (hQ : Odd Q) {a₀ : ℤ}
    (hcop : Nat.Coprime a₀.natAbs Q) (A : ℕ → ℕ) (i : ℕ)
    (hP_pos : 0 < ∏ k ∈ Finset.range i, A k)
    (hP_lt : (∏ k ∈ Finset.range i, A k) < Q) :
    clPhaseSeq Q (inv4Mod Q) a₀ A i ≠ 0 := by
  intro hzero
  have hmod := clPhaseSeq_modEq_prod hQ a₀ A i
  rw [hzero, mul_zero] at hmod
  rcases Int.modEq_iff_dvd.mp hmod with ⟨t, ht⟩
  have hdvd : Q ∣ (∏ k ∈ Finset.range i, A k) * a₀.natAbs := by
    refine ⟨t.natAbs, ?_⟩
    have h := congrArg Int.natAbs ht
    have hprod : (∏ k ∈ Finset.range i, (A k : ℤ)).natAbs = ∏ k ∈ Finset.range i, A k := by
      rw [← Nat.cast_prod, Int.natAbs_natCast]
    simpa [Int.natAbs_mul, Int.natAbs_natCast, hprod] using h
  have hdvd_P : Q ∣ ∏ k ∈ Finset.range i, A k := hcop.symm.dvd_of_dvd_mul_right hdvd
  exact absurd (Nat.le_of_dvd hP_pos hdvd_P) (not_le.mpr hP_lt)

/-- On any small run of length `len` where `a_u ≠ 0`, `2 * 4^(len - 1) < Q`. -/
theorem cl_small_run_four_pow_lt {Q : ℕ} (hQ : Odd Q) (a₀ : ℤ) (A : ℕ → ℕ)
    (hA_odd : ∀ k, Odd (A k)) (hA_le : ∀ k, A k ≤ 9)
    (u len : ℕ) (hlen : 1 ≤ len)
    (hne : clPhaseSeq Q (inv4Mod Q) a₀ A u ≠ 0)
    (hsmall : ∀ k < len, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ A (u + k)) = false) :
    2 * 4 ^ (len - 1) < Q := by
  have hstep_cf : ∀ k < len - 1,
      4 * clPhaseSeq Q (inv4Mod Q) a₀ A (u + (k + 1)) =
        (A (u + k) : ℤ) * clPhaseSeq Q (inv4Mod Q) a₀ A (u + k) := by
    intro k hk
    obtain ⟨j, hj⟩ := clPhaseSeq_step hQ a₀ A (u + k)
    have hs1 : |clPhaseSeq Q (inv4Mod Q) a₀ A (u + k)| * (CL_E_INV : ℤ) < (Q : ℤ) := by
      have h := hsmall k (by omega)
      simp only [clIsLarge, decide_eq_false_iff_not, not_le] at h
      exact h
    have hs2 : |clPhaseSeq Q (inv4Mod Q) a₀ A (u + (k + 1))| * (CL_E_INV : ℤ) < (Q : ℤ) := by
      have h := hsmall (k + 1) (by omega)
      simp only [clIsLarge, decide_eq_false_iff_not, not_le] at h
      exact h
    exact (cl_small_run_zero_carry Q (A (u + k))
      (clPhaseSeq Q (inv4Mod Q) a₀ A (u + k))
      (clPhaseSeq Q (inv4Mod Q) a₀ A (u + (k + 1))) j
      (hA_le (u + k)) (by simpa [Nat.add_assoc] using hj) hs1 hs2).2
  have hdvd := (cl_small_run_four_pow_dvd (len - 1)
    (fun k => clPhaseSeq Q (inv4Mod Q) a₀ A (u + k))
    (fun k => A (u + k))
    (fun k _ => hA_odd (u + k))
    hstep_cf).2
  have hnat_dvd : 4 ^ (len - 1) ∣ (clPhaseSeq Q (inv4Mod Q) a₀ A u).natAbs := by
    rcases hdvd with ⟨t, ht⟩
    refine ⟨t.natAbs, ?_⟩
    have h := congrArg Int.natAbs ht
    simpa [Int.natAbs_mul] using h
  have hpos : 0 < (clPhaseSeq Q (inv4Mod Q) a₀ A u).natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
  have hle := Nat.le_of_dvd hpos hnat_dvd
  have hcent := clPhaseSeq_centered hQ (inv4Mod Q) a₀ A u
  have hcentN : 2 * (clPhaseSeq Q (inv4Mod Q) a₀ A u).natAbs < Q := by
    have : ((2 * (clPhaseSeq Q (inv4Mod Q) a₀ A u).natAbs : ℕ) : ℤ) < (Q : ℤ) := by
      simpa [Int.natCast_natAbs] using hcent
    exact_mod_cast this
  omega

/-- Inductive carry-free propagation when `4^len ∣ a_u` and `a_{u}, ..., a_{u+len-1}` are small. -/
lemma cl_carry_free_of_four_pow_dvd {Q : ℕ} (hQ : Odd Q) (a₀ : ℤ) (A : ℕ → ℕ)
    (hA_le : ∀ k, A k ≤ 9)
    (u len : ℕ)
    (hdvd_init : ((4 : ℤ) ^ len) ∣ clPhaseSeq Q (inv4Mod Q) a₀ A u)
    (hsmall : ∀ k < len, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ A (u + k)) = false) :
    ∀ r ≤ len,
      ((4 : ℤ) ^ (len - r)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ A (u + r) ∧
      (4 : ℤ) ^ r * clPhaseSeq Q (inv4Mod Q) a₀ A (u + r) =
        ((∏ k ∈ Finset.range r, A (u + k) : ℕ) : ℤ) * clPhaseSeq Q (inv4Mod Q) a₀ A u := by
  intro r hr
  induction r with
  | zero =>
    simpa using hdvd_init
  | succ r ih =>
    obtain ⟨hdvd_r, heq_r⟩ := ih (by omega)
    have h4_r : (4 : ℤ) ∣ clPhaseSeq Q (inv4Mod Q) a₀ A (u + r) :=
      dvd_trans (dvd_pow_self 4 (by omega)) hdvd_r
    obtain ⟨j, hj⟩ := clPhaseSeq_step hQ a₀ A (u + r)
    have hs : |clPhaseSeq Q (inv4Mod Q) a₀ A (u + r)| * (CL_E_INV : ℤ) < (Q : ℤ) := by
      have h := hsmall r (by omega)
      simp only [clIsLarge, decide_eq_false_iff_not, not_le] at h
      exact h
    have hstep := (cl_small_step_of_four_dvd Q (A (u + r))
      (clPhaseSeq Q (inv4Mod Q) a₀ A (u + r))
      (clPhaseSeq Q (inv4Mod Q) a₀ A (u + (r + 1))) j
      hQ (hA_le (u + r)) (by simpa [Nat.add_assoc] using hj) hs
      (clPhaseSeq_centered hQ (inv4Mod Q) a₀ A (u + (r + 1))) h4_r).2
    constructor
    · rcases hdvd_r with ⟨q, hq⟩
      have hpow : (4 : ℤ) ^ (len - r) = 4 * (4 : ℤ) ^ (len - (r + 1)) := by
        rw [show len - r = (len - (r + 1)) + 1 by omega, pow_succ']
      rw [hpow] at hq
      have hmul : 4 * clPhaseSeq Q (inv4Mod Q) a₀ A (u + (r + 1)) =
          4 * ((A (u + r) : ℤ) * ((4 : ℤ) ^ (len - (r + 1)) * q)) := by
        rw [hstep, hq]; ring
      have hcancel := mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) hmul
      exact ⟨(A (u + r) : ℤ) * q, by rw [hcancel]; ring⟩
    · rw [Finset.prod_range_succ, Nat.cast_mul]
      calc
        (4 : ℤ) ^ (r + 1) * clPhaseSeq Q (inv4Mod Q) a₀ A (u + (r + 1))
            = (4 : ℤ) ^ r * (4 * clPhaseSeq Q (inv4Mod Q) a₀ A (u + (r + 1))) := by
                rw [pow_succ]; ring
        _ = (4 : ℤ) ^ r * ((A (u + r) : ℤ) * clPhaseSeq Q (inv4Mod Q) a₀ A (u + r)) := by
              rw [hstep]
        _ = (A (u + r) : ℤ) * ((4 : ℤ) ^ r * clPhaseSeq Q (inv4Mod Q) a₀ A (u + r)) := by ring
        _ = (A (u + r) : ℤ) * (((∏ k ∈ Finset.range r, A (u + k) : ℕ) : ℤ) *
              clPhaseSeq Q (inv4Mod Q) a₀ A u) := by rw [heq_r]
        _ = ((∏ k ∈ Finset.range r, A (u + k) : ℕ) : ℤ) * (A (u + r) : ℤ) *
              clPhaseSeq Q (inv4Mod Q) a₀ A u := by ring

/-- **Early exit forces `∏_{k=0}^{len-1} A_{u+k} > 4^len`:** -/
theorem cl_early_exit_prod_gt {Q : ℕ} (hQ : Odd Q) (a₀ : ℤ) (A : ℕ → ℕ)
    (hA_le : ∀ k, A k ≤ 9)
    (u len : ℕ) (hlen : 1 ≤ len)
    (hdvd_init : ((4 : ℤ) ^ len) ∣ clPhaseSeq Q (inv4Mod Q) a₀ A u)
    (hsmall : ∀ k < len, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ A (u + k)) = false)
    (hlarge : clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ A (u + len)) = true) :
    4 ^ len < ∏ k ∈ Finset.range len, A (u + k) := by
  have heq := (cl_carry_free_of_four_pow_dvd hQ a₀ A hA_le u len hdvd_init hsmall len le_rfl).2
  have hs0 : |clPhaseSeq Q (inv4Mod Q) a₀ A u| * (CL_E_INV : ℤ) < (Q : ℤ) := by
    have h := hsmall 0 (by omega)
    simp only [Nat.add_zero, clIsLarge, decide_eq_false_iff_not, not_le] at h
    exact h
  have hl : (Q : ℤ) ≤ |clPhaseSeq Q (inv4Mod Q) a₀ A (u + len)| * (CL_E_INV : ℤ) := by
    simp only [clIsLarge, decide_eq_true_eq] at hlarge
    exact hlarge
  have hE_pos : (0 : ℤ) < (CL_E_INV : ℤ) := by norm_num [CL_E_INV]
  have habs_lt : |clPhaseSeq Q (inv4Mod Q) a₀ A u| <
      |clPhaseSeq Q (inv4Mod Q) a₀ A (u + len)| := by nlinarith
  have heq_abs : (4 : ℤ) ^ len * |clPhaseSeq Q (inv4Mod Q) a₀ A (u + len)| =
      ((∏ k ∈ Finset.range len, A (u + k) : ℕ) : ℤ) * |clPhaseSeq Q (inv4Mod Q) a₀ A u| := by
    have h := congrArg abs heq
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (4 : ℤ) ^ len),
      abs_of_nonneg (Int.natCast_nonneg _)] at h
    exact h
  have hpos_u : 0 < |clPhaseSeq Q (inv4Mod Q) a₀ A (u + len)| :=
    lt_of_le_of_lt (abs_nonneg _) habs_lt
  have hltZ : (4 : ℤ) ^ len < ((∏ k ∈ Finset.range len, A (u + k) : ℕ) : ℤ) := by
    by_contra hle
    push_neg at hle
    have h1 : ((∏ k ∈ Finset.range len, A (u + k) : ℕ) : ℤ) * |clPhaseSeq Q (inv4Mod Q) a₀ A u| ≤
        (4 : ℤ) ^ len * |clPhaseSeq Q (inv4Mod Q) a₀ A u| :=
      mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    have h2 : (4 : ℤ) ^ len * |clPhaseSeq Q (inv4Mod Q) a₀ A u| <
        (4 : ℤ) ^ len * |clPhaseSeq Q (inv4Mod Q) a₀ A (u + len)| :=
      mul_lt_mul_of_pos_left habs_lt (by positivity)
    linarith
  exact_mod_cast hltZ

/-! ## 2. Block Splitting & Early-Exit Union Bound -/

/-- Exact product split `Fin (a + b) → ClBlock ≃ (Fin a → ClBlock) × (Fin b → ClBlock)`. -/
def clBlockSplitEquiv (a b : ℕ) :
    (Fin (a + b) → ClBlock) ≃ (Fin a → ClBlock) × (Fin b → ClBlock) where
  toFun ws := (fun i => ws ⟨i.1, by omega⟩, fun j => ws ⟨a + j.1, by omega⟩)
  invFun p k := if h : k.1 < a then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - a, by omega⟩
  left_inv ws := by
    funext k
    by_cases h : k.1 < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp
      omega
  right_inv p := by
    rcases p with ⟨w₁, w₂⟩
    apply Prod.ext
    · funext i; simp [i.2]
    · funext j
      simp only [show ¬ (a + j.1 < a) by omega, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega

/-- Cast `Fin m → ClBlock ≃ Fin n → ClBlock` along `m = n`. -/
def clBlockCast {m n : ℕ} (h : m = n) : (Fin m → ClBlock) ≃ (Fin n → ClBlock) :=
  Equiv.arrowCongr (Fin.castOrderIso h).toEquiv (Equiv.refl ClBlock)

lemma clBlockExpect_split (a b : ℕ) (f : (Fin (a + b) → ClBlock) → ℝ) :
    clBlockExpect (a + b) f =
      clBlockExpect a (fun w₁ => clBlockExpect b (fun w₂ => f ((clBlockSplitEquiv a b).symm (w₁, w₂)))) := by
  unfold clBlockExpect
  rw [Fintype.sum_equiv (clBlockSplitEquiv a b) f
    (fun p => f ((clBlockSplitEquiv a b).symm p))
    (fun ws => by simp)]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [pow_add]
  ring

lemma clBlockExpect_cast {m n : ℕ} (h : m = n) (f : (Fin n → ClBlock) → ℝ) :
    clBlockExpect n f = clBlockExpect m (fun ws => f (clBlockCast h ws)) := by
  subst h
  rfl

/-- Probability of a fixed sub-segment `[u, u + k)` having product `> 4^k` is `≤ (966/1000)^(2k)`. -/
lemma cl_subseg_prod_gt_four_pow_le (W u k : ℕ) (huk : u + k ≤ W) :
    clBlockProb W (fun ws => 4 ^ k < ∏ j ∈ Finset.range k, clBlockAFn ws (u + j)) ≤
      (966 / 1000 : ℝ) ^ (2 * k) := by
  have hcast : u + (k + (W - (u + k))) = W := by omega
  unfold clBlockProb
  rw [clBlockExpect_cast hcast, clBlockExpect_split u (k + (W - (u + k)))]
  have hinner : ∀ w₁ : Fin u → ClBlock,
      clBlockExpect (k + (W - (u + k)))
        (fun w₂₃ =>
          if 4 ^ k < ∏ j ∈ Finset.range k,
              clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv u (k + (W - (u + k)))).symm (w₁, w₂₃))) (u + j)
          then (1 : ℝ) else 0) ≤
        (966 / 1000 : ℝ) ^ (2 * k) := by
    intro w₁
    rw [clBlockExpect_split k (W - (u + k))]
    have hconst : ∀ w₂ : Fin k → ClBlock,
        clBlockExpect (W - (u + k))
          (fun w₃ =>
            if 4 ^ k < ∏ j ∈ Finset.range k,
                clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv u (k + (W - (u + k)))).symm
                  (w₁, (clBlockSplitEquiv k (W - (u + k))).symm (w₂, w₃)))) (u + j)
            then (1 : ℝ) else 0) =
          if 4 ^ k < clBlockProd w₂ then (1 : ℝ) else 0 := by
      intro w₂
      have hprod_eq : ∀ w₃ : Fin (W - (u + k)) → ClBlock,
          (∏ j ∈ Finset.range k,
            clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv u (k + (W - (u + k)))).symm
              (w₁, (clBlockSplitEquiv k (W - (u + k))).symm (w₂, w₃)))) (u + j)) =
          clBlockProd w₂ := by
        intro w₃
        rw [← Fin.prod_univ_eq_prod_range (fun j =>
          clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv u (k + (W - (u + k)))).symm
            (w₁, (clBlockSplitEquiv k (W - (u + k))).symm (w₂, w₃)))) (u + j)) k]
        unfold clBlockProd
        refine Finset.prod_congr rfl (fun j _ => ?_)
        have hjW : u + j.1 < W := by omega
        have hnot : ¬ (u + j.1 < u) := by omega
        have hlt : u + j.1 - u < k := by omega
        simp [clBlockAFn, hjW, clBlockCast, clBlockSplitEquiv, hnot, hlt]
      simp_rw [hprod_eq]
      exact clBlockExpect_const _ _
    simp_rw [hconst]
    -- Apply Markov + `cl_block_fractional_moment_le k` at threshold `t = 1`!
    have hmarkov := clBlockProb_markov
      (f := fun w₂ : Fin k → ClBlock => Real.sqrt ((clBlockProd w₂ : ℝ) / (4 : ℝ) ^ k))
      (fun _ => Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) < 1)
    have hsub :
        clBlockExpect k (fun w₂ => if 4 ^ k < clBlockProd w₂ then (1 : ℝ) else 0) ≤
          clBlockProb k (fun w₂ => 1 ≤ Real.sqrt ((clBlockProd w₂ : ℝ) / (4 : ℝ) ^ k)) := by
      unfold clBlockProb
      apply clBlockExpect_mono
      intro w₂
      by_cases h : 4 ^ k < clBlockProd w₂
      · have hge : (1 : ℝ) ≤ (clBlockProd w₂ : ℝ) / (4 : ℝ) ^ k := by
          rw [one_le_div (by positivity)]
          exact_mod_cast h.le
        have hsq : (1 : ℝ) ≤ Real.sqrt ((clBlockProd w₂ : ℝ) / (4 : ℝ) ^ k) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hge
        simp only [h, hsq, ↓reduceIte, le_refl]
      · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
    calc
      clBlockExpect k (fun w₂ => if 4 ^ k < clBlockProd w₂ then (1 : ℝ) else 0)
          ≤ clBlockProb k (fun w₂ => 1 ≤ Real.sqrt ((clBlockProd w₂ : ℝ) / (4 : ℝ) ^ k)) := hsub
      _ ≤ clBlockExpect k (fun w₂ => Real.sqrt ((clBlockProd w₂ : ℝ) / (4 : ℝ) ^ k)) / 1 := hmarkov
      _ = clBlockExpect k (fun w₂ => Real.sqrt ((clBlockProd w₂ : ℝ) / (4 : ℝ) ^ k)) := div_one _
      _ ≤ (966 / 1000 : ℝ) ^ (2 * k) := cl_block_fractional_moment_le k
  calc
    clBlockExpect u (fun w₁ => clBlockExpect (k + (W - (u + k))) _)
        ≤ clBlockExpect u (fun _ => (966 / 1000 : ℝ) ^ (2 * k)) := clBlockExpect_mono hinner
    _ = (966 / 1000 : ℝ) ^ (2 * k) := clBlockExpect_const u _

/-- Early real-slope exit event: some sub-segment of length `k ≥ L_min` has product `> 4^k`. -/
def clEarlyExitEv (W L_min : ℕ) (ws : Fin W → ClBlock) : Prop :=
  ∃ u ∈ Finset.range W, ∃ k ∈ Finset.Icc L_min (W - u),
    4 ^ k < ∏ j ∈ Finset.range k, clBlockAFn ws (u + j)

/-- **Early-exit union bound:** over all `(u, k)` with `u + k ≤ W` and `L_min ≤ k`,
    `Pr(clEarlyExitEv W L_min) ≤ W^2 * (966/1000)^(2 * L_min)`. -/
theorem cl_early_exit_union_bound (W L_min : ℕ) (hL : 1 ≤ L_min) :
    clBlockProb W (clEarlyExitEv W L_min) ≤
      (W : ℝ) ^ 2 * (966 / 1000 : ℝ) ^ (2 * L_min) := by
  have hpt : ∀ ws : Fin W → ClBlock,
      (if clEarlyExitEv W L_min ws then (1 : ℝ) else 0) ≤
        ∑ u ∈ Finset.range W, ∑ k ∈ Finset.Icc L_min (W - u),
          if 4 ^ k < ∏ j ∈ Finset.range k, clBlockAFn ws (u + j) then (1 : ℝ) else 0 := by
    intro ws
    split_ifs with h
    · rcases h with ⟨u, hu, k, hk, hgt⟩
      have h1 : (1 : ℝ) ≤ ∑ k' ∈ Finset.Icc L_min (W - u),
          if 4 ^ k' < ∏ j ∈ Finset.range k', clBlockAFn ws (u + j) then (1 : ℝ) else 0 := by
        have hle := Finset.single_le_sum
          (f := fun k' => if 4 ^ k' < ∏ j ∈ Finset.range k', clBlockAFn ws (u + j) then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hk
        simpa [hgt] using hle
      exact le_trans h1 (Finset.single_le_sum
        (f := fun u' => ∑ k' ∈ Finset.Icc L_min (W - u'),
          if 4 ^ k' < ∏ j ∈ Finset.range k', clBlockAFn ws (u' + j) then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) hu)
    · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  unfold clBlockProb
  have h1 := clBlockExpect_mono hpt
  have hswap :
      clBlockExpect W (fun ws => ∑ u ∈ Finset.range W, ∑ k ∈ Finset.Icc L_min (W - u),
        if 4 ^ k < ∏ j ∈ Finset.range k, clBlockAFn ws (u + j) then (1 : ℝ) else 0) =
      ∑ u ∈ Finset.range W, ∑ k ∈ Finset.Icc L_min (W - u),
        clBlockProb W (fun ws => 4 ^ k < ∏ j ∈ Finset.range k, clBlockAFn ws (u + j)) := by
    unfold clBlockProb clBlockExpect
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hswap] at h1
  have hterm : ∀ u ∈ Finset.range W, ∀ k ∈ Finset.Icc L_min (W - u),
      clBlockProb W (fun ws => 4 ^ k < ∏ j ∈ Finset.range k, clBlockAFn ws (u + j)) ≤
        (966 / 1000 : ℝ) ^ (2 * L_min) := by
    intro u hu k hk
    have huW := Finset.mem_range.mp hu
    have hk' := Finset.mem_Icc.mp hk
    have hbd := cl_subseg_prod_gt_four_pow_le W u k (by omega)
    have hpow : (966 / 1000 : ℝ) ^ (2 * k) ≤ (966 / 1000 : ℝ) ^ (2 * L_min) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact le_trans hbd hpow
  have h2 :
      ∑ u ∈ Finset.range W, ∑ k ∈ Finset.Icc L_min (W - u),
        clBlockProb W (fun ws => 4 ^ k < ∏ j ∈ Finset.range k, clBlockAFn ws (u + j)) ≤
      ∑ u ∈ Finset.range W, ∑ _k ∈ Finset.Icc L_min (W - u),
        (966 / 1000 : ℝ) ^ (2 * L_min) :=
    Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun k hk => hterm u hu k hk))
  have h3 :
      ∑ u ∈ Finset.range W, ∑ _k ∈ Finset.Icc L_min (W - u), (966 / 1000 : ℝ) ^ (2 * L_min) ≤
        (W : ℝ) ^ 2 * (966 / 1000 : ℝ) ^ (2 * L_min) := by
    have hcard : ∀ u ∈ Finset.range W,
        ((Finset.Icc L_min (W - u)).card : ℝ) ≤ (W : ℝ) := by
      intro u hu
      have huW := Finset.mem_range.mp hu
      have hc : (Finset.Icc L_min (W - u)).card ≤ W := by
        rw [Nat.card_Icc]; omega
      exact_mod_cast hc
    calc
      ∑ u ∈ Finset.range W, ∑ _k ∈ Finset.Icc L_min (W - u), (966 / 1000 : ℝ) ^ (2 * L_min)
          = ∑ u ∈ Finset.range W, ((Finset.Icc L_min (W - u)).card : ℝ) *
              (966 / 1000 : ℝ) ^ (2 * L_min) := by simp
      _ ≤ ∑ _u ∈ Finset.range W, (W : ℝ) * (966 / 1000 : ℝ) ^ (2 * L_min) :=
            Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_right (hcard u hu) (by positivity))
      _ = (W : ℝ) ^ 2 * (966 / 1000 : ℝ) ^ (2 * L_min) := by
            simp [sq, mul_assoc]
  exact le_trans h1 (le_trans h2 h3)

/-! ## 3. Adapted Stopping Time `T_res` & Exact-Dyadic-Exit Anti-Concentration Bound -/

/-- Number of factors of `4` dividing `z`: `⌊v₂(|z|) / 2⌋`. -/
def clVal4 (z : ℤ) : ℕ :=
  z.natAbs.factorization 2 / 2

lemma clVal4_four_pow_dvd (z : ℤ) : ((4 : ℤ) ^ clVal4 z) ∣ z := by
  by_cases hz : z = 0
  · rw [hz]; exact dvd_zero _
  · have h2dvd : 2 ^ (2 * clVal4 z) ∣ z.natAbs := by
      have h1 : 2 ^ (z.natAbs.factorization 2) ∣ z.natAbs := Nat.ordProj_dvd z.natAbs 2
      have h2 : 2 ^ (2 * clVal4 z) ∣ 2 ^ (z.natAbs.factorization 2) :=
        Nat.pow_dvd_pow 2 (by unfold clVal4; omega)
      exact dvd_trans h2 h1
    have h4dvd : 4 ^ clVal4 z ∣ z.natAbs := by
      have h4eq : 4 ^ clVal4 z = 2 ^ (2 * clVal4 z) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      rwa [h4eq]
    rcases h4dvd with ⟨q, hq⟩
    rcases Int.natAbs_eq z with h | h
    · refine ⟨(q : ℤ), ?_⟩
      have h1 : (z.natAbs : ℤ) = (4 : ℤ) ^ clVal4 z * (q : ℤ) := by exact_mod_cast hq
      linarith
    · refine ⟨-(q : ℤ), ?_⟩
      have : (z.natAbs : ℤ) = (4 : ℤ) ^ clVal4 z * (q : ℤ) := by exact_mod_cast hq
      linarith

lemma clVal4_not_four_dvd_quot {z : ℤ} (hz : z ≠ 0) :
    ¬ ((4 : ℤ) ∣ (z / (4 : ℤ) ^ clVal4 z)) := by
  intro h4
  have hdvd := clVal4_four_pow_dvd z
  rcases h4 with ⟨q, hq⟩
  have hmul : z = (4 : ℤ) ^ (clVal4 z + 1) * q := by
    have h1 := Int.mul_ediv_cancel' hdvd
    rw [hq] at h1
    rw [pow_succ]; linarith
  have h2dvd : 2 ^ (2 * (clVal4 z + 1)) ∣ z.natAbs := by
    refine ⟨q.natAbs, ?_⟩
    have h := congrArg Int.natAbs hmul
    simp only [Int.natAbs_mul, Int.natAbs_pow] at h
    have h42 : ((4 : ℤ).natAbs) ^ (clVal4 z + 1) = 2 ^ (2 * (clVal4 z + 1)) := by
      rw [show (4 : ℤ).natAbs = 2 ^ 2 by decide, ← pow_mul]
    rwa [h42] at h
  have hle : 2 * (clVal4 z + 1) ≤ z.natAbs.factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Int.natAbs_ne_zero.mpr hz)).mp h2dvd
  unfold clVal4 at hle
  omega

/-- First index `u < t` ending a run of `S` consecutive nonzero small prephases. -/
def clFirstSmallRunEnd (S Q : ℕ) (inv4Q a₀ : ℤ) (A : ℕ → ℕ) : ℕ → Option ℕ
  | 0 => none
  | t + 1 =>
    match clFirstSmallRunEnd S Q inv4Q a₀ A t with
    | some u => some u
    | none =>
      if S - 1 ≤ t ∧ ∀ k < S,
          clPhaseSeq Q inv4Q a₀ A (t - k) ≠ 0 ∧
          clIsLarge Q (clPhaseSeq Q inv4Q a₀ A (t - k)) = false
      then some t else none

lemma clFirstSmallRunEnd_some_lt (S Q : ℕ) (inv4Q a₀ : ℤ) (A : ℕ → ℕ) (t u : ℕ)
    (h : clFirstSmallRunEnd S Q inv4Q a₀ A t = some u) : u < t := by
  induction t with
  | zero => simp [clFirstSmallRunEnd] at h
  | succ t ih =>
    unfold clFirstSmallRunEnd at h
    cases hprev : clFirstSmallRunEnd S Q inv4Q a₀ A t with
    | some u' =>
      rw [hprev] at h
      have heq : u' = u := Option.some.inj h
      subst heq
      have := ih hprev
      omega
    | none =>
      rw [hprev] at h
      split_ifs at h with hc
      · have heq : t = u := Option.some.inj h
        omega

lemma clFirstSmallRunEnd_mono (S Q : ℕ) (inv4Q a₀ : ℤ) (A : ℕ → ℕ) {t₁ t₂ u : ℕ}
    (hle : t₁ ≤ t₂) (h : clFirstSmallRunEnd S Q inv4Q a₀ A t₁ = some u) :
    clFirstSmallRunEnd S Q inv4Q a₀ A t₂ = some u := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := by omega
    subst this; exact h
  | succ t₂ ih =>
    by_cases heq : t₁ = t₂ + 1
    · subst heq; exact h
    · have ih' := ih (by omega)
      unfold clFirstSmallRunEnd
      rw [ih']

lemma clFirstSmallRunEnd_congr (S Q : ℕ) (inv4Q a₀ : ℤ) {A₁ A₂ : ℕ → ℕ} (t : ℕ)
    (h : ∀ k < t, A₁ k = A₂ k) :
    clFirstSmallRunEnd S Q inv4Q a₀ A₁ t = clFirstSmallRunEnd S Q inv4Q a₀ A₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold clFirstSmallRunEnd
    rw [ih (fun k hk => h k (by omega))]
    cases clFirstSmallRunEnd S Q inv4Q a₀ A₂ t with
    | some u => rfl
    | none =>
      have hiff :
          (S - 1 ≤ t ∧ ∀ k < S,
              clPhaseSeq Q inv4Q a₀ A₁ (t - k) ≠ 0 ∧
              clIsLarge Q (clPhaseSeq Q inv4Q a₀ A₁ (t - k)) = false) ↔
          (S - 1 ≤ t ∧ ∀ k < S,
              clPhaseSeq Q inv4Q a₀ A₂ (t - k) ≠ 0 ∧
              clIsLarge Q (clPhaseSeq Q inv4Q a₀ A₂ (t - k)) = false) := by
        refine and_congr_right (fun _ => forall_congr' (fun k => imp_congr_right (fun _ => ?_)))
        have hpeq := clPhaseSeq_congr (Q := Q) inv4Q a₀ (t - k) (fun j hj => h j (by omega))
        rw [hpeq]
      simp only [hiff]

/-- Prefix stopping predicate `T_res = t` on `ω : Fin t → ClBlock`. -/
def clIsTresPrefix (S d Q : ℕ) (inv4Q a₀ : ℤ) {t : ℕ} (ω : Fin t → ClBlock) : Bool :=
  match clFirstSmallRunEnd S Q inv4Q a₀ (clBlockAFn ω) t with
  | none => false
  | some u =>
    let v := clVal4 (clPhaseSeq Q inv4Q a₀ (clBlockAFn ω) u)
    decide (d < v ∧ u + v = t + d ∧
      ∀ r ∈ Finset.Icc u t,
        clPhaseSeq Q inv4Q a₀ (clBlockAFn ω) r ≠ 0 ∧
        clIsLarge Q (clPhaseSeq Q inv4Q a₀ (clBlockAFn ω) r) = false)

/-- Prefix restriction `ws[0..t)` of `ws : Fin W → ClBlock`. -/
def clBlockTake {W : ℕ} (t : ℕ) (ht : t ≤ W) (ws : Fin W → ClBlock) : Fin t → ClBlock :=
  fun i => ws ⟨i.1, by omega⟩

lemma clIsTresPrefix_unique_time {W : ℕ} (S d Q : ℕ) (inv4Q a₀ : ℤ) (ws : Fin W → ClBlock)
    {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ W) (ht₂ : t₂ ≤ W)
    (h1 : clIsTresPrefix S d Q inv4Q a₀ (clBlockTake t₁ ht₁ ws) = true)
    (h2 : clIsTresPrefix S d Q inv4Q a₀ (clBlockTake t₂ ht₂ ws) = true) :
    t₁ = t₂ := by
  have hcongr1 : clFirstSmallRunEnd S Q inv4Q a₀ (clBlockAFn (clBlockTake t₁ ht₁ ws)) t₁ =
      clFirstSmallRunEnd S Q inv4Q a₀ (clBlockAFn ws) t₁ :=
    clFirstSmallRunEnd_congr S Q inv4Q a₀ t₁ (fun k hk => by
      simp [clBlockAFn, clBlockTake, hk, show k < W by omega])
  have hcongr2 : clFirstSmallRunEnd S Q inv4Q a₀ (clBlockAFn (clBlockTake t₂ ht₂ ws)) t₂ =
      clFirstSmallRunEnd S Q inv4Q a₀ (clBlockAFn ws) t₂ :=
    clFirstSmallRunEnd_congr S Q inv4Q a₀ t₂ (fun k hk => by
      simp [clBlockAFn, clBlockTake, hk, show k < W by omega])
  unfold clIsTresPrefix at h1 h2
  rw [hcongr1] at h1
  rw [hcongr2] at h2
  cases hu1 : clFirstSmallRunEnd S Q inv4Q a₀ (clBlockAFn ws) t₁ with
  | none => rw [hu1] at h1; simp at h1
  | some u₁ =>
    cases hu2 : clFirstSmallRunEnd S Q inv4Q a₀ (clBlockAFn ws) t₂ with
    | none => rw [hu2] at h2; simp at h2
    | some u₂ =>
      have hu_eq : u₁ = u₂ := by
        rcases le_total t₁ t₂ with hle | hle
        · have hm := clFirstSmallRunEnd_mono S Q inv4Q a₀ (clBlockAFn ws) hle hu1
          rw [hu2] at hm; exact (Option.some.inj hm).symm
        · have hm := clFirstSmallRunEnd_mono S Q inv4Q a₀ (clBlockAFn ws) hle hu2
          rw [hu1] at hm; exact Option.some.inj hm
      subst hu_eq
      rw [hu1] at h1; rw [hu2] at h2
      simp only [decide_eq_true_eq] at h1 h2
      have hu_lt1 := clFirstSmallRunEnd_some_lt S Q inv4Q a₀ (clBlockAFn ws) t₁ u₁ hu1
      have hu_lt2 := clFirstSmallRunEnd_some_lt S Q inv4Q a₀ (clBlockAFn ws) t₂ u₁ hu2
      have hp1 : clPhaseSeq Q inv4Q a₀ (clBlockAFn (clBlockTake t₁ ht₁ ws)) u₁ =
          clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) u₁ :=
        clPhaseSeq_congr inv4Q a₀ u₁ (fun k hk => by
          simp [clBlockAFn, clBlockTake, show k < t₁ by omega, show k < W by omega])
      have hp2 : clPhaseSeq Q inv4Q a₀ (clBlockAFn (clBlockTake t₂ ht₂ ws)) u₁ =
          clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) u₁ :=
        clPhaseSeq_congr inv4Q a₀ u₁ (fun k hk => by
          simp [clBlockAFn, clBlockTake, show k < t₂ by omega, show k < W by omega])
      rw [hp1] at h1; rw [hp2] at h2
      omega

/-- Disjoint stopping-time prefix probabilities sum to at most `1`. -/
theorem clIsTresPrefix_sum_prob_le_one (W S d Q : ℕ) (inv4Q a₀ : ℤ) :
    ∑ t ∈ Finset.range (W + 1),
      clBlockProb t (fun ω => clIsTresPrefix S d Q inv4Q a₀ ω = true) ≤ 1 := by
  have heq : ∀ t ∈ Finset.range (W + 1),
      clBlockProb t (fun ω => clIsTresPrefix S d Q inv4Q a₀ ω = true) =
      clBlockProb W (fun ws =>
        if h : t ≤ W then clIsTresPrefix S d Q inv4Q a₀ (clBlockTake t h ws) = true else False) := by
    intro t ht
    have htW : t ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hcast : t + (W - t) = W := by omega
    unfold clBlockProb
    rw [clBlockExpect_cast hcast, clBlockExpect_split t (W - t)]
    refine congrArg (clBlockExpect t) (funext (fun w₁ => ?_))
    have htake : ∀ w₂ : Fin (W - t) → ClBlock,
        clBlockTake t htW (clBlockCast hcast ((clBlockSplitEquiv t (W - t)).symm (w₁, w₂))) = w₁ := by
      intro w₂; funext i
      simp [clBlockTake, clBlockCast, clBlockSplitEquiv, Fin.castOrderIso, i.2]
    simp_rw [dif_pos htW, htake]
    exact (clBlockExpect_const (W - t) _).symm
  rw [Finset.sum_congr rfl heq]
  have hsum_eq :
      ∑ t ∈ Finset.range (W + 1),
        clBlockProb W (fun ws =>
          if h : t ≤ W then clIsTresPrefix S d Q inv4Q a₀ (clBlockTake t h ws) = true else False) =
      clBlockExpect W (fun ws =>
        ∑ t ∈ Finset.range (W + 1),
          if (if h : t ≤ W then clIsTresPrefix S d Q inv4Q a₀ (clBlockTake t h ws) = true else False)
          then (1 : ℝ) else 0) := by
    unfold clBlockProb clBlockExpect
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hsum_eq]
  calc
    clBlockExpect W _ ≤ clBlockExpect W (fun _ => (1 : ℝ)) := by
      apply clBlockExpect_mono
      intro ws
      by_cases hex : ∃ t ∈ Finset.range (W + 1),
          (if h : t ≤ W then clIsTresPrefix S d Q inv4Q a₀ (clBlockTake t h ws) = true else False)
      · rcases hex with ⟨t₀, ht₀, hp₀⟩
        have huniq : ∀ t ∈ Finset.range (W + 1), t ≠ t₀ →
            ¬ (if h : t ≤ W then clIsTresPrefix S d Q inv4Q a₀ (clBlockTake t h ws) = true else False) := by
          intro t ht hne hp
          have htW : t ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have ht₀W : t₀ ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₀)
          rw [dif_pos htW] at hp
          rw [dif_pos ht₀W] at hp₀
          exact hne (clIsTresPrefix_unique_time S d Q inv4Q a₀ ws htW ht₀W hp hp₀)
        rw [Finset.sum_eq_single t₀ (fun t ht hne => by simp [huniq t ht hne])
          (fun h => absurd ht₀ h)]
        simp [hp₀]
      · push_neg at hex
        have hzero : ∀ t ∈ Finset.range (W + 1),
            (if (if h : t ≤ W then clIsTresPrefix S d Q inv4Q a₀ (clBlockTake t h ws) = true else False)
              then (1 : ℝ) else 0) = 0 := by
          intro t ht; simp [hex t ht]
        rw [Finset.sum_eq_zero hzero]
        norm_num
    _ = 1 := clBlockExpect_const W 1

/-- Exact dyadic-exit event at scale `(S, d, H, G)`:
    there exist `t ≤ W` and `1 ≤ g ≤ G` with `t + d + g ≤ W` such that `T_res = t`,
    the reserved segment `[t, t + d)` stays small, and the post-gap phase `a_{t + d + g}`
    is divisible by `4^(H - 1)`. -/
def clDyadicExitEv (W S d H G Q : ℕ) (a₀ : ℤ) (ws : Fin W → ClBlock) : Prop :=
  ∃ t ∈ Finset.range (W + 1), ∃ g ∈ Finset.Icc 1 G,
    ∃ htdg : t + d + g ≤ W,
      clIsTresPrefix S d Q (inv4Mod Q) a₀ (clBlockTake t (by omega) ws) = true ∧
      (∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + k)) = false) ∧
      ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + d + g)

/-- **Exact-dyadic-exit anti-concentration bound (eq. (2.5)):**
    When `Odd Q` and `2 * 9^(G + d) < 4^(H - 1)`,
    `Pr(clDyadicExitEv W S d H G Q a₀) ≤ (2 * G^2 + 3 * G) / √(2 * d + 1)`. -/
theorem cl_dyadic_exit_bound (W S d H G Q : ℕ) (hQ : Odd Q) (a₀ : ℤ)
    (hsize : 2 * 9 ^ (G + d) < 4 ^ (H - 1)) :
    clBlockProb W (clDyadicExitEv W S d H G Q a₀) ≤
      (2 * (G : ℝ) ^ 2 + 3 * (G : ℝ)) / Real.sqrt (2 * (d : ℝ) + 1) := by
  classical
  -- Step 1: Union bound over `g ∈ [1, G]` and `t ≤ W` with `t + d + g ≤ W`.
  have hQ_pos : 0 < Q := Odd.pos hQ
  -- Helper: for fixed `(t, g)` with `t + d + g ≤ W`, fixed prefix `ω₁ : Fin t → ClBlock` with
  -- `clIsTresPrefix ... ω₁ = true`, and fixed gap `ω₃ : Fin g → ClBlock`, the `ω₂`-probability
  -- of satisfying smallness on `[t, t+d)` and `4^(H-1) ∣ a_{t+d+g}` is `≤ (4g + 1) / √(2d + 1)`.
  have hfiber : ∀ (t g : ℕ) (hg : 1 ≤ g) (hgG : g ≤ G) (htdg : t + d + g ≤ W)
      (ω₁ : Fin t → ClBlock)
      (htres : clIsTresPrefix S d Q (inv4Mod Q) a₀ ω₁ = true)
      (ω₃ : Fin g → ClBlock),
      let tail := W - (t + d + g)
      let hcast : t + (d + (g + tail)) = W := by omega
      let P₂ : (Fin d → ClBlock) → Prop := fun ω₂ =>
        let ws := clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
          (ω₁, (clBlockSplitEquiv d (g + tail)).symm
            (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, fun _ => mkClBlock false false))))
        (∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + k)) = false) ∧
        ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + d + g)
      clBlockProb d P₂ ≤ (4 * (g : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) + 1) := by
    intro t g hg hgG htdg ω₁ htres ω₃ tail hcast P₂
    -- Extract `a_t`, `4^d ∣ a_t`, and `¬ (4 ∣ a_t / 4^d)` from `htres`.
    have hat_props :
        ∃ b : ℤ,
          clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ω₁) t = b * (4 : ℤ) ^ d ∧
          ¬ ((4 : ℤ) ∣ b) := by
      unfold clIsTresPrefix at htres
      cases hu : clFirstSmallRunEnd S Q (inv4Mod Q) a₀ (clBlockAFn ω₁) t with
      | none => rw [hu] at htres; simp at htres
      | some u =>
        rw [hu] at htres
        simp only [decide_eq_true_eq] at htres
        rcases htres with ⟨hdv, huv, hsmall_ut⟩
        set v := clVal4 (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ω₁) u)
        have hu_lt : u < t := clFirstSmallRunEnd_some_lt S Q (inv4Mod Q) a₀ (clBlockAFn ω₁) t u hu
        have hlen_ut : t - u ≤ v := by omega
        have h4dvd_u : ((4 : ℤ) ^ (t - u)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ω₁) u :=
          dvd_trans (pow_dvd_pow (4 : ℤ) hlen_ut) (clVal4_four_pow_dvd _)
        have hsmall_run : ∀ k < t - u,
            clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ω₁) (u + k)) = false := by
          intro k hk
          exact (hsmall_ut (u + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
        have hcf := (cl_carry_free_of_four_pow_dvd hQ a₀ (clBlockAFn ω₁)
          (clBlockAFn_le_nine ω₁) u (t - u) h4dvd_u hsmall_run (t - u) le_rfl).2
        have hut : u + (t - u) = t := by omega
        rw [hut] at hcf
        -- `4^(t - u) * a_t = P * a_u`, where `v_4(a_u) = v = (t - u) + d` and `P` is odd!
        -- So `4^d ∣ a_t` and `¬ (4^(d+1) ∣ a_t)`!
        set P : ℕ := ∏ k ∈ Finset.range (t - u), clBlockAFn ω₁ (u + k)
        have hP_odd : Odd P := by
          have : ∀ m, Odd (∏ k ∈ Finset.range m, clBlockAFn ω₁ (u + k)) := by
            intro m; induction m with
            | zero => exact ⟨0, rfl⟩
            | succ m ih => rw [Finset.prod_range_succ]; exact ih.mul (clBlockAFn_odd ω₁ _)
          exact this (t - u)
        have hau_ne : clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ω₁) u ≠ 0 :=
          (hsmall_ut u (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).1
        set q_u : ℤ := clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ω₁) u / (4 : ℤ) ^ v
        have hau_eq : clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ω₁) u = (4 : ℤ) ^ v * q_u :=
          (Int.mul_ediv_cancel' (clVal4_four_pow_dvd _)).symm
        have hqu_ndvd : ¬ ((4 : ℤ) ∣ q_u) := clVal4_not_four_dvd_quot hau_ne
        have hv_split : (4 : ℤ) ^ v = (4 : ℤ) ^ (t - u) * (4 : ℤ) ^ d := by
          rw [← pow_add]; congr 1; omega
        have hat_eq : clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ω₁) t =
            ((P : ℤ) * q_u) * (4 : ℤ) ^ d := by
          have hmul : (4 : ℤ) ^ (t - u) * clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ω₁) t =
              (4 : ℤ) ^ (t - u) * (((P : ℤ) * q_u) * (4 : ℤ) ^ d) := by
            rw [hcf, hau_eq, hv_split]; ring
          exact mul_left_cancel₀ (by positivity : (4 : ℤ) ^ (t - u) ≠ 0) hmul
        refine ⟨(P : ℤ) * q_u, hat_eq, ?_⟩
        intro h4Pq
        have hPZ_odd : Odd (P : ℤ) := by
          rcases hP_odd with ⟨m, hm⟩; exact ⟨(m : ℤ), by exact_mod_cast hm⟩
        have h4q := two_pow_dvd_of_mul_odd 2 hPZ_odd (by simpa using h4Pq)
        exact hqu_ndvd (by simpa using h4q)
    rcases hat_props with ⟨b, hat_eq, hb_ndvd⟩
    -- Define the feasible exponent set `S_feas ⊆ Finset.range (2 * d + 1)`.
    let mkWs : (Fin d → ClBlock) → (Fin W → ClBlock) := fun ω₂ =>
      clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
        (ω₁, (clBlockSplitEquiv d (g + tail)).symm
          (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, fun _ => mkClBlock false false))))
    -- Every `ω₂` satisfying `P₂ ω₂` yields a `J : ℤ` with `0 < |J| < 9^g` and
    -- `4^g * a_{t+d+g} = F * (b * 3^e) + Q * J` where `e = clBlockTotalOnes ω₂`.
    have hgap_eq : ∀ ω₂ : Fin d → ClBlock, P₂ ω₂ →
        ∃ J : ℤ, J ≠ 0 ∧ |J| < (9 : ℤ) ^ g ∧
          (4 : ℤ) ^ g * clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn (mkWs ω₂)) (t + d + g) =
            ((clBlockProd ω₃ : ℕ) : ℤ) * (b * (3 ^ clBlockTotalOnes ω₂ : ℤ)) + (Q : ℤ) * J := by
      intro ω₂ hP₂
      have hws_pre : ∀ k < t, clBlockAFn (mkWs ω₂) k = clBlockAFn ω₁ k := by
        intro k hk
        have hkW : k < W := by omega
        simp [mkWs, clBlockAFn, hk, hkW, clBlockCast, clBlockSplitEquiv, Fin.castOrderIso]
      have hat_ws : clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn (mkWs ω₂)) t = b * (4 : ℤ) ^ d := by
        rw [clPhaseSeq_congr (inv4Mod Q) a₀ t hws_pre, hat_eq]
      have h4d_dvd : ((4 : ℤ) ^ d) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn (mkWs ω₂)) t :=
        ⟨b, by rw [hat_ws]; ring⟩
      have hcf_d := (cl_carry_free_of_four_pow_dvd hQ a₀ (clBlockAFn (mkWs ω₂))
        (clBlockAFn_le_nine _) t d h4d_dvd hP₂.1 d le_rfl).2
      have hprod_d : (∏ k ∈ Finset.range d, clBlockAFn (mkWs ω₂) (t + k)) = clBlockProd ω₂ := by
        rw [← Fin.prod_univ_eq_prod_range (fun k => clBlockAFn (mkWs ω₂) (t + k)) d]
        unfold clBlockProd
        refine Finset.prod_congr rfl (fun k _ => ?_)
        have hkW : t + k.1 < W := by omega
        have hnot1 : ¬ (t + k.1 < t) := by omega
        have hlt2 : t + k.1 - t < d := by omega
        simp [mkWs, clBlockAFn, hkW, clBlockCast, clBlockSplitEquiv, hnot1, hlt2]
      have hatd_eq : clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn (mkWs ω₂)) (t + d) =
          b * (clBlockProd ω₂ : ℤ) := by
        rw [hprod_d, hat_ws] at hcf_d
        have hmul : (4 : ℤ) ^ d * clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn (mkWs ω₂)) (t + d) =
            (4 : ℤ) ^ d * (b * (clBlockProd ω₂ : ℤ)) := by linarith
        exact mul_left_cancel₀ (by positivity : (4 : ℤ) ^ d ≠ 0) hmul
      have hprod_g : (∏ k ∈ Finset.range g, clBlockAFn (mkWs ω₂) (t + d + k)) = clBlockProd ω₃ := by
        rw [← Fin.prod_univ_eq_prod_range (fun k => clBlockAFn (mkWs ω₂) (t + d + k)) g]
        unfold clBlockProd
        refine Finset.prod_congr rfl (fun k _ => ?_)
        have hkW : t + d + k.1 < W := by omega
        have hnot1 : ¬ (t + d + k.1 < t) := by omega
        have hnot2 : ¬ (t + d + k.1 - t < d) := by omega
        have hlt3 : t + d + k.1 - t - d < g := by omega
        simp [mkWs, clBlockAFn, hkW, clBlockCast, clBlockSplitEquiv, hnot1, hnot2, hlt3]
        congr 1; exact congrArg ω₃ (Fin.ext (by dsimp; omega))
      have hsteps : ∀ k < g, ∃ j : ℤ,
          4 * clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn (mkWs ω₂)) (t + d + (k + 1)) =
            (clBlockAFn (mkWs ω₂) (t + d + k) : ℤ) *
              clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn (mkWs ω₂)) (t + d + k) + (Q : ℤ) * j := by
        intro k _
        simpa [Nat.add_assoc] using clPhaseSeq_step hQ a₀ (clBlockAFn (mkWs ω₂)) (t + d + k)
      choose jfn hjfn using hsteps
      obtain ⟨J, hJeq, _, hJlt⟩ := cl_gap_carry_bound Q g hg
        (fun k => clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn (mkWs ω₂)) (t + d + k))
        (fun k => if h : k < g then jfn k h else 0)
        (fun k => clBlockAFn (mkWs ω₂) (t + d + k))
        hQ_pos (fun k _ => clBlockAFn_le_nine _ _)
        (fun k hk => by simp [hk, hjfn k hk])
        (clPhaseSeq_centered hQ (inv4Mod Q) a₀ _ _)
        (clPhaseSeq_centered hQ (inv4Mod Q) a₀ _ _)
      rw [Nat.add_zero, hprod_g, hatd_eq] at hJeq
      have hJne := cl_gap_carry_nonzero Q g (clBlockProd ω₃) (clBlockProd ω₂) hg b _ J
        (clBlockProd_odd ω₃) (clBlockProd_odd ω₂) hb_ndvd hJeq
      rw [clBlockProd_eq_pow_three ω₂, Nat.cast_pow, Nat.cast_ofNat] at hJeq
      exact ⟨J, hJne, hJlt, hJeq⟩
    -- Now bound `clBlockProb d P₂`: either no `ω₂` satisfies `P₂` (prob 0), or pick one `ω₂₀`!
    by_cases hex : ∃ ω₂₀ : Fin d → ClBlock, P₂ ω₂₀
    · rcases hex with ⟨ω₂₀, hP₂₀⟩
      obtain ⟨J₀, hJ₀_ne, hJ₀_lt, hJ₀_eq⟩ := hgap_eq ω₂₀ hP₂₀
      set e₀ := clBlockTotalOnes ω₂₀
      have hmem : ∀ ω₂ : Fin d → ClBlock, P₂ ω₂ →
          clBlockTotalOnes ω₂ ∈ Finset.Icc (e₀ - 2 * g) (e₀ + 2 * g) := by
        intro ω₂ hP₂
        obtain ⟨J, hJ_ne, hJ_lt, hJ_eq⟩ := hgap_eq ω₂ hP₂
        have hsize_g : 2 * 9 ^ (g + d) < 4 ^ (H - 1) :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega))) hsize
        have hD0 : 3 ^ e₀ ≤ 9 ^ d := by
          rw [← clBlockProd_eq_pow_three]; exact clBlockProd_le_nine_pow ω₂₀
        have hD1 : 3 ^ clBlockTotalOnes ω₂ ≤ 9 ^ d := by
          rw [← clBlockProd_eq_pow_three]; exact clBlockProd_le_nine_pow ω₂
        have hratio := cl_gap_elimination_exact_ratio Q g d H (clBlockProd ω₃)
          (3 ^ e₀) (3 ^ clBlockTotalOnes ω₂) b _ _ J₀ J hQ hD0 hD1 hJ₀_lt hJ_lt
          (by simpa [Nat.cast_pow] using hJ₀_eq)
          (by simpa [Nat.cast_pow] using hJ_eq)
          hP₂₀.2 hP₂.2 hsize_g
        exact cl_pow3_feasible_exponent_mem g e₀ (clBlockTotalOnes ω₂) J₀ J hJ₀_ne hJ_ne
          hJ₀_lt hJ_lt (by simpa [Nat.cast_pow] using hratio)
      -- Sum `cl_block_prod_anti_conc d (3 ^ e)` over `e ∈ Icc (e₀ - 2g) (e₀ + 2g)`!
      have hsub : clBlockProb d P₂ ≤
          ∑ e ∈ Finset.Icc (e₀ - 2 * g) (e₀ + 2 * g),
            clBlockProb d (fun ω₂ => clBlockProd ω₂ = 3 ^ e) := by
        unfold clBlockProb clBlockExpect
        rw [← Finset.mul_sum, Finset.sum_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro ω₂ _
        by_cases hp : P₂ ω₂
        · simp only [hp, ↓reduceIte]
          have hm := hmem ω₂ hp
          have hle := Finset.single_le_sum
            (f := fun e => if clBlockProd ω₂ = 3 ^ e then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hm
          simpa [clBlockProd_eq_pow_three] using hle
        · simp only [hp, ↓reduceIte]
          exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      have hcard_le : ((Finset.Icc (e₀ - 2 * g) (e₀ + 2 * g)).card : ℝ) ≤ 4 * (g : ℝ) + 1 := by
        have hc := cl_pow3_feasible_card_le g e₀ (Finset.Icc (e₀ - 2 * g) (e₀ + 2 * g)) (fun _ h => h)
        exact_mod_cast hc
      calc
        clBlockProb d P₂
            ≤ ∑ e ∈ Finset.Icc (e₀ - 2 * g) (e₀ + 2 * g),
                clBlockProb d (fun ω₂ => clBlockProd ω₂ = 3 ^ e) := hsub
        _ ≤ ∑ _e ∈ Finset.Icc (e₀ - 2 * g) (e₀ + 2 * g),
                (1 / Real.sqrt (2 * (d : ℝ) + 1)) :=
              Finset.sum_le_sum (fun e _ => cl_block_prod_anti_conc d (3 ^ e))
        _ = ((Finset.Icc (e₀ - 2 * g) (e₀ + 2 * g)).card : ℝ) / Real.sqrt (2 * (d : ℝ) + 1) := by
              simp [div_eq_mul_inv]
        _ ≤ (4 * (g : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) + 1) :=
              div_le_div_of_nonneg_right hcard_le (Real.sqrt_nonneg _)
    · have hzero : clBlockProb d P₂ = 0 := by
        unfold clBlockProb clBlockExpect
        have hs : (∑ ω₂ : Fin d → ClBlock, if P₂ ω₂ then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero (fun ω₂ _ => ?_)
          have hnot : ¬ P₂ ω₂ := fun hp => hex ⟨ω₂, hp⟩
          simp [hnot]
        rw [hs, mul_zero]
      rw [hzero]
      positivity
  -- Step 2: Average `hfiber` over `ω₃`, sum over `(t, ω₁)` via `clIsTresPrefix_sum_prob_le_one`,
  -- and sum over `g ∈ Finset.Icc 1 G`.
  have hfixed_tg : ∀ (t g : ℕ) (_hg : 1 ≤ g) (_hgG : g ≤ G) (htdg : t + d + g ≤ W),
      clBlockProb W (fun ws =>
        clIsTresPrefix S d Q (inv4Mod Q) a₀ (clBlockTake t (by omega) ws) = true ∧
        (∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + k)) = false) ∧
        ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + d + g)) ≤
      clBlockProb t (fun ω₁ => clIsTresPrefix S d Q (inv4Mod Q) a₀ ω₁ = true) *
        ((4 * (g : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) + 1)) := by
    intro t g hg hgG htdg
    set tail := W - (t + d + g)
    have hcast : t + (d + (g + tail)) = W := by omega
    unfold clBlockProb
    rw [clBlockExpect_cast hcast, clBlockExpect_split t (d + (g + tail))]
    rw [mul_comm, ← clBlockExpect_mul_const]
    apply clBlockExpect_mono
    intro ω₁
    by_cases htres : clIsTresPrefix S d Q (inv4Mod Q) a₀ ω₁ = true
    · simp only [htres, ↓reduceIte, mul_one]
      rw [clBlockExpect_split d (g + tail)]
      -- Swap `ω₂` and `ω₃` via Fubini: `clBlockExpect d (fun ω₂ => clBlockExpect (g + tail) ...)`
      -- equals `clBlockExpect g (fun ω₃ => clBlockExpect d ...)`, since the event ignores `ω₄`!
      have hsplit_inner : ∀ ω₂ : Fin d → ClBlock,
          clBlockExpect (g + tail) (fun ω₃₄ =>
            if (clIsTresPrefix S d Q (inv4Mod Q) a₀ (clBlockTake t (by omega)
                (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
                  (ω₁, (clBlockSplitEquiv d (g + tail)).symm (ω₂, ω₃₄))))) = true ∧
                (∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀
                  (clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
                    (ω₁, (clBlockSplitEquiv d (g + tail)).symm (ω₂, ω₃₄))))) (t + k)) = false) ∧
                ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀
                  (clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
                    (ω₁, (clBlockSplitEquiv d (g + tail)).symm (ω₂, ω₃₄))))) (t + d + g))
            then (1 : ℝ) else 0) =
          clBlockExpect g (fun ω₃ =>
            let ws := clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
              (ω₁, (clBlockSplitEquiv d (g + tail)).symm
                (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, fun _ => mkClBlock false false))))
            if ((∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + k)) = false) ∧
                ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + d + g))
            then (1 : ℝ) else 0) := by
        intro ω₂
        rw [clBlockExpect_split g tail]
        refine congrArg (clBlockExpect g) (funext (fun ω₃ => ?_))
        have hconst_tail : ∀ ω₄ : Fin tail → ClBlock,
            (clIsTresPrefix S d Q (inv4Mod Q) a₀ (clBlockTake t (by omega)
              (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
                (ω₁, (clBlockSplitEquiv d (g + tail)).symm
                  (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, ω₄)))))) = true ∧
              (∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀
                (clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
                  (ω₁, (clBlockSplitEquiv d (g + tail)).symm
                    (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, ω₄)))))) (t + k)) = false) ∧
              ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀
                (clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
                  (ω₁, (clBlockSplitEquiv d (g + tail)).symm
                    (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, ω₄)))))) (t + d + g)) ↔
            ((∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀
              (clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
                (ω₁, (clBlockSplitEquiv d (g + tail)).symm
                  (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, fun _ => mkClBlock false false))))))
              (t + k)) = false) ∧
              ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀
                (clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
                  (ω₁, (clBlockSplitEquiv d (g + tail)).symm
                    (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, fun _ => mkClBlock false false))))))
                (t + d + g)) := by
          intro ω₄
          have htake_eq : clBlockTake t (by omega)
              (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
                (ω₁, (clBlockSplitEquiv d (g + tail)).symm
                  (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, ω₄))))) = ω₁ := by
            funext i
            simp [clBlockTake, clBlockCast, clBlockSplitEquiv, Fin.castOrderIso, i.2]
          have hA_eq : ∀ j < t + d + g,
              clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
                (ω₁, (clBlockSplitEquiv d (g + tail)).symm
                  (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, ω₄))))) j =
              clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
                (ω₁, (clBlockSplitEquiv d (g + tail)).symm
                  (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, fun _ => mkClBlock false false))))) j := by
            intro j hj
            have hjW : j < W := by omega
            simp [clBlockAFn, hjW, clBlockCast, clBlockSplitEquiv]
            by_cases h1 : j < t
            · simp [h1]
            · by_cases h2 : j - t < d
              · simp [h1, h2]
              · have h3 : j - t - d < g := by omega
                simp [h1, h2, h3]
          have hp_eq : ∀ r ≤ t + d + g,
              clPhaseSeq Q (inv4Mod Q) a₀
                (clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
                  (ω₁, (clBlockSplitEquiv d (g + tail)).symm
                    (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, ω₄)))))) r =
              clPhaseSeq Q (inv4Mod Q) a₀
                (clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
                  (ω₁, (clBlockSplitEquiv d (g + tail)).symm
                    (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, fun _ => mkClBlock false false)))))) r :=
            fun r hr => clPhaseSeq_congr (inv4Mod Q) a₀ r (fun j hj => hA_eq j (by omega))
          simp only [htake_eq, htres, true_and, hp_eq (t + d + g) le_rfl]
          refine and_congr_left (fun _ => forall_congr' (fun k => imp_congr_right (fun hk => ?_)))
          rw [hp_eq (t + k) (by omega)]
        simp_rw [hconst_tail]
        exact clBlockExpect_const tail _
      simp_rw [hsplit_inner]
      -- Swap `clBlockExpect d` and `clBlockExpect g`
      have hswap :
          clBlockExpect d (fun ω₂ => clBlockExpect g (fun ω₃ =>
            let ws := clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
              (ω₁, (clBlockSplitEquiv d (g + tail)).symm
                (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, fun _ => mkClBlock false false))))
            if ((∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + k)) = false) ∧
                ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + d + g))
            then (1 : ℝ) else 0)) =
          clBlockExpect g (fun ω₃ => clBlockProb d (fun ω₂ =>
            let ws := clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm
              (ω₁, (clBlockSplitEquiv d (g + tail)).symm
                (ω₂, (clBlockSplitEquiv g tail).symm (ω₃, fun _ => mkClBlock false false))))
            (∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + k)) = false) ∧
            ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + d + g))) := by
        unfold clBlockProb clBlockExpect
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_comm]
        ring
      rw [hswap]
      calc
        clBlockExpect g _ ≤ clBlockExpect g (fun _ => (4 * (g : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) + 1)) :=
          clBlockExpect_mono (fun ω₃ => hfiber t g hg hgG htdg ω₁ htres ω₃)
        _ = (4 * (g : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) + 1) := clBlockExpect_const g _
    · simp [htres]
      have hzero : ∀ ω₂₃ : Fin (d + (g + tail)) → ClBlock,
          (if (clIsTresPrefix S d Q (inv4Mod Q) a₀ (clBlockTake t (by omega)
              (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm (ω₁, ω₂₃)))) = true ∧
              (∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀
                (clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm (ω₁, ω₂₃))))
                (t + k)) = false) ∧
              ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀
                (clBlockAFn (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm (ω₁, ω₂₃))))
                (t + d + g))
          then (1 : ℝ) else 0) = 0 := by
        intro ω₂₃
        have htake_eq : clBlockTake t (by omega)
            (clBlockCast hcast ((clBlockSplitEquiv t (d + (g + tail))).symm (ω₁, ω₂₃))) = ω₁ := by
          funext i
          simp [clBlockTake, clBlockCast, clBlockSplitEquiv, Fin.castOrderIso, i.2]
        rw [htake_eq]
        simp [htres]
      simp_rw [hzero]
      rw [clBlockExpect_const]
  -- Step 3: Union bound over `g ∈ [1, G]` and `t ∈ [0, W]`.
  have hunion :
      clBlockProb W (clDyadicExitEv W S d H G Q a₀) ≤
        ∑ g ∈ Finset.Icc 1 G, ∑ t ∈ Finset.range (W + 1),
          clBlockProb t (fun ω₁ => clIsTresPrefix S d Q (inv4Mod Q) a₀ ω₁ = true) *
            ((4 * (g : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) + 1)) := by
    have hpt : ∀ ws : Fin W → ClBlock,
        (if clDyadicExitEv W S d H G Q a₀ ws then (1 : ℝ) else 0) ≤
          ∑ g ∈ Finset.Icc 1 G, ∑ t ∈ Finset.range (W + 1),
            if (if htdg : t + d + g ≤ W then
                clIsTresPrefix S d Q (inv4Mod Q) a₀ (clBlockTake t (by omega) ws) = true ∧
                (∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + k)) = false) ∧
                ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + d + g)
              else False) then (1 : ℝ) else 0 := by
      intro ws
      split_ifs with h
      · rcases h with ⟨t, ht, g, hg, htdg, htres, hsm, hdvd⟩
        have hinner : (1 : ℝ) ≤ ∑ t' ∈ Finset.range (W + 1),
            if (if htdg' : t' + d + g ≤ W then
                clIsTresPrefix S d Q (inv4Mod Q) a₀ (clBlockTake t' (by omega) ws) = true ∧
                (∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t' + k)) = false) ∧
                ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t' + d + g)
              else False) then (1 : ℝ) else 0 := by
          have hle := Finset.single_le_sum
            (f := fun t' =>
              if (if htdg' : t' + d + g ≤ W then
                  clIsTresPrefix S d Q (inv4Mod Q) a₀ (clBlockTake t' (by omega) ws) = true ∧
                  (∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t' + k)) = false) ∧
                  ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t' + d + g)
                else False) then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) ht
          have hcond_t :
              (if htdg' : t + d + g ≤ W then
                  clIsTresPrefix S d Q (inv4Mod Q) a₀ (clBlockTake t (by omega) ws) = true ∧
                  (∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + k)) = false) ∧
                  ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + d + g)
                else False) := by
            rw [dif_pos htdg]; exact ⟨htres, hsm, hdvd⟩
          rw [if_pos hcond_t] at hle
          exact hle
        exact le_trans hinner (Finset.single_le_sum
          (f := fun g' => ∑ t' ∈ Finset.range (W + 1),
            if (if htdg' : t' + d + g' ≤ W then
                clIsTresPrefix S d Q (inv4Mod Q) a₀ (clBlockTake t' (by omega) ws) = true ∧
                (∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t' + k)) = false) ∧
                ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t' + d + g')
              else False) then (1 : ℝ) else 0)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) hg)
      · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
    unfold clBlockProb
    have h1 := clBlockExpect_mono hpt
    have hswap :
        clBlockExpect W (fun ws => ∑ g ∈ Finset.Icc 1 G, ∑ t ∈ Finset.range (W + 1),
          if (if htdg : t + d + g ≤ W then
              clIsTresPrefix S d Q (inv4Mod Q) a₀ (clBlockTake t (by omega) ws) = true ∧
              (∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + k)) = false) ∧
              ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + d + g)
            else False) then (1 : ℝ) else 0) =
        ∑ g ∈ Finset.Icc 1 G, ∑ t ∈ Finset.range (W + 1),
          clBlockProb W (fun ws =>
            if htdg : t + d + g ≤ W then
              clIsTresPrefix S d Q (inv4Mod Q) a₀ (clBlockTake t (by omega) ws) = true ∧
              (∀ k < d, clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + k)) = false) ∧
              ((4 : ℤ) ^ (H - 1)) ∣ clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (t + d + g)
            else False) := by
      unfold clBlockProb clBlockExpect
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hswap] at h1
    refine le_trans h1 (Finset.sum_le_sum (fun g hg => Finset.sum_le_sum (fun t _ => ?_)))
    rcases Finset.mem_Icc.mp hg with ⟨hg1, hgG⟩
    by_cases htdg : t + d + g ≤ W
    · simp only [dif_pos htdg]
      exact hfixed_tg t g hg1 hgG htdg
    · simp only [dif_neg htdg]
      have hz : clBlockProb W (fun _ => False) = 0 := by
        unfold clBlockProb; simp [clBlockExpect_const]
      rw [hz]
      exact mul_nonneg (clBlockProb_nonneg _ _) (by positivity)
  -- Step 4: Collapse `∑_t ≤ 1` and `∑_{g=1}^G (4g + 1) = 2G^2 + 3G`.
  have hsum_g :
      ∑ g ∈ Finset.Icc 1 G, ((4 * (g : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) + 1)) =
        (2 * (G : ℝ) ^ 2 + 3 * (G : ℝ)) / Real.sqrt (2 * (d : ℝ) + 1) := by
    rw [← Finset.sum_div]
    congr 1
    have haux : ∀ n : ℕ, ∑ g ∈ Finset.Icc 1 n, (4 * (g : ℝ) + 1) = 2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih]
        push_cast; ring
    exact haux G
  calc
    clBlockProb W (clDyadicExitEv W S d H G Q a₀)
        ≤ ∑ g ∈ Finset.Icc 1 G,
            (∑ t ∈ Finset.range (W + 1),
              clBlockProb t (fun ω₁ => clIsTresPrefix S d Q (inv4Mod Q) a₀ ω₁ = true)) *
              ((4 * (g : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) + 1)) := by
          simpa [Finset.sum_mul] using hunion
    _ ≤ ∑ g ∈ Finset.Icc 1 G, 1 * ((4 * (g : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) + 1)) :=
          Finset.sum_le_sum (fun g _ => mul_le_mul_of_nonneg_right
            (clIsTresPrefix_sum_prob_le_one W S d Q (inv4Mod Q) a₀) (by positivity))
    _ = (2 * (G : ℝ) ^ 2 + 3 * (G : ℝ)) / Real.sqrt (2 * (d : ℝ) + 1) := by
          simpa [one_mul] using hsum_g

/-! ## 4. Multi-Scale Pigeonhole (Lemma 2.4) & Single-Window Contraction (Corollary 3.1) -/

/-- Classical window block count `W = ⌈1.002 * M / 2⌉` (`2 * W ≈ 1.002 * log₂ Q`). -/
noncomputable def clWindowLen (M : ℝ) : ℕ :=
  Nat.ceil ((1002 / 1000 : ℝ) * M / 2)

/-- Number of large prephases among steps `0, ..., W - 1`. -/
def clLargePhaseCount (W Q : ℕ) (inv4Q a₀ : ℤ) (A : ℕ → ℕ) : ℕ :=
  ((Finset.range W).filter (fun i => clIsLarge Q (clPhaseSeq Q inv4Q a₀ A i) = true)).card

/-- Explicit quantitative multi-scale union bound on `Pr(clLargePhaseCount ≤ B)`. -/
theorem cl_many_large_prephases_union_bound (B W Q : ℕ) (hQ : Odd Q) (a₀ : ℤ)
    (hcop : Nat.Coprime a₀.natAbs Q)
    (hM_pos : 0 < log2R (Q : ℝ))
    (h2W_lo : log2R (Q : ℝ) ≤ 2 * (W : ℝ))
    (h2W_hi : 2 * (W : ℝ) ≤ (1005 / 1000 : ℝ) * log2R (Q : ℝ))
    (hdisj : ∀ j < B + 1, scaleH (log2R (Q : ℝ)) (j + 1) ≤ scaleS (log2R (Q : ℝ)) j)
    (hSH : ∀ j < B + 2, 1 ≤ scaleS (log2R (Q : ℝ)) j ∧
      scaleS (log2R (Q : ℝ)) j + 2 * scaleD (log2R (Q : ℝ)) j + 2 < scaleH (log2R (Q : ℝ)) j)
    (hH_gap : ∀ j < B + 2,
      2 * 9 ^ (scaleG B (log2R (Q : ℝ)) j + scaleD (log2R (Q : ℝ)) j) <
        4 ^ (scaleH (log2R (Q : ℝ)) j - 1))
    (hW_pig : (Nat.floor (log2R (Q : ℝ) / 2) + 1) + (B + 1) * scaleS (log2R (Q : ℝ)) 0 + B < W) :
    clBlockProb W (fun ws => clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) ≤ B) ≤
      (2 : ℝ) ^ (-(44 / 1000 : ℝ) * log2R (Q : ℝ)) +
      ∑ j ∈ Finset.range (B + 2),
        ((W : ℝ) ^ 2 * (966 / 1000 : ℝ) ^ (2 * (scaleH (log2R (Q : ℝ)) j - scaleS (log2R (Q : ℝ)) j + 1)) +
         (2 * (scaleG B (log2R (Q : ℝ)) j : ℝ) ^ 2 + 3 * (scaleG B (log2R (Q : ℝ)) j : ℝ)) /
            Real.sqrt (2 * (scaleD (log2R (Q : ℝ)) j : ℝ) + 1)) := by
  classical
  set M : ℝ := log2R (Q : ℝ)
  set inv4Q := inv4Mod Q
  set L_max : ℕ := Nat.floor (M / 2) + 1
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := by rcases hQ with ⟨k, rfl⟩; positivity
  have hcover : ∀ ws : Fin W → ClBlock,
      clLargePhaseCount W Q inv4Q a₀ (clBlockAFn ws) ≤ B →
      (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ) ∨
      ∃ j ∈ Finset.range (B + 2),
        clEarlyExitEv W (scaleH M j - scaleS M j + 1) ws ∨
        clDyadicExitEv W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q a₀ ws := by
    intro ws hfew
    by_cases hprod : (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ)
    · exact Or.inl hprod
    · right
      push Not at hprod
      have hprod_lt_Q : clBlockProd ws < Q := by
        have h1 : (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) < (Q : ℝ) := by
          rw [← two_rpow_log2R hQ_posR]
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        exact_mod_cast (hprod.trans h1)
      have hprefix_lt_Q : ∀ i ≤ W, (∏ k ∈ Finset.range i, clBlockAFn ws k) < Q := by
        intro i hiW
        have hle_tot : (∏ k ∈ Finset.range i, clBlockAFn ws k) ≤ clBlockProd ws := by
          have heq_univ : clBlockProd ws = ∏ k ∈ Finset.range W, clBlockAFn ws k := by
            unfold clBlockProd
            rw [← Fin.prod_univ_eq_prod_range (fun k => clBlockAFn ws k) W]
            apply Finset.prod_congr rfl; intro k _; simp [clBlockAFn, k.isLt]
          rw [heq_univ]
          have hsub : Finset.range i ⊆ Finset.range W := Finset.range_mono hiW
          rw [← Finset.prod_sdiff hsub]
          have hpos_sdiff : 1 ≤ ∏ k ∈ Finset.range W \ Finset.range i, clBlockAFn ws k := by
            apply Finset.one_le_prod; intro k _
            unfold clBlockAFn; split_ifs with hk
            · exact clBlockA_pos _
            · exact le_rfl
          calc
            ∏ k ∈ Finset.range i, clBlockAFn ws k
                = 1 * ∏ k ∈ Finset.range i, clBlockAFn ws k := (one_mul _).symm
            _ ≤ (∏ k ∈ Finset.range W \ Finset.range i, clBlockAFn ws k) *
                  ∏ k ∈ Finset.range i, clBlockAFn ws k := Nat.mul_le_mul_right _ hpos_sdiff
        exact lt_of_le_of_lt hle_tot hprod_lt_Q
      have hne_all : ∀ i ≤ W, clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) i ≠ 0 := by
        intro i hiW
        have hpos : 0 < ∏ k ∈ Finset.range i, clBlockAFn ws k := by
          apply Finset.prod_pos; intro k _
          unfold clBlockAFn; split_ifs with hk
          · exact clBlockA_pos _
          · exact Nat.zero_lt_one
        exact clPhaseSeq_ne_zero_of_prod_lt hQ hcop (clBlockAFn ws) i hpos (hprefix_lt_Q i hiW)
      have hOdd_all : ∀ k, Odd (clBlockAFn ws k) := by
        intro k; unfold clBlockAFn; split_ifs with hk
        · exact clBlockA_odd _
        · exact odd_one
      have hAle_all : ∀ k, clBlockAFn ws k ≤ 9 := by
        intro k; unfold clBlockAFn; split_ifs with hk
        · exact clBlockA_le_nine _
        · norm_num
      have hLmax_ok : ∀ a len, a + len ≤ W →
          (∀ k < len, clIsLarge Q (clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) (a + k)) = false) →
          len ≤ L_max := by
        intro a len halen hsm
        cases len with
        | zero => exact Nat.zero_le _
        | succ r =>
          have h4lt := cl_small_run_four_pow_lt hQ a₀ (clBlockAFn ws) hOdd_all hAle_all a (r + 1) (by omega)
            (hne_all a (by omega)) hsm
          simp only [Nat.add_sub_cancel] at h4lt
          have h2lt : 2 ^ (2 * r) < Q := by
            have h4eq : 4 ^ r = 2 ^ (2 * r) := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
            omega
          have h2ltR : (2 : ℝ) ^ ((2 * r : ℕ) : ℝ) < (2 : ℝ) ^ M := by
            rw [Real.rpow_natCast, two_rpow_log2R hQ_posR]
            exact_mod_cast h2lt
          have h2r_lt : ((2 * r : ℕ) : ℝ) < M :=
            (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2ltR
          have hr_lt : (r : ℝ) < M / 2 := by push_cast at h2r_lt; linarith
          have hr_le_fl : r ≤ Nat.floor (M / 2) := Nat.le_floor hr_lt.le
          dsimp [L_max]; omega
      rcases deterministic_two_long_runs
          (fun i => clIsLarge Q (clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) i))
          W B L_max (scaleS M) (scaleH M) hfew hdisj
          (fun j hj => ⟨(hSH j hj).1, by have := (hSH j hj).2; omega⟩)
          hLmax_ok hW_pig with
        ⟨j, hj, a₁, i₁, a₂, hi1_ge, hi1_lt_a2, ha2_W, hgap_le, hsm1, hi1_big, hmin_tau, hsm2⟩
      refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
      set S := scaleS M j
      set d_res := scaleD M j
      set H := scaleH M j
      set tau := a₁ + S - 1
      have hSHj := hSH j hj
      have htau_le_i1 : tau ≤ i₁ := by omega
      have htau_lt_W : tau < W := by omega
      set v := clVal4 (clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) tau)
      by_cases hearly : i₁ - tau < v
      · left
        have hdvd_init : ((4 : ℤ) ^ (i₁ + 1 - tau)) ∣ clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) tau :=
          dvd_trans (pow_dvd_pow (4 : ℤ) (by omega : i₁ + 1 - tau ≤ v)) (clVal4_four_pow_dvd _)
        have hgt := cl_early_exit_prod_gt hQ a₀ (clBlockAFn ws) hAle_all tau (i₁ + 1 - tau) (by omega)
          hdvd_init
          (fun k hk => by
            have hrew : tau + k = a₁ + (S - 1 + k) := by omega
            rw [hrew]; exact hsm1 (S - 1 + k) (by omega))
          (by
            have hrew : tau + (i₁ + 1 - tau) = i₁ + 1 := by omega
            rw [hrew]; exact hi1_big)
        exact ⟨tau, Finset.mem_range.mpr htau_lt_W, i₁ + 1 - tau,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩
      · right
        have hstep1 : ∀ k < i₁ - tau,
            4 * clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) (tau + (k + 1)) =
              (clBlockAFn ws (tau + k) : ℤ) * clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) (tau + k) := by
          intro k hk
          rcases clPhaseSeq_step hQ a₀ (clBlockAFn ws) (tau + k) with ⟨jk, hjk⟩
          have hs1 : |clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) (tau + k)| * (CL_E_INV : ℤ) < (Q : ℤ) := by
            have h := hsm1 (S - 1 + k) (by omega)
            have hrew : a₁ + (S - 1 + k) = tau + k := by omega
            rw [hrew] at h
            simp only [clIsLarge, decide_eq_false_iff_not, not_le] at h; exact h
          have hs2 : |clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) (tau + (k + 1))| * (CL_E_INV : ℤ) < (Q : ℤ) := by
            have h := hsm1 (S - 1 + (k + 1)) (by omega)
            have hrew : a₁ + (S - 1 + (k + 1)) = tau + (k + 1) := by omega
            rw [hrew] at h
            simp only [clIsLarge, decide_eq_false_iff_not, not_le] at h; exact h
          exact (cl_small_run_zero_carry Q _ _ _ jk (hAle_all _)
            (by simpa [Nat.add_assoc] using hjk) hs1 hs2).2
        have hdvd_v := (cl_small_run_four_pow_dvd (i₁ - tau)
          (fun k => clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) (tau + k))
          (fun k => clBlockAFn ws (tau + k))
          (fun k _ => hOdd_all _) hstep1).2
        simp only [Nat.add_zero] at hdvd_v
        have h2le_v2 : 2 * (i₁ - tau) ≤ (clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) tau).natAbs.factorization 2 := by
          have hdvdN : 2 ^ (2 * (i₁ - tau)) ∣ (clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) tau).natAbs := by
            rcases hdvd_v with ⟨q, hq⟩
            refine ⟨q.natAbs, ?_⟩
            have h := congrArg Int.natAbs hq
            have h42 : ((4 : ℤ) ^ (i₁ - tau)).natAbs = 2 ^ (2 * (i₁ - tau)) := by
              rw [Int.natAbs_pow, show (4 : ℤ).natAbs = 2 ^ 2 by decide, ← pow_mul]
            simpa [Int.natAbs_mul, h42] using h
          exact (Nat.prime_two.pow_dvd_iff_le_factorization
            (Int.natAbs_ne_zero.mpr (hne_all tau (by omega)))).mp hdvdN
        have hv_eq : v = i₁ - tau := by
          dsimp only [v] at hearly ⊢; unfold clVal4 at hearly ⊢; omega
        have hd_lt_v : d_res < v := by omega
        set t_res := tau + (v - d_res)
        have ht_res_le_W : t_res ≤ W := by omega
        have ht_res_add : t_res + d_res = i₁ := by omega
        -- Show `clFirstSmallRunEnd S Q inv4Q a₀ (clBlockAFn ws) t_res = some tau`
        have hfirst : clFirstSmallRunEnd S Q inv4Q a₀ (clBlockAFn ws) t_res = some tau := by
          have hnone : ∀ s ≤ tau, clFirstSmallRunEnd S Q inv4Q a₀ (clBlockAFn ws) s = none := by
            intro s hs
            induction s with
            | zero => rfl
            | succ s ih =>
              unfold clFirstSmallRunEnd
              rw [ih (by omega)]
              split_ifs with hc
              · exfalso
                have hlt : s < tau := by omega
                exact hmin_tau s hlt ⟨hc.1, fun k hkS => (hc.2 k hkS).2⟩
              · rfl
          have hsucc : clFirstSmallRunEnd S Q inv4Q a₀ (clBlockAFn ws) (tau + 1) = some tau := by
            unfold clFirstSmallRunEnd
            rw [hnone tau le_rfl]
            have hcond : S - 1 ≤ tau ∧ ∀ k < S,
                clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) (tau - k) ≠ 0 ∧
                clIsLarge Q (clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) (tau - k)) = false := by
              refine ⟨by omega, fun k hk => ⟨hne_all (tau - k) (by omega), ?_⟩⟩
              have hrew : tau - k = a₁ + (S - 1 - k) := by omega
              rw [hrew]; exact hsm1 (S - 1 - k) (by omega)
            rw [if_pos hcond]
          exact clFirstSmallRunEnd_mono S Q inv4Q a₀ (clBlockAFn ws) (by omega) hsucc
        have htr_true : clIsTresPrefix S d_res Q inv4Q a₀ (clBlockTake t_res ht_res_le_W ws) = true := by
          unfold clIsTresPrefix
          rw [clFirstSmallRunEnd_congr (A₂ := clBlockAFn ws) S Q inv4Q a₀ t_res (fun i hi => by
            simp only [clBlockAFn, clBlockTake, hi, show i < W by omega, ↓reduceDIte]), hfirst]
          dsimp only
          rw [clPhaseSeq_congr (A₂ := clBlockAFn ws) inv4Q a₀ tau (fun i hi => by
            simp only [clBlockAFn, clBlockTake, show i < t_res by omega, show i < W by omega, ↓reduceDIte])]
          simp only [decide_eq_true_eq]
          refine ⟨hd_lt_v, by omega, fun r hr => ?_⟩
          rcases Finset.mem_Icc.mp hr with ⟨hru, hrt⟩
          rw [clPhaseSeq_congr (A₂ := clBlockAFn ws) inv4Q a₀ r (fun i hi => by
            simp only [clBlockAFn, clBlockTake, show i < t_res by omega, show i < W by omega, ↓reduceDIte])]
          refine ⟨hne_all r (by omega), ?_⟩
          have hrew : r = a₁ + (r - a₁) := by omega
          rw [hrew]; exact hsm1 (r - a₁) (by omega)
        -- Second long run `[a₂, a₂ + H)` gives `4^(H - 1) ∣ a_{a₂}`
        have hstep2 : ∀ k < H - 1,
            4 * clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) (a₂ + (k + 1)) =
              (clBlockAFn ws (a₂ + k) : ℤ) * clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) (a₂ + k) := by
          intro k hk
          rcases clPhaseSeq_step hQ a₀ (clBlockAFn ws) (a₂ + k) with ⟨jk, hjk⟩
          have hs1 : |clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) (a₂ + k)| * (CL_E_INV : ℤ) < (Q : ℤ) := by
            have h := hsm2 k (by omega)
            simp only [clIsLarge, decide_eq_false_iff_not, not_le] at h; exact h
          have hs2 : |clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) (a₂ + (k + 1))| * (CL_E_INV : ℤ) < (Q : ℤ) := by
            have h := hsm2 (k + 1) (by omega)
            simp only [clIsLarge, decide_eq_false_iff_not, not_le] at h; exact h
          exact (cl_small_run_zero_carry Q _ _ _ jk (hAle_all _)
            (by simpa [Nat.add_assoc] using hjk) hs1 hs2).2
        have hdvd_a2 := (cl_small_run_four_pow_dvd (H - 1)
          (fun k => clPhaseSeq Q inv4Q a₀ (clBlockAFn ws) (a₂ + k))
          (fun k => clBlockAFn ws (a₂ + k))
          (fun k _ => hOdd_all _) hstep2).2
        simp only [Nat.add_zero] at hdvd_a2
        refine ⟨t_res, Finset.mem_range.mpr (by omega), a₂ - i₁,
          Finset.mem_Icc.mpr ⟨by omega, hgap_le⟩, by omega, htr_true, ?_, ?_⟩
        · intro k hk
          have hrew : t_res + k = a₁ + (t_res + k - a₁) := by omega
          rw [hrew]; exact hsm1 (t_res + k - a₁) (by omega)
        · have hrew : t_res + d_res + (a₂ - i₁) = a₂ := by omega
          rwa [hrew]
  have hpt : ∀ ws : Fin W → ClBlock,
      (if clLargePhaseCount W Q inv4Q a₀ (clBlockAFn ws) ≤ B then (1 : ℝ) else 0) ≤
      (if (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ) then (1 : ℝ) else 0) +
      ∑ j ∈ Finset.range (B + 2),
        ((if clEarlyExitEv W (scaleH M j - scaleS M j + 1) ws then (1 : ℝ) else 0) +
         (if clDyadicExitEv W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q a₀ ws then (1 : ℝ) else 0)) := by
    intro ws
    have hterm_nn : ∀ j ∈ Finset.range (B + 2),
        (0 : ℝ) ≤ (if clEarlyExitEv W (scaleH M j - scaleS M j + 1) ws then 1 else 0) +
          (if clDyadicExitEv W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q a₀ ws then 1 else 0) :=
      fun _ _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    have hsum_nn := Finset.sum_nonneg hterm_nn
    have h1nn : (0 : ℝ) ≤ if (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ) then 1 else 0 := by
      split_ifs <;> norm_num
    by_cases hfew : clLargePhaseCount W Q inv4Q a₀ (clBlockAFn ws) ≤ B
    · simp only [hfew, ↓reduceIte]
      rcases hcover ws hfew with h1 | ⟨j, hj, h2 | h3⟩
      · simp only [h1, ↓reduceIte]; linarith
      · have hle_j : (1 : ℝ) ≤
            (if clEarlyExitEv W (scaleH M j - scaleS M j + 1) ws then 1 else 0) +
            (if clDyadicExitEv W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q a₀ ws then 1 else 0) := by
          simp only [h2, ↓reduceIte]; split_ifs <;> norm_num
        linarith [hle_j.trans (Finset.single_le_sum hterm_nn hj)]
      · have hle_j : (1 : ℝ) ≤
            (if clEarlyExitEv W (scaleH M j - scaleS M j + 1) ws then 1 else 0) +
            (if clDyadicExitEv W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q a₀ ws then 1 else 0) := by
          simp only [h3, ↓reduceIte]; split_ifs <;> norm_num
        linarith [hle_j.trans (Finset.single_le_sum hterm_nn hj)]
    · simp only [hfew, ↓reduceIte]; linarith
  have h1 := clBlockExpect_mono hpt
  have hswap :
      clBlockExpect W (fun ws =>
        (if (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ) then (1 : ℝ) else 0) +
        ∑ j ∈ Finset.range (B + 2),
          ((if clEarlyExitEv W (scaleH M j - scaleS M j + 1) ws then (1 : ℝ) else 0) +
           (if clDyadicExitEv W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q a₀ ws then (1 : ℝ) else 0))) =
      clBlockProb W (fun ws => (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ)) +
      ∑ j ∈ Finset.range (B + 2),
        (clBlockProb W (clEarlyExitEv W (scaleH M j - scaleS M j + 1)) +
         clBlockProb W (clDyadicExitEv W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q a₀)) := by
    unfold clBlockProb clBlockExpect
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_add_distrib, mul_add]
  unfold clBlockProb at *
  rw [hswap] at h1
  refine le_trans h1 (add_le_add
    (cl_window_prod_exceed_le W M hM_pos.le h2W_lo h2W_hi)
    (Finset.sum_le_sum (fun j hj => ?_)))
  have hj' : j < B + 2 := Finset.mem_range.mp hj
  exact add_le_add
    (cl_early_exit_union_bound W (scaleH M j - scaleS M j + 1) (by omega))
    (cl_dyadic_exit_bound W (scaleS M j) (scaleD M j) (scaleH M j) (scaleG B M j) Q
      hQ a₀ (hH_gap j hj'))

set_option maxHeartbeats 400000 in
/-- **Lemma 2.4 (Many large prephases per window):**
    For every `B : ℕ` and `ε > 0`, there exists `M₀ > 0` such that for every odd `Q` with
    `log₂ Q ≥ M₀` and every `a₀ : ℤ` coprime to `Q`,
    `Pr(clLargePhaseCount (clWindowLen (log₂ Q)) Q (inv4Mod Q) a₀ ≤ B) ≤ ε`. -/
theorem cl_many_large_prephases (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ (Q : ℕ), Odd Q → M₀ ≤ log2R (Q : ℝ) →
        ∀ a₀ : ℤ, Nat.Coprime a₀.natAbs Q →
          clBlockProb (clWindowLen (log2R (Q : ℝ)))
            (fun ws => clLargePhaseCount (clWindowLen (log2R (Q : ℝ))) Q (inv4Mod Q) a₀ (clBlockAFn ws) ≤ B) ≤ ε := by
  classical
  let Kexp : ℕ := 2 * 25 ^ (B + 2) + 1
  let Cdyad : ℝ := ((B : ℝ) + 2) * (18 * ((B : ℝ) + 1) ^ 2 + 9 * ((B : ℝ) + 1))
  let Y₀ : ℝ := max (max 100 (9000 * ((B : ℝ) + 2)))
    (max (max (100 * (Kexp : ℝ)) (3000 / ε))
      (max (3 * Cdyad / ε) (3 * ((B : ℝ) + 2) / ε)))
  have hY0_ge100 : 100 ≤ Y₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hY0_pos : 0 < Y₀ := by linarith
  let M₀ : ℝ := Y₀ ^ (25 ^ (B + 2))
  have hM0_pos : 0 < M₀ := pow_pos hY0_pos _
  refine ⟨M₀, hM0_pos, ?_⟩
  intro Q hQ hM_ge a₀ hcop
  set M : ℝ := log2R (Q : ℝ)
  set W : ℕ := clWindowLen M
  have hM_ge_Y0 : Y₀ ≤ M := by
    have hpow : Y₀ ≤ Y₀ ^ (25 ^ (B + 2)) := by
      have hexp : 1 ≤ 25 ^ (B + 2) := Nat.one_le_pow _ _ (by omega)
      calc Y₀ = Y₀ ^ 1 := (pow_one Y₀).symm
        _ ≤ Y₀ ^ (25 ^ (B + 2)) := pow_le_pow_right₀ (by linarith) hexp
    exact hpow.trans hM_ge
  have hM_ge100 : 100 ≤ M := hY0_ge100.trans hM_ge_Y0
  have hM_ge1 : 1 ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  have hy_ge : ∀ j < B + 2, Y₀ ≤ M ^ scaleExp j := by
    intro j hj
    have hexp_ge : scaleExp (B + 1) ≤ scaleExp j := by
      unfold scaleExp
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hY_eq : Y₀ = M₀ ^ scaleExp (B + 1) := by
      dsimp [M₀, scaleExp]
      rw [← Real.rpow_natCast Y₀, ← Real.rpow_mul hY0_pos.le]
      have hne : ((25 : ℝ) ^ (B + 2)) ≠ 0 := by positivity
      have hmul : ((25 ^ (B + 2) : ℕ) : ℝ) * (1 / (25 : ℝ) ^ (B + 2)) = 1 := by
        push_cast; field_simp [hne]
      rw [hmul, Real.rpow_one]
    calc
      Y₀ = M₀ ^ scaleExp (B + 1) := hY_eq
      _ ≤ M ^ scaleExp (B + 1) := Real.rpow_le_rpow hM0_pos.le hM_ge (by unfold scaleExp; positivity)
      _ ≤ M ^ scaleExp j := Real.rpow_le_rpow_of_exponent_le hM_ge1 hexp_ge
  have hy_pow_M : ∀ j : ℕ, (M ^ scaleExp j) ^ (25 ^ (j + 1)) = M := by
    intro j
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
    unfold scaleExp
    have hne : ((25 : ℝ) ^ (j + 1)) ≠ 0 := by positivity
    have hmul : (1 / (25 : ℝ) ^ (j + 1)) * ((25 ^ (j + 1) : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [hne]
    rw [hmul, Real.rpow_one]
  have hW_lt : (W : ℝ) < (1002 / 1000 : ℝ) * M / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hW_ge : (1002 / 1000 : ℝ) * M / 2 ≤ (W : ℝ) := Nat.le_ceil _
  have hM_ge3000 : 3000 ≤ M := by
    have : 9000 * ((B : ℝ) + 2) ≤ Y₀ := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have h2W_lo : M ≤ 2 * (W : ℝ) := by linarith
  have h2W_hi : 2 * (W : ℝ) ≤ (1005 / 1000 : ℝ) * M := by linarith
  have hW_le_M : (W : ℝ) ≤ M := by linarith
  have hdisj : ∀ j < B + 1, scaleH M (j + 1) ≤ scaleS M j := by
    intro j hj
    unfold scaleH scaleS
    set y := M ^ scaleExp j
    have hy100 : 100 ≤ y := hY0_ge100.trans (hy_ge j (by omega))
    have hrew : M ^ (20 * scaleExp (j + 1)) = y ^ ((4 : ℝ) / 5) := by
      dsimp [y, scaleExp]
      rw [← Real.rpow_mul hM_pos.le]
      congr 1; rw [pow_succ]; ring
    rw [hrew]
    have hle_y : y ^ ((4 : ℝ) / 5) + 1 ≤ y := by
      set z := y ^ ((1 : ℝ) / 5)
      have hz_nn : 0 ≤ z := Real.rpow_nonneg (by linarith) _
      have hz5 : z ^ 5 = y := by
        dsimp [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      have hz4 : z ^ 4 = y ^ ((4 : ℝ) / 5) := by
        dsimp [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      have hz_ge2 : 2 ≤ z := by
        by_contra hlt; push Not at hlt
        have hlt5 : z ^ 5 < 2 ^ 5 := pow_lt_pow_left₀ hlt hz_nn (by omega)
        norm_num at hlt5; linarith
      rw [← hz4, ← hz5]
      have hz4_ge : 16 ≤ z ^ 4 := calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ z ^ 4 := pow_le_pow_left₀ (by norm_num) hz_ge2 4
      have hz5_ge : 2 * z ^ 4 ≤ z ^ 5 := calc 2 * z ^ 4 ≤ z * z ^ 4 := mul_le_mul_of_nonneg_right hz_ge2 (by positivity)
        _ = z ^ 5 := by ring
      linarith
    have hceil_lt : (Nat.ceil (y ^ ((4 : ℝ) / 5)) : ℝ) < y ^ ((4 : ℝ) / 5) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
    have hlt_S : (Nat.ceil (y ^ ((4 : ℝ) / 5)) : ℝ) < (Nat.ceil y : ℝ) :=
      lt_of_lt_of_le (hceil_lt.trans_le hle_y) (Nat.le_ceil y)
    exact Nat.le_of_lt (by exact_mod_cast hlt_S)
  have hSH : ∀ j < B + 2, 1 ≤ scaleS M j ∧ scaleS M j + 2 * scaleD M j + 2 < scaleH M j := by
    intro j hj
    set y := M ^ scaleExp j
    have hy100 : 100 ≤ y := hY0_ge100.trans (hy_ge j hj)
    have h10 : M ^ (10 * scaleExp j) = y ^ 10 := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, mul_comm]; norm_num
    have h20 : M ^ (20 * scaleExp j) = y ^ 20 := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, mul_comm]; norm_num
    have hS_lt : (scaleS M j : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
    have hS_ge1 : 1 ≤ scaleS M j := by
      have : (1 : ℝ) ≤ (scaleS M j : ℝ) := (by linarith : (1 : ℝ) ≤ y).trans (Nat.le_ceil y)
      exact_mod_cast this
    have hD_le : (scaleD M j : ℝ) ≤ y ^ 10 := by
      unfold scaleD; rw [h10]; exact Nat.floor_le (by positivity)
    have hH_ge : y ^ 20 ≤ (scaleH M j : ℝ) := by
      unfold scaleH; rw [h20]; exact Nat.le_ceil _
    have hgapR : (scaleS M j : ℝ) + 2 * (scaleD M j : ℝ) + 2 < (scaleH M j : ℝ) := by
      have hy10_ge : 100 ≤ y ^ 10 := calc (100 : ℝ) ≤ y := hy100
        _ = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ 10 := pow_le_pow_right₀ (by linarith) (by omega)
      have hy_le10 : y ≤ y ^ 10 := calc y = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ 10 := pow_le_pow_right₀ (by linarith) (by omega)
      have h100y10 : 100 * y ^ 10 ≤ y ^ 20 := by
        calc
          100 * y ^ 10 ≤ y ^ 10 * y ^ 10 := mul_le_mul_of_nonneg_right hy10_ge (by positivity)
          _ = y ^ 20 := by ring
      linarith
    exact ⟨hS_ge1, by exact_mod_cast hgapR⟩
  have hH_gap : ∀ j < B + 2, 2 * 9 ^ (scaleG B M j + scaleD M j) < 4 ^ (scaleH M j - 1) := by
    intro j hj
    set y := M ^ scaleExp j
    have hyY0 : Y₀ ≤ y := hy_ge j hj
    have hy100 : 100 ≤ y := hY0_ge100.trans hyY0
    have hyB : 9000 * ((B : ℝ) + 2) ≤ y :=
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hyY0
    have h10 : M ^ (10 * scaleExp j) = y ^ 10 := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, mul_comm]; norm_num
    have h20 : M ^ (20 * scaleExp j) = y ^ 20 := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, mul_comm]; norm_num
    have hS_lt : (scaleS M j : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
    have hD_le : (scaleD M j : ℝ) ≤ y ^ 10 := by unfold scaleD; rw [h10]; exact Nat.floor_le (by positivity)
    have hH_ge : y ^ 20 ≤ (scaleH M j : ℝ) := by unfold scaleH; rw [h20]; exact Nat.le_ceil _
    have hG_le : (scaleG B M j : ℝ) ≤ y ^ 2 := by
      unfold scaleG; push_cast
      have hB_le : ((B : ℝ) + 1) * (scaleS M j : ℝ) ≤ ((B : ℝ) + 1) * (y + 1) :=
        mul_le_mul_of_nonneg_left hS_lt.le (by positivity)
      have hB1 : ((B : ℝ) + 1) * (y + 1) ≤ (y / 10) * (2 * y) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have hy_sq : y ≤ y ^ 2 := calc y = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ 2 := pow_le_pow_right₀ (by linarith) (by omega)
      have hmul_sq : (y / 10) * (2 * y) = (1 / 5 : ℝ) * y ^ 2 := by ring
      linarith
    have hexpR : 2 * ((scaleG B M j : ℝ) + (scaleD M j : ℝ)) + 2 < (scaleH M j : ℝ) := by
      have hy10_ge : y ^ 2 ≤ y ^ 10 := pow_le_pow_right₀ (by linarith) (by omega)
      have hy10_100 : 100 ≤ y ^ 10 := calc (100 : ℝ) ≤ y := hy100
        _ = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ 10 := pow_le_pow_right₀ (by linarith) (by omega)
      have h100y10 : 100 * y ^ 10 ≤ y ^ 20 := by
        calc
          100 * y ^ 10 ≤ y ^ 10 * y ^ 10 := mul_le_mul_of_nonneg_right hy10_100 (by positivity)
          _ = y ^ 20 := by ring
      linarith
    have hexpN : 2 * (scaleG B M j + scaleD M j) + 1 < scaleH M j - 1 := by
      have h1 : 2 * (scaleG B M j + scaleD M j) + 2 < scaleH M j := by exact_mod_cast hexpR
      omega
    calc
      2 * 9 ^ (scaleG B M j + scaleD M j)
          ≤ 4 * (4 ^ 2) ^ (scaleG B M j + scaleD M j) :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by norm_num : 9 ≤ 4 ^ 2) _)
      _ = 4 ^ (2 * (scaleG B M j + scaleD M j) + 1) := by rw [← pow_mul, pow_succ']
      _ < 4 ^ (scaleH M j - 1) := Nat.pow_lt_pow_right (by omega) hexpN
  set L_max : ℕ := Nat.floor (M / 2) + 1
  have hW_pig : L_max + (B + 1) * scaleS M 0 + B < W := by
    set y0 := M ^ scaleExp 0
    have hy0_Y0 : Y₀ ≤ y0 := hy_ge 0 (by omega)
    have hy0_B : 9000 * ((B : ℝ) + 2) ≤ y0 :=
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hy0_Y0
    have hy0_100 : 100 ≤ y0 := hY0_ge100.trans hy0_Y0
    have hM_eq : y0 ^ 25 = M := by simpa using hy_pow_M 0
    have hS0_lt : (scaleS M 0 : ℝ) < y0 + 1 := Nat.ceil_lt_add_one (by linarith)
    have hLmax_le : (L_max : ℝ) ≤ M / 2 + 1 := by
      dsimp [L_max]; push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ M / 2)]
    have hy0_25 : 100 * y0 ^ 2 ≤ M := by
      rw [← hM_eq]
      calc 100 * y0 ^ 2 ≤ y0 * y0 ^ 2 := mul_le_mul_of_nonneg_right hy0_100 (by positivity)
        _ = y0 ^ 3 := by ring
        _ ≤ y0 ^ 25 := pow_le_pow_right₀ (by linarith) (by omega)
    have hBS0 : ((B : ℝ) + 1) * (scaleS M 0 : ℝ) ≤ (1 / 450000 : ℝ) * M := by
      have h1 : ((B : ℝ) + 1) * (scaleS M 0 : ℝ) ≤ (y0 / 9000) * (2 * y0) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have h2 : (y0 / 9000) * (2 * y0) = (1 / 4500 : ℝ) * y0 ^ 2 := by ring
      linarith
    have hB_le_M : (B : ℝ) ≤ (1 / 900000 : ℝ) * M := by
      have hy0_le_M : 100 * y0 ≤ M := by
        have h1 : y0 ≤ y0 ^ 2 := calc y0 = y0 ^ 1 := (pow_one y0).symm
          _ ≤ y0 ^ 2 := pow_le_pow_right₀ (by linarith) (by omega)
        linarith
      linarith
    have hW_big : 1000000 ≤ M := by
      have h10000 : (10000 : ℝ) ≤ y0 ^ 2 := calc (10000 : ℝ) = 100 ^ 2 := by norm_num
        _ ≤ y0 ^ 2 := pow_le_pow_left₀ (by norm_num) hy0_100 2
      linarith
    have hltR : (L_max : ℝ) + ((B : ℝ) + 1) * (scaleS M 0 : ℝ) + (B : ℝ) < (W : ℝ) := by linarith
    exact_mod_cast hltR
  have hunion := cl_many_large_prephases_union_bound B W Q hQ a₀ hcop hM_pos h2W_lo h2W_hi
    hdisj hSH hH_gap hW_pig
  -- Bound the three contributions each by `ε / 3`!
  have hterm1 : (2 : ℝ) ^ (-(44 / 1000 : ℝ) * M) ≤ ε / 3 := by
    have hM_big : 3000 / ε ≤ M :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hM_ge_Y0)
    set n := Nat.floor ((44 / 1000 : ℝ) * M)
    have hn_ge : (1 / 1000 : ℝ) * M ≤ (n : ℝ) := by
      have h1 : (44 / 1000 : ℝ) * M - 1 < (n : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hpow_ge : (1 / 1000 : ℝ) * M ≤ (2 : ℝ) ^ ((44 / 1000 : ℝ) * M) := by
      have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((44 / 1000 : ℝ) * M) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
      exact hn_ge.trans (h1.trans h2)
    have hinv_le : (2 : ℝ) ^ (-(44 / 1000 : ℝ) * M) ≤ 1000 / M := by
      have hneg : -(44 / 1000 : ℝ) * M = -((44 / 1000 : ℝ) * M) := by ring
      rw [hneg, Real.rpow_neg (by norm_num), inv_eq_one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _) hM_pos]
      linarith
    have h1000_le : 1000 / M ≤ ε / 3 := by
      rw [div_le_iff₀ hM_pos]
      have h2 := (div_le_iff₀ hε).mp hM_big
      linarith
    exact hinv_le.trans h1000_le
  have hterm_scale : ∀ j ∈ Finset.range (B + 2),
      (W : ℝ) ^ 2 * (966 / 1000 : ℝ) ^ (2 * (scaleH M j - scaleS M j + 1)) +
      (2 * (scaleG B M j : ℝ) ^ 2 + 3 * (scaleG B M j : ℝ)) /
        Real.sqrt (2 * (scaleD M j : ℝ) + 1) ≤
      (1 / Y₀) + (Cdyad / ((B : ℝ) + 2)) / Y₀ := by
    intro j hj
    have hj' : j < B + 2 := Finset.mem_range.mp hj
    set y := M ^ scaleExp j
    have hyY0 : Y₀ ≤ y := hy_ge j hj'
    have hy100 : 100 ≤ y := hY0_ge100.trans hyY0
    have hy_pos : 0 < y := by linarith
    have h10 : M ^ (10 * scaleExp j) = y ^ 10 := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, mul_comm]; norm_num
    have h20 : M ^ (20 * scaleExp j) = y ^ 20 := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, mul_comm]; norm_num
    have hS_lt : (scaleS M j : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
    have hH_ge : y ^ 20 ≤ (scaleH M j : ℝ) := by unfold scaleH; rw [h20]; exact Nat.le_ceil _
    have hslope_le :
        (W : ℝ) ^ 2 * (966 / 1000 : ℝ) ^ (2 * (scaleH M j - scaleS M j + 1)) ≤ 1 / Y₀ := by
      set n := scaleH M j - scaleS M j + 1
      have hlam2 : (966 / 1000 : ℝ) ^ 2 ≤ 94 / 100 := by norm_num
      have hK_le_y : 100 * (Kexp : ℝ) ≤ y :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hyY0)
      have hn_ge : (Kexp : ℝ) * (20 * y) ≤ (n : ℝ) := by
        have h1 : (scaleH M j : ℝ) - (scaleS M j : ℝ) ≤ (n : ℝ) := by
          dsimp [n]
          have hSHj := (hSH j hj').2
          have hsub : ((scaleH M j - scaleS M j : ℕ) : ℝ) = (scaleH M j : ℝ) - (scaleS M j : ℝ) :=
            Nat.cast_sub (by omega)
          push_cast; linarith
        have hy20_big : (Kexp : ℝ) * (20 * y) + (y + 1) ≤ y ^ 20 := by
          have h100y2 : 100 * y ^ 2 ≤ y ^ 20 := calc
            100 * y ^ 2 ≤ y * y ^ 2 := mul_le_mul_of_nonneg_right hy100 (by positivity)
            _ = y ^ 3 := by ring
            _ ≤ y ^ 20 := pow_le_pow_right₀ (by linarith) (by omega)
          have hKy : (Kexp : ℝ) * (20 * y) ≤ (y / 100) * (20 * y) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have h1 : (y / 100) * (20 * y) = (20 / 100 : ℝ) * y ^ 2 := by ring
          have hy_le_sq : y ≤ y ^ 2 := calc y = y ^ 1 := (pow_one y).symm
            _ ≤ y ^ 2 := pow_le_pow_right₀ (by linarith) (by omega)
          have hy2_ge100 : 100 ≤ y ^ 2 := by linarith
          linarith
        linarith
      set m := n / Kexp
      have hK_pos : 0 < Kexp := by dsimp [Kexp]; positivity
      have hm_ge : 19 * y ≤ (m : ℝ) := by
        have hdiv : (n : ℝ) / (Kexp : ℝ) - 1 < (m : ℝ) := by
          have hq : Kexp * m + Kexp > n := by
            change n < Kexp * (n / Kexp) + Kexp
            rw [mul_comm]; exact Nat.lt_div_mul_add hK_pos
          have hqR : (Kexp : ℝ) * (m : ℝ) + (Kexp : ℝ) > (n : ℝ) := by exact_mod_cast hq
          have hK_posR : (0 : ℝ) < (Kexp : ℝ) := Nat.cast_pos.mpr hK_pos
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_posR]; linarith
        have h20 : 20 * y ≤ (n : ℝ) / (Kexp : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hK_pos)]; linarith
        linarith
      have hbern : y ≤ ((100 / 94 : ℝ)) ^ m := by
        have h10094 : (100 / 94 : ℝ) = 1 + 6 / 94 := by norm_num
        rw [h10094]
        have hb := one_add_mul_le_pow (by norm_num : (0 : ℝ) ≤ 6 / 94) m
        linarith
      have hpow_ge : y ^ Kexp ≤ (100 / 94 : ℝ) ^ n := by
        have hKm_le : Kexp * m ≤ n := Nat.mul_div_le n Kexp
        calc
          y ^ Kexp ≤ ((100 / 94 : ℝ) ^ m) ^ Kexp := pow_le_pow_left₀ hy_pos.le hbern Kexp
          _ = (100 / 94 : ℝ) ^ (Kexp * m) := by rw [← pow_mul, mul_comm]
          _ ≤ (100 / 94 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hKm_le
      have hdecay : (966 / 1000 : ℝ) ^ (2 * n) ≤ 1 / y ^ Kexp := by
        have h1 : (966 / 1000 : ℝ) ^ (2 * n) ≤ (94 / 100 : ℝ) ^ n := by
          rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hlam2 n
        have h2 : (94 / 100 : ℝ) ^ n ≤ 1 / y ^ Kexp := by
          rw [le_div_iff₀ (pow_pos hy_pos Kexp)]
          have hinv100 : (94 / 100 : ℝ) ^ n * (100 / 94 : ℝ) ^ n = 1 := by
            rw [← mul_pow]; norm_num
          have hmul := mul_le_mul_of_nonneg_left hpow_ge (by positivity : (0 : ℝ) ≤ (94 / 100 : ℝ) ^ n)
          linarith
        exact h1.trans h2
      have hW2_le : (W : ℝ) ^ 2 ≤ y ^ (2 * 25 ^ (B + 2)) := by
        have hM_le : M ≤ y ^ (25 ^ (B + 2)) := by
          rw [← hy_pow_M j]
          exact pow_le_pow_right₀ (by linarith) (Nat.pow_le_pow_right (by omega) (by omega))
        calc
          (W : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg W) hW_le_M 2
          _ ≤ (y ^ (25 ^ (B + 2))) ^ 2 := pow_le_pow_left₀ hM_pos.le hM_le 2
          _ = y ^ (2 * 25 ^ (B + 2)) := by rw [← pow_mul, mul_comm]
      calc
        (W : ℝ) ^ 2 * (966 / 1000 : ℝ) ^ (2 * n)
            ≤ y ^ (2 * 25 ^ (B + 2)) * (1 / y ^ Kexp) :=
              mul_le_mul hW2_le hdecay (by positivity) (by positivity)
        _ = 1 / y := by
              dsimp [Kexp]
              have hne : y ^ (2 * 25 ^ (B + 2)) ≠ 0 := (pow_pos hy_pos _).ne'
              rw [pow_succ y (2 * 25 ^ (B + 2))]
              field_simp [hne, hy_pos.ne']
        _ ≤ 1 / Y₀ := div_le_div_of_nonneg_left (by norm_num) hY0_pos hyY0
    have hdyad_le :
        (2 * (scaleG B M j : ℝ) ^ 2 + 3 * (scaleG B M j : ℝ)) /
          Real.sqrt (2 * (scaleD M j : ℝ) + 1) ≤
        (Cdyad / ((B : ℝ) + 2)) / Y₀ := by
      have hG_le : (scaleG B M j : ℝ) ≤ 3 * ((B : ℝ) + 1) * y := by
        unfold scaleG; push_cast
        have h1 : ((B : ℝ) + 1) * (scaleS M j : ℝ) ≤ ((B : ℝ) + 1) * (2 * y) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : ((B : ℝ) + 1) * 1 ≤ ((B : ℝ) + 1) * y :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hnum_le : 2 * (scaleG B M j : ℝ) ^ 2 + 3 * (scaleG B M j : ℝ) ≤
          (18 * ((B : ℝ) + 1) ^ 2 + 9 * ((B : ℝ) + 1)) * y ^ 2 := by
        have hG2 : (scaleG B M j : ℝ) ^ 2 ≤ (3 * ((B : ℝ) + 1) * y) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hG_le 2
        have hy_le_y2 : y ≤ y ^ 2 := calc y = y ^ 1 := (pow_one y).symm
          _ ≤ y ^ 2 := pow_le_pow_right₀ (by linarith) (by omega)
        have h3G : 3 * (scaleG B M j : ℝ) ≤ 9 * ((B : ℝ) + 1) * y ^ 2 := by
          have : 3 * (3 * ((B : ℝ) + 1) * y) ≤ 9 * ((B : ℝ) + 1) * y ^ 2 := by
            have := mul_le_mul_of_nonneg_left hy_le_y2 (by positivity : (0 : ℝ) ≤ 9 * ((B : ℝ) + 1))
            linarith
          linarith
        nlinarith
      have hsqrt_ge : y ^ 5 ≤ Real.sqrt (2 * (scaleD M j : ℝ) + 1) := by
        have hfl : y ^ 10 < (scaleD M j : ℝ) + 1 := by
          unfold scaleD; rw [h10]; exact Nat.lt_floor_add_one _
        have hsq : (y ^ 5) ^ 2 = y ^ 10 := by ring
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ y ^ 5), hsq]
        exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (scaleD M j)])
      have hy3_ge : y ≤ y ^ 3 := calc y = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
      calc
        (2 * (scaleG B M j : ℝ) ^ 2 + 3 * (scaleG B M j : ℝ)) /
            Real.sqrt (2 * (scaleD M j : ℝ) + 1)
            ≤ ((18 * ((B : ℝ) + 1) ^ 2 + 9 * ((B : ℝ) + 1)) * y ^ 2) / y ^ 5 :=
              div_le_div₀ (by positivity) hnum_le (pow_pos hy_pos 5) hsqrt_ge
        _ = (Cdyad / ((B : ℝ) + 2)) / y ^ 3 := by
              dsimp [Cdyad]
              have hB2 : ((B : ℝ) + 2) ≠ 0 := by positivity
              field_simp [hB2, hy_pos.ne']
        _ ≤ (Cdyad / ((B : ℝ) + 2)) / y :=
              div_le_div_of_nonneg_left (by dsimp [Cdyad]; positivity) hy_pos hy3_ge
        _ ≤ (Cdyad / ((B : ℝ) + 2)) / Y₀ :=
              div_le_div_of_nonneg_left (by dsimp [Cdyad]; positivity) hY0_pos hyY0
    exact add_le_add hslope_le hdyad_le
  have hsum_scales :
      (∑ j ∈ Finset.range (B + 2),
        ((W : ℝ) ^ 2 * (966 / 1000 : ℝ) ^ (2 * (scaleH M j - scaleS M j + 1)) +
         (2 * (scaleG B M j : ℝ) ^ 2 + 3 * (scaleG B M j : ℝ)) /
            Real.sqrt (2 * (scaleD M j : ℝ) + 1))) ≤
      ε / 3 + ε / 3 := by
    have h1 := Finset.sum_le_sum hterm_scale
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hB2_pos : (0 : ℝ) < (B : ℝ) + 2 := by positivity
    have hrew : ((B + 2 : ℕ) : ℝ) * (1 / Y₀ + (Cdyad / ((B : ℝ) + 2)) / Y₀) =
        ((B : ℝ) + 2) / Y₀ + Cdyad / Y₀ := by
      push_cast; field_simp [hB2_pos.ne']
    rw [hrew] at h1
    have hY_slope : 3 * ((B : ℝ) + 2) / ε ≤ Y₀ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hY_dyad : 3 * Cdyad / ε ≤ Y₀ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hs1 : ((B : ℝ) + 2) / Y₀ ≤ ε / 3 := by
      rw [div_le_iff₀ hY0_pos]
      have h := (div_le_iff₀ hε).mp hY_slope
      linarith
    have hs2 : Cdyad / Y₀ ≤ ε / 3 := by
      rw [div_le_iff₀ hY0_pos]
      have h := (div_le_iff₀ hε).mp hY_dyad
      linarith
    linarith
  linarith

/-- Martingale supermartingale bound: `E[(1 - clKappa)^(-N_W) * ∏_{i < W} clPhi (a_i / Q) A_i] ≤ 1`. -/
lemma cl_window_martingale_le_one (W Q : ℕ) (hQ : Odd Q) (a₀ : ℤ) :
    clBlockExpect W (fun ws =>
      (1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) *
        ∏ i : Fin W, clPhi ((clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1 : ℝ) / (Q : ℝ))
          (clBlockA (ws i))) ≤ 1 := by
  have h1mk_pos : 0 < 1 - clKappa := by linarith [clKappa_lt_one]
  induction W generalizing a₀ with
  | zero =>
    simp [clBlockExpect, clLargePhaseCount]
  | succ W ih =>
    have hcast : 1 + W = W + 1 := by omega
    rw [clBlockExpect_cast hcast, clBlockExpect_split 1 W]
    -- Peel off the first block `b = w₁ 0`; `a₀` is fixed!
    have hstep0 : ∀ w₁ : Fin 1 → ClBlock,
        clBlockExpect W (fun w₂ =>
          let ws := clBlockCast hcast ((clBlockSplitEquiv 1 W).symm (w₁, w₂))
          (1 - clKappa)⁻¹ ^ clLargePhaseCount (W + 1) Q (inv4Mod Q) a₀ (clBlockAFn ws) *
            ∏ i : Fin (W + 1), clPhi ((clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1 : ℝ) / (Q : ℝ))
              (clBlockA (ws i))) ≤
        (if clIsLarge Q (centerMod Q a₀) = true then (1 - clKappa)⁻¹ else 1) *
          clPhi ((centerMod Q a₀ : ℝ) / (Q : ℝ)) (clBlockA (w₁ 0)) := by
      intro w₁
      set a₁ : ℤ := centerMod Q (inv4Mod Q * (clBlockA (w₁ 0) : ℤ) * centerMod Q a₀)
      have heq_fn : ∀ w₂ : Fin W → ClBlock,
          let ws := clBlockCast hcast ((clBlockSplitEquiv 1 W).symm (w₁, w₂))
          (1 - clKappa)⁻¹ ^ clLargePhaseCount (W + 1) Q (inv4Mod Q) a₀ (clBlockAFn ws) *
            ∏ i : Fin (W + 1), clPhi ((clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1 : ℝ) / (Q : ℝ))
              (clBlockA (ws i)) =
          ((if clIsLarge Q (centerMod Q a₀) = true then (1 - clKappa)⁻¹ else 1) *
            clPhi ((centerMod Q a₀ : ℝ) / (Q : ℝ)) (clBlockA (w₁ 0))) *
          ((1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₁ (clBlockAFn w₂) *
            ∏ i : Fin W, clPhi ((clPhaseSeq Q (inv4Mod Q) a₁ (clBlockAFn w₂) i.1 : ℝ) / (Q : ℝ))
              (clBlockA (w₂ i))) := by
        intro w₂
        set ws := clBlockCast hcast ((clBlockSplitEquiv 1 W).symm (w₁, w₂))
        have hws0 : ws 0 = w₁ 0 := by simp [ws, clBlockCast, clBlockSplitEquiv]
        have hws_succ : ∀ i : Fin W, ws i.succ = w₂ i := by
          intro i; simp [ws, clBlockCast, clBlockSplitEquiv]
        have hphase0 : clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) 0 = centerMod Q a₀ := rfl
        have hphase_succ : ∀ k : ℕ,
            clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) (k + 1) =
              clPhaseSeq Q (inv4Mod Q) a₁ (clBlockAFn w₂) k := by
          intro k
          induction k with
          | zero =>
            simp only [clPhaseSeq, clBlockAFn, show 0 < W + 1 by omega, ↓reduceDIte]
            have h0 : ws ⟨0, by omega⟩ = w₁ 0 := hws0
            rw [h0]; dsimp only [a₁]
            rw [centerMod_idem hQ]
            congr 1; ring
          | succ k ihk =>
            conv_lhs => rw [clPhaseSeq]
            conv_rhs => rw [clPhaseSeq]
            rw [ihk]
            by_cases hkW : k < W
            · have hAeq : clBlockAFn ws (k + 1) = clBlockAFn w₂ k := by
                simp only [clBlockAFn, show k + 1 < W + 1 by omega, hkW, ↓reduceDIte]
                exact congrArg clBlockA (hws_succ ⟨k, hkW⟩)
              rw [hAeq]
            · have hAeq : clBlockAFn ws (k + 1) = clBlockAFn w₂ k := by
                simp only [clBlockAFn, show ¬ (k + 1 < W + 1) by omega, hkW, ↓reduceDIte]
              rw [hAeq]
        have hcount : clLargePhaseCount (W + 1) Q (inv4Mod Q) a₀ (clBlockAFn ws) =
            (if clIsLarge Q (centerMod Q a₀) = true then 1 else 0) +
              clLargePhaseCount W Q (inv4Mod Q) a₁ (clBlockAFn w₂) := by
          unfold clLargePhaseCount
          rw [Finset.range_add_one', Finset.filter_insert]
          have h0_not : 0 ∉ (Finset.range W).map ⟨Nat.succ, Nat.succ_injective⟩ := by simp
          have hmap : ((Finset.range W).map ⟨Nat.succ, Nat.succ_injective⟩).filter
                (fun i => clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i) = true) =
              ((Finset.range W).filter
                (fun i => clIsLarge Q (clPhaseSeq Q (inv4Mod Q) a₁ (clBlockAFn w₂) i) = true)).map
                ⟨Nat.succ, Nat.succ_injective⟩ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨⟨k, hk, rfl⟩, hlg⟩; exact ⟨k, ⟨hk, by rwa [← hphase_succ k]⟩, rfl⟩
            · rintro ⟨k, ⟨hk, hlg⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, by rwa [hphase_succ k]⟩
          rw [hphase0]
          split_ifs with h0
          · rw [Finset.card_insert_of_notMem (fun hm => h0_not (Finset.mem_of_mem_filter _ hm)),
              hmap, Finset.card_map]; omega
          · rw [hmap, Finset.card_map, zero_add]
        have hprod : (∏ i : Fin (W + 1),
            clPhi ((clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1 : ℝ) / (Q : ℝ)) (clBlockA (ws i))) =
            clPhi ((centerMod Q a₀ : ℝ) / (Q : ℝ)) (clBlockA (w₁ 0)) *
              ∏ i : Fin W, clPhi ((clPhaseSeq Q (inv4Mod Q) a₁ (clBlockAFn w₂) i.1 : ℝ) / (Q : ℝ))
                (clBlockA (w₂ i)) := by
          rw [Fin.prod_univ_succ, hws0]
          congr 1
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [hws_succ i, show (i.succ : ℕ) = i.1 + 1 from rfl, hphase_succ i.1]
        dsimp only
        rw [hcount, hprod, pow_add]
        split_ifs <;> simp <;> ring
      simp_rw [heq_fn]
      unfold clBlockExpect
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((1 / (4 : ℝ) ^ W)), mul_assoc]
      have hfactor_nn : 0 ≤ (if clIsLarge Q (centerMod Q a₀) = true then (1 - clKappa)⁻¹ else 1) *
          clPhi ((centerMod Q a₀ : ℝ) / (Q : ℝ)) (clBlockA (w₁ 0)) :=
        mul_nonneg (by split_ifs <;> positivity) (clPhi_nonneg _ _)
      have hih := ih a₁
      unfold clBlockExpect at hih
      calc
        _ ≤ ((if clIsLarge Q (centerMod Q a₀) = true then (1 - clKappa)⁻¹ else 1) *
              clPhi ((centerMod Q a₀ : ℝ) / (Q : ℝ)) (clBlockA (w₁ 0))) * 1 :=
            mul_le_mul_of_nonneg_left hih hfactor_nn
        _ = _ := mul_one _
    refine le_trans (clBlockExpect_mono hstep0) ?_
    unfold clBlockExpect
    rw [pow_one, ← Finset.mul_sum]
    have hsum_fin1 :
        ∑ w₁ : Fin 1 → ClBlock, clPhi ((centerMod Q a₀ : ℝ) / (Q : ℝ)) (clBlockA (w₁ 0)) =
        ∑ b : ClBlock, clPhi ((centerMod Q a₀ : ℝ) / (Q : ℝ)) (clBlockA b) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) ClBlock) _ _ (fun _ => rfl)
    rw [hsum_fin1]
    split_ifs with hlg
    · have hdist : (1 / 64 : ℝ) ≤ distToInt ((centerMod Q a₀ : ℝ) / (Q : ℝ)) := by
        have hQ_pos : (0 : ℝ) < (Q : ℝ) := by rcases hQ with ⟨k, rfl⟩; positivity
        rw [distToInt_div_eq_centerMod hQ, centerMod_idem hQ]
        simp only [clIsLarge, decide_eq_true_eq] at hlg
        have hR : (Q : ℝ) ≤ |(centerMod Q a₀ : ℝ)| * 64 := by
          have hc : ((Q : ℤ) : ℝ) ≤ ((|centerMod Q a₀| * (CL_E_INV : ℤ) : ℤ) : ℝ) := by exact_mod_cast hlg
          simpa [CL_E_INV, Int.cast_abs] using hc
        rw [div_le_div_iff₀ (by norm_num) hQ_pos]
        linarith
      have hcon := cl_block_offset_pair_contraction ((centerMod Q a₀ : ℝ) / (Q : ℝ)) hdist
      calc
        (1 / 4 : ℝ) * ((1 - clKappa)⁻¹ * ∑ b : ClBlock, clPhi ((centerMod Q a₀ : ℝ) / (Q : ℝ)) (clBlockA b))
            = (1 - clKappa)⁻¹ * ((1 / 4 : ℝ) * ∑ b : ClBlock, clPhi ((centerMod Q a₀ : ℝ) / (Q : ℝ)) (clBlockA b)) := by ring
        _ ≤ (1 - clKappa)⁻¹ * (1 - clKappa) := mul_le_mul_of_nonneg_left hcon (by positivity)
        _ = 1 := inv_mul_cancel₀ h1mk_pos.ne'
    · have hle4 : ∑ b : ClBlock, clPhi ((centerMod Q a₀ : ℝ) / (Q : ℝ)) (clBlockA b) ≤ 4 := by
        calc
          ∑ b : ClBlock, clPhi ((centerMod Q a₀ : ℝ) / (Q : ℝ)) (clBlockA b)
              ≤ ∑ _b : ClBlock, (1 : ℝ) := Finset.sum_le_sum (fun b _ => clPhi_le_one _ _)
          _ = 4 := by simp [ClBlock]
      linarith

/-- **Corollary 3.1 (Single-window Fourier contraction):**
    For every `η > 0`, there exists `M₀ > 0` such that for every odd `Q` with `log₂ Q ≥ M₀`
    and every `a₀ : ℤ` coprime to `Q`, the window damping expectation is at most `η`. -/
theorem cl_single_window_contraction (η : ℝ) (hη : 0 < η) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ (Q : ℕ), Odd Q → M₀ ≤ log2R (Q : ℝ) →
        ∀ a₀ : ℤ, Nat.Coprime a₀.natAbs Q →
          clBlockExpect (clWindowLen (log2R (Q : ℝ))) (fun ws =>
            ∏ i : Fin (clWindowLen (log2R (Q : ℝ))),
              clPhi ((clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1 : ℝ) / (Q : ℝ))
                (clBlockA (ws i))) ≤ η := by
  have h1mk_pos : 0 < 1 - clKappa := by linarith [clKappa_lt_one]
  have h1mk_lt1 : 1 - clKappa < 1 := by linarith [clKappa_pos]
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (1 - clKappa) ^ (B + 1) ≤ η / 2 := by
    have htend : Filter.Tendsto (fun n : ℕ => (1 - clKappa) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h1mk_pos.le h1mk_lt1
    have hev := (Metric.tendsto_atTop.mp htend) (η / 2) (by linarith)
    rcases hev with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have h := hN (N + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg h1mk_pos.le _)] at h
    exact h.le
  obtain ⟨M₀, hM0_pos, hmany⟩ := cl_many_large_prephases B (η / 2) (by linarith)
  refine ⟨M₀, hM0_pos, ?_⟩
  intro Q hQ hM a₀ hcop
  set W := clWindowLen (log2R (Q : ℝ))
  have hpt : ∀ ws : Fin W → ClBlock,
      (∏ i : Fin W, clPhi ((clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1 : ℝ) / (Q : ℝ))
          (clBlockA (ws i))) ≤
      (if clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) ≤ B then (1 : ℝ) else 0) +
      (1 - clKappa) ^ (B + 1) *
        ((1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) *
          ∏ i : Fin W, clPhi ((clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1 : ℝ) / (Q : ℝ))
            (clBlockA (ws i))) := by
    intro ws
    have hprod_nn : 0 ≤ ∏ i : Fin W, clPhi ((clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1 : ℝ) / (Q : ℝ))
        (clBlockA (ws i)) := Finset.prod_nonneg (fun i _ => clPhi_nonneg _ _)
    have hprod_le1 : ∏ i : Fin W, clPhi ((clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1 : ℝ) / (Q : ℝ))
        (clBlockA (ws i)) ≤ 1 := by
      have : ∀ s : Finset (Fin W),
          ∏ i ∈ s, clPhi ((clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1 : ℝ) / (Q : ℝ)) (clBlockA (ws i)) ≤ 1 := by
        intro s; induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact mul_le_one₀ (clPhi_le_one _ _) (Finset.prod_nonneg (fun i _ => clPhi_nonneg _ _)) ih
      exact this Finset.univ
    by_cases hfew : clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) ≤ B
    · simp only [hfew, ↓reduceIte]
      have hnn : 0 ≤ (1 - clKappa) ^ (B + 1) *
          ((1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) *
            ∏ i : Fin W, clPhi ((clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1 : ℝ) / (Q : ℝ))
              (clBlockA (ws i))) := by positivity
      linarith
    · simp only [hfew, ↓reduceIte, zero_add]
      have hge : B + 1 ≤ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) := by omega
      have hinv_ge : (1 : ℝ) ≤ (1 - clKappa) ^ (B + 1) *
          (1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) := by
        have h1 : (1 - clKappa)⁻¹ ^ (B + 1) ≤
            (1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) :=
          pow_le_pow_right₀ (one_le_inv₀ h1mk_pos |>.mpr h1mk_lt1.le) hge
        have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg h1mk_pos.le (B + 1))
        rw [← mul_pow, mul_inv_cancel₀ h1mk_pos.ne', one_pow] at h2
        exact h2
      calc
        ∏ i : Fin W, clPhi _ (clBlockA (ws i))
            = 1 * ∏ i : Fin W, clPhi _ (clBlockA (ws i)) := (one_mul _).symm
        _ ≤ ((1 - clKappa) ^ (B + 1) *
              (1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws)) *
              ∏ i : Fin W, clPhi _ (clBlockA (ws i)) := mul_le_mul_of_nonneg_right hinv_ge hprod_nn
        _ = _ := by ring
  have h1 := clBlockExpect_mono hpt
  have hlin :
      clBlockExpect W (fun ws =>
        (if clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) ≤ B then (1 : ℝ) else 0) +
        (1 - clKappa) ^ (B + 1) *
          ((1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) *
            ∏ i : Fin W, clPhi ((clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1 : ℝ) / (Q : ℝ))
              (clBlockA (ws i)))) =
      clBlockProb W (fun ws => clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) ≤ B) +
      (1 - clKappa) ^ (B + 1) *
        clBlockExpect W (fun ws =>
          (1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) *
            ∏ i : Fin W, clPhi ((clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1 : ℝ) / (Q : ℝ))
              (clBlockA (ws i))) := by
    unfold clBlockProb clBlockExpect
    rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
    ring
  rw [hlin] at h1
  have h2 := hmany Q hQ hM a₀ hcop
  have h3 := cl_window_martingale_le_one W Q hQ a₀
  have h4 : (1 - clKappa) ^ (B + 1) *
      clBlockExpect W (fun ws =>
        (1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) *
          ∏ i : Fin W, clPhi ((clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1 : ℝ) / (Q : ℝ))
            (clBlockA (ws i))) ≤ η / 2 :=
    le_trans (mul_le_mul_of_nonneg_left h3 (pow_nonneg h1mk_pos.le _)) (by linarith)
  linarith

end ClassicalNaturalDensity
