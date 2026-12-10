/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosNaturalDensity.ClassicalStage12
public import OuroborosNaturalDensity.Stage2Window

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 1: Length-2 Blocks, Fractional Moment, and Product-Control Tail

Pure-kernel Lean 4 formalization (standard Lean axioms only) of Lemmas 1.1–1.2, eq. (1.1),
and Lemma 2.3 of `papers/ouroboros/research/natural-density-almost-bounded/classical-stages-1-2-fourier.md`.
-/

/-- A length-2 classical parity block `b : Fin 2 → Bool`, stored oldest-first (`b 0`, then `b 1`). -/
abbrev ClBlock := Fin 2 → Bool

/-- Multiplicative coefficient `A_i ∈ {1, 3, 9}` of a length-2 block `b`. -/
def clBlockA (b : ClBlock) : ℕ :=
  (clWordAffFwd (List.ofFn b)).1

/-- Additive offset `B_i ∈ {0, 1, 2, 5}` of a length-2 block `b`. -/
def clBlockB (b : ClBlock) : ℕ :=
  (clWordAffFwd (List.ofFn b)).2

/-- Count of odd steps (`true` bits) in a length-2 block `b`. -/
def clBlockOnes (b : ClBlock) : ℕ :=
  (if b 0 then 1 else 0) + (if b 1 then 1 else 0)

lemma clBlockA_eq_pow_three (b : ClBlock) : clBlockA b = 3 ^ clBlockOnes b := by
  cases h0 : b 0 <;> cases h1 : b 1 <;>
    simp [clBlockA, clBlockOnes, clWordAffFwd, clWordAff, List.ofFn_succ, h0, h1]

lemma clBlockB_values (b : ClBlock) :
    clBlockB b =
      if b 0 then (if b 1 then 5 else 1) else (if b 1 then 2 else 0) := by
  cases h0 : b 0 <;> cases h1 : b 1 <;>
    simp [clBlockB, clWordAffFwd, clWordAff, List.ofFn_succ, h0, h1]

lemma clBlockA_odd (b : ClBlock) : Odd (clBlockA b) := by
  rw [clBlockA_eq_pow_three]
  exact (by decide : Odd 3).pow

lemma clBlockA_pos (b : ClBlock) : 0 < clBlockA b := by
  rw [clBlockA_eq_pow_three]
  positivity

lemma clBlockA_le_nine (b : ClBlock) : clBlockA b ≤ 9 := by
  rw [clBlockA_eq_pow_three]
  have h : clBlockOnes b ≤ 2 := by
    unfold clBlockOnes
    cases b 0 <;> cases b 1 <;> decide
  calc
    3 ^ clBlockOnes b ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) h
    _ = 9 := by norm_num

/-- Total odd-step count of a `k`-block sequence `ws : Fin k → ClBlock`. -/
def clBlockTotalOnes {k : ℕ} (ws : Fin k → ClBlock) : ℕ :=
  ∑ i : Fin k, clBlockOnes (ws i)

/-- Total multiplicative product `P_k = ∏_{i < k} A_i` of a `k`-block sequence. -/
def clBlockProd {k : ℕ} (ws : Fin k → ClBlock) : ℕ :=
  ∏ i : Fin k, clBlockA (ws i)

lemma clBlockProd_eq_pow_three {k : ℕ} (ws : Fin k → ClBlock) :
    clBlockProd ws = 3 ^ clBlockTotalOnes ws := by
  unfold clBlockProd clBlockTotalOnes
  simp_rw [clBlockA_eq_pow_three]
  rw [Finset.prod_pow_eq_pow_sum]

lemma clBlockProd_odd {k : ℕ} (ws : Fin k → ClBlock) : Odd (clBlockProd ws) := by
  rw [clBlockProd_eq_pow_three]
  exact (by decide : Odd 3).pow

lemma clBlockProd_pos {k : ℕ} (ws : Fin k → ClBlock) : 0 < clBlockProd ws := by
  rw [clBlockProd_eq_pow_three]
  positivity

lemma clBlockProd_le_nine_pow {k : ℕ} (ws : Fin k → ClBlock) :
    clBlockProd ws ≤ 9 ^ k := by
  have h := Finset.prod_le_pow_card (Finset.univ : Finset (Fin k))
    (fun i => clBlockA (ws i)) 9 (fun i _ => clBlockA_le_nine (ws i))
  simpa [clBlockProd] using h

/-! ## Composition of `clWordAff` -/

/-- Exact composition law for newest-first parity words `w₁ ++ w₂`:
    `A(w₁ ++ w₂) = A(w₁) * A(w₂)` and `B(w₁ ++ w₂) = A(w₁) * B(w₂) + 2^|w₂| * B(w₁)`. -/
theorem clWordAff_append (w₁ w₂ : List Bool) :
    (clWordAff (w₁ ++ w₂)).1 = (clWordAff w₁).1 * (clWordAff w₂).1 ∧
    (clWordAff (w₁ ++ w₂)).2 =
      (clWordAff w₁).1 * (clWordAff w₂).2 + 2 ^ w₂.length * (clWordAff w₁).2 := by
  induction w₁ with
  | nil => simp [clWordAff]
  | cons b w₁ ih =>
    cases b
    · simp only [List.cons_append, clWordAff, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [List.cons_append, clWordAff, ↓reduceIte, List.length_append]
      constructor
      · rw [ih.1]; ring
      · rw [ih.2, pow_add]; ring

/-- Count of `true` bits in a `List Bool`. -/
def listOnes (w : List Bool) : ℕ :=
  w.count true

lemma clWordAff_A_eq_pow_three (w : List Bool) :
    (clWordAff w).1 = 3 ^ listOnes w := by
  induction w with
  | nil => simp [clWordAff, listOnes]
  | cons b w ih =>
    cases b
    · simp [clWordAff, listOnes, ih]
    · simp only [clWordAff, ↓reduceIte, listOnes, List.count_cons, beq_self_eq_true, ih]
      rw [pow_succ']

/-! ## Finite Uniform Expectations on Words and Length-2 Blocks -/

/-- Uniform expectation over binary words `Fin k → Bool`. -/
noncomputable def clWordExpect (k : ℕ) (f : (Fin k → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ k) * ∑ w : Fin k → Bool, f w

/-- Uniform expectation over `k`-tuples of length-2 blocks `Fin k → ClBlock`. -/
noncomputable def clBlockExpect (k : ℕ) (f : (Fin k → ClBlock) → ℝ) : ℝ :=
  (1 / (4 : ℝ) ^ k) * ∑ ws : Fin k → ClBlock, f ws

/-- Uniform probability of a decidable event on `Fin k → ClBlock`. -/
noncomputable def clBlockProb (k : ℕ) (P : (Fin k → ClBlock) → Prop) [DecidablePred P] : ℝ :=
  clBlockExpect k (fun ws => if P ws then (1 : ℝ) else 0)

lemma clBlockExpect_const (k : ℕ) (c : ℝ) : clBlockExpect k (fun _ => c) = c := by
  unfold clBlockExpect
  have hcard : Fintype.card (Fin k → ClBlock) = 4 ^ k := by
    simp [ClBlock]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  push_cast
  field_simp [h4]

lemma clBlockExpect_nonneg {k : ℕ} {f : (Fin k → ClBlock) → ℝ} (hf : ∀ ws, 0 ≤ f ws) :
    0 ≤ clBlockExpect k f := by
  unfold clBlockExpect
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun ws _ => hf ws))

lemma clBlockExpect_mono {k : ℕ} {f g : (Fin k → ClBlock) → ℝ} (hfg : ∀ ws, f ws ≤ g ws) :
    clBlockExpect k f ≤ clBlockExpect k g := by
  unfold clBlockExpect
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ws _ => hfg ws)) (by positivity)

lemma clBlockExpect_add {k : ℕ} (f g : (Fin k → ClBlock) → ℝ) :
    clBlockExpect k (fun ws => f ws + g ws) = clBlockExpect k f + clBlockExpect k g := by
  unfold clBlockExpect
  rw [Finset.sum_add_distrib, mul_add]

lemma clBlockExpect_mul_const {k : ℕ} (c : ℝ) (f : (Fin k → ClBlock) → ℝ) :
    clBlockExpect k (fun ws => c * f ws) = c * clBlockExpect k f := by
  unfold clBlockExpect
  rw [← Finset.mul_sum]
  ring

lemma clBlockProb_nonneg (k : ℕ) (P : (Fin k → ClBlock) → Prop) [DecidablePred P] :
    0 ≤ clBlockProb k P := by
  unfold clBlockProb
  exact clBlockExpect_nonneg (fun ws => by split_ifs <;> norm_num)

lemma clBlockProb_le_one (k : ℕ) (P : (Fin k → ClBlock) → Prop) [DecidablePred P] :
    clBlockProb k P ≤ 1 := by
  unfold clBlockProb
  calc
    clBlockExpect k (fun ws => if P ws then (1 : ℝ) else 0)
        ≤ clBlockExpect k (fun _ => (1 : ℝ)) :=
          clBlockExpect_mono (fun ws => by split_ifs <;> norm_num)
    _ = 1 := clBlockExpect_const k 1

lemma clBlockProb_mono {k : ℕ} {P Q : (Fin k → ClBlock) → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ ws, P ws → Q ws) :
    clBlockProb k P ≤ clBlockProb k Q := by
  unfold clBlockProb
  apply clBlockExpect_mono
  intro ws
  by_cases hp : P ws
  · simp [hp, h ws hp]
  · simp [hp]
    split_ifs <;> norm_num

lemma clBlockProb_or_le {k : ℕ} (P Q : (Fin k → ClBlock) → Prop)
    [DecidablePred P] [DecidablePred Q] :
    clBlockProb k (fun ws => P ws ∨ Q ws) ≤ clBlockProb k P + clBlockProb k Q := by
  unfold clBlockProb
  rw [← clBlockExpect_add]
  apply clBlockExpect_mono
  intro ws
  by_cases hp : P ws <;> by_cases hq : Q ws <;> simp [hp, hq]

/-- Finite Markov inequality on `Fin k → ClBlock`. -/
lemma clBlockProb_markov {k : ℕ} {f : (Fin k → ClBlock) → ℝ} (hf : ∀ ws, 0 ≤ f ws)
    {t : ℝ} (ht : 0 < t) :
    clBlockProb k (fun ws => t ≤ f ws) ≤ clBlockExpect k f / t := by
  rw [le_div_iff₀ ht]
  unfold clBlockProb
  rw [mul_comm, ← clBlockExpect_mul_const]
  apply clBlockExpect_mono
  intro ws
  by_cases h : t ≤ f ws
  · simp [h]
  · simp [h, hf ws]

/-! ## Stage 1 Fractional-Moment Certificate (Lemma 1.2) -/

/-- Construct a length-2 block from its two bits `(b₀, b₁)`. -/
def mkClBlock (b0 b1 : Bool) : ClBlock :=
  fun i => if i = 0 then b0 else b1

/-- Exact 4-term expansion of a sum over `ClBlock`. -/
lemma sum_clBlock {α : Type*} [AddCommMonoid α] (f : ClBlock → α) :
    ∑ b : ClBlock, f b =
      f (mkClBlock true true) + f (mkClBlock true false) +
      (f (mkClBlock false true) + f (mkClBlock false false)) := by
  let hequiv : ClBlock ≃ Bool × Bool :=
    { toFun := fun b => (b 0, b 1)
      invFun := fun p => mkClBlock p.1 p.2
      left_inv := fun b => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ => rfl }
  rw [Fintype.sum_equiv hequiv f (fun p => f (mkClBlock p.1 p.2))
    (fun b => by
      congr 1
      funext i; fin_cases i <;> rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]

/-- Exact single-block `t = 1/2` fractional-moment sum over the 4 length-2 blocks:
    `1/4 * ∑ b, √(A(b) / 4) = ((1/√2 + √(3/2)) / 2)^2 ≤ (966 / 1000)^2`. -/
lemma cl_single_block_moment_le :
    (1 / 4 : ℝ) * ∑ b : ClBlock, Real.sqrt ((clBlockA b : ℝ) / 4) ≤ (966 / 1000 : ℝ) ^ 2 := by
  have hcert := cl_stage1_moment_cert_real.2.2
  have hsum :
      (1 / 4 : ℝ) * ∑ b : ClBlock, Real.sqrt ((clBlockA b : ℝ) / 4) =
        ((1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2) ^ 2 := by
    have hfin : (∑ b : ClBlock, Real.sqrt ((clBlockA b : ℝ) / 4)) =
        Real.sqrt (1 / 4) + Real.sqrt (3 / 4) + Real.sqrt (3 / 4) + Real.sqrt (9 / 4) := by
      rw [sum_clBlock (fun b => Real.sqrt ((clBlockA b : ℝ) / 4))]
      have h00 : clBlockA (mkClBlock false false) = 1 := by
        rw [clBlockA_eq_pow_three]; decide
      have h01 : clBlockA (mkClBlock false true) = 3 := by
        rw [clBlockA_eq_pow_three]; decide
      have h10 : clBlockA (mkClBlock true false) = 3 := by
        rw [clBlockA_eq_pow_three]; decide
      have h11 : clBlockA (mkClBlock true true) = 9 := by
        rw [clBlockA_eq_pow_three]; decide
      rw [h00, h01, h10, h11]
      push_cast
      ring
    rw [hfin]
    have hs1 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    have hs9 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    have hs3 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    have hs32 : Real.sqrt (3 / 2 : ℝ) = Real.sqrt 3 / Real.sqrt 2 :=
      Real.sqrt_div (by norm_num) 2
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hs1, hs9, hs3, hs32]
    field_simp [h2ne]
    nlinarith [hsq2, hsq3]
  rw [hsum]
  have hnn : 0 ≤ (1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2 := by positivity
  nlinarith [hcert, hnn]

/-- Exact product factorization of `clBlockExpect` for separable functions. -/
lemma clBlockExpect_prod (k : ℕ) (g : ClBlock → ℝ) :
    clBlockExpect k (fun ws => ∏ i : Fin k, g (ws i)) =
      ((1 / 4 : ℝ) * ∑ b : ClBlock, g b) ^ k := by
  unfold clBlockExpect
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : ClBlock) => g b)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_pow, one_div_pow]

/-- **Lemma 1.2 (Length-2 block fractional-moment bound):**
    `E[(P_k / 4^k)^{1/2}] ≤ (966 / 1000)^(2k)` for all `k : ℕ`. -/
theorem cl_block_fractional_moment_le (k : ℕ) :
    clBlockExpect k (fun ws => Real.sqrt ((clBlockProd ws : ℝ) / (4 : ℝ) ^ k)) ≤
      (966 / 1000 : ℝ) ^ (2 * k) := by
  have hprod :
      (fun ws : Fin k → ClBlock => Real.sqrt ((clBlockProd ws : ℝ) / (4 : ℝ) ^ k)) =
      (fun ws : Fin k → ClBlock => ∏ i : Fin k, Real.sqrt ((clBlockA (ws i) : ℝ) / 4)) := by
    funext ws
    have h1 : (clBlockProd ws : ℝ) / (4 : ℝ) ^ k =
        ∏ i : Fin k, ((clBlockA (ws i) : ℝ) / 4) := by
      unfold clBlockProd
      push_cast
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, Real.sqrt_prod _ (fun i _ => by positivity)]
  rw [hprod, clBlockExpect_prod k (fun b => Real.sqrt ((clBlockA b : ℝ) / 4)), pow_mul]
  exact pow_le_pow_left₀ (by positivity) cl_single_block_moment_le k

/-- Exact rational inequality `(966 / 1000) ≤ 2 ^ (-49 / 1000)` (`γ > 0.049`). -/
theorem cl_lambda_le_two_rpow :
    (966 / 1000 : ℝ) ≤ (2 : ℝ) ^ (-(49 / 1000 : ℝ)) := by
  have hpow : (966 / 1000 : ℝ) ^ (101 : ℕ) * (2 : ℝ) ^ (5 : ℕ) ≤ 1 := by norm_num
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlam_pos : (0 : ℝ) < (966 / 1000 : ℝ) := by norm_num
  have hle5 : (966 / 1000 : ℝ) ≤ (2 : ℝ) ^ (-(5 / 101 : ℝ)) := by
    have h1 : (966 / 1000 : ℝ) ^ (101 : ℝ) ≤ (2 : ℝ) ^ (-(5 : ℝ)) := by
      rw [show (101 : ℝ) = ((101 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.rpow_neg h2pos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h25pos : (0 : ℝ) < (2 : ℝ) ^ (5 : ℕ) := by positivity
      calc
        (966 / 1000 : ℝ) ^ (101 : ℕ)
            = ((966 / 1000 : ℝ) ^ (101 : ℕ) * (2 : ℝ) ^ (5 : ℕ)) * ((2 : ℝ) ^ (5 : ℕ))⁻¹ := by
                field_simp [h25pos.ne']
        _ ≤ 1 * ((2 : ℝ) ^ (5 : ℕ))⁻¹ :=
                mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = ((2 : ℝ) ^ (5 : ℕ))⁻¹ := one_mul _
    have h2 : ((966 / 1000 : ℝ) ^ (101 : ℝ)) ^ ((1 : ℝ) / 101) ≤
        ((2 : ℝ) ^ (-(5 : ℝ))) ^ ((1 : ℝ) / 101) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rw [← Real.rpow_mul hlam_pos.le, ← Real.rpow_mul h2pos.le] at h2
    have h101 : (101 : ℝ) * (1 / 101) = 1 := by norm_num
    have h5 : -(5 : ℝ) * (1 / 101) = -(5 / 101 : ℝ) := by norm_num
    rw [h101, Real.rpow_one, h5] at h2
    exact h2
  have hexp : -(5 / 101 : ℝ) ≤ -(49 / 1000 : ℝ) := by norm_num
  exact le_trans hle5 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)

/-- **Lemma 2.3 (Window product-control tail):**
    If `2 * W ≤ 1.005 * M` and `M ≤ 2 * W` (for example `W = ⌈1.002 * M / 2⌉` with `M ≥ 2000`),
    then `Pr(P_W > 2^(0.995 * M)) ≤ 2^(-0.044 * M)`. -/
theorem cl_window_prod_exceed_le (W : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hlo : M ≤ 2 * (W : ℝ)) (hhi : 2 * (W : ℝ) ≤ (1005 / 1000 : ℝ) * M) :
    clBlockProb W (fun ws => (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ)) ≤
      (2 : ℝ) ^ (-(44 / 1000 : ℝ) * M) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  set t : ℝ := Real.sqrt ((2 : ℝ) ^ ((995 / 1000 : ℝ) * M) / (4 : ℝ) ^ W)
  have ht_pos : 0 < t := by positivity
  have hsub :
      clBlockProb W (fun ws => (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ)) ≤
      clBlockProb W (fun ws => t ≤ Real.sqrt ((clBlockProd ws : ℝ) / (4 : ℝ) ^ W)) := by
    apply clBlockProb_mono
    intro ws hws
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hws (by positivity))
  have hmarkov := clBlockProb_markov
    (f := fun ws : Fin W → ClBlock => Real.sqrt ((clBlockProd ws : ℝ) / (4 : ℝ) ^ W))
    (fun _ => Real.sqrt_nonneg _) ht_pos
  have hmom := cl_block_fractional_moment_le W
  have hstep1 :
      clBlockProb W (fun ws => (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ)) ≤
        (966 / 1000 : ℝ) ^ (2 * W) / t :=
    le_trans hsub (le_trans hmarkov (div_le_div_of_nonneg_right hmom ht_pos.le))
  have ht_eq : t = (2 : ℝ) ^ (((995 / 1000 : ℝ) * M - 2 * (W : ℝ)) / 2) := by
    dsimp only [t]
    have h4 : (4 : ℝ) ^ W = (2 : ℝ) ^ (2 * (W : ℝ)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast]
      push_cast; rfl
    rw [h4, ← Real.rpow_sub h2pos, Real.sqrt_eq_rpow, ← Real.rpow_mul h2pos.le]
    congr 1; ring
  have hlam : (966 / 1000 : ℝ) ^ (2 * W) ≤ (2 : ℝ) ^ (-(49 / 1000 : ℝ) * (2 * (W : ℝ))) := by
    calc
      (966 / 1000 : ℝ) ^ (2 * W)
          ≤ ((2 : ℝ) ^ (-(49 / 1000 : ℝ))) ^ (2 * W) :=
            pow_le_pow_left₀ (by norm_num) cl_lambda_le_two_rpow (2 * W)
      _ = (2 : ℝ) ^ (-(49 / 1000 : ℝ) * (2 * (W : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
            push_cast; ring_nf
  have hdiv :
      (966 / 1000 : ℝ) ^ (2 * W) / t ≤
        (2 : ℝ) ^ (-(49 / 1000 : ℝ) * (2 * (W : ℝ)) - ((995 / 1000 : ℝ) * M - 2 * (W : ℝ)) / 2) := by
    rw [ht_eq, Real.rpow_sub h2pos]
    exact div_le_div_of_nonneg_right hlam (Real.rpow_pos_of_pos h2pos _).le
  have hexp :
      -(49 / 1000 : ℝ) * (2 * (W : ℝ)) - ((995 / 1000 : ℝ) * M - 2 * (W : ℝ)) / 2 ≤
        -(44 / 1000 : ℝ) * M := by
    linarith
  exact le_trans hstep1 (le_trans hdiv (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp))

end ClassicalNaturalDensity
