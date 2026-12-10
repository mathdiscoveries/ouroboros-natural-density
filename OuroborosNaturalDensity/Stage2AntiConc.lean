/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosNaturalDensity.Stage1Expectation
public import OuroborosNaturalDensity.Stage2Loops
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace OuroborosNaturalDensity

/-!
# Stage 2 Lemma 2.1: Pure-Combinatorial Block-Product Anti-Concentration

This module proves Lemma 2.1 of `stages-1-2-fourier.md` in pure-kernel Lean 4
(zero measure theory, zero `Real.exp`/`Real.log`):
for every number of length-9 blocks `d : ℕ`, every starting/terminal chart `s, u : Fin 5`,
and every target product `D : ℕ`,
- `fwd_block_prod_anti_conc`: `fwdProdAtomProb (9 * d) s D ≤ 1043 / Real.sqrt (d + 1)`,
- `rev_block_prod_anti_conc`: `revProdAtomProb (9 * d) u D ≤ 15645 / Real.sqrt (d + 1)`,
together with exact equivalence bridges `fwd_prod_atom_prob_eq_block` and
`rev_prod_atom_prob_eq_block` connecting raw `Fin (9 * d) → Bool` words (`Stage1Moment.wordAff`)
to `d`-block sequences `Fin d → (Fin 9 → Bool)`.
-/

/-! ## 1. Pure-`ℕ` Wallis Central Binomial Bound -/

/-- Exact absorption identity `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`. -/
lemma succ_mul_choose_succ (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      have h3 : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      calc
        (k + 1 + 1) * Nat.choose (n + 1 + 1) (k + 1 + 1)
            = (k + 1 + 1) * (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1 + 1)) := by
                rw [Nat.choose_succ_succ (n + 1) (k + 1)]
        _ = (k + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) +
            (k + 1 + 1) * Nat.choose (n + 1) (k + 1 + 1) := by ring
        _ = (n + 1) * Nat.choose n k + Nat.choose (n + 1) (k + 1) +
            (n + 1) * Nat.choose n (k + 1) := by rw [h2, h1]
        _ = (n + 1) * (Nat.choose n k + Nat.choose n (k + 1)) + Nat.choose (n + 1) (k + 1) := by ring
        _ = (n + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) := by rw [← h3]
        _ = (n + 1 + 1) * Nat.choose (n + 1) (k + 1) := by ring

/-- Exact central binomial identity `(k + 1) * C(2k + 1, k) = (2k + 1) * C(2k, k)`. -/
lemma succ_mul_choose_two_mul_add_one (k : ℕ) :
    (k + 1) * Nat.choose (2 * k + 1) k = (2 * k + 1) * Nat.choose (2 * k) k := by
  have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
    rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
    congr 1; omega
  rw [hsym]
  exact succ_mul_choose_succ (2 * k) k

/-- Exact doubling identity `C(2k + 2, k + 1) = 2 * C(2k + 1, k)`. -/
lemma choose_two_mul_succ (k : ℕ) :
    Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
  have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]
    congr 1; omega
  rw [Nat.choose_succ_succ, hsym]
  ring

/-- Even-index Wallis inequality `(C(2k, k))^2 * (2k + 1) ≤ 4^(2k)`. -/
lemma central_binom_even_sq_mul_le (k : ℕ) :
    (Nat.choose (2 * k) k) ^ 2 * (2 * k + 1) ≤ 4 ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h1, choose_two_mul_succ k]
      have h2 := succ_mul_choose_two_mul_add_one k
      linarith
    have hquad : (2 * k + 1) * (2 * k + 3) ≤ 4 * (k + 1) ^ 2 := by nlinarith
    have hpow : 4 ^ (2 * (k + 1)) = 16 * 4 ^ (2 * k) := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, pow_add]; norm_num; ring
    have hmul :
        (k + 1) ^ 2 * ((Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (2 * (k + 1) + 1)) ≤
        (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) := by
      calc
        (k + 1) ^ 2 * ((Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (2 * (k + 1) + 1))
            = ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (2 * k + 3) := by ring
        _ = (2 * (2 * k + 1) * Nat.choose (2 * k) k) ^ 2 * (2 * k + 3) := by rw [hstep]
        _ = 4 * ((2 * k + 1) * (2 * k + 3)) * ((Nat.choose (2 * k) k) ^ 2 * (2 * k + 1)) := by ring
        _ ≤ 4 * (4 * (k + 1) ^ 2) * 4 ^ (2 * k) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 4 hquad) ih
        _ = (k + 1) ^ 2 * (16 * 4 ^ (2 * k)) := by ring
        _ = (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) := by rw [hpow]
    exact Nat.le_of_mul_le_mul_left hmul (by positivity : 0 < (k + 1) ^ 2)

/-- **Pure-`ℕ` Wallis Central Binomial Bound:**
    `(Nat.choose m (m / 2)) ^ 2 * (m + 1) ≤ 4 ^ m` for every `m : ℕ`. -/
theorem central_binom_sq_mul_le (m : ℕ) :
    (Nat.choose m (m / 2)) ^ 2 * (m + 1) ≤ 4 ^ m := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have hdiv : 2 * j / 2 = j := by omega
    rw [hdiv]
    exact central_binom_even_sq_mul_le j
  · have hdiv : (2 * j + 1) / 2 = j := by omega
    rw [hdiv]
    have hstep := succ_mul_choose_two_mul_add_one j
    have hev := central_binom_even_sq_mul_le j
    have hquad : (2 * j + 1) * (2 * j + 2) ≤ 4 * (j + 1) ^ 2 := by nlinarith
    have hmul :
        (j + 1) ^ 2 * ((Nat.choose (2 * j + 1) j) ^ 2 * (2 * j + 1 + 1)) ≤
        (j + 1) ^ 2 * 4 ^ (2 * j + 1) := by
      calc
        (j + 1) ^ 2 * ((Nat.choose (2 * j + 1) j) ^ 2 * (2 * j + 1 + 1))
            = ((j + 1) * Nat.choose (2 * j + 1) j) ^ 2 * (2 * j + 2) := by ring
        _ = ((2 * j + 1) * Nat.choose (2 * j) j) ^ 2 * (2 * j + 2) := by rw [hstep]
        _ = ((2 * j + 1) * (2 * j + 2)) * ((Nat.choose (2 * j) j) ^ 2 * (2 * j + 1)) := by ring
        _ ≤ (4 * (j + 1) ^ 2) * 4 ^ (2 * j) := Nat.mul_le_mul hquad hev
        _ = (j + 1) ^ 2 * 4 ^ (2 * j + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity : 0 < (j + 1) ^ 2)

/-- Real-valued maximal binomial atom bound:
    `(Nat.choose m k : ℝ) / 2^m ≤ 1 / Real.sqrt (m + 1)` for all `m, k : ℕ`. -/
theorem binom_div_two_pow_le_inv_sqrt (m k : ℕ) :
    (Nat.choose m k : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
  have hmid : (Nat.choose m k : ℝ) ≤ (Nat.choose m (m / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle k m
  have hmid_div :
      (Nat.choose m k : ℝ) / (2 : ℝ) ^ m ≤ (Nat.choose m (m / 2) : ℝ) / (2 : ℝ) ^ m :=
    div_le_div_of_nonneg_right hmid (by positivity)
  have hsq :
      ((Nat.choose m (m / 2) : ℝ) / (2 : ℝ) ^ m) ^ 2 ≤
      (1 / Real.sqrt ((m : ℝ) + 1)) ^ 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt hm_pos.le,
      div_le_div_iff₀ (by positivity) hm_pos, one_mul]
    have h4 : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    have hr : (((Nat.choose m (m / 2)) ^ 2 * (m + 1) : ℕ) : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by
      exact_mod_cast central_binom_sq_mul_le m
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hr
    exact hr
  have hcentral : (Nat.choose m (m / 2) : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt ((m : ℝ) + 1) :=
    le_of_sq_le_sq hsq (by positivity)
  exact hmid_div.trans hcentral

/-! ## 2. Exact `Bin(d, 1/256)` Moments, Variance, and Chebyshev Low-Tail Bound -/

/-- Pascal summation identity for any weight function `f : ℕ → ℝ` and reals `p, q : ℝ`. -/
lemma binom_sum_succ (p q : ℝ) (f : ℕ → ℝ) (d : ℕ) :
    ∑ m ∈ Finset.range (d + 2), f m * (Nat.choose (d + 1) m : ℝ) * p ^ m * q ^ (d + 1 - m) =
      q * (∑ m ∈ Finset.range (d + 1), f m * (Nat.choose d m : ℝ) * p ^ m * q ^ (d - m)) +
      p * (∑ m ∈ Finset.range (d + 1), f (m + 1) * (Nat.choose d m : ℝ) * p ^ m * q ^ (d - m)) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, mul_one]
  have hsplit :
      ∑ m ∈ Finset.range (d + 1),
        f (m + 1) * (Nat.choose (d + 1) (m + 1) : ℝ) * p ^ (m + 1) * q ^ (d + 1 - (m + 1)) =
      (∑ m ∈ Finset.range (d + 1),
        f (m + 1) * (Nat.choose d m : ℝ) * p ^ (m + 1) * q ^ (d - m)) +
      (∑ m ∈ Finset.range (d + 1),
        f (m + 1) * (Nat.choose d (m + 1) : ℝ) * p ^ (m + 1) * q ^ (d - m)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
    ring
  rw [hsplit]
  have h1 :
      ∑ m ∈ Finset.range (d + 1),
        f (m + 1) * (Nat.choose d m : ℝ) * p ^ (m + 1) * q ^ (d - m) =
      p * ∑ m ∈ Finset.range (d + 1), f (m + 1) * (Nat.choose d m : ℝ) * p ^ m * q ^ (d - m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [pow_succ]; ring
  have h2 :
      (∑ m ∈ Finset.range (d + 1),
        f (m + 1) * (Nat.choose d (m + 1) : ℝ) * p ^ (m + 1) * q ^ (d - m)) +
      f 0 * q ^ (d + 1) =
      q * ∑ m ∈ Finset.range (d + 1), f m * (Nat.choose d m : ℝ) * p ^ m * q ^ (d - m) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, mul_one, mul_add]
    have hshift :
        ∑ m ∈ Finset.range d,
          f (m + 1) * (Nat.choose d (m + 1) : ℝ) * p ^ (m + 1) * q ^ (d - m) =
        q * ∑ m ∈ Finset.range d,
          f (m + 1) * (Nat.choose d (m + 1) : ℝ) * p ^ (m + 1) * q ^ (d - (m + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hmd : m < d := Finset.mem_range.mp hm
      have hexp : d - m = (d - (m + 1)) + 1 := by omega
      rw [hexp, pow_succ]; ring
    rw [hshift, pow_succ]; ring
  rw [h1]
  linarith only [h2]

/-- Exact 0th, 1st, and 2nd binomial moments for arbitrary real weights `p, q : ℝ`, proved
    jointly without division or subtraction by Pascal induction on `d`. -/
lemma binom_moments_exact (p q : ℝ) (d : ℕ) :
    (∑ m ∈ Finset.range (d + 1), (Nat.choose d m : ℝ) * p ^ m * q ^ (d - m)) = (p + q) ^ d ∧
    (p + q) * (∑ m ∈ Finset.range (d + 1), (m : ℝ) * (Nat.choose d m : ℝ) * p ^ m * q ^ (d - m)) =
      (d : ℝ) * p * (p + q) ^ d ∧
    (p + q) ^ 2 * (∑ m ∈ Finset.range (d + 1), (m : ℝ) ^ 2 * (Nat.choose d m : ℝ) * p ^ m * q ^ (d - m)) =
      (d : ℝ) * p * (q + (d : ℝ) * p) * (p + q) ^ d := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rcases ih with ⟨h0, h1, h2⟩
    set S0 := ∑ m ∈ Finset.range (d + 1), (Nat.choose d m : ℝ) * p ^ m * q ^ (d - m)
    set S1 := ∑ m ∈ Finset.range (d + 1), (m : ℝ) * (Nat.choose d m : ℝ) * p ^ m * q ^ (d - m)
    set S2 := ∑ m ∈ Finset.range (d + 1), (m : ℝ) ^ 2 * (Nat.choose d m : ℝ) * p ^ m * q ^ (d - m)
    have hrec0 :
        ∑ m ∈ Finset.range (d + 2), (Nat.choose (d + 1) m : ℝ) * p ^ m * q ^ (d + 1 - m) =
          (p + q) * S0 := by
      have h := binom_sum_succ p q (fun _ => (1 : ℝ)) d
      simp only [one_mul] at h
      rw [h]; dsimp [S0]; ring
    have hrec1 :
        ∑ m ∈ Finset.range (d + 2), (m : ℝ) * (Nat.choose (d + 1) m : ℝ) * p ^ m * q ^ (d + 1 - m) =
          (p + q) * S1 + p * S0 := by
      have h := binom_sum_succ p q (fun m => (m : ℝ)) d
      have hshift :
          ∑ m ∈ Finset.range (d + 1), ((m + 1 : ℕ) : ℝ) * (Nat.choose d m : ℝ) * p ^ m * q ^ (d - m) =
            S1 + S0 := by
        dsimp [S1, S0]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m _; push_cast; ring
      rw [h, hshift]; dsimp [S1]; ring
    have hrec2 :
        ∑ m ∈ Finset.range (d + 2), (m : ℝ) ^ 2 * (Nat.choose (d + 1) m : ℝ) * p ^ m * q ^ (d + 1 - m) =
          (p + q) * S2 + 2 * p * S1 + p * S0 := by
      have h := binom_sum_succ p q (fun m => (m : ℝ) ^ 2) d
      have hshift :
          ∑ m ∈ Finset.range (d + 1), ((m + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose d m : ℝ) * p ^ m * q ^ (d - m) =
            S2 + 2 * S1 + S0 := by
        dsimp [S2, S1, S0]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m _; push_cast; ring
      rw [h, hshift]; dsimp [S2]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hrec0, h0, pow_succ]; ring
    · calc
        (p + q) * ∑ m ∈ Finset.range (d + 2),
            (m : ℝ) * (Nat.choose (d + 1) m : ℝ) * p ^ m * q ^ (d + 1 - m)
            = (p + q) * ((p + q) * S1 + p * S0) := by rw [hrec1]
        _ = (p + q) * ((p + q) * S1) + p * (p + q) * S0 := by ring
        _ = (p + q) * ((d : ℝ) * p * (p + q) ^ d) + p * (p + q) * (p + q) ^ d := by rw [h1, h0]
        _ = ((d + 1 : ℕ) : ℝ) * p * (p + q) ^ (d + 1) := by push_cast; rw [pow_succ]; ring
    · calc
        (p + q) ^ 2 * ∑ m ∈ Finset.range (d + 2),
            (m : ℝ) ^ 2 * (Nat.choose (d + 1) m : ℝ) * p ^ m * q ^ (d + 1 - m)
            = (p + q) ^ 2 * ((p + q) * S2 + 2 * p * S1 + p * S0) := by rw [hrec2]
        _ = (p + q) * ((p + q) ^ 2 * S2) + 2 * p * (p + q) * ((p + q) * S1) +
              p * (p + q) ^ 2 * S0 := by ring
        _ = (p + q) * ((d : ℝ) * p * (q + (d : ℝ) * p) * (p + q) ^ d) +
              2 * p * (p + q) * ((d : ℝ) * p * (p + q) ^ d) +
              p * (p + q) ^ 2 * (p + q) ^ d := by rw [h2, h1, h0]
        _ = ((d + 1 : ℕ) : ℝ) * p * (q + ((d + 1 : ℕ) : ℝ) * p) * (p + q) ^ (d + 1) := by
              push_cast; rw [pow_succ]; ring

/-- **Exact `Bin(d, 1/256)` variance identity** (scaled by `512^d` and `256^2`):
    `∑_{m ≤ d} C(d, m) * 2^m * 510^(d - m) * (256 m - d)^2 = d * 255 * 512^d`. -/
theorem binom_2_510_variance (d : ℕ) :
    ∑ m ∈ Finset.range (d + 1),
      (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m) * (256 * (m : ℝ) - (d : ℝ)) ^ 2 =
      (d : ℝ) * 255 * 512 ^ d := by
  have hm := binom_moments_exact 2 510 d
  have h512 : (2 : ℝ) + 510 = 512 := by norm_num
  rw [h512] at hm
  rcases hm with ⟨h0, h1, h2⟩
  set S0 := ∑ m ∈ Finset.range (d + 1), (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m)
  set S1 := ∑ m ∈ Finset.range (d + 1), (m : ℝ) * (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m)
  set S2 := ∑ m ∈ Finset.range (d + 1), (m : ℝ) ^ 2 * (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m)
  have hexp :
      ∑ m ∈ Finset.range (d + 1),
        (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m) * (256 * (m : ℝ) - (d : ℝ)) ^ 2 =
      256 ^ 2 * S2 - 512 * (d : ℝ) * S1 + (d : ℝ) ^ 2 * S0 := by
    dsimp [S2, S1, S0]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _; ring
  rw [hexp]
  have h4 :
      4 * (256 ^ 2 * S2 - 512 * (d : ℝ) * S1 + (d : ℝ) ^ 2 * S0) =
      4 * ((d : ℝ) * 255 * 512 ^ d) := by
    calc
      4 * (256 ^ 2 * S2 - 512 * (d : ℝ) * S1 + (d : ℝ) ^ 2 * S0)
          = 512 ^ 2 * S2 - 4 * (d : ℝ) * (512 * S1) + 4 * (d : ℝ) ^ 2 * S0 := by ring
      _ = (d : ℝ) * 2 * (510 + (d : ℝ) * 2) * 512 ^ d -
            4 * (d : ℝ) * ((d : ℝ) * 2 * 512 ^ d) +
            4 * (d : ℝ) ^ 2 * 512 ^ d := by rw [h2, h1, h0]
      _ = 4 * ((d : ℝ) * 255 * 512 ^ d) := by ring
  linarith only [h4]

/-- **Chebyshev low-tail bound for `Bin(d, 1/256)`:**
    for every `d ≥ 1`, `Pr(512 * m < d) ≤ 1020 / d`. -/
theorem binom_2_510_low_tail (d : ℕ) (hd : 1 ≤ d) :
    (∑ m ∈ (Finset.range (d + 1)).filter (fun m => 512 * m < d),
      (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m)) / (512 : ℝ) ^ d ≤ 1020 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h512_pos : (0 : ℝ) < (512 : ℝ) ^ d := by positivity
  have hcheb :
      ((d : ℝ) ^ 2 / 4) *
        (∑ m ∈ (Finset.range (d + 1)).filter (fun m => 512 * m < d),
          (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m)) ≤
      ∑ m ∈ Finset.range (d + 1),
        (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m) * (256 * (m : ℝ) - (d : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    have hstep1 :
        ∑ m ∈ (Finset.range (d + 1)).filter (fun m => 512 * m < d),
          ((d : ℝ) ^ 2 / 4) * ((Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m)) ≤
        ∑ m ∈ (Finset.range (d + 1)).filter (fun m => 512 * m < d),
          (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m) * (256 * (m : ℝ) - (d : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro m hm
      have hlt : 512 * m < d := (Finset.mem_filter.mp hm).2
      have hltR : 512 * (m : ℝ) < (d : ℝ) := by exact_mod_cast hlt
      have hsq : (d : ℝ) ^ 2 / 4 ≤ (256 * (m : ℝ) - (d : ℝ)) ^ 2 := by nlinarith
      have hw_nn : (0 : ℝ) ≤ (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m) := by positivity
      have hm_le := mul_le_mul_of_nonneg_left hsq hw_nn
      linarith only [hm_le]
    have hstep2 :
        ∑ m ∈ (Finset.range (d + 1)).filter (fun m => 512 * m < d),
          (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m) * (256 * (m : ℝ) - (d : ℝ)) ^ 2 ≤
        ∑ m ∈ Finset.range (d + 1),
          (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m) * (256 * (m : ℝ) - (d : ℝ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun m _ _ => by positivity)
    exact hstep1.trans hstep2
  rw [binom_2_510_variance d] at hcheb
  rw [div_le_div_iff₀ h512_pos hd_pos]
  have hmul : (d : ℝ) * ((d : ℝ) *
      ∑ m ∈ (Finset.range (d + 1)).filter (fun m => 512 * m < d),
        (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m)) ≤
      (d : ℝ) * (1020 * (512 : ℝ) ^ d) := by
    linarith only [hcheb]
  have hcancel := le_of_mul_le_mul_left hmul hd_pos
  linarith only [hcancel]

/-! ## 3. Length-9 Block Concatenation, Coin Loops, and Skeleton Decomposition -/

/-- Concatenation factorization of `wordAff`: `w₂ ++ w₁` runs `w₁` first from `s`, then `w₂`. -/
lemma wordAff_append (s : Fin 5) (w₂ w₁ : List Bool) :
    (wordAff s (w₂ ++ w₁)).1 = (wordAff (wordAff s w₁).1 w₂).1 ∧
    (wordAff s (w₂ ++ w₁)).2.1 = (wordAff (wordAff s w₁).1 w₂).2.1 * (wordAff s w₁).2.1 := by
  induction w₂ with
  | nil => simp [wordAff]
  | cons b w₂ ih =>
    rcases ih with ⟨hs, hA⟩
    cases b
    · simp only [List.cons_append, wordAff, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by rw [hs], hA⟩
    · simp only [List.cons_append, wordAff, ↓reduceIte]
      exact ⟨by rw [hs], by rw [hs, hA]; ring⟩

/-- Equivalence splitting a length-`9 * (d + 1)` word into its newest `9 * d` bits (`w_head`)
    and oldest length-9 block (`w_tail`). -/
def blockSplitEquiv (d : ℕ) :
    (Fin (9 * d) → Bool) × (Fin 9 → Bool) ≃ (Fin (9 * (d + 1)) → Bool) where
  toFun p := Fin.addCases p.1 p.2
  invFun w := (fun i => w (Fin.castAdd 9 i), fun j => w (Fin.natAdd (9 * d) j))
  left_inv p := by
    rcases p with ⟨w1, w2⟩
    apply Prod.ext
    · ext i; dsimp only; exact Fin.addCases_left i
    · ext j; dsimp only; exact Fin.addCases_right j
  right_inv w := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro j; dsimp only; exact Fin.addCases_left j
    · intro j; dsimp only; exact Fin.addCases_right j

lemma list_ofFn_blockSplit {d : ℕ} (w1 : Fin (9 * d) → Bool) (w2 : Fin 9 → Bool) :
    List.ofFn (blockSplitEquiv d (w1, w2)) = List.ofFn w1 ++ List.ofFn w2 := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, blockSplitEquiv, Equiv.coe_fn_mk]
    by_cases hlt : i < 9 * d
    · rw [List.getElem_append_left (by simpa using hlt)]
      simp only [List.getElem_ofFn]
      have hcast : (⟨i, hi1⟩ : Fin (9 * (d + 1))) = Fin.castAdd 9 ⟨i, hlt⟩ := by
        ext; rfl
      rw [hcast, Fin.addCases_left]
    · have hge : 9 * d ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right (by simpa using hge)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      have hnat : (⟨i, hi1⟩ : Fin (9 * (d + 1))) = Fin.natAdd (9 * d) ⟨i - 9 * d, by omega⟩ := by
        ext; dsimp [Fin.natAdd]; omega
      rw [hnat]
      exact Fin.addCases_right _

/-- Explicit bijection between `d`-block sequences `Fin d → (Fin 9 → Bool)` (oldest block at
    index `0`) and raw length-`9 * d` words `Fin (9 * d) → Bool`. -/
def blocksEquiv : ∀ d : ℕ, (Fin d → (Fin 9 → Bool)) ≃ (Fin (9 * d) → Bool)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun B => by ext i; exact Fin.elim0 i
      right_inv := fun w => by ext i; exact Fin.elim0 i }
  | d + 1 =>
    { toFun := fun B => blockSplitEquiv d (blocksEquiv d (fun i => B i.succ), B 0)
      invFun := fun w =>
        let p := (blockSplitEquiv d).symm w
        Fin.cons p.2 ((blocksEquiv d).symm p.1)
      left_inv := fun B => by
        simp only [Equiv.symm_apply_apply]
        ext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; simp [Fin.cons_succ]
      right_inv := fun w => by
        simp only [Fin.cons_zero, Fin.cons_succ, Equiv.apply_symm_apply, Prod.mk.eta] }

/-- Forward `d`-block evaluation `(end_state, ∏_{i < d} A_i)` on `Fin d → (Fin 9 → Bool)`. -/
def blockEval : ∀ {d : ℕ}, Fin 5 → (Fin d → (Fin 9 → Bool)) → Fin 5 × ℕ
  | 0, s, _ => (s, 1)
  | _ + 1, s, B =>
    let step := wordAff s (List.ofFn (B 0))
    let rest := blockEval step.1 (fun i => B i.succ)
    (rest.1, rest.2 * step.2.1)

/-- Exact correspondence between `d`-block evaluation `blockEval` and raw `wordAff` on
    `Fin (9 * d) → Bool` via `blocksEquiv d`. -/
theorem blockEval_eq_wordAff : ∀ (d : ℕ) (s : Fin 5) (B : Fin d → (Fin 9 → Bool)),
    (blockEval s B).1 = (wordAff s (List.ofFn (blocksEquiv d B))).1 ∧
    (blockEval s B).2 = (wordAff s (List.ofFn (blocksEquiv d B))).2.1
  | 0, s, B => by
    simp [blockEval, wordAff]
  | d + 1, s, B => by
    simp only [blockEval, blocksEquiv, Equiv.coe_fn_mk, list_ofFn_blockSplit]
    have hih := blockEval_eq_wordAff d (wordAff s (List.ofFn (B 0))).1 (fun i => B i.succ)
    have happ := wordAff_append s (List.ofFn (blocksEquiv d (fun i => B i.succ))) (List.ofFn (B 0))
    exact ⟨hih.1.trans happ.1.symm, by rw [hih.2, happ.2]⟩

/-- Newest-first length-9 coin loop `0` (`prodLoop000 s` reversed) at state `s`. -/
def coinLoop0 (s : Fin 5) : Fin 9 → Bool :=
  fun i => (prodLoop000 s).reverse.get
    (Fin.cast (by rw [List.length_reverse, (prodLoop000_length_and_return s).1]) i)

/-- Newest-first length-9 coin loop `1` (`offsetLoopA s` reversed) at state `s`. -/
def coinLoop1 (s : Fin 5) : Fin 9 → Bool :=
  fun i => (offsetLoopA s).reverse.get
    (Fin.cast (by rw [List.length_reverse, (offsetLoop_lengths s).1]) i)

lemma list_ofFn_coinLoop0 (s : Fin 5) :
    List.ofFn (coinLoop0 s) = (prodLoop000 s).reverse := by
  apply List.ext_getElem
  · simp [(prodLoop000_length_and_return s).1]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, coinLoop0, List.get_eq_getElem, Fin.val_cast]

lemma list_ofFn_coinLoop1 (s : Fin 5) :
    List.ofFn (coinLoop1 s) = (offsetLoopA s).reverse := by
  apply List.ext_getElem
  · simp [(offsetLoop_lengths s).1]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, coinLoop1, List.get_eq_getElem, Fin.val_cast]

/-- Both length-9 coin loops return to `s`, satisfy exact product ratio `A_1 = 15 * A_0`,
    and are distinct (`coinLoop0 s ≠ coinLoop1 s`). -/
theorem coinLoop_properties (s : Fin 5) :
    (wordAff s (List.ofFn (coinLoop0 s))).1 = s ∧
    (wordAff s (List.ofFn (coinLoop1 s))).1 = s ∧
    (wordAff s (List.ofFn (coinLoop1 s))).2.1 = 15 * (wordAff s (List.ofFn (coinLoop0 s))).2.1 ∧
    coinLoop0 s ≠ coinLoop1 s := by
  have h0 : wordAff s (List.ofFn (coinLoop0 s)) = wordAffFwd s (prodLoop000 s) := by
    rw [list_ofFn_coinLoop0]; rfl
  have h1 : wordAff s (List.ofFn (coinLoop1 s)) = wordAffFwd s (offsetLoopA s) := by
    rw [list_ofFn_coinLoop1]; rfl
  have hret0 : (wordAff s (List.ofFn (coinLoop0 s))).1 = s := by
    rw [h0]; exact (prodLoop000_length_and_return s).2
  have hret1 : (wordAff s (List.ofFn (coinLoop1 s))).1 = s := by
    rw [h1]; exact (offsetLoop_returns_to_state s).1
  have hrat : (wordAff s (List.ofFn (coinLoop1 s))).2.1 =
      15 * (wordAff s (List.ofFn (coinLoop0 s))).2.1 := by
    rw [h0, h1]; exact prodLoop_ratio_15 s
  have hne : coinLoop0 s ≠ coinLoop1 s := by
    intro heq
    rw [heq] at hrat
    have hpos : 0 < (wordAff s (List.ofFn (coinLoop1 s))).2.1 := wordAff_A_pos s _
    omega
  exact ⟨hret0, hret1, hrat, hne⟩

/-- Predicate testing whether a length-9 block `b` is one of the two coin loops at state `s`. -/
def isCoinBlock (s : Fin 5) (b : Fin 9 → Bool) : Bool :=
  decide (b = coinLoop0 s ∨ b = coinLoop1 s)

lemma card_nonCoinBlocks (s : Fin 5) :
    (Finset.univ.filter (fun b : Fin 9 → Bool => isCoinBlock s b = false)).card = 510 := by
  have hcoin_set :
      Finset.univ.filter (fun b : Fin 9 → Bool => isCoinBlock s b = true) =
        {coinLoop0 s, coinLoop1 s} := by
    ext b
    simp [isCoinBlock]
  have hcoin_card :
      (Finset.univ.filter (fun b : Fin 9 → Bool => isCoinBlock s b = true)).card = 2 := by
    rw [hcoin_set, Finset.card_pair (coinLoop_properties s).2.2.2]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 9 → Bool)))
    (p := fun b => isCoinBlock s b = true)
  have hnot : Finset.univ.filter (fun b : Fin 9 → Bool => ¬ isCoinBlock s b = true) =
      Finset.univ.filter (fun b : Fin 9 → Bool => isCoinBlock s b = false) := by
    ext b; simp
  rw [hnot, hcoin_card] at htot
  have huniv : (Finset.univ : Finset (Fin 9 → Bool)).card = 512 := by
    simp
  omega

/-- Number of coin blocks encountered along a length-`9 * d` word `w` starting from `s`. -/
def coinCount : ∀ {d : ℕ}, Fin 5 → (Fin (9 * d) → Bool) → ℕ
  | 0, _, _ => 0
  | d + 1, s, w =>
    let p := (blockSplitEquiv d).symm w
    let s' := (wordAff s (List.ofFn p.2)).1
    (if isCoinBlock s p.2 then 1 else 0) + coinCount s' p.1

/-- Number of coin blocks equal to `coinLoop1` ("heads") along `w` starting from `s`. -/
def headsCount : ∀ {d : ℕ}, Fin 5 → (Fin (9 * d) → Bool) → ℕ
  | 0, _, _ => 0
  | d + 1, s, w =>
    let p := (blockSplitEquiv d).symm w
    let s' := (wordAff s (List.ofFn p.2)).1
    (if p.2 = coinLoop1 s then 1 else 0) + headsCount s' p.1

/-- Coin skeleton of `w` from `s`: replaces every `coinLoop1 c` block by `coinLoop0 c`
    (preserving all block boundary states, all non-coin blocks, and `coinCount`). -/
def coinSkeleton : ∀ {d : ℕ}, Fin 5 → (Fin (9 * d) → Bool) → (Fin (9 * d) → Bool)
  | 0, _, w => w
  | d + 1, s, w =>
    let p := (blockSplitEquiv d).symm w
    let s' := (wordAff s (List.ofFn p.2)).1
    let b' := if p.2 = coinLoop1 s then coinLoop0 s else p.2
    blockSplitEquiv d (coinSkeleton s' p.1, b')

lemma coinCount_le : ∀ {d : ℕ} (s : Fin 5) (w : Fin (9 * d) → Bool), coinCount s w ≤ d
  | 0, _, _ => le_rfl
  | d + 1, s, w => by
    simp only [coinCount]
    have hih := coinCount_le (wordAff s (List.ofFn ((blockSplitEquiv d).symm w).2)).1
      ((blockSplitEquiv d).symm w).1
    split_ifs <;> omega

lemma coinSkeleton_idem : ∀ {d : ℕ} (s : Fin 5) (w : Fin (9 * d) → Bool),
    coinSkeleton s (coinSkeleton s w) = coinSkeleton s w
  | 0, _, _ => rfl
  | d + 1, s, w => by
    simp only [coinSkeleton, Equiv.symm_apply_apply]
    set p := (blockSplitEquiv d).symm w
    by_cases h1 : p.2 = coinLoop1 s
    · have hne : coinLoop0 s ≠ coinLoop1 s := (coinLoop_properties s).2.2.2
      have hret0 : (wordAff s (List.ofFn (coinLoop0 s))).1 = s := (coinLoop_properties s).1
      have hret1 : (wordAff s (List.ofFn (coinLoop1 s))).1 = s := (coinLoop_properties s).2.1
      simp only [h1, ↓reduceIte, hne, hret0, hret1]
      congr 1
      exact Prod.ext (coinSkeleton_idem s p.1) rfl
    · simp only [h1, ↓reduceIte]
      congr 1
      exact Prod.ext (coinSkeleton_idem _ p.1) rfl

lemma coinCount_coinSkeleton : ∀ {d : ℕ} (s : Fin 5) (w : Fin (9 * d) → Bool),
    coinCount s (coinSkeleton s w) = coinCount s w
  | 0, _, _ => rfl
  | d + 1, s, w => by
    simp only [coinCount, coinSkeleton, Equiv.symm_apply_apply]
    set p := (blockSplitEquiv d).symm w
    by_cases h1 : p.2 = coinLoop1 s
    · have hret0 : (wordAff s (List.ofFn (coinLoop0 s))).1 = s := (coinLoop_properties s).1
      have hret1 : (wordAff s (List.ofFn (coinLoop1 s))).1 = s := (coinLoop_properties s).2.1
      have hc0 : isCoinBlock s (coinLoop0 s) = true := by simp [isCoinBlock]
      have hc1 : isCoinBlock s (coinLoop1 s) = true := by simp [isCoinBlock]
      simp only [h1, ↓reduceIte, hret0, hret1, hc0, hc1]
      rw [coinCount_coinSkeleton s p.1]
    · simp only [h1, ↓reduceIte]
      rw [coinCount_coinSkeleton _ p.1]

/-- **Exact product factorization through the coin skeleton:**
    `A(s, w) = A(s, coinSkeleton s w) * 15^(headsCount s w)`. -/
theorem wordAff_A_eq_skeleton_mul_pow15 : ∀ {d : ℕ} (s : Fin 5) (w : Fin (9 * d) → Bool),
    (wordAff s (List.ofFn w)).2.1 =
      (wordAff s (List.ofFn (coinSkeleton s w))).2.1 * 15 ^ (headsCount s w)
  | 0, s, w => by
    simp [headsCount]
  | d + 1, s, w => by
    set p := (blockSplitEquiv d).symm w
    have hw : w = blockSplitEquiv d (p.1, p.2) := by
      rw [Prod.mk.eta]; exact ((blockSplitEquiv d).apply_symm_apply w).symm
    rw [hw]
    simp only [coinSkeleton, headsCount, Equiv.symm_apply_apply, list_ofFn_blockSplit]
    have happ1 := wordAff_append s (List.ofFn p.1) (List.ofFn p.2)
    rw [happ1.2]
    by_cases h1 : p.2 = coinLoop1 s
    · have hret0 : (wordAff s (List.ofFn (coinLoop0 s))).1 = s := (coinLoop_properties s).1
      have hret1 : (wordAff s (List.ofFn (coinLoop1 s))).1 = s := (coinLoop_properties s).2.1
      have hrat : (wordAff s (List.ofFn (coinLoop1 s))).2.1 =
          15 * (wordAff s (List.ofFn (coinLoop0 s))).2.1 := (coinLoop_properties s).2.2.1
      simp only [h1, ↓reduceIte]
      have happ2 := wordAff_append s (List.ofFn (coinSkeleton (wordAff s (List.ofFn (coinLoop1 s))).1 p.1))
        (List.ofFn (coinLoop0 s))
      rw [happ2.2, hret0, hret1, hrat]
      have hih := wordAff_A_eq_skeleton_mul_pow15 s p.1
      rw [hih, pow_add, pow_one]; ring
    · simp only [h1, ↓reduceIte, Nat.zero_add]
      have happ2 := wordAff_append s (List.ofFn (coinSkeleton (wordAff s (List.ofFn p.2)).1 p.1))
        (List.ofFn p.2)
      rw [happ2.2]
      have hih := wordAff_A_eq_skeleton_mul_pow15 (wordAff s (List.ofFn p.2)).1 p.1
      rw [hih]; ring

/-- Exact fiber bound: at most `C(coinCount s skel, h)` words `w` have skeleton `skel` and
    exact head count `h`. -/
theorem card_skeleton_fiber_heads_le :
    ∀ {d : ℕ} (s : Fin 5) (skel : Fin (9 * d) → Bool) (h : ℕ),
      (Finset.univ.filter (fun w : Fin (9 * d) → Bool =>
        coinSkeleton s w = skel ∧ headsCount s w = h)).card ≤
        Nat.choose (coinCount s skel) h
  | 0, s, skel, h => by
    cases h with
    | zero =>
      have hle : (Finset.univ.filter (fun w : Fin (9 * 0) → Bool =>
          coinSkeleton s w = skel ∧ headsCount s w = 0)).card ≤
          (Finset.univ : Finset (Fin (9 * 0) → Bool)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      simpa [coinCount] using hle
    | succ h =>
      have hemp : Finset.univ.filter (fun w : Fin (9 * 0) → Bool =>
          coinSkeleton s w = skel ∧ headsCount s w = h + 1) = ∅ := by
        ext w; simp [headsCount]
      simp [hemp]
  | d + 1, s, skel, h => by
    set q := (blockSplitEquiv d).symm skel
    have hskel : skel = blockSplitEquiv d q := ((blockSplitEquiv d).apply_symm_apply skel).symm
    have hrew :
        (Finset.univ.filter (fun w : Fin (9 * (d + 1)) → Bool =>
          coinSkeleton s w = skel ∧ headsCount s w = h)).card =
        (Finset.univ.filter (fun p : (Fin (9 * d) → Bool) × (Fin 9 → Bool) =>
          coinSkeleton s (blockSplitEquiv d p) = blockSplitEquiv d q ∧
          headsCount s (blockSplitEquiv d p) = h)).card := by
      rw [hskel]
      refine Finset.card_bij (fun w _ => (blockSplitEquiv d).symm w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hw ⊢
        exact hw
      · intro w₁ _ w₂ _ heq
        exact (blockSplitEquiv d).symm.injective heq
      · intro p hp
        refine ⟨blockSplitEquiv d p, ?_, Equiv.symm_apply_apply _ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    rw [hrew]
    by_cases hcoin : isCoinBlock s q.2 = true
    · -- Only two possible values for `p.2`: `coinLoop0 s` and `coinLoop1 s` (when `q.2 = coinLoop0 s`)
      have hsub :
          Finset.univ.filter (fun p : (Fin (9 * d) → Bool) × (Fin 9 → Bool) =>
            coinSkeleton s (blockSplitEquiv d p) = blockSplitEquiv d q ∧
            headsCount s (blockSplitEquiv d p) = h) ⊆
          (Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
            coinSkeleton s w1 = q.1 ∧ headsCount s w1 = h)).map
              ⟨fun w1 => (w1, coinLoop0 s), fun _ _ heq => (Prod.mk.inj heq).1⟩ ∪
          (Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
            coinSkeleton s w1 = q.1 ∧ 1 + headsCount s w1 = h)).map
              ⟨fun w1 => (w1, coinLoop1 s), fun _ _ heq => (Prod.mk.inj heq).1⟩ := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, coinSkeleton, headsCount,
          Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Prod.ext_iff] at hp
        rcases hp with ⟨⟨hsk1, hsk2⟩, hhd⟩
        by_cases hp2 : p.2 = coinLoop1 s
        · have hret1 : (wordAff s (List.ofFn (coinLoop1 s))).1 = s := (coinLoop_properties s).2.1
          simp only [hp2, ↓reduceIte, hret1] at hsk1 hhd
          refine Finset.mem_union_right _ ?_
          rw [Finset.mem_map]
          exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk1, hhd⟩, Prod.ext rfl hp2.symm⟩
        · simp only [hp2, ↓reduceIte, Nat.zero_add] at hsk2 hhd
          have hq2_eq : p.2 = coinLoop0 s := by
            have hq2 : q.2 = coinLoop0 s ∨ q.2 = coinLoop1 s := by
              simpa [isCoinBlock] using hcoin
            rw [← hsk2] at hq2
            exact hq2.resolve_right hp2
          have hret0 : (wordAff s (List.ofFn p.2)).1 = s := by
            rw [hq2_eq]; exact (coinLoop_properties s).1
          rw [hret0] at hsk1 hhd
          refine Finset.mem_union_left _ ?_
          rw [Finset.mem_map]
          exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk1, hhd⟩, Prod.ext rfl hq2_eq.symm⟩
      have hcard_le := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      simp only [Finset.card_map] at hcard_le
      have hretq : (wordAff s (List.ofFn q.2)).1 = s := by
        have hq2 : q.2 = coinLoop0 s ∨ q.2 = coinLoop1 s := by simpa [isCoinBlock] using hcoin
        rcases hq2 with hq0 | hq1
        · rw [hq0]; exact (coinLoop_properties s).1
        · rw [hq1]; exact (coinLoop_properties s).2.1
      have hcc : coinCount s skel = coinCount s q.1 + 1 := by
        conv_lhs => rw [hskel]
        simp only [coinCount, Equiv.symm_apply_apply, hcoin, ↓reduceIte, hretq]
        ring
      rw [hcc]
      have h0 := card_skeleton_fiber_heads_le s q.1 h
      cases h with
      | zero =>
        have hemp : Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
            coinSkeleton s w1 = q.1 ∧ 1 + headsCount s w1 = 0) = ∅ := by
          ext w1; simp
        rw [hemp, Finset.card_empty, add_zero] at hcard_le
        simpa using hcard_le.trans h0
      | succ h =>
        have h1_set : Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
            coinSkeleton s w1 = q.1 ∧ 1 + headsCount s w1 = h + 1) =
            Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
            coinSkeleton s w1 = q.1 ∧ headsCount s w1 = h) := by
          ext w1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_congr_right fun _ => by omega
        rw [h1_set] at hcard_le
        have h1 := card_skeleton_fiber_heads_le s q.1 h
        rw [Nat.choose_succ_succ]
        exact hcard_le.trans ((Nat.add_le_add h0 h1).trans_eq (Nat.add_comm _ _))
    · -- Non-coin block: `p.2` is uniquely forced to equal `q.2`
      have hq2_ne1 : q.2 ≠ coinLoop1 s := by
        intro heq; apply hcoin; simp [isCoinBlock, heq]
      have hsub :
          Finset.univ.filter (fun p : (Fin (9 * d) → Bool) × (Fin 9 → Bool) =>
            coinSkeleton s (blockSplitEquiv d p) = blockSplitEquiv d q ∧
            headsCount s (blockSplitEquiv d p) = h) ⊆
          (Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
            coinSkeleton (wordAff s (List.ofFn q.2)).1 w1 = q.1 ∧
            headsCount (wordAff s (List.ofFn q.2)).1 w1 = h)).map
              ⟨fun w1 => (w1, q.2), fun _ _ heq => (Prod.mk.inj heq).1⟩ := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, coinSkeleton, headsCount,
          Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Prod.ext_iff] at hp
        rcases hp with ⟨⟨hsk1, hsk2⟩, hhd⟩
        have hp2_ne1 : p.2 ≠ coinLoop1 s := by
          intro hp1
          simp only [hp1, ↓reduceIte] at hsk2
          apply hcoin; simp [isCoinBlock, ← hsk2]
        simp only [hp2_ne1, ↓reduceIte, Nat.zero_add] at hsk2 hhd
        rw [hsk2] at hsk1 hhd
        rw [Finset.mem_map]
        exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk1, hhd⟩, Prod.ext rfl hsk2.symm⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_map] at hcard_le
      have hcc : coinCount s skel = coinCount (wordAff s (List.ofFn q.2)).1 q.1 := by
        conv_lhs => rw [hskel]
        simp only [coinCount, Equiv.symm_apply_apply, hcoin, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add]
      rw [hcc]
      exact hcard_le.trans (card_skeleton_fiber_heads_le (wordAff s (List.ofFn q.2)).1 q.1 h)

/-- Exact count of fixed-point skeletons with `m` coin blocks:
    `#{skel | coinSkeleton s skel = skel ∧ coinCount s skel = m} = C(d, m) * 510^(d - m)`. -/
theorem card_fixed_skeletons_eq :
    ∀ (d : ℕ) (s : Fin 5) (m : ℕ),
      (Finset.univ.filter (fun skel : Fin (9 * d) → Bool =>
        coinSkeleton s skel = skel ∧ coinCount s skel = m)).card =
        Nat.choose d m * 510 ^ (d - m)
  | 0, s, m => by
    cases m with
    | zero =>
      have h : Finset.univ.filter (fun skel : Fin (9 * 0) → Bool =>
          coinSkeleton s skel = skel ∧ coinCount s skel = 0) = Finset.univ := by
        ext skel; simp [coinSkeleton, coinCount]
      rw [h]; simp
    | succ m =>
      have h : Finset.univ.filter (fun skel : Fin (9 * 0) → Bool =>
          coinSkeleton s skel = skel ∧ coinCount s skel = m + 1) = ∅ := by
        ext skel; simp [coinCount]
      rw [h]; simp
  | d + 1, s, m => by
    have hrew :
        (Finset.univ.filter (fun skel : Fin (9 * (d + 1)) → Bool =>
          coinSkeleton s skel = skel ∧ coinCount s skel = m)).card =
        ∑ b : Fin 9 → Bool,
          (Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
            coinSkeleton s (blockSplitEquiv d (w1, b)) = blockSplitEquiv d (w1, b) ∧
            coinCount s (blockSplitEquiv d (w1, b)) = m)).card := by
      have hbij :
          (Finset.univ.filter (fun skel : Fin (9 * (d + 1)) → Bool =>
            coinSkeleton s skel = skel ∧ coinCount s skel = m)).card =
          (Finset.univ.filter (fun p : (Fin (9 * d) → Bool) × (Fin 9 → Bool) =>
            coinSkeleton s (blockSplitEquiv d p) = blockSplitEquiv d p ∧
            coinCount s (blockSplitEquiv d p) = m)).card := by
        refine Finset.card_bij (fun skel _ => (blockSplitEquiv d).symm skel) ?_ ?_ ?_
        · intro skel hskel
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hskel ⊢
          exact hskel
        · intro s₁ _ s₂ _ heq
          exact (blockSplitEquiv d).symm.injective heq
        · intro p hp
          refine ⟨blockSplitEquiv d p, ?_, Equiv.symm_apply_apply _ _⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
      rw [hbij]
      trans (∑ b : Fin 9 → Bool,
        ((Finset.univ.filter (fun p : (Fin (9 * d) → Bool) × (Fin 9 → Bool) =>
          coinSkeleton s (blockSplitEquiv d p) = blockSplitEquiv d p ∧
          coinCount s (blockSplitEquiv d p) = m)).filter (fun p => p.2 = b)).card)
      · rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2
          exact hne (hp1.2.symm.trans hp2.2)
      · apply Finset.sum_congr rfl
        intro b _
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨⟨h1, h2⟩, rfl⟩
          exact ⟨h1, h2⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
        · intro w1 hw1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1
          exact ⟨(w1, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩, rfl⟩, rfl⟩
    rw [hrew]
    have hterm : ∀ b : Fin 9 → Bool,
        (Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
          coinSkeleton s (blockSplitEquiv d (w1, b)) = blockSplitEquiv d (w1, b) ∧
          coinCount s (blockSplitEquiv d (w1, b)) = m)).card =
        if b = coinLoop0 s then
          (if m = 0 then 0 else Nat.choose d (m - 1) * 510 ^ (d - (m - 1)))
        else if isCoinBlock s b = false then
          Nat.choose d m * 510 ^ (d - m)
        else 0 := by
      intro b
      by_cases hb0 : b = coinLoop0 s
      · have hbne1 : b ≠ coinLoop1 s := by rw [hb0]; exact (coinLoop_properties s).2.2.2
        have hcb : isCoinBlock s b = true := by simp [isCoinBlock, hb0]
        have hret0 : (wordAff s (List.ofFn b)).1 = s := by rw [hb0]; exact (coinLoop_properties s).1
        simp only [hb0, ↓reduceIte]
        have hsimp :
            Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
              coinSkeleton s (blockSplitEquiv d (w1, coinLoop0 s)) = blockSplitEquiv d (w1, coinLoop0 s) ∧
              coinCount s (blockSplitEquiv d (w1, coinLoop0 s)) = m) =
            Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
              coinSkeleton s w1 = w1 ∧ 1 + coinCount s w1 = m) := by
          ext w1
          have hne01 : coinLoop0 s ≠ coinLoop1 s := (coinLoop_properties s).2.2.2
          have hret0' : (wordAff s (List.ofFn (coinLoop0 s))).1 = s := (coinLoop_properties s).1
          have hcb0 : isCoinBlock s (coinLoop0 s) = true := by simp [isCoinBlock]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, coinSkeleton, coinCount,
            Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Prod.ext_iff, hne01, ↓reduceIte,
            hcb0, hret0', and_true]
        rw [hsimp]
        cases m with
        | zero =>
          have hemp : Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
              coinSkeleton s w1 = w1 ∧ 1 + coinCount s w1 = 0) = ∅ := by
            ext w1; simp
          rw [hemp]; simp
        | succ m =>
          have hset : Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
              coinSkeleton s w1 = w1 ∧ 1 + coinCount s w1 = m + 1) =
              Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
              coinSkeleton s w1 = w1 ∧ coinCount s w1 = m) := by
            ext w1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact and_congr_right fun _ => by omega
          rw [hset]
          simpa using card_fixed_skeletons_eq d s m
      · simp only [hb0, ↓reduceIte]
        by_cases hcb : isCoinBlock s b = false
        · have hbne1 : b ≠ coinLoop1 s := by
            intro heq; simp [isCoinBlock, heq] at hcb
          simp only [hcb, ↓reduceIte]
          have hsimp :
              Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
                coinSkeleton s (blockSplitEquiv d (w1, b)) = blockSplitEquiv d (w1, b) ∧
                coinCount s (blockSplitEquiv d (w1, b)) = m) =
              Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
                coinSkeleton (wordAff s (List.ofFn b)).1 w1 = w1 ∧
                coinCount (wordAff s (List.ofFn b)).1 w1 = m) := by
            ext w1
            simp [coinSkeleton, coinCount, hbne1, hcb]
          rw [hsimp]
          exact card_fixed_skeletons_eq d (wordAff s (List.ofFn b)).1 m
        · -- `b = coinLoop1 s`, which is never fixed by `coinSkeleton`
          have hb1 : b = coinLoop1 s := by
            have h := Bool.eq_true_of_not_eq_false hcb
            have hor : b = coinLoop0 s ∨ b = coinLoop1 s := by simpa [isCoinBlock] using h
            exact hor.resolve_left hb0
          have hemp : Finset.univ.filter (fun w1 : Fin (9 * d) → Bool =>
              coinSkeleton s (blockSplitEquiv d (w1, b)) = blockSplitEquiv d (w1, b) ∧
              coinCount s (blockSplitEquiv d (w1, b)) = m) = ∅ := by
            ext w1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and, coinSkeleton, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq,
              Prod.ext_iff, hb1, ↓reduceIte]
            intro h _
            exact (coinLoop_properties s).2.2.2 h.2
          rw [hemp]; simp [hcb]
    simp_rw [hterm]
    -- Split sum into the single term `b = coinLoop0 s` and the 510 non-coin blocks
    have hsplit_sum :
        (∑ b : Fin 9 → Bool,
          if b = coinLoop0 s then
            (if m = 0 then 0 else Nat.choose d (m - 1) * 510 ^ (d - (m - 1)))
          else if isCoinBlock s b = false then
            Nat.choose d m * 510 ^ (d - m)
          else 0) =
        (if m = 0 then 0 else Nat.choose d (m - 1) * 510 ^ (d - (m - 1))) +
        510 * (Nat.choose d m * 510 ^ (d - m)) := by
      have hdisj : ∀ b : Fin 9 → Bool,
          (if b = coinLoop0 s then
            (if m = 0 then 0 else Nat.choose d (m - 1) * 510 ^ (d - (m - 1)))
          else if isCoinBlock s b = false then
            Nat.choose d m * 510 ^ (d - m)
          else 0) =
          (if b = coinLoop0 s then
            (if m = 0 then 0 else Nat.choose d (m - 1) * 510 ^ (d - (m - 1))) else 0) +
          (if isCoinBlock s b = false then Nat.choose d m * 510 ^ (d - m) else 0) := by
        intro b
        by_cases hb0 : b = coinLoop0 s
        · have hcb : isCoinBlock s (coinLoop0 s) = true := by simp [isCoinBlock]
          simp [hb0, hcb]
        · simp [hb0]
      simp_rw [hdisj]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (coinLoop0 s)]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        card_nonCoinBlocks s]
    rw [hsplit_sum]
    cases m with
    | zero =>
      simp [pow_succ]; ring
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.choose_succ_succ]
      by_cases hmd : m < d
      · have hexp : d - m = (d - (m + 1)) + 1 := by omega
        have hexp2 : d + 1 - (m + 1) = d - m := by omega
        rw [hexp2, hexp, pow_succ]; ring
      · by_cases hmeq : m = d
        · subst hmeq
          simp [Nat.choose_succ_self]
        · have hgt : d < m := by omega
          simp [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt (by omega : d < m + 1)]

/-- **Key m-coin product atom count bound:**
    at fixed coin-block count `m`, at most `C(d, m) * C(m, m / 2) * 510^(d - m)` words
    satisfy `coinCount s w = m ∧ A(s, w) = D`. -/
theorem card_coinCount_and_prod_le (d : ℕ) (s : Fin 5) (m D : ℕ) :
    (Finset.univ.filter (fun w : Fin (9 * d) → Bool =>
      coinCount s w = m ∧ (wordAff s (List.ofFn w)).2.1 = D)).card ≤
      Nat.choose d m * 510 ^ (d - m) * Nat.choose m (m / 2) := by
  set S_w := Finset.univ.filter (fun w : Fin (9 * d) → Bool =>
    coinCount s w = m ∧ (wordAff s (List.ofFn w)).2.1 = D)
  set S_sk := Finset.univ.filter (fun skel : Fin (9 * d) → Bool =>
    coinSkeleton s skel = skel ∧ coinCount s skel = m)
  have hmaps : ∀ w ∈ S_w, coinSkeleton s w ∈ S_sk := by
    intro w hw
    simp only [S_w, S_sk, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨coinSkeleton_idem s w, (coinCount_coinSkeleton s w).trans hw.1⟩
  have hfib_sum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hfib_sum]
  have hfib_bound : ∀ skel ∈ S_sk,
      (S_w.filter (fun w => coinSkeleton s w = skel)).card ≤ Nat.choose m (m / 2) := by
    intro skel hskel
    have hcc : coinCount s skel = m := (Finset.mem_filter.mp hskel).2.2
    by_cases hne : (S_w.filter (fun w => coinSkeleton s w = skel)).Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      set h₀ := headsCount s w₀
      have hsub : S_w.filter (fun w => coinSkeleton s w = skel) ⊆
          Finset.univ.filter (fun w : Fin (9 * d) → Bool =>
            coinSkeleton s w = skel ∧ headsCount s w = h₀) := by
        intro w hw
        simp only [S_w, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw₀ ⊢
        refine ⟨hw.2, ?_⟩
        have hA0 := wordAff_A_eq_skeleton_mul_pow15 s w₀
        have hAw := wordAff_A_eq_skeleton_mul_pow15 s w
        rw [hw₀.2, hw₀.1.2] at hA0
        rw [hw.2, hw.1.2] at hAw
        have heq_mul :
            (wordAff s (List.ofFn skel)).2.1 * 15 ^ headsCount s w =
            (wordAff s (List.ofFn skel)).2.1 * 15 ^ h₀ := by
          rw [← hAw, hA0]
        have heq_pow : 15 ^ headsCount s w = 15 ^ h₀ :=
          Nat.eq_of_mul_eq_mul_left (wordAff_A_pos s _) heq_mul
        exact Nat.pow_right_injective (by omega : 2 ≤ 15) heq_pow
      calc
        (S_w.filter (fun w => coinSkeleton s w = skel)).card
            ≤ (Finset.univ.filter (fun w : Fin (9 * d) → Bool =>
                coinSkeleton s w = skel ∧ headsCount s w = h₀)).card := Finset.card_le_card hsub
        _ ≤ Nat.choose (coinCount s skel) h₀ := card_skeleton_fiber_heads_le s skel h₀
        _ = Nat.choose m h₀ := by rw [hcc]
        _ ≤ Nat.choose m (m / 2) := Nat.choose_le_middle h₀ m
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  calc
    ∑ skel ∈ S_sk, (S_w.filter (fun w => coinSkeleton s w = skel)).card
        ≤ ∑ _skel ∈ S_sk, Nat.choose m (m / 2) := Finset.sum_le_sum hfib_bound
    _ = S_sk.card * Nat.choose m (m / 2) := by simp
    _ = Nat.choose d m * 510 ^ (d - m) * Nat.choose m (m / 2) := by
          rw [card_fixed_skeletons_eq d s m]

/-! ## 4. Lemma 2.1: Forward and Reversed Block-Product Anti-Concentration -/

/-- Exact forward product-atom probability over all `2^k` length-`k` binary words
    (`Stage1Moment.wordAff` convention). -/
noncomputable def fwdProdAtomProb (k : ℕ) (s : Fin 5) (D : ℕ) : ℝ :=
  ((1 : ℝ) / 2 ^ k) *
    ((Finset.univ.filter (fun w : Fin k → Bool =>
      (wordAff s (List.ofFn w)).2.1 = D)).card : ℝ)

/-- Exact stationary reversed product-atom probability over all length-`k` reversed paths
    starting from newest chart `u : Fin 5` (`Stage1Expectation` convention). -/
noncomputable def revProdAtomProb (k : ℕ) (u : Fin 5) (D : ℕ) : ℝ :=
  ∑ s : Fin 5, ∑ w : Fin k → Bool,
    if (wordAff s (List.ofFn w)).1 = u ∧ (wordAff s (List.ofFn w)).2.1 = D then
      ((1 : ℝ) / 2 ^ k) * ((piNum s : ℝ) / (piNum u : ℝ))
    else 0

/-- Exact bridge equating raw length-`9 * d` forward atom probability with `d`-block
    forward evaluation `blockEval` on `Fin d → (Fin 9 → Bool)`. -/
theorem fwd_prod_atom_prob_eq_block (d : ℕ) (s : Fin 5) (D : ℕ) :
    fwdProdAtomProb (9 * d) s D =
      ((1 : ℝ) / 512 ^ d) *
        ((Finset.univ.filter (fun B : Fin d → (Fin 9 → Bool) =>
          (blockEval s B).2 = D)).card : ℝ) := by
  unfold fwdProdAtomProb
  have h512 : (2 : ℝ) ^ (9 * d) = 512 ^ d := by
    rw [pow_mul]; norm_num
  rw [h512]
  congr 1
  norm_cast
  refine Finset.card_bij (fun w _ => (blocksEquiv d).symm w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hbr := (blockEval_eq_wordAff d s ((blocksEquiv d).symm w)).2
    rw [Equiv.apply_symm_apply] at hbr
    exact hbr.trans hw
  · intro w₁ _ w₂ _ heq
    exact (blocksEquiv d).symm.injective heq
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    refine ⟨blocksEquiv d B, ?_, Equiv.symm_apply_apply _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (blockEval_eq_wordAff d s B).2.symm.trans hB

/-- Exact bridge equating raw length-`9 * d` stationary reversed atom probability with
    `d`-block evaluation `blockEval` on `Fin d → (Fin 9 → Bool)`. -/
theorem rev_prod_atom_prob_eq_block (d : ℕ) (u : Fin 5) (D : ℕ) :
    revProdAtomProb (9 * d) u D =
      ∑ s : Fin 5, ∑ B : Fin d → (Fin 9 → Bool),
        if (blockEval s B).1 = u ∧ (blockEval s B).2 = D then
          ((1 : ℝ) / 512 ^ d) * ((piNum s : ℝ) / (piNum u : ℝ))
        else 0 := by
  unfold revProdAtomProb
  have h512 : (2 : ℝ) ^ (9 * d) = 512 ^ d := by
    rw [pow_mul]; norm_num
  apply Finset.sum_congr rfl
  intro s _
  rw [← Equiv.sum_comp (blocksEquiv d)]
  apply Finset.sum_congr rfl
  intro B _
  have hbr := blockEval_eq_wordAff d s B
  rw [h512, ← hbr.1, ← hbr.2]

/-- **Lemma 2.1 (Forward Block-Product Anti-Concentration, `stages-1-2-fourier.md`):**
    For EVERY `d : ℕ`, EVERY starting state `s : Fin 5`, and EVERY target product `D : ℕ`,
    `fwdProdAtomProb (9 * d) s D ≤ 1043 / Real.sqrt (d + 1)`. -/
theorem fwd_block_prod_anti_conc (d : ℕ) (s : Fin 5) (D : ℕ) :
    fwdProdAtomProb (9 * d) s D ≤ 1043 / Real.sqrt ((d : ℝ) + 1) := by
  have htriv : fwdProdAtomProb (9 * d) s D ≤ 1 := by
    unfold fwdProdAtomProb
    have hcard : (Finset.univ.filter (fun w : Fin (9 * d) → Bool =>
        (wordAff s (List.ofFn w)).2.1 = D)).card ≤ 2 ^ (9 * d) := by
      have h := Finset.card_le_card (Finset.filter_subset
        (fun w : Fin (9 * d) → Bool => (wordAff s (List.ofFn w)).2.1 = D) Finset.univ)
      simpa using h
    have hcardR : ((Finset.univ.filter (fun w : Fin (9 * d) → Bool =>
        (wordAff s (List.ofFn w)).2.1 = D)).card : ℝ) ≤ (2 : ℝ) ^ (9 * d) := by
      exact_mod_cast hcard
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (9 * d) := by positivity
    rw [one_div_mul_eq_div, div_le_one hpos]
    exact hcardR
  by_cases hd2 : d < 2
  · have hsqrt_le : Real.sqrt ((d : ℝ) + 1) ≤ 1043 := by
      rw [Real.sqrt_le_iff]
      have hdR : (d : ℝ) ≤ 1 := by exact_mod_cast (by omega : d ≤ 1)
      refine ⟨by norm_num, by linarith⟩
    have h1_le : (1 : ℝ) ≤ 1043 / Real.sqrt ((d : ℝ) + 1) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      linarith only [hsqrt_le]
    exact htriv.trans h1_le
  · have hd_ge2 : 2 ≤ d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h512_pos : (0 : ℝ) < (512 : ℝ) ^ d := by positivity
    have h512_eq : (2 : ℝ) ^ (9 * d) = (512 : ℝ) ^ d := by rw [pow_mul]; norm_num
    -- Partition by coin-block count `m ∈ Finset.range (d + 1)`
    set S_w := Finset.univ.filter (fun w : Fin (9 * d) → Bool =>
      (wordAff s (List.ofFn w)).2.1 = D)
    have hmaps : ∀ w ∈ S_w, coinCount s w ∈ Finset.range (d + 1) := fun w _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (coinCount_le s w))
    have hpart : S_w.card = ∑ m ∈ Finset.range (d + 1),
        (Finset.univ.filter (fun w : Fin (9 * d) → Bool =>
          coinCount s w = m ∧ (wordAff s (List.ofFn w)).2.1 = D)).card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      apply Finset.sum_congr rfl
      intro m _
      congr 1; ext w; simp [S_w, and_comm]
    have hterm_nat : ∀ m ∈ Finset.range (d + 1),
        ((Finset.univ.filter (fun w : Fin (9 * d) → Bool =>
          coinCount s w = m ∧ (wordAff s (List.ofFn w)).2.1 = D)).card : ℝ) ≤
        (Nat.choose d m : ℝ) * 510 ^ (d - m) * (Nat.choose m (m / 2) : ℝ) := by
      intro m _
      exact_mod_cast card_coinCount_and_prod_le d s m D
    have hsum_le :
        (S_w.card : ℝ) / (512 : ℝ) ^ d ≤
        (∑ m ∈ Finset.range (d + 1),
          (Nat.choose d m : ℝ) * 510 ^ (d - m) * (Nat.choose m (m / 2) : ℝ)) / (512 : ℝ) ^ d := by
      apply div_le_div_of_nonneg_right _ h512_pos.le
      rw [hpart, Nat.cast_sum]
      exact Finset.sum_le_sum hterm_nat
    -- Split `range (d + 1)` into low tail `512 * m < d` and bulk `d ≤ 512 * m`
    have hsplit :
        ∑ m ∈ Finset.range (d + 1),
          (Nat.choose d m : ℝ) * 510 ^ (d - m) * (Nat.choose m (m / 2) : ℝ) =
        (∑ m ∈ (Finset.range (d + 1)).filter (fun m => 512 * m < d),
          (Nat.choose d m : ℝ) * 510 ^ (d - m) * (Nat.choose m (m / 2) : ℝ)) +
        (∑ m ∈ (Finset.range (d + 1)).filter (fun m => ¬ 512 * m < d),
          (Nat.choose d m : ℝ) * 510 ^ (d - m) * (Nat.choose m (m / 2) : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    -- Low tail: `C(m, m/2) ≤ 2^m`, then Chebyshev `≤ 1020 / d ≤ 1020 / √(d + 1)`
    have hlow_tail :
        (∑ m ∈ (Finset.range (d + 1)).filter (fun m => 512 * m < d),
          (Nat.choose d m : ℝ) * 510 ^ (d - m) * (Nat.choose m (m / 2) : ℝ)) / (512 : ℝ) ^ d ≤
        1020 / Real.sqrt ((d : ℝ) + 1) := by
      have h1 :
          (∑ m ∈ (Finset.range (d + 1)).filter (fun m => 512 * m < d),
            (Nat.choose d m : ℝ) * 510 ^ (d - m) * (Nat.choose m (m / 2) : ℝ)) ≤
          ∑ m ∈ (Finset.range (d + 1)).filter (fun m => 512 * m < d),
            (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m) := by
        apply Finset.sum_le_sum
        intro m _
        have hch : (Nat.choose m (m / 2) : ℝ) ≤ (2 : ℝ) ^ m := by
          have h1 : Nat.choose m (m / 2) ≤ ∑ k ∈ Finset.range (m + 1), Nat.choose m k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (by omega))
          rw [Nat.sum_range_choose] at h1
          exact_mod_cast h1
        have hmul := mul_le_mul_of_nonneg_left hch
          (by positivity : (0 : ℝ) ≤ (Nat.choose d m : ℝ) * 510 ^ (d - m))
        linarith only [hmul]
      have h2 :
          (∑ m ∈ (Finset.range (d + 1)).filter (fun m => 512 * m < d),
            (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m)) / (512 : ℝ) ^ d ≤ 1020 / (d : ℝ) :=
        binom_2_510_low_tail d (by omega)
      have hsqrt_le_d : Real.sqrt ((d : ℝ) + 1) ≤ (d : ℝ) := by
        rw [Real.sqrt_le_iff]
        have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
        refine ⟨by linarith, by nlinarith⟩
      have h3 : (1020 : ℝ) / (d : ℝ) ≤ 1020 / Real.sqrt ((d : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hsqrt_le_d
      exact (div_le_div_of_nonneg_right h1 h512_pos.le).trans (h2.trans h3)
    -- Bulk (`512 * m ≥ d`): Wallis `C(m, m/2) / 2^m ≤ 1/√(m+1) ≤ 23/√(d+1)`, sum `≤ 23/√(d+1)`
    have hbulk :
        (∑ m ∈ (Finset.range (d + 1)).filter (fun m => ¬ 512 * m < d),
          (Nat.choose d m : ℝ) * 510 ^ (d - m) * (Nat.choose m (m / 2) : ℝ)) / (512 : ℝ) ^ d ≤
        23 / Real.sqrt ((d : ℝ) + 1) := by
      have hterm_bulk : ∀ m ∈ (Finset.range (d + 1)).filter (fun m => ¬ 512 * m < d),
          (Nat.choose d m : ℝ) * 510 ^ (d - m) * (Nat.choose m (m / 2) : ℝ) ≤
          (23 / Real.sqrt ((d : ℝ) + 1)) * ((Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m)) := by
        intro m hm
        have hge : d ≤ 512 * m := Nat.le_of_not_lt (Finset.mem_filter.mp hm).2
        have hsq_ge : (d : ℝ) + 1 ≤ 529 * ((m : ℝ) + 1) := by
          have hgeR : (d : ℝ) ≤ 512 * (m : ℝ) := by exact_mod_cast hge
          linarith
        have hinv_le : 1 / Real.sqrt ((m : ℝ) + 1) ≤ 23 / Real.sqrt ((d : ℝ) + 1) := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)),
            one_mul]
          have hsq : (Real.sqrt ((d : ℝ) + 1)) ^ 2 ≤ (23 * Real.sqrt ((m : ℝ) + 1)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            linarith only [hsq_ge]
          exact le_of_sq_le_sq hsq (by positivity)
        have hwal : (Nat.choose m (m / 2) : ℝ) ≤ (23 / Real.sqrt ((d : ℝ) + 1)) * (2 : ℝ) ^ m := by
          have h1 := (binom_div_two_pow_le_inv_sqrt m (m / 2)).trans hinv_le
          rwa [div_le_iff₀ (by positivity)] at h1
        have hmul := mul_le_mul_of_nonneg_left hwal
          (by positivity : (0 : ℝ) ≤ (Nat.choose d m : ℝ) * 510 ^ (d - m))
        linarith only [hmul]
      have h1 :
          ∑ m ∈ (Finset.range (d + 1)).filter (fun m => ¬ 512 * m < d),
            (Nat.choose d m : ℝ) * 510 ^ (d - m) * (Nat.choose m (m / 2) : ℝ) ≤
          (23 / Real.sqrt ((d : ℝ) + 1)) *
            ∑ m ∈ Finset.range (d + 1), (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m) := by
        calc
          ∑ m ∈ (Finset.range (d + 1)).filter (fun m => ¬ 512 * m < d),
              (Nat.choose d m : ℝ) * 510 ^ (d - m) * (Nat.choose m (m / 2) : ℝ)
              ≤ ∑ m ∈ (Finset.range (d + 1)).filter (fun m => ¬ 512 * m < d),
                  (23 / Real.sqrt ((d : ℝ) + 1)) *
                    ((Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m)) :=
                Finset.sum_le_sum hterm_bulk
          _ = (23 / Real.sqrt ((d : ℝ) + 1)) *
                ∑ m ∈ (Finset.range (d + 1)).filter (fun m => ¬ 512 * m < d),
                  (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m) := by
                rw [Finset.mul_sum]
          _ ≤ (23 / Real.sqrt ((d : ℝ) + 1)) *
                ∑ m ∈ Finset.range (d + 1), (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ => by positivity))
                  (by positivity)
      have htot :
          ∑ m ∈ Finset.range (d + 1), (Nat.choose d m : ℝ) * 2 ^ m * 510 ^ (d - m) =
            (512 : ℝ) ^ d := by
        have h := (binom_moments_exact 2 510 d).1
        have h512 : (2 : ℝ) + 510 = 512 := by norm_num
        rwa [h512] at h
      rw [htot] at h1
      rw [div_le_iff₀ h512_pos]
      exact h1
    unfold fwdProdAtomProb
    rw [one_div_mul_eq_div, h512_eq]
    have hcomb :
        ((Finset.univ.filter (fun w : Fin (9 * d) → Bool =>
            (wordAff s (List.ofFn w)).2.1 = D)).card : ℝ) / (512 : ℝ) ^ d ≤
          1020 / Real.sqrt ((d : ℝ) + 1) + 23 / Real.sqrt ((d : ℝ) + 1) := by
      calc
        ((Finset.univ.filter (fun w : Fin (9 * d) → Bool =>
            (wordAff s (List.ofFn w)).2.1 = D)).card : ℝ) / (512 : ℝ) ^ d
            ≤ (∑ m ∈ Finset.range (d + 1),
                (Nat.choose d m : ℝ) * 510 ^ (d - m) * (Nat.choose m (m / 2) : ℝ)) /
                (512 : ℝ) ^ d := hsum_le
        _ = (∑ m ∈ (Finset.range (d + 1)).filter (fun m => 512 * m < d),
                (Nat.choose d m : ℝ) * 510 ^ (d - m) * (Nat.choose m (m / 2) : ℝ)) /
                (512 : ℝ) ^ d +
            (∑ m ∈ (Finset.range (d + 1)).filter (fun m => ¬ 512 * m < d),
                (Nat.choose d m : ℝ) * 510 ^ (d - m) * (Nat.choose m (m / 2) : ℝ)) /
                (512 : ℝ) ^ d := by rw [hsplit, add_div]
        _ ≤ 1020 / Real.sqrt ((d : ℝ) + 1) + 23 / Real.sqrt ((d : ℝ) + 1) :=
              add_le_add hlow_tail hbulk
    have h1043 : (1020 : ℝ) / Real.sqrt ((d : ℝ) + 1) + 23 / Real.sqrt ((d : ℝ) + 1) =
        1043 / Real.sqrt ((d : ℝ) + 1) := by ring
    exact hcomb.trans_eq h1043

/-- **Lemma 2.1 (Stationary Reversed Block-Product Anti-Concentration, `stages-1-2-fourier.md`):**
    For EVERY `d : ℕ`, EVERY newest chart `u : Fin 5`, and EVERY target product `D : ℕ`,
    `revProdAtomProb (9 * d) u D ≤ 15645 / Real.sqrt (d + 1)`. -/
theorem rev_block_prod_anti_conc (d : ℕ) (u : Fin 5) (D : ℕ) :
    revProdAtomProb (9 * d) u D ≤ 15645 / Real.sqrt ((d : ℝ) + 1) := by
  unfold revProdAtomProb
  have hpi_ge_one : (1 : ℝ) ≤ (piNum u : ℝ) := by
    fin_cases u <;> norm_num [piNum]
  have hpi_sum : (∑ s : Fin 5, (piNum s : ℝ)) = 15 := by
    rw [Fin.sum_univ_five]; norm_num [piNum]
  have hdrop :
      (∑ s : Fin 5, ∑ w : Fin (9 * d) → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧ (wordAff s (List.ofFn w)).2.1 = D then
          ((1 : ℝ) / 2 ^ (9 * d)) * ((piNum s : ℝ) / (piNum u : ℝ))
        else 0) ≤
      ∑ s : Fin 5, ((piNum s : ℝ) / (piNum u : ℝ)) * fwdProdAtomProb (9 * d) s D := by
    apply Finset.sum_le_sum
    intro s _
    unfold fwdProdAtomProb
    have hrhs :
        ((piNum s : ℝ) / (piNum u : ℝ)) *
          (((1 : ℝ) / 2 ^ (9 * d)) *
            ((Finset.univ.filter (fun w : Fin (9 * d) → Bool =>
              (wordAff s (List.ofFn w)).2.1 = D)).card : ℝ)) =
        ∑ w : Fin (9 * d) → Bool,
          if (wordAff s (List.ofFn w)).2.1 = D then
            ((1 : ℝ) / 2 ^ (9 * d)) * ((piNum s : ℝ) / (piNum u : ℝ))
          else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hrhs]
    apply Finset.sum_le_sum
    intro w _
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 h1.2)
    · positivity
    · exact le_rfl
  have hbound :
      (∑ s : Fin 5, ((piNum s : ℝ) / (piNum u : ℝ)) * fwdProdAtomProb (9 * d) s D) ≤
      ∑ s : Fin 5, ((piNum s : ℝ) / (piNum u : ℝ)) * (1043 / Real.sqrt ((d : ℝ) + 1)) := by
    apply Finset.sum_le_sum
    intro s _
    exact mul_le_mul_of_nonneg_left (fwd_block_prod_anti_conc d s D) (by positivity)
  have hpull :
      (∑ s : Fin 5, ((piNum s : ℝ) / (piNum u : ℝ)) * (1043 / Real.sqrt ((d : ℝ) + 1))) =
      (15 / (piNum u : ℝ)) * (1043 / Real.sqrt ((d : ℝ) + 1)) := by
    rw [← Finset.sum_mul, ← Finset.sum_div, hpi_sum]
  have h15 : (15 : ℝ) / (piNum u : ℝ) ≤ 15 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hfin :
      (15 / (piNum u : ℝ)) * (1043 / Real.sqrt ((d : ℝ) + 1)) ≤
      15645 / Real.sqrt ((d : ℝ) + 1) := by
    have hm := mul_le_mul_of_nonneg_right h15
      (by positivity : (0 : ℝ) ≤ 1043 / Real.sqrt ((d : ℝ) + 1))
    exact hm.trans_eq (by ring)
  exact hdrop.trans (hbound.trans (by rw [hpull]; exact hfin))

end OuroborosNaturalDensity
