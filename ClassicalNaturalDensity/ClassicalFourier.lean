/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalWindow
public import ClassicalNaturalDensity.ClassicalFourierDef
public import ClassicalNaturalDensity.ClassicalComparison

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 2: Unconditional All-Orders Tagged Fourier Decay & Natural Density 1 of Almost-Bounded Orbits

Pure-kernel Lean 4 formalization (standard Lean axioms only) of:
1. **Proposition 1 (`cl_all_orders_tagged_fourier_decay : ClAllOrdersTaggedFourierDecay`):**
   Unconditional all-orders finite tagged `3`-adic Fourier decay via the exact length-2 offset-pair
   fiber bound, single-window contraction (`cl_many_large_prephases`), and lexicographic induction
   on `(a, m)`.
2. **Headline Unconditional Theorem (`classical_collatz_natural_density_one`):**
   For every `f : ℕ → ℝ` with `f(n) → +∞`, the set `{n ≥ 1 : colMin n < f n}` has natural density `1`
   along ALL `N : ℕ` (the natural-density upgrade of Tao (2022) Theorem 1.3 discussed in Remark 1.16;
   as noted in Tao's Remark 1.4, almost-bounded orbits for divergent `f(n) → ∞` remain far from the
   Collatz conjecture, which requires a fixed constant bound in place of `f`).
3. **Raw Unaccelerated Collatz & `Filter.Tendsto` Corollaries:**
   `classical_collatz_raw_natural_density_one` (for `colRaw n := if n % 2 = 0 then n / 2 else 3*n + 1`)
   and `Filter.Tendsto ... Filter.atTop (nhds 0)` wrappers for both `colMin` and `colMinRaw`.
-/

/-! ## 1. Exact Modular-Inverse Damping Factor `clPhiMod` & Window Contraction -/

/-- Exact length-2 offset-pair damping factor at phase `a` modulo odd `Q`:
    `‖(eChar ((a * inv4Mod Q) / Q) + eChar (2 * (a * inv4Mod Q) / Q)) / 2‖` when `A = 3`,
    and `1` otherwise. -/
noncomputable def clPhiMod (Q : ℕ) (a : ℤ) (A : ℕ) : ℝ :=
  if A = 3 then
    ‖(eChar (((a * inv4Mod Q : ℤ) : ℝ) / (Q : ℝ)) +
      eChar (2 * (((a * inv4Mod Q : ℤ) : ℝ) / (Q : ℝ)))) / 2‖
  else 1

lemma clPhiMod_nonneg (Q : ℕ) (a : ℤ) (A : ℕ) : 0 ≤ clPhiMod Q a A := by
  unfold clPhiMod; split_ifs
  · exact norm_nonneg _
  · norm_num

lemma clPhiMod_le_one (Q : ℕ) (a : ℤ) (A : ℕ) : clPhiMod Q a A ≤ 1 := by
  unfold clPhiMod; split_ifs
  · rw [norm_div, Complex.norm_ofNat]
    have htri := norm_add_le
      (eChar (((a * inv4Mod Q : ℤ) : ℝ) / (Q : ℝ)))
      (eChar (2 * (((a * inv4Mod Q : ℤ) : ℝ) / (Q : ℝ))))
    rw [norm_eChar, norm_eChar] at htri
    linarith
  · norm_num

lemma clPhiMod_congr {Q : ℕ} (hQ : Odd Q) {a b : ℤ} (hmod : a ≡ b [ZMOD (Q : ℤ)]) (A : ℕ) :
    clPhiMod Q a A = clPhiMod Q b A := by
  have hQ_pos : 0 < Q := Odd.pos hQ
  unfold clPhiMod
  split_ifs
  · have h1 : a * inv4Mod Q ≡ b * inv4Mod Q [ZMOD (Q : ℤ)] := hmod.mul_right _
    have h2 : 2 * (a * inv4Mod Q) ≡ 2 * (b * inv4Mod Q) [ZMOD (Q : ℤ)] := h1.mul_left 2
    have he1 := eChar_div_congr hQ_pos h1
    have he2 : eChar (2 * (((a * inv4Mod Q : ℤ) : ℝ) / (Q : ℝ))) =
        eChar (2 * (((b * inv4Mod Q : ℤ) : ℝ) / (Q : ℝ))) := by
      have ha : 2 * (((a * inv4Mod Q : ℤ) : ℝ) / (Q : ℝ)) =
          (((2 * (a * inv4Mod Q) : ℤ) : ℝ) / (Q : ℝ)) := by push_cast; ring
      have hb : 2 * (((b * inv4Mod Q : ℤ) : ℝ) / (Q : ℝ)) =
          (((2 * (b * inv4Mod Q) : ℤ) : ℝ) / (Q : ℝ)) := by push_cast; ring
      rw [ha, hb]
      exact eChar_div_congr hQ_pos h2
    rw [he1, he2]
  · rfl

/-- Single-block `1 - clKappa` contraction for `clPhiMod` whenever `clIsLarge Q (centerMod Q a) = true`. -/
theorem clPhiMod_block_contraction {Q : ℕ} (hQ : Odd Q) (a : ℤ)
    (hlg : clIsLarge Q (centerMod Q a) = true) :
    (1 / 4 : ℝ) * ∑ b : ClBlock, clPhiMod Q a (clBlockA b) ≤ 1 - clKappa := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by rcases hQ with ⟨k, rfl⟩; positivity
  set y : ℝ := ((a * inv4Mod Q : ℤ) : ℝ) / (Q : ℝ)
  have h4y_dist : distToInt ((a : ℝ) / (Q : ℝ)) = distToInt ((4 : ℕ) * y) := by
    have hinv := four_mul_inv4Mod_modEq hQ
    have hmod : (4 : ℤ) * (a * inv4Mod Q) ≡ a [ZMOD (Q : ℤ)] := by
      have h1 := hinv.mul_left a
      have hrew : a * ((4 : ℤ) * inv4Mod Q) = (4 : ℤ) * (a * inv4Mod Q) := by ring
      rw [hrew, mul_one] at h1
      exact h1
    rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨k, hk⟩
    have hdiv : ((4 : ℕ) : ℝ) * y = (a : ℝ) / (Q : ℝ) + (k : ℝ) := by
      dsimp only [y]
      have hZ : (4 : ℤ) * (a * inv4Mod Q) = a + (Q : ℤ) * k := by linarith
      have hR : (4 : ℝ) * ((a * inv4Mod Q : ℤ) : ℝ) = (a : ℝ) + (Q : ℝ) * (k : ℝ) := by exact_mod_cast hZ
      push_cast at hR ⊢
      field_simp [hQ_pos.ne']
      linarith
    rw [hdiv, distToInt_add_int]
  have hdist_a : (1 / 64 : ℝ) ≤ distToInt ((a : ℝ) / (Q : ℝ)) := by
    rw [distToInt_div_eq_centerMod hQ]
    simp only [clIsLarge, decide_eq_true_eq] at hlg
    have hR : (Q : ℝ) ≤ |(centerMod Q a : ℝ)| * 64 := by
      have hc : ((Q : ℤ) : ℝ) ≤ ((|centerMod Q a| * (CL_E_INV : ℤ) : ℤ) : ℝ) := by exact_mod_cast hlg
      simpa [CL_E_INV, Int.cast_abs] using hc
    rw [div_le_div_iff₀ (by norm_num) hQ_pos]
    linarith
  have hy_sep : (1 / 256 : ℝ) ≤ distToInt y := by
    have h4 := distToInt_mul_nat_le 4 y
    rw [← h4y_dist] at h4
    linarith
  have hpair : ‖(eChar y + eChar (2 * y)) / 2‖ ≤ 1 - (1 / 256 : ℝ) ^ 2 := by
    rw [norm_div, Complex.norm_ofNat, add_comm]
    have h := norm_eChar_add_le (2 * y) y
    have hdiff : 2 * y - y = y := by ring
    rw [hdiff] at h
    have hsq : (1 / 256 : ℝ) ^ 2 ≤ (distToInt y) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hy_sep 2
    linarith
  have hsum :
      (1 / 4 : ℝ) * ∑ b : ClBlock, clPhiMod Q a (clBlockA b) =
        1 / 2 + (1 / 2) * ‖(eChar y + eChar (2 * y)) / 2‖ := by
    rw [sum_clBlock (fun b => clPhiMod Q a (clBlockA b))]
    have h00 : clBlockA (mkClBlock false false) = 1 := by rw [clBlockA_eq_pow_three]; decide
    have h01 : clBlockA (mkClBlock false true) = 3 := by rw [clBlockA_eq_pow_three]; decide
    have h10 : clBlockA (mkClBlock true false) = 3 := by rw [clBlockA_eq_pow_three]; decide
    have h11 : clBlockA (mkClBlock true true) = 9 := by rw [clBlockA_eq_pow_three]; decide
    rw [h00, h01, h10, h11]
    simp only [clPhiMod, show (1 : ℕ) ≠ 3 by decide, show (9 : ℕ) ≠ 3 by decide, ↓reduceIte]
    dsimp only [y]; ring
  rw [hsum]
  unfold clKappa
  linarith

/-- Martingale supermartingale bound for `clPhiMod`. -/
lemma cl_window_martingale_clPhiMod_le_one (W Q : ℕ) (hQ : Odd Q) (a₀ : ℤ) :
    clBlockExpect W (fun ws =>
      (1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) *
        ∏ i : Fin W, clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1)
          (clBlockA (ws i))) ≤ 1 := by
  have h1mk_pos : 0 < 1 - clKappa := by linarith [clKappa_lt_one]
  induction W generalizing a₀ with
  | zero =>
    simp [clBlockExpect, clLargePhaseCount]
  | succ W ih =>
    have hcast : 1 + W = W + 1 := by omega
    rw [clBlockExpect_cast hcast, clBlockExpect_split 1 W]
    have hstep0 : ∀ w₁ : Fin 1 → ClBlock,
        clBlockExpect W (fun w₂ =>
          let ws := clBlockCast hcast ((clBlockSplitEquiv 1 W).symm (w₁, w₂))
          (1 - clKappa)⁻¹ ^ clLargePhaseCount (W + 1) Q (inv4Mod Q) a₀ (clBlockAFn ws) *
            ∏ i : Fin (W + 1), clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1)
              (clBlockA (ws i))) ≤
        (if clIsLarge Q (centerMod Q a₀) = true then (1 - clKappa)⁻¹ else 1) *
          clPhiMod Q (centerMod Q a₀) (clBlockA (w₁ 0)) := by
      intro w₁
      set a₁ : ℤ := centerMod Q (inv4Mod Q * (clBlockA (w₁ 0) : ℤ) * centerMod Q a₀)
      have heq_fn : ∀ w₂ : Fin W → ClBlock,
          let ws := clBlockCast hcast ((clBlockSplitEquiv 1 W).symm (w₁, w₂))
          (1 - clKappa)⁻¹ ^ clLargePhaseCount (W + 1) Q (inv4Mod Q) a₀ (clBlockAFn ws) *
            ∏ i : Fin (W + 1), clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1)
              (clBlockA (ws i)) =
          ((if clIsLarge Q (centerMod Q a₀) = true then (1 - clKappa)⁻¹ else 1) *
            clPhiMod Q (centerMod Q a₀) (clBlockA (w₁ 0))) *
          ((1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₁ (clBlockAFn w₂) *
            ∏ i : Fin W, clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₁ (clBlockAFn w₂) i.1)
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
            clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1) (clBlockA (ws i))) =
            clPhiMod Q (centerMod Q a₀) (clBlockA (w₁ 0)) *
              ∏ i : Fin W, clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₁ (clBlockAFn w₂) i.1)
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
          clPhiMod Q (centerMod Q a₀) (clBlockA (w₁ 0)) :=
        mul_nonneg (by split_ifs <;> positivity) (clPhiMod_nonneg _ _ _)
      have hih := ih a₁
      unfold clBlockExpect at hih
      calc
        _ ≤ ((if clIsLarge Q (centerMod Q a₀) = true then (1 - clKappa)⁻¹ else 1) *
              clPhiMod Q (centerMod Q a₀) (clBlockA (w₁ 0))) * 1 :=
            mul_le_mul_of_nonneg_left hih hfactor_nn
        _ = _ := mul_one _
    refine le_trans (clBlockExpect_mono hstep0) ?_
    unfold clBlockExpect
    rw [pow_one, ← Finset.mul_sum]
    have hsum_fin1 :
        ∑ w₁ : Fin 1 → ClBlock, clPhiMod Q (centerMod Q a₀) (clBlockA (w₁ 0)) =
        ∑ b : ClBlock, clPhiMod Q (centerMod Q a₀) (clBlockA b) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) ClBlock) _ _ (fun _ => rfl)
    rw [hsum_fin1]
    split_ifs with hlg
    · have hcon := clPhiMod_block_contraction hQ (centerMod Q a₀) (by rwa [centerMod_idem hQ])
      calc
        (1 / 4 : ℝ) * ((1 - clKappa)⁻¹ * ∑ b : ClBlock, clPhiMod Q (centerMod Q a₀) (clBlockA b))
            = (1 - clKappa)⁻¹ * ((1 / 4 : ℝ) * ∑ b : ClBlock, clPhiMod Q (centerMod Q a₀) (clBlockA b)) := by ring
        _ ≤ (1 - clKappa)⁻¹ * (1 - clKappa) := mul_le_mul_of_nonneg_left hcon (by positivity)
        _ = 1 := inv_mul_cancel₀ h1mk_pos.ne'
    · have hle4 : ∑ b : ClBlock, clPhiMod Q (centerMod Q a₀) (clBlockA b) ≤ 4 := by
        calc
          ∑ b : ClBlock, clPhiMod Q (centerMod Q a₀) (clBlockA b)
              ≤ ∑ _b : ClBlock, (1 : ℝ) := Finset.sum_le_sum (fun b _ => clPhiMod_le_one _ _ _)
          _ = 4 := by simp [ClBlock]
      linarith

/-- Single-window contraction for `clPhiMod` (Corollary 3.1). -/
theorem cl_single_window_clPhiMod_contraction (η : ℝ) (hη : 0 < η) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ (Q : ℕ), Odd Q → M₀ ≤ log2R (Q : ℝ) →
        ∀ a₀ : ℤ, Nat.Coprime a₀.natAbs Q →
          clBlockExpect (clWindowLen (log2R (Q : ℝ))) (fun ws =>
            ∏ i : Fin (clWindowLen (log2R (Q : ℝ))),
              clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1)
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
      (∏ i : Fin W, clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1) (clBlockA (ws i))) ≤
      (if clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) ≤ B then (1 : ℝ) else 0) +
      (1 - clKappa) ^ (B + 1) *
        ((1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) *
          ∏ i : Fin W, clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1) (clBlockA (ws i))) := by
    intro ws
    have hprod_nn : 0 ≤ ∏ i : Fin W, clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1)
        (clBlockA (ws i)) := Finset.prod_nonneg (fun i _ => clPhiMod_nonneg _ _ _)
    have hprod_le1 : ∏ i : Fin W, clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1)
        (clBlockA (ws i)) ≤ 1 := by
      have : ∀ s : Finset (Fin W),
          ∏ i ∈ s, clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1) (clBlockA (ws i)) ≤ 1 := by
        intro s; induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact le_trans (mul_le_mul (clPhiMod_le_one _ _ _) ih
            (Finset.prod_nonneg (fun _ _ => clPhiMod_nonneg _ _ _)) (by norm_num)) (by norm_num)
      exact this Finset.univ
    by_cases hfew : clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) ≤ B
    · simp only [hfew, ↓reduceIte]
      have hnn : 0 ≤ (1 - clKappa) ^ (B + 1) *
          ((1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) *
            ∏ i : Fin W, clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1) (clBlockA (ws i))) := by
        positivity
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
        ∏ i : Fin W, clPhiMod Q _ (clBlockA (ws i))
            = 1 * ∏ i : Fin W, clPhiMod Q _ (clBlockA (ws i)) := (one_mul _).symm
        _ ≤ ((1 - clKappa) ^ (B + 1) *
              (1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws)) *
              ∏ i : Fin W, clPhiMod Q _ (clBlockA (ws i)) := mul_le_mul_of_nonneg_right hinv_ge hprod_nn
        _ = _ := by ring
  have h1 := clBlockExpect_mono hpt
  have hlin :
      clBlockExpect W (fun ws =>
        (if clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) ≤ B then (1 : ℝ) else 0) +
        (1 - clKappa) ^ (B + 1) *
          ((1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) *
            ∏ i : Fin W, clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1) (clBlockA (ws i)))) =
      clBlockProb W (fun ws => clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) ≤ B) +
      (1 - clKappa) ^ (B + 1) *
        clBlockExpect W (fun ws =>
          (1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) *
            ∏ i : Fin W, clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1) (clBlockA (ws i))) := by
    unfold clBlockProb clBlockExpect
    rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
    ring
  rw [hlin] at h1
  have h2 := hmany Q hQ hM a₀ hcop
  have h3 := cl_window_martingale_clPhiMod_le_one W Q hQ a₀
  have h4 : (1 - clKappa) ^ (B + 1) *
      clBlockExpect W (fun ws =>
        (1 - clKappa)⁻¹ ^ clLargePhaseCount W Q (inv4Mod Q) a₀ (clBlockAFn ws) *
          ∏ i : Fin W, clPhiMod Q (clPhaseSeq Q (inv4Mod Q) a₀ (clBlockAFn ws) i.1) (clBlockA (ws i))) ≤ η / 2 :=
    le_trans (mul_le_mul_of_nonneg_left h3 (pow_nonneg h1mk_pos.le _)) (by linarith)
  linarith

/-! ## 2. Exact Twisted Sum, Single-Block & `W`-Block Fiber Contraction -/

/-- Exact twisted sum with general tag `G : ℕ → ℂ` and modulus `q`. -/
noncomputable def clTwistedSum (m q : ℕ) (ξ : ℤ) (G : ℕ → ℂ) : ℂ :=
  ((1 : ℂ) / (2 : ℂ) ^ m) *
    ∑ w : Fin m → Bool,
      let res := clWordAff (List.ofFn w)
      G res.1 * eChar (((ξ * inv2PowMod q m * (res.2 : ℤ) : ℤ) : ℝ) / (q : ℝ))

lemma clTaggedFourierSum_eq_clTwistedSum (m q : ℕ) (hq : Odd q) (ξ : ℤ)
    (hcop : Nat.Coprime ξ.natAbs q) (F : ℕ → ℂ) :
    clTaggedFourierSum m q ξ F = clTwistedSum m q ξ (fun D => if q ∣ D then F D else 0) := by
  unfold clTaggedFourierSum clTwistedSum
  congr 1
  refine Finset.sum_congr rfl (fun w _ => ?_)
  dsimp only
  rw [clHaarCharAvg_eq m q hq ξ hcop _ _]
  split_ifs <;> simp

lemma norm_clTwistedSum_le_one (m q : ℕ) (ξ : ℤ) (G : ℕ → ℂ) (hG : ∀ D, ‖G D‖ ≤ 1) :
    ‖clTwistedSum m q ξ G‖ ≤ 1 := by
  unfold clTwistedSum
  rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_ofNat]
  have hsum : ‖∑ w : Fin m → Bool,
      let res := clWordAff (List.ofFn w)
      G res.1 * eChar (((ξ * inv2PowMod q m * (res.2 : ℤ) : ℤ) : ℝ) / (q : ℝ))‖ ≤ (2 : ℝ) ^ m := by
    refine le_trans (norm_sum_le _ _) ?_
    calc
      ∑ w : Fin m → Bool, ‖let res := clWordAff (List.ofFn w)
          G res.1 * eChar (((ξ * inv2PowMod q m * (res.2 : ℤ) : ℤ) : ℝ) / (q : ℝ))‖
          ≤ ∑ _w : Fin m → Bool, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun w _ => ?_)
            dsimp only; rw [norm_mul, norm_eChar, mul_one]; exact hG _
      _ = (2 : ℝ) ^ m := by simp
  calc
    (1 / (2 : ℝ) ^ m) * _ ≤ (1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp

lemma clTwistedSum_congr_xi {m q : ℕ} (hq : Odd q) {ξ₁ ξ₂ : ℤ} (hmod : ξ₁ ≡ ξ₂ [ZMOD (q : ℤ)])
    (G : ℕ → ℂ) :
    clTwistedSum m q ξ₁ G = clTwistedSum m q ξ₂ G := by
  unfold clTwistedSum
  congr 1
  refine Finset.sum_congr rfl (fun w _ => ?_)
  dsimp only
  congr 1
  exact eChar_div_congr (Odd.pos hq) ((hmod.mul_right _).mul_right _)

/-- Short-word upper tail: if `10 * m ≤ 16 * a`, then
    `‖clTwistedSum m (3^a) ξ (fun D => if 3^a ∣ D then F D else 0)‖ ≤ (96 / 100)^a`. -/
lemma norm_clTwistedSum_short_le (m a : ℕ) (ξ : ℤ) (F : ℕ → ℂ)
    (hF : ∀ D, ‖F D‖ ≤ 1) (hm : 10 * m ≤ 16 * a) :
    ‖clTwistedSum m (3 ^ a) ξ (fun D => if 3 ^ a ∣ D then F D else 0)‖ ≤ (96 / 100 : ℝ) ^ a := by
  unfold clTwistedSum
  rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_ofNat]
  have hprob : (1 / (2 : ℝ) ^ m) * ∑ w : Fin m → Bool,
      (if a ≤ listOnes (List.ofFn w) then (1 : ℝ) else 0) ≤ (96 / 100 : ℝ) ^ a := by
    have hmom : (1 / (2 : ℝ) ^ m) * ∑ w : Fin m → Bool, Real.sqrt 3 ^ listOnes (List.ofFn w) =
        ((1 + Real.sqrt 3) / 2) ^ m := by
      have hprod : ∀ n (w : Fin n → Bool),
          Real.sqrt 3 ^ listOnes (List.ofFn w) = ∏ i : Fin n, if w i then Real.sqrt 3 else (1 : ℝ) := by
        intro n
        induction n with
        | zero => intro w; simp [listOnes]
        | succ n ih =>
          intro w
          rw [List.ofFn_succ, Fin.prod_univ_succ]
          have hih := ih (fun i => w i.succ)
          cases hw0 : w 0
          · simp only [listOnes, List.count_cons, show (false == true) = false by rfl,
              Bool.false_eq_true, ↓reduceIte, add_zero, one_mul] at hih ⊢
            exact hih
          · simp only [listOnes, List.count_cons, beq_self_eq_true, ↓reduceIte] at hih ⊢
            rw [pow_succ', hih]
      simp_rw [hprod m]
      rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then Real.sqrt 3 else (1 : ℝ))]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [add_comm (Real.sqrt 3) 1, div_pow, one_div_mul_eq_div]
    have hmarkov : (1 / (2 : ℝ) ^ m) * ∑ w : Fin m → Bool,
        (if a ≤ listOnes (List.ofFn w) then (1 : ℝ) else 0) ≤
        (((1 + Real.sqrt 3) / 2) ^ m) / (Real.sqrt 3) ^ a := by
      rw [← hmom, le_div_iff₀ (by positivity)]
      rw [mul_comm _ ((Real.sqrt 3) ^ a), ← mul_assoc, mul_comm ((Real.sqrt 3) ^ a), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun w _ => ?_)
      split_ifs with h
      · rw [mul_one]
        exact pow_le_pow_right₀ (by
          rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)) h
      · rw [mul_zero]; positivity
    have hsqrt3_le : Real.sqrt 3 ≤ 1733 / 1000 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsqrt3_ge : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hbase : ((1 + Real.sqrt 3) / 2) ^ 16 ≤ ((96 / 100 : ℝ) * Real.sqrt 3) ^ 10 := by
      have h1 : ((1 + Real.sqrt 3) / 2) ^ 16 ≤ ((1 + 1733 / 1000 : ℝ) / 2) ^ 16 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 16
      have h2 : ((96 / 100 : ℝ) * (1732 / 1000)) ^ 10 ≤ ((96 / 100 : ℝ) * Real.sqrt 3) ^ 10 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 10
      have hnum : ((1 + 1733 / 1000 : ℝ) / 2) ^ 16 ≤ ((96 / 100 : ℝ) * (1732 / 1000)) ^ 10 := by norm_num
      linarith
    have hpow10 : (((1 + Real.sqrt 3) / 2) ^ m) ^ 10 ≤ (((96 / 100 : ℝ) * Real.sqrt 3) ^ a) ^ 10 := by
      have hge1 : (1 : ℝ) ≤ (1 + Real.sqrt 3) / 2 := by linarith
      calc
        (((1 + Real.sqrt 3) / 2) ^ m) ^ 10 = ((1 + Real.sqrt 3) / 2) ^ (10 * m) := by
          rw [← pow_mul, mul_comm m 10]
        _ ≤ ((1 + Real.sqrt 3) / 2) ^ (16 * a) := pow_le_pow_right₀ hge1 hm
        _ = (((1 + Real.sqrt 3) / 2) ^ 16) ^ a := by rw [pow_mul]
        _ ≤ (((96 / 100 : ℝ) * Real.sqrt 3) ^ 10) ^ a := pow_le_pow_left₀ (by positivity) hbase a
        _ = (((96 / 100 : ℝ) * Real.sqrt 3) ^ a) ^ 10 := by rw [← pow_mul, ← pow_mul, mul_comm 10 a]
    have hpow1 := le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) hpow10
    rw [mul_pow] at hpow1
    have hdiv : ((1 + Real.sqrt 3) / 2) ^ m / (Real.sqrt 3) ^ a ≤ (96 / 100 : ℝ) ^ a := by
      rw [div_le_iff₀ (by positivity)]; exact hpow1
    exact le_trans hmarkov hdiv
  refine le_trans ?_ hprob
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun w _ => ?_))
  dsimp only
  have hAeq : (clWordAff (List.ofFn w)).1 = 3 ^ listOnes (List.ofFn w) := clWordAff_A_eq_pow_three _
  split_ifs with h1 h2
  · rw [norm_mul, norm_eChar, mul_one]; exact hF _
  · exfalso; rw [hAeq] at h1
    exact h2 ((Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 3)).mp h1)
  · rw [zero_mul, norm_zero]; norm_num
  · rw [zero_mul, norm_zero]

/-- Exact single-block fiber contraction for `clTwistedSum` (`m = 2 + m'`). -/
lemma norm_clTwistedSum_step_block (m' q : ℕ) (hq : Odd q) (ξ : ℤ) (G : ℕ → ℂ) :
    ‖clTwistedSum (2 + m') q ξ G‖ ≤
      (1 / 4 : ℝ) * ∑ b : ClBlock,
        clPhiMod q (centerMod q ξ) (clBlockA b) *
          ‖clTwistedSum m' q (centerMod q (inv4Mod q * (clBlockA b : ℤ) * centerMod q ξ))
            (fun D => G (clBlockA b * D))‖ := by
  have hq_pos : 0 < q := Odd.pos hq
  -- Equivalence `Fin (2 + m') → Bool ≃ ClBlock × (Fin m' → Bool)` where `b : ClBlock` is reversed into newest-first!
  let e : (Fin (2 + m') → Bool) ≃ ClBlock × (Fin m' → Bool) :=
    { toFun := fun w => (fun i : Fin 2 => w ⟨1 - i.1, by omega⟩, fun j : Fin m' => w ⟨2 + j.1, by omega⟩)
      invFun := fun p k => if h : k.1 < 2 then p.1 ⟨1 - k.1, by omega⟩ else p.2 ⟨k.1 - 2, by omega⟩
      left_inv := fun w => by
        funext k; by_cases h : k.1 < 2
        · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
        · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨b, w_old⟩ => by
        apply Prod.ext
        · funext i; simp only [show 1 - i.1 < 2 by omega, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
        · funext j; simp only [show ¬ (2 + j.1 < 2) by omega, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega }
  have hinv2_eq : inv2PowMod q (2 + m') ≡ inv4Mod q * inv2PowMod q m' [ZMOD (q : ℤ)] := by
    have h1 := inv2PowMod_add_modEq hq 2 m'
    have h2 : inv2PowMod q 2 ≡ inv4Mod q [ZMOD (q : ℤ)] := by
      have ha := two_pow_mul_inv2PowMod_modEq hq 2
      have hb := four_mul_inv4Mod_modEq hq
      have hmul : inv2PowMod q 2 * ((4 : ℤ) * inv4Mod q) ≡ inv2PowMod q 2 * 1 [ZMOD (q : ℤ)] :=
        hb.mul_left _
      have hmul2 : ((2 ^ 2 : ℤ) * inv2PowMod q 2) * inv4Mod q ≡ 1 * inv4Mod q [ZMOD (q : ℤ)] :=
        ha.mul_right _
      have hrew : inv2PowMod q 2 * ((4 : ℤ) * inv4Mod q) = ((2 ^ 2 : ℤ) * inv2PowMod q 2) * inv4Mod q := by
        norm_num; ring
      rw [hrew, mul_one] at hmul
      rw [one_mul] at hmul2
      exact hmul.symm.trans hmul2
    exact h1.trans (h2.mul_right _)
  -- Rewrite `clTwistedSum (2 + m') q ξ G` as `(1 / 4) * ∑ b : ClBlock, c_b * S(clBlockA b)`!
  have hsplit :
      clTwistedSum (2 + m') q ξ G =
        ((1 : ℂ) / 4) * ∑ b : ClBlock,
          eChar (((centerMod q ξ * inv4Mod q * (clBlockB b : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
            clTwistedSum m' q (centerMod q (inv4Mod q * (clBlockA b : ℤ) * centerMod q ξ))
              (fun D => G (clBlockA b * D)) := by
    unfold clTwistedSum
    rw [Fintype.sum_equiv e _ (fun p =>
      let res := clWordAff (List.ofFn (e.symm p))
      G res.1 * eChar (((ξ * inv2PowMod q (2 + m') * (res.2 : ℤ) : ℤ) : ℝ) / (q : ℝ)))
      (fun w => by simp)]
    rw [Fintype.sum_prod_type]
    have hpow : (1 : ℂ) / (2 : ℂ) ^ (2 + m') = ((1 : ℂ) / 4) * ((1 : ℂ) / (2 : ℂ) ^ m') := by
      rw [pow_add]; ring
    rw [hpow]
    have hrew_factor : ∀ (f : ClBlock → ℂ),
        ((1 : ℂ) / 4) * ∑ b : ClBlock,
          eChar (((centerMod q ξ * inv4Mod q * (clBlockB b : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
            (((1 : ℂ) / (2 : ℂ) ^ m') * f b) =
        ((1 : ℂ) / 4) * ((1 : ℂ) / (2 : ℂ) ^ m') * ∑ b : ClBlock,
          eChar (((centerMod q ξ * inv4Mod q * (clBlockB b : ℤ) : ℤ) : ℝ) / (q : ℝ)) * f b := by
      intro f
      rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    rw [hrew_factor]
    congr 1
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w_old _ => ?_)
    dsimp only
    have hlist : List.ofFn (e.symm (b, w_old)) = [b 1, b 0] ++ List.ofFn w_old := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        by_cases h0 : i = 0
        · subst h0; simp [e]
        · by_cases h1 : i = 1
          · subst h1; simp [e]
          · simp only [List.getElem_ofFn, List.getElem_append_right (by simp; omega : [b 1, b 0].length ≤ i),
              List.length_cons, List.length_nil, e, Equiv.coe_fn_symm_mk,
              show ¬ (i < 2) by omega, ↓reduceDIte]
    have haff := clWordAff_append [b 1, b 0] (List.ofFn w_old)
    have hrev_aff : clWordAff [b 1, b 0] = (clBlockA b, clBlockB b) := by
      unfold clBlockA clBlockB clWordAffFwd
      have : (List.ofFn b).reverse = [b 1, b 0] := by simp [List.ofFn_succ]
      rw [this]
    rw [hlist, haff.1, haff.2, hrev_aff]
    simp only [List.length_ofFn]
    conv_rhs => rw [← mul_assoc, mul_comm (eChar _), mul_assoc]
    congr 1
    rw [mul_comm (eChar _), ← eChar_mul_eq_add]
    have hphase_mod :
        ξ * inv2PowMod q (2 + m') *
            ((clBlockA b : ℤ) * ((clWordAff (List.ofFn w_old)).2 : ℤ) +
              (2 ^ m' : ℤ) * (clBlockB b : ℤ)) ≡
        centerMod q (inv4Mod q * (clBlockA b : ℤ) * centerMod q ξ) * inv2PowMod q m' *
            ((clWordAff (List.ofFn w_old)).2 : ℤ) +
        centerMod q ξ * inv4Mod q * (clBlockB b : ℤ) [ZMOD (q : ℤ)] := by
      have hxi : ξ ≡ centerMod q ξ [ZMOD (q : ℤ)] := (centerMod_modEq q ξ).symm
      have h2m := two_pow_mul_inv2PowMod_modEq hq m'
      have hcm := centerMod_modEq q (inv4Mod q * (clBlockA b : ℤ) * centerMod q ξ)
      have hstep1 : ξ * inv2PowMod q (2 + m') ≡ centerMod q ξ * (inv4Mod q * inv2PowMod q m') [ZMOD (q : ℤ)] :=
        hxi.mul hinv2_eq
      have hterm1 :
          (centerMod q ξ * (inv4Mod q * inv2PowMod q m')) *
              ((clBlockA b : ℤ) * ((clWordAff (List.ofFn w_old)).2 : ℤ)) ≡
          centerMod q (inv4Mod q * (clBlockA b : ℤ) * centerMod q ξ) * inv2PowMod q m' *
              ((clWordAff (List.ofFn w_old)).2 : ℤ) [ZMOD (q : ℤ)] := by
        have heq1 : (centerMod q ξ * (inv4Mod q * inv2PowMod q m')) *
              ((clBlockA b : ℤ) * ((clWordAff (List.ofFn w_old)).2 : ℤ)) =
            (inv4Mod q * (clBlockA b : ℤ) * centerMod q ξ) * inv2PowMod q m' *
              ((clWordAff (List.ofFn w_old)).2 : ℤ) := by ring
        rw [heq1]
        exact ((hcm.symm).mul_right _).mul_right _
      have hterm2 :
          (centerMod q ξ * (inv4Mod q * inv2PowMod q m')) * ((2 ^ m' : ℤ) * (clBlockB b : ℤ)) ≡
          centerMod q ξ * inv4Mod q * (clBlockB b : ℤ) [ZMOD (q : ℤ)] := by
        have heq2 : (centerMod q ξ * (inv4Mod q * inv2PowMod q m')) * ((2 ^ m' : ℤ) * (clBlockB b : ℤ)) =
            ((2 ^ m' : ℤ) * inv2PowMod q m') * (centerMod q ξ * inv4Mod q * (clBlockB b : ℤ)) := by ring
        rw [heq2]
        simpa using h2m.mul_right (centerMod q ξ * inv4Mod q * (clBlockB b : ℤ))
      have hdist := hstep1.mul_right ((clBlockA b : ℤ) * ((clWordAff (List.ofFn w_old)).2 : ℤ) +
        (2 ^ m' : ℤ) * (clBlockB b : ℤ))
      rw [mul_add (centerMod q ξ * (inv4Mod q * inv2PowMod q m'))] at hdist
      exact hdist.trans (hterm1.add hterm2)
    have hadd_div :
        ((centerMod q (inv4Mod q * (clBlockA b : ℤ) * centerMod q ξ) * inv2PowMod q m' *
            ((clWordAff (List.ofFn w_old)).2 : ℤ) : ℤ) : ℝ) / (q : ℝ) +
          ((centerMod q ξ * inv4Mod q * (clBlockB b : ℤ) : ℤ) : ℝ) / (q : ℝ) =
        (((centerMod q (inv4Mod q * (clBlockA b : ℤ) * centerMod q ξ) * inv2PowMod q m' *
            ((clWordAff (List.ofFn w_old)).2 : ℤ) +
          centerMod q ξ * inv4Mod q * (clBlockB b : ℤ) : ℤ) : ℝ)) / (q : ℝ) := by
      push_cast; rw [add_div]
    rw [hadd_div]
    exact eChar_div_congr hq_pos (by simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hphase_mod)
  rw [hsplit, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_clBlock, sum_clBlock]
  have hA00 : clBlockA (mkClBlock false false) = 1 := by rw [clBlockA_eq_pow_three]; decide
  have hA01 : clBlockA (mkClBlock false true) = 3 := by rw [clBlockA_eq_pow_three]; decide
  have hA10 : clBlockA (mkClBlock true false) = 3 := by rw [clBlockA_eq_pow_three]; decide
  have hA11 : clBlockA (mkClBlock true true) = 9 := by rw [clBlockA_eq_pow_three]; decide
  have hB01 : clBlockB (mkClBlock false true) = 2 := by rw [clBlockB_values]; decide
  have hB10 : clBlockB (mkClBlock true false) = 1 := by rw [clBlockB_values]; decide
  rw [hA00, hA01, hA10, hA11, hB01, hB10]
  set S1 := clTwistedSum m' q (centerMod q (inv4Mod q * ((1 : ℕ) : ℤ) * centerMod q ξ)) (fun D => G (1 * D))
  set S3 := clTwistedSum m' q (centerMod q (inv4Mod q * ((3 : ℕ) : ℤ) * centerMod q ξ)) (fun D => G (3 * D))
  set S9 := clTwistedSum m' q (centerMod q (inv4Mod q * ((9 : ℕ) : ℤ) * centerMod q ξ)) (fun D => G (9 * D))
  set y : ℝ := ((centerMod q ξ * inv4Mod q : ℤ) : ℝ) / (q : ℝ)
  have hgroup :
      (eChar (((centerMod q ξ * inv4Mod q * (clBlockB (mkClBlock true true) : ℤ) : ℤ) : ℝ) / (q : ℝ)) * S9 +
       eChar (((centerMod q ξ * inv4Mod q * ((1 : ℕ) : ℤ) : ℤ) : ℝ) / (q : ℝ)) * S3) +
      (eChar (((centerMod q ξ * inv4Mod q * ((2 : ℕ) : ℤ) : ℤ) : ℝ) / (q : ℝ)) * S3 +
       eChar (((centerMod q ξ * inv4Mod q * (clBlockB (mkClBlock false false) : ℤ) : ℤ) : ℝ) / (q : ℝ)) * S1) =
      eChar (((centerMod q ξ * inv4Mod q * (clBlockB (mkClBlock false false) : ℤ) : ℤ) : ℝ) / (q : ℝ)) * S1 +
      (eChar y + eChar (2 * y)) * S3 +
      eChar (((centerMod q ξ * inv4Mod q * (clBlockB (mkClBlock true true) : ℤ) : ℤ) : ℝ) / (q : ℝ)) * S9 := by
    have he1 : (((centerMod q ξ * inv4Mod q * ((1 : ℕ) : ℤ) : ℤ) : ℝ) / (q : ℝ)) = y := by dsimp [y]; push_cast; ring
    have he2 : (((centerMod q ξ * inv4Mod q * ((2 : ℕ) : ℤ) : ℤ) : ℝ) / (q : ℝ)) = 2 * y := by dsimp [y]; push_cast; ring
    rw [he1, he2]; ring
  rw [hgroup]
  have htri1 := norm_add_le
    (eChar (((centerMod q ξ * inv4Mod q * (clBlockB (mkClBlock false false) : ℤ) : ℤ) : ℝ) / (q : ℝ)) * S1 +
      (eChar y + eChar (2 * y)) * S3)
    (eChar (((centerMod q ξ * inv4Mod q * (clBlockB (mkClBlock true true) : ℤ) : ℤ) : ℝ) / (q : ℝ)) * S9)
  have htri2 := norm_add_le
    (eChar (((centerMod q ξ * inv4Mod q * (clBlockB (mkClBlock false false) : ℤ) : ℤ) : ℝ) / (q : ℝ)) * S1)
    ((eChar y + eChar (2 * y)) * S3)
  simp only [norm_mul, norm_eChar, one_mul] at htri1 htri2
  have hpair_eq : ‖eChar y + eChar (2 * y)‖ = 2 * clPhiMod q (centerMod q ξ) 3 := by
    unfold clPhiMod; simp only [↓reduceIte, norm_div, Complex.norm_ofNat]
    dsimp only [y]; ring
  have hphi1 : clPhiMod q (centerMod q ξ) 1 = 1 := by unfold clPhiMod; simp
  have hphi9 : clPhiMod q (centerMod q ξ) 9 = 1 := by unfold clPhiMod; simp
  rw [hphi1, hphi9, one_mul, one_mul]
  rw [hpair_eq] at htri2
  linarith

/-- Iterated `W`-block fiber contraction for `clTwistedSum` (`m = 2 * W + m'`). -/
theorem norm_clTwistedSum_window (W m' q : ℕ) (hq : Odd q) (ξ : ℤ) (G : ℕ → ℂ) :
    ‖clTwistedSum (2 * W + m') q ξ G‖ ≤
      clBlockExpect W (fun ws =>
        (∏ i : Fin W, clPhiMod q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) i.1) (clBlockA (ws i))) *
        ‖clTwistedSum m' q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) W)
          (fun D => G (clBlockProd ws * D))‖) := by
  induction W generalizing ξ G with
  | zero =>
    simp only [Nat.mul_zero, zero_add, clBlockExpect, pow_zero, div_one, one_mul,
      Finset.univ_eq_empty, Finset.prod_empty, Fintype.sum_unique, clBlockProd, clPhaseSeq]
    exact le_of_eq (by
      rw [clTwistedSum_congr_xi hq (centerMod_modEq q ξ).symm])
  | succ W ih =>
    have h2W : 2 * (W + 1) + m' = 2 + (2 * W + m') := by omega
    rw [h2W]
    have hstep := norm_clTwistedSum_step_block (2 * W + m') q hq ξ G
    have hcast : 1 + W = W + 1 := by omega
    rw [clBlockExpect_cast hcast, clBlockExpect_split 1 W]
    have hsum_fin1 :
        clBlockExpect 1 (fun w₁ => clBlockExpect W (fun w₂ =>
          let ws := clBlockCast hcast ((clBlockSplitEquiv 1 W).symm (w₁, w₂))
          (∏ i : Fin (W + 1), clPhiMod q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) i.1) (clBlockA (ws i))) *
          ‖clTwistedSum m' q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) (W + 1))
            (fun D => G (clBlockProd ws * D))‖)) =
        (1 / 4 : ℝ) * ∑ b : ClBlock,
          clPhiMod q (centerMod q ξ) (clBlockA b) *
            clBlockExpect W (fun w₂ =>
              let ξ₁ := centerMod q (inv4Mod q * (clBlockA b : ℤ) * centerMod q ξ)
              (∏ i : Fin W, clPhiMod q (clPhaseSeq q (inv4Mod q) ξ₁ (clBlockAFn w₂) i.1) (clBlockA (w₂ i))) *
              ‖clTwistedSum m' q (clPhaseSeq q (inv4Mod q) ξ₁ (clBlockAFn w₂) W)
                (fun D => G (clBlockA b * (clBlockProd w₂ * D)))‖) := by
      unfold clBlockExpect
      rw [pow_one]
      congr 1
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ClBlock) _ _ (fun w₁ => ?_)
      set b : ClBlock := w₁ 0
      change (1 / (4 : ℝ) ^ W) * ∑ w₂ : Fin W → ClBlock, _ =
        clPhiMod q (centerMod q ξ) (clBlockA b) * ((1 / (4 : ℝ) ^ W) * ∑ w₂ : Fin W → ClBlock, _)
      rw [← mul_assoc, mul_comm (clPhiMod q (centerMod q ξ) (clBlockA b)), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w₂ _ => ?_)
      set ws := clBlockCast hcast ((clBlockSplitEquiv 1 W).symm (w₁, w₂))
      set ξ₁ := centerMod q (inv4Mod q * (clBlockA b : ℤ) * centerMod q ξ)
      have hws0 : ws 0 = b := by simp [ws, b, clBlockCast, clBlockSplitEquiv]
      have hws_succ : ∀ i : Fin W, ws i.succ = w₂ i := by
        intro i; simp [ws, clBlockCast, clBlockSplitEquiv]
      have hphase_succ : ∀ k : ℕ,
          clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) (k + 1) =
            clPhaseSeq q (inv4Mod q) ξ₁ (clBlockAFn w₂) k := by
        intro k
        induction k with
        | zero =>
          simp only [clPhaseSeq, clBlockAFn, show 0 < W + 1 by omega, ↓reduceDIte]
          have h0 : ws ⟨0, by omega⟩ = b := hws0
          rw [h0]; dsimp only [ξ₁]
          rw [centerMod_idem hq]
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
      have hprod_phi :
          (∏ i : Fin (W + 1), clPhiMod q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) i.1) (clBlockA (ws i))) =
          clPhiMod q (centerMod q ξ) (clBlockA b) *
            ∏ i : Fin W, clPhiMod q (clPhaseSeq q (inv4Mod q) ξ₁ (clBlockAFn w₂) i.1) (clBlockA (w₂ i)) := by
        rw [Fin.prod_univ_succ, hws0]
        congr 1
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [hws_succ i, show (i.succ : ℕ) = i.1 + 1 from rfl, hphase_succ i.1]
      have hprod_A : clBlockProd ws = clBlockA b * clBlockProd w₂ := by
        unfold clBlockProd
        rw [Fin.prod_univ_succ, hws0]
        exact congrArg (clBlockA b * ·) (Finset.prod_congr rfl (fun i _ => congrArg clBlockA (hws_succ i)))
      dsimp only [Equiv.funUnique_apply]
      change (∏ i : Fin (W + 1), clPhiMod q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) i.1) (clBlockA (ws i))) *
        ‖clTwistedSum m' q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) (W + 1)) (fun D => G (clBlockProd ws * D))‖ =
        clPhiMod q (centerMod q ξ) (clBlockA b) *
          ((∏ i : Fin W, clPhiMod q (clPhaseSeq q (inv4Mod q) ξ₁ (clBlockAFn w₂) i.1) (clBlockA (w₂ i))) *
            ‖clTwistedSum m' q (clPhaseSeq q (inv4Mod q) ξ₁ (clBlockAFn w₂) W) (fun D => G (clBlockA b * (clBlockProd w₂ * D)))‖)
      rw [hprod_phi, hphase_succ W, hprod_A, mul_assoc]
      congr 2; congr 1; congr 1; funext D; rw [mul_assoc]
    rw [hsum_fin1]
    refine le_trans hstep (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b _ => ?_)) (by positivity))
    exact mul_le_mul_of_nonneg_left
      (ih (centerMod q (inv4Mod q * (clBlockA b : ℤ) * centerMod q ξ)) (fun D => G (clBlockA b * D)))
      (clPhiMod_nonneg _ _ _)

/-- Conductor reduction after `W` blocks when `s := clBlockTotalOnes ws < a`:
    `clTwistedSum m' (3^a) (clPhaseSeq (3^a) ... W) (fun D => if 3^a ∣ 3^s * D then F (3^s * D) else 0)`
    equals `clTwistedSum m' (3^(a - s)) (ξ * inv2PowMod (3^a) (2 * W)) (fun D => if 3^(a - s) ∣ D then F (3^s * D) else 0)`. -/
lemma clTwistedSum_conductor_reduce (W m' a : ℕ) (ξ : ℤ) (F : ℕ → ℂ)
    (ws : Fin W → ClBlock) (hs : clBlockTotalOnes ws < a) :
    clTwistedSum m' (3 ^ a) (clPhaseSeq (3 ^ a) (inv4Mod (3 ^ a)) ξ (clBlockAFn ws) W)
        (fun D => if 3 ^ a ∣ clBlockProd ws * D then F (clBlockProd ws * D) else 0) =
      clTwistedSum m' (3 ^ (a - clBlockTotalOnes ws)) (ξ * inv2PowMod (3 ^ a) (2 * W))
        (fun D => if 3 ^ (a - clBlockTotalOnes ws) ∣ D then F (clBlockProd ws * D) else 0) := by
  set s := clBlockTotalOnes ws
  set a' := a - s
  have hq_odd : Odd (3 ^ a) := (by decide : Odd 3).pow
  have hq'_odd : Odd (3 ^ a') := (by decide : Odd 3).pow
  have hq_split : 3 ^ a = 3 ^ s * 3 ^ a' := by rw [← pow_add, Nat.add_sub_of_le hs.le]
  have hP_eq : clBlockProd ws = 3 ^ s := clBlockProd_eq_pow_three ws
  unfold clTwistedSum
  congr 1
  refine Finset.sum_congr rfl (fun w _ => ?_)
  dsimp only
  have hdvd_iff : (3 ^ a ∣ clBlockProd ws * (clWordAff (List.ofFn w)).1) ↔
      (3 ^ a' ∣ (clWordAff (List.ofFn w)).1) := by
    rw [hq_split, hP_eq]
    exact mul_dvd_mul_iff_left (by positivity : 3 ^ s ≠ 0)
  by_cases hd : 3 ^ a' ∣ (clWordAff (List.ofFn w)).1
  · simp only [hdvd_iff.mpr hd, hd, ↓reduceIte]
    congr 1
    -- Show `clPhaseSeq (3^a) (inv4Mod (3^a)) ξ (clBlockAFn ws) W ≡ 3^s * (ξ * inv2PowMod (3^a) (2*W)) [ZMOD 3^a]`!
    have hphase_mod :
        clPhaseSeq (3 ^ a) (inv4Mod (3 ^ a)) ξ (clBlockAFn ws) W ≡
          (3 ^ s : ℤ) * (ξ * inv2PowMod (3 ^ a) (2 * W)) [ZMOD (3 ^ a : ℤ)] := by
      have h1 := clPhaseSeq_modEq_prod hq_odd ξ (clBlockAFn ws) W
      have hN : (∏ k ∈ Finset.range W, clBlockAFn ws k) = 3 ^ s := by
        rw [← Fin.prod_univ_eq_prod_range (clBlockAFn ws) W]
        have : (∏ k : Fin W, clBlockAFn ws k.1) = clBlockProd ws := by
          unfold clBlockProd; refine Finset.prod_congr rfl (fun k _ => by simp [clBlockAFn, k.isLt])
        rw [this, hP_eq]
      rw [hN] at h1
      push_cast at h1
      have h2W : (4 ^ W : ℤ) = (2 ^ (2 * W) : ℤ) := by
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h2W] at h1
      have hinv := two_pow_mul_inv2PowMod_modEq hq_odd (2 * W)
      have hmul := h1.mul_right (inv2PowMod (3 ^ a) (2 * W))
      have hleft : (2 ^ (2 * W) : ℤ) * clPhaseSeq (3 ^ a) (inv4Mod (3 ^ a)) ξ (clBlockAFn ws) W *
            inv2PowMod (3 ^ a) (2 * W) =
          ((2 ^ (2 * W) : ℤ) * inv2PowMod (3 ^ a) (2 * W)) *
            clPhaseSeq (3 ^ a) (inv4Mod (3 ^ a)) ξ (clBlockAFn ws) W := by ring
      have hright : (3 ^ s : ℤ) * ξ * inv2PowMod (3 ^ a) (2 * W) =
          (3 ^ s : ℤ) * (ξ * inv2PowMod (3 ^ a) (2 * W)) := by ring
      rw [hleft, hright] at hmul
      have hcancel : ((2 ^ (2 * W) : ℤ) * inv2PowMod (3 ^ a) (2 * W)) *
            clPhaseSeq (3 ^ a) (inv4Mod (3 ^ a)) ξ (clBlockAFn ws) W ≡
          clPhaseSeq (3 ^ a) (inv4Mod (3 ^ a)) ξ (clBlockAFn ws) W [ZMOD (3 ^ a : ℤ)] := by
        simpa using hinv.mul_right _
      exact hcancel.symm.trans hmul
    -- Rewrite the LHS phase using `hphase_mod` and cancel `3^s` from numerator and denominator!
    rw [eChar_div_congr (by positivity : 0 < 3 ^ a) ((hphase_mod.mul_right _).mul_right _)]
    have hdiv_cancel :
        (((3 ^ s : ℤ) * (ξ * inv2PowMod (3 ^ a) (2 * W)) * inv2PowMod (3 ^ a) m' *
            ((clWordAff (List.ofFn w)).2 : ℤ) : ℤ) : ℝ) / ((3 ^ a : ℕ) : ℝ) =
        (((ξ * inv2PowMod (3 ^ a) (2 * W) * inv2PowMod (3 ^ a) m' *
            ((clWordAff (List.ofFn w)).2 : ℤ) : ℤ) : ℝ)) / ((3 ^ a' : ℕ) : ℝ) := by
      have hqR : ((3 ^ a : ℕ) : ℝ) = ((3 ^ s : ℕ) : ℝ) * ((3 ^ a' : ℕ) : ℝ) := by exact_mod_cast hq_split
      rw [hqR]; push_cast
      have h3s : (3 : ℝ) ^ s ≠ 0 := by positivity
      have h3a' : (3 : ℝ) ^ a' ≠ 0 := by positivity
      field_simp [h3s, h3a']
    rw [hdiv_cancel]
    -- Finally replace `inv2PowMod (3^a) m'` by `inv2PowMod (3^a') m'` modulo `3^a'`!
    have hinv_red : inv2PowMod (3 ^ a) m' ≡ inv2PowMod (3 ^ a') m' [ZMOD (3 ^ a' : ℤ)] := by
      have ha1 := two_pow_mul_inv2PowMod_modEq hq_odd m'
      have ha2 : (2 ^ m' : ℤ) * inv2PowMod (3 ^ a) m' ≡ 1 [ZMOD (3 ^ a' : ℤ)] :=
        Int.ModEq.of_dvd (by exact_mod_cast (⟨3 ^ s, by rw [hq_split, mul_comm]⟩ : 3 ^ a' ∣ 3 ^ a)) ha1
      have hb := two_pow_mul_inv2PowMod_modEq hq'_odd m'
      have h1 := hb.mul_left (inv2PowMod (3 ^ a) m')
      have h2 := ha2.mul_right (inv2PowMod (3 ^ a') m')
      have hrew : inv2PowMod (3 ^ a) m' * ((2 ^ m' : ℤ) * inv2PowMod (3 ^ a') m') =
          ((2 ^ m' : ℤ) * inv2PowMod (3 ^ a) m') * inv2PowMod (3 ^ a') m' := by ring
      rw [hrew, mul_one] at h1
      rw [one_mul] at h2
      exact h1.symm.trans h2
    exact eChar_div_congr (by positivity : 0 < 3 ^ a')
      ((hinv_red.mul_left (ξ * inv2PowMod (3 ^ a) (2 * W))).mul_right _)
  · simp only [hdvd_iff.not.mpr hd, hd, ↓reduceIte, zero_mul]

/-! ## 3. Unconditional Proposition 1 (`cl_all_orders_tagged_fourier_decay`) & Natural Density 1 -/

/-- Elementary bound: for any `A_ord : ℕ` and `0 < c < 1`, there exists `C ≥ 1` such that
    `c ^ a * (1 + a)^A_ord ≤ C` for all `a : ℕ`. -/
lemma exp_mul_poly_bounded (A_ord : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℕ, c ^ a ≤ C / (1 + (a : ℝ)) ^ A_ord := by
  have hinv_gt : 1 < c⁻¹ := one_lt_inv₀ hc0 |>.mpr hc1
  set δ := c⁻¹ - 1
  have hδ : 0 < δ := by linarith
  -- By binomial theorem / Bernoulli: for `a ≥ A_ord`, `(1 + δ)^a ≥ ...` — even simpler:
  -- `c^a * (1 + a)^A_ord → 0`, so it's bounded by `1` for `a ≥ N`, and by `max` for `a < N`!
  have htend : Filter.Tendsto (fun a : ℕ => c ^ a * (1 + (a : ℝ)) ^ A_ord) Filter.atTop (nhds 0) := by
    have hpow : ∀ a : ℕ, 0 ≤ c ^ a * (1 + (a : ℝ)) ^ A_ord := fun _ => by positivity
    -- `(1 + a) ≤ (1 + δ/...)`: use `tendsto_pow_const_mul_const_pow_of_lt_one` or direct `A_ord`-fold split!
    have h0 : Filter.Tendsto (fun a : ℕ => ((a + 1 : ℕ) : ℝ) ^ A_ord * c ^ a) Filter.atTop (nhds 0) := by
      have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one A_ord (r := c)
        (by rw [abs_of_pos hc0]; exact hc1)
      have hshift : Filter.Tendsto (fun a : ℕ => ((a + 1 : ℕ) : ℝ) ^ A_ord * c ^ (a + 1)) Filter.atTop (nhds 0) :=
        h1.comp (Filter.tendsto_add_atTop_nat 1)
      have hdiv := hshift.div_const c
      simp only [zero_div] at hdiv
      refine hdiv.congr (fun a => ?_)
      rw [pow_succ, mul_div_assoc, mul_div_cancel_right₀ _ hc0.ne']
    refine h0.congr (fun a => ?_)
    push_cast; ring
  have hev := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  rcases hev with ⟨N, hN⟩
  refine ⟨max 1 (∑ k ∈ Finset.range N, c ^ k * (1 + (k : ℝ)) ^ A_ord), le_max_left _ _, fun a => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  by_cases ha : N ≤ a
  · have h1 := hN a ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact le_trans h1.le (le_max_left _ _)
  · push Not at ha
    have hle := Finset.single_le_sum
      (f := fun k : ℕ => c ^ k * (1 + (k : ℝ)) ^ A_ord)
      (fun _ _ => by positivity) (Finset.mem_range.mpr ha)
    exact le_trans hle (le_max_right _ _)

/-- **Proposition 1 (Unconditional All-Orders Finite Tagged `3`-adic Fourier Decay):**
    Pure-kernel proof of `ClAllOrdersTaggedFourierDecay` via single-window contraction
    (`cl_single_window_clPhiMod_contraction`) and lexicographic induction on `(a, m)`. -/
theorem cl_all_orders_tagged_fourier_decay : ClAllOrdersTaggedFourierDecay := by
  intro A_ord
  set η : ℝ := (1 / 200 : ℝ) ^ (A_ord + 1)
  have hη_pos : 0 < η := by positivity
  obtain ⟨M₀, hM0_pos, hwin⟩ := cl_single_window_clPhiMod_contraction η hη_pos
  obtain ⟨C_short, hCs1, hshort_bd⟩ := exp_mul_poly_bounded A_ord (c := 96 / 100) (by norm_num) (by norm_num)
  obtain ⟨C_tail, hCt1, htail_bd⟩ := exp_mul_poly_bounded A_ord
    (c := (2 : ℝ) ^ (-(44 / 1000 : ℝ))) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  set M_cut : ℝ := max M₀ 4000
  set C : ℝ := max (max ((1 + M_cut) ^ A_ord) C_short) (2 * C_tail)
  have hC_pos : 0 ≤ C := le_trans (by positivity : (0 : ℝ) ≤ C_short)
    (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, ?_⟩
  -- Prove the bound on `clTwistedSum` by strong induction on `a`, and for fixed `a` by strong induction on `m`!
  suffices hmain : ∀ a : ℕ, 1 ≤ a → ∀ m : ℕ, ∀ (ξ : ℤ) (F : ℕ → ℂ),
      Nat.Coprime ξ.natAbs 3 → (∀ D, ‖F D‖ ≤ 1) →
      ‖clTwistedSum m (3 ^ a) ξ (fun D => if 3 ^ a ∣ D then F D else 0)‖ ≤
        C / (1 + (a : ℝ)) ^ A_ord by
    intro m a ξ F ha hcop hF
    have hq_odd : Odd (3 ^ a) := (by decide : Odd 3).pow
    have hcop_q : Nat.Coprime ξ.natAbs (3 ^ a) := hcop.pow_right a
    rw [clTaggedFourierSum_eq_clTwistedSum m (3 ^ a) hq_odd ξ hcop_q F]
    exact hmain a ha m ξ F hcop hF
  intro a
  induction a using Nat.strong_induction_on with
  | h a iha =>
    intro ha m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro ξ F hcop hF
      set q := 3 ^ a
      have hq_odd : Odd q := (by decide : Odd 3).pow
      have hcop_q : Nat.Coprime ξ.natAbs q := hcop.pow_right a
      set M : ℝ := log2R (q : ℝ)
      -- Case 1: `M < M_cut` (small conductor: trivial bound `≤ 1 ≤ C / (1 + a)^A_ord`)
      by_cases hM_small : M < M_cut
      · have ha_lt_M : (a : ℝ) < M := by
          have h2a_lt_3a : (2 : ℝ) ^ a < (3 : ℝ) ^ a :=
            pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
          have h1 : (2 : ℝ) ^ (a : ℝ) < (2 : ℝ) ^ M := by
            rw [Real.rpow_natCast, two_rpow_log2R (by positivity : (0 : ℝ) < (q : ℝ))]
            exact_mod_cast h2a_lt_3a
          exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h1
        have hG1 : ∀ D, ‖if q ∣ D then F D else 0‖ ≤ 1 := fun D => by
          split_ifs
          · exact hF D
          · rw [norm_zero]; norm_num
        calc
          ‖clTwistedSum m q ξ (fun D => if q ∣ D then F D else 0)‖
              ≤ 1 := norm_clTwistedSum_le_one m q ξ _ hG1
          _ ≤ ((1 + M_cut) ^ A_ord) / (1 + (a : ℝ)) ^ A_ord := by
                rw [le_div_iff₀ (by positivity), one_mul]
                exact pow_le_pow_left₀ (by positivity) (by linarith) A_ord
          _ ≤ C / (1 + (a : ℝ)) ^ A_ord :=
                div_le_div_of_nonneg_right
                  (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity)
      · push Not at hM_small
        have hM_ge_M0 : M₀ ≤ M := le_trans (le_max_left _ _) hM_small
        have hM_ge_4000 : 4000 ≤ M := le_trans (le_max_right _ _) hM_small
        set W := clWindowLen M
        have hW_ge : (1002 / 1000 : ℝ) * M / 2 ≤ (W : ℝ) := Nat.le_ceil _
        have hW_lt : (W : ℝ) < (1002 / 1000 : ℝ) * M / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
        have h2W_lo : M ≤ 2 * (W : ℝ) := by linarith
        have h2W_hi : 2 * (W : ℝ) ≤ (1005 / 1000 : ℝ) * M := by linarith
        have hW_pos : 1 ≤ W := by
          have : (1 : ℝ) < (W : ℝ) := by linarith
          exact le_of_lt (by exact_mod_cast this)
        -- Case 2: `m < 2 * W` (short word: `10 * m ≤ 16 * a` -> `(96/100)^a ≤ C / (1 + a)^A_ord`)
        by_cases hm_short : m < 2 * W
        · have hM_le_159a : M ≤ (159 / 100 : ℝ) * (a : ℝ) := by
            have h3_100 : (3 : ℝ) ^ 100 ≤ (2 : ℝ) ^ 159 := by norm_num
            have hpow : ((q : ℝ)) ^ 100 ≤ ((2 : ℝ) ^ ((159 / 100 : ℝ) * (a : ℝ))) ^ 100 := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
              have hexp : (159 / 100 : ℝ) * (a : ℝ) * (100 : ℕ) = ((159 * a : ℕ) : ℝ) := by push_cast; ring
              rw [hexp, Real.rpow_natCast]
              have hq_eq : (q : ℝ) = (3 : ℝ) ^ a := by dsimp [q]; push_cast; rfl
              rw [hq_eq, ← pow_mul, mul_comm a 100, pow_mul, pow_mul]
              exact pow_le_pow_left₀ (by positivity) h3_100 a
            have hle1 := le_of_pow_le_pow_left₀ (by norm_num : 100 ≠ 0) (by positivity) hpow
            rw [← two_rpow_log2R (by positivity : (0 : ℝ) < (q : ℝ))] at hle1
            exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hle1
          have h10m : 10 * m ≤ 16 * a := by
            have hR : (10 * (m : ℝ)) ≤ 16 * (a : ℝ) := by
              have hmR : (m : ℝ) < 2 * (W : ℝ) := by exact_mod_cast hm_short
              linarith
            exact_mod_cast hR
          calc
            ‖clTwistedSum m q ξ (fun D => if q ∣ D then F D else 0)‖
                ≤ (96 / 100 : ℝ) ^ a := norm_clTwistedSum_short_le m a ξ F hF h10m
            _ ≤ C_short / (1 + (a : ℝ)) ^ A_ord := hshort_bd a
            _ ≤ C / (1 + (a : ℝ)) ^ A_ord :=
                  div_le_div_of_nonneg_right
                    (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity)
        · -- Case 3: `2 * W ≤ m` (peel off one window of `W` blocks and apply IH on `(a', m - 2*W)`!)
          push Not at hm_short
          set m' := m - 2 * W
          have hm_eq : m = 2 * W + m' := by omega
          rw [hm_eq]
          have hwin_bd := norm_clTwistedSum_window W m' q hq_odd ξ (fun D => if q ∣ D then F D else 0)
          -- Pointwise split of the `clBlockExpect W` integrand into `{P_W ≥ 2^(0.995 M)}` and `{P_W < 2^(0.995 M)}`!
          have hpt : ∀ ws : Fin W → ClBlock,
              (∏ i : Fin W, clPhiMod q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) i.1) (clBlockA (ws i))) *
                ‖clTwistedSum m' q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) W)
                  (fun D => if q ∣ clBlockProd ws * D then F (clBlockProd ws * D) else 0)‖ ≤
              (if (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ) then (1 : ℝ) else 0) +
              ((200 : ℝ) ^ A_ord * (C / (1 + (a : ℝ)) ^ A_ord)) *
                (∏ i : Fin W, clPhiMod q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) i.1) (clBlockA (ws i))) := by
            intro ws
            have hprod_nn : 0 ≤ ∏ i : Fin W, clPhiMod q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) i.1)
                (clBlockA (ws i)) := Finset.prod_nonneg (fun i _ => clPhiMod_nonneg _ _ _)
            have hprod_le1 : ∏ i : Fin W, clPhiMod q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) i.1)
                (clBlockA (ws i)) ≤ 1 := by
              have : ∀ s : Finset (Fin W),
                  ∏ i ∈ s, clPhiMod q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) i.1) (clBlockA (ws i)) ≤ 1 := by
                intro s; induction s using Finset.induction with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.prod_insert ha]
                  exact le_trans (mul_le_mul (clPhiMod_le_one _ _ _) ih
                    (Finset.prod_nonneg (fun _ _ => clPhiMod_nonneg _ _ _)) (by norm_num)) (by norm_num)
              exact this Finset.univ
            by_cases hbig : (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ)
            · simp only [hbig, ↓reduceIte]
              have hinner1 : ‖clTwistedSum m' q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) W)
                  (fun D => if q ∣ clBlockProd ws * D then F (clBlockProd ws * D) else 0)‖ ≤ 1 :=
                norm_clTwistedSum_le_one m' q _ _ (fun D => by
                  split_ifs
                  · exact hF _
                  · rw [norm_zero]; norm_num)
              have h1 : (∏ i : Fin W, clPhiMod q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) i.1) (clBlockA (ws i))) *
                  ‖clTwistedSum m' q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) W)
                    (fun D => if q ∣ clBlockProd ws * D then F (clBlockProd ws * D) else 0)‖ ≤ 1 :=
                le_trans (mul_le_mul hprod_le1 hinner1 (norm_nonneg _) (by norm_num)) (by norm_num)
              have hnn : 0 ≤ ((200 : ℝ) ^ A_ord * (C / (1 + (a : ℝ)) ^ A_ord)) *
                  ∏ i : Fin W, clPhiMod q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) i.1) (clBlockA (ws i)) := by
                positivity
              linarith
            · push Not at hbig
              simp only [show ¬ ((2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ)) by linarith,
                ↓reduceIte, zero_add]
              -- Since `3^s = clBlockProd ws < 2^(0.995 * M) = (3^a)^0.995 = 3^(0.995 * a)`, we get `s < 0.995 * a`!
              set s := clBlockTotalOnes ws
              have hs_lt : (s : ℝ) < (995 / 1000 : ℝ) * (a : ℝ) := by
                have hP_lt : (3 : ℝ) ^ (s : ℝ) < (3 : ℝ) ^ ((995 / 1000 : ℝ) * (a : ℝ)) := by
                  have h1 : (clBlockProd ws : ℝ) = (3 : ℝ) ^ (s : ℝ) := by
                    rw [clBlockProd_eq_pow_three, Real.rpow_natCast]; push_cast; rfl
                  have h2 : (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) = (3 : ℝ) ^ ((995 / 1000 : ℝ) * (a : ℝ)) := by
                    rw [mul_comm (995 / 1000 : ℝ) M, Real.rpow_mul (by norm_num),
                      two_rpow_log2R (by positivity : (0 : ℝ) < (q : ℝ))]
                    have hqR : (q : ℝ) = (3 : ℝ) ^ (a : ℝ) := by
                      dsimp [q]; rw [Real.rpow_natCast]; push_cast; rfl
                    rw [hqR, ← Real.rpow_mul (by norm_num), mul_comm (a : ℝ)]
                  linarith
                exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mp hP_lt
              have hs_lt_a : s < a := by
                have hR : (s : ℝ) < (a : ℝ) := by linarith
                exact_mod_cast hR
              set a' := a - s
              have ha'_pos : 1 ≤ a' := by omega
              have ha'_ge : (5 / 1000 : ℝ) * (a : ℝ) ≤ (a' : ℝ) := by
                have hcast : (a' : ℝ) = (a : ℝ) - (s : ℝ) := Nat.cast_sub hs_lt_a.le
                linarith
              -- Conductor reduction!
              rw [clTwistedSum_conductor_reduce W m' a ξ F ws hs_lt_a]
              -- Check `Nat.Coprime (ξ * inv2PowMod q (2 * W)).natAbs 3`!
              have hcop' : Nat.Coprime (ξ * inv2PowMod q (2 * W)).natAbs 3 := by
                rw [Int.natAbs_mul]
                apply Nat.Coprime.mul_left hcop
                have hinv := two_pow_mul_inv2PowMod_modEq hq_odd (2 * W)
                have hmod3 : (2 ^ (2 * W) : ℤ) * inv2PowMod q (2 * W) ≡ 1 [ZMOD (3 : ℤ)] :=
                  Int.ModEq.of_dvd (by exact_mod_cast (dvd_pow_self 3 (by omega : a ≠ 0) : 3 ∣ 3 ^ a)) hinv
                rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
                intro hd3
                have hd3Z : (3 : ℤ) ∣ inv2PowMod q (2 * W) := by
                  rcases hd3 with ⟨k, hk⟩
                  rcases Int.natAbs_eq (inv2PowMod q (2 * W)) with h | h
                  · refine ⟨k, ?_⟩; exact_mod_cast (by rw [h, hk] : inv2PowMod q (2 * W) = (3 * k : ℕ))
                  · refine ⟨-k, ?_⟩; have : ((inv2PowMod q (2 * W)).natAbs : ℤ) = 3 * (k : ℤ) := by exact_mod_cast hk
                    linarith
                have h0 : (2 ^ (2 * W) : ℤ) * inv2PowMod q (2 * W) ≡ 0 [ZMOD (3 : ℤ)] :=
                  Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd3Z _)
                have h10 : (1 : ℤ) ≡ 0 [ZMOD (3 : ℤ)] := hmod3.symm.trans h0
                norm_num [Int.ModEq] at h10
              -- Apply IH at `(a', m')` (either `a' < a` if `s > 0`, or `a' = a` and `m' < m` if `s = 0`)!
              have hIH : ‖clTwistedSum m' (3 ^ a') (ξ * inv2PowMod q (2 * W))
                  (fun D => if 3 ^ a' ∣ D then F (clBlockProd ws * D) else 0)‖ ≤
                  C / (1 + (a' : ℝ)) ^ A_ord := by
                by_cases hs0 : s = 0
                · have ha'eq : a' = a := by omega
                  rw [ha'eq]
                  exact ihm m' (by omega) (ξ * inv2PowMod q (2 * W))
                    (fun D => F (clBlockProd ws * D)) hcop' (fun D => hF _)
                · exact iha a' (by omega) ha'_pos m' (ξ * inv2PowMod q (2 * W))
                    (fun D => F (clBlockProd ws * D)) hcop' (fun D => hF _)
              have h200 : C / (1 + (a' : ℝ)) ^ A_ord ≤ (200 : ℝ) ^ A_ord * (C / (1 + (a : ℝ)) ^ A_ord) := by
                have hden : 1 + (a : ℝ) ≤ 200 * (1 + (a' : ℝ)) := by linarith
                have hpow : (1 + (a : ℝ)) ^ A_ord ≤ (200 : ℝ) ^ A_ord * (1 + (a' : ℝ)) ^ A_ord := by
                  rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hden A_ord
                rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
                calc
                  C * (1 + (a : ℝ)) ^ A_ord
                      ≤ C * ((200 : ℝ) ^ A_ord * (1 + (a' : ℝ)) ^ A_ord) :=
                        mul_le_mul_of_nonneg_left hpow hC_pos
                  _ = (200 : ℝ) ^ A_ord * C * (1 + (a' : ℝ)) ^ A_ord := by ring
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (le_trans hIH h200) hprod_nn
          have h1 := le_trans hwin_bd (clBlockExpect_mono hpt)
          have hlin :
              clBlockExpect W (fun ws =>
                (if (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ) then (1 : ℝ) else 0) +
                ((200 : ℝ) ^ A_ord * (C / (1 + (a : ℝ)) ^ A_ord)) *
                  (∏ i : Fin W, clPhiMod q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) i.1) (clBlockA (ws i)))) =
              clBlockProb W (fun ws => (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ)) +
              ((200 : ℝ) ^ A_ord * (C / (1 + (a : ℝ)) ^ A_ord)) *
                clBlockExpect W (fun ws =>
                  ∏ i : Fin W, clPhiMod q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) i.1) (clBlockA (ws i))) := by
            unfold clBlockProb clBlockExpect
            rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
            ring
          rw [hlin] at h1
          have htail : clBlockProb W (fun ws => (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (clBlockProd ws : ℝ)) ≤
              (1 / 2 : ℝ) * (C / (1 + (a : ℝ)) ^ A_ord) := by
            have h2 := cl_window_prod_exceed_le W M (by linarith) h2W_lo h2W_hi
            have ha_le_M : (a : ℝ) ≤ M := by
              have h2a_le_3a : (2 : ℝ) ^ a ≤ (3 : ℝ) ^ a := pow_le_pow_left₀ (by norm_num) (by norm_num) a
              have h1' : (2 : ℝ) ^ (a : ℝ) ≤ (2 : ℝ) ^ M := by
                rw [Real.rpow_natCast, two_rpow_log2R (by positivity : (0 : ℝ) < (q : ℝ))]
                exact_mod_cast h2a_le_3a
              exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h1'
            have h3 : (2 : ℝ) ^ (-(44 / 1000 : ℝ) * M) ≤ ((2 : ℝ) ^ (-(44 / 1000 : ℝ))) ^ a := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
            have h4 := htail_bd a
            have hCt : 2 * C_tail ≤ C := le_max_right _ _
            have h5 : C_tail / (1 + (a : ℝ)) ^ A_ord ≤ (1 / 2 : ℝ) * (C / (1 + (a : ℝ)) ^ A_ord) := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [pow_pos (by positivity : (0 : ℝ) < 1 + (a : ℝ)) A_ord]
            exact le_trans h2 (le_trans h3 (le_trans h4 h5))
          have hmain_part :
              ((200 : ℝ) ^ A_ord * (C / (1 + (a : ℝ)) ^ A_ord)) *
                clBlockExpect W (fun ws =>
                  ∏ i : Fin W, clPhiMod q (clPhaseSeq q (inv4Mod q) ξ (clBlockAFn ws) i.1) (clBlockA (ws i))) ≤
              (1 / 200 : ℝ) * (C / (1 + (a : ℝ)) ^ A_ord) := by
            have hw := hwin q hq_odd hM_ge_M0 ξ hcop_q
            calc
              _ ≤ ((200 : ℝ) ^ A_ord * (C / (1 + (a : ℝ)) ^ A_ord)) * η :=
                mul_le_mul_of_nonneg_left hw (by positivity)
              _ = (1 / 200 : ℝ) * (C / (1 + (a : ℝ)) ^ A_ord) := by
                dsimp only [η]; rw [pow_succ, one_div_pow]; field_simp
          have hCdiv_nn : 0 ≤ C / (1 + (a : ℝ)) ^ A_ord := by positivity
          linarith

/-- **Headline Unconditional Theorem (Natural Density 1 of Almost-Bounded Orbits for Classical Collatz `3x + 1`):**
    For every function `f : ℕ → ℝ` tending to `+∞`, the set `{n ≥ 1 : colMin n < f n}` has
    natural density `1` along ALL `N : ℕ`:
    for every `ε > 0`, there exists `N₀ ≥ 1` such that for all `N ≥ N₀`,
    `#({n ∈ [1, N] : f n ≤ colMin n}) / N ≤ ε`.

    This is the natural-density upgrade of Tao (2022) Theorem 1.3 discussed in Remark 1.16.
    As noted in Tao's Remark 1.4, almost-boundedness for divergent `f(n) → ∞` does not resolve
    the Collatz conjecture (which requires a fixed constant bound in place of `f`).

    Unconditional pure-kernel Lean 4 theorem (zero `sorry`, zero custom axioms,
    standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound`). -/
theorem classical_collatz_natural_density_one
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∀ ε > 0, ∃ N₀ ≥ 1, ∀ N ≥ N₀,
      letI := Classical.decPred (fun n : ℕ => f n ≤ (colMin n : ℝ))
      (((Finset.Icc 1 N).filter (fun n => f n ≤ (colMin n : ℝ))).card : ℝ) / (N : ℝ) ≤ ε :=
  classical_collatz_natural_density_one_of_tagged_decay cl_all_orders_tagged_fourier_decay f hf

/-! ## 5. Unaccelerated Raw Collatz Map & `Filter.Tendsto` Corollaries -/

/-- Unaccelerated (raw) classical Collatz map: `n / 2` if `n` is even, `3n + 1` if `n` is odd. -/
def colRaw (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Orbit minimum under the unaccelerated classical Collatz map `colRaw` (including `k = 0`). -/
noncomputable def colMinRaw (n : ℕ) : ℕ :=
  sInf {y : ℕ | ∃ k : ℕ, colRaw^[k] n = y}

/-- One step of the shortcut map `Tcl` is either `1` or `2` steps of `colRaw`. -/
lemma tcl_eq_colRaw_iterate (n : ℕ) : ∃ j : ℕ, Tcl n = colRaw^[j] n := by
  by_cases h : n % 2 = 0
  · refine ⟨1, ?_⟩
    simp [Tcl, colRaw, h]
  · refine ⟨2, ?_⟩
    have hodd : (3 * n + 1) % 2 = 0 := by omega
    simp [Tcl, colRaw, h, hodd]

/-- Every `Tcl`-iterate lies in the `colRaw`-orbit. -/
lemma tcl_iterate_mem_colRaw_orbit (n k : ℕ) : ∃ j : ℕ, Tcl^[k] n = colRaw^[j] n := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rcases ih with ⟨j₁, hj₁⟩
    rcases tcl_eq_colRaw_iterate (Tcl^[k] n) with ⟨j₂, hj₂⟩
    refine ⟨j₂ + j₁, ?_⟩
    rw [Function.iterate_succ_apply', hj₂, hj₁, ← Function.iterate_add_apply]

/-- The raw Collatz orbit minimum is at most the shortcut Collatz orbit minimum: `colMinRaw n ≤ colMin n`. -/
lemma colMinRaw_le_colMin (n : ℕ) : colMinRaw n ≤ colMin n := by
  unfold colMinRaw colMin
  apply csInf_le_csInf (OrderBot.bddBelow _) (⟨n, 0, rfl⟩ : {y : ℕ | ∃ k : ℕ, Tcl^[k] n = y}.Nonempty)
  rintro y ⟨k, rfl⟩
  rcases tcl_iterate_mem_colRaw_orbit n k with ⟨j, hj⟩
  exact ⟨j, hj.symm⟩

/-- **Corollary (Raw Unaccelerated Classical Collatz Map):**
    For every `f : ℕ → ℝ` tending to `+∞`, the set `{n ≥ 1 : colMinRaw n < f n}` has
    natural density `1` along ALL `N : ℕ`. -/
theorem classical_collatz_raw_natural_density_one
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∀ ε > 0, ∃ N₀ ≥ 1, ∀ N ≥ N₀,
      letI := Classical.decPred (fun n : ℕ => f n ≤ (colMinRaw n : ℝ))
      (((Finset.Icc 1 N).filter (fun n => f n ≤ (colMinRaw n : ℝ))).card : ℝ) / (N : ℝ) ≤ ε := by
  intro ε hε
  obtain ⟨N₀, hN0, hbd⟩ := classical_collatz_natural_density_one f hf ε hε
  refine ⟨N₀, hN0, fun N hN => ?_⟩
  let _ := Classical.decPred (fun n : ℕ => f n ≤ (colMinRaw n : ℝ))
  let _ := Classical.decPred (fun n : ℕ => f n ≤ (colMin n : ℝ))
  have hsub : (Finset.Icc 1 N).filter (fun n => f n ≤ (colMinRaw n : ℝ)) ⊆
      (Finset.Icc 1 N).filter (fun n => f n ≤ (colMin n : ℝ)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hle⟩
    refine Finset.mem_filter.mpr ⟨hI, le_trans hle ?_⟩
    exact_mod_cast colMinRaw_le_colMin n
  have hcard : (((Finset.Icc 1 N).filter (fun n => f n ≤ (colMinRaw n : ℝ))).card : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun n => f n ≤ (colMin n : ℝ))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg N)) (hbd N hN)

/-- **`Filter.Tendsto` Wrapper (Shortcut `Tcl`):**
    The natural density of `{n ∈ [1, N] : f n ≤ colMin n}` tends to `0` as `N → ∞`. -/
theorem classical_collatz_natural_density_tendsto_zero
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        letI := Classical.decPred (fun n : ℕ => f n ≤ (colMin n : ℝ))
        (((Finset.Icc 1 N).filter (fun n => f n ≤ (colMin n : ℝ))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, _, hbd⟩ := classical_collatz_natural_density_one f hf (ε / 2) (by linarith)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith [hbd N hN]

/-- **`Filter.Tendsto` Wrapper (Raw Unaccelerated `colRaw`):**
    The natural density of `{n ∈ [1, N] : f n ≤ colMinRaw n}` tends to `0` as `N → ∞`. -/
theorem classical_collatz_raw_natural_density_tendsto_zero
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        letI := Classical.decPred (fun n : ℕ => f n ≤ (colMinRaw n : ℝ))
        (((Finset.Icc 1 N).filter (fun n => f n ≤ (colMinRaw n : ℝ))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, _, hbd⟩ := classical_collatz_raw_natural_density_one f hf (ε / 2) (by linarith)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith [hbd N hN]

end ClassicalNaturalDensity
