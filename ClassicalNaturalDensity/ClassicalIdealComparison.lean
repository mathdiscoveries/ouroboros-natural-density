/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalIdealBounds

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 3 Section 3A (Part 4): Final Wide & Narrow Ideal Comparison

Pure-kernel Lean 4 formalization (standard Lean axioms only) proving the two headline ideal-measure
comparison theorems on `Fin (3 ^ clK x)` conditional on `hFourier : ClAllOrdersTaggedFourierDecay`:
1. `cl_ideal_wide_vs_frozen_l1`: for both `wideWin1 x` and `wideWin2 x` (any `Ioc a b` in
   `[⌊x^α⌋, ⌊x^(α^3)⌋]` with `log(b/a) ≥ L/2000`),
   `‖clIdealTotalMeas - (1 / clMu) * clFrozenRModK‖_{L¹(3^K)} ≤ C_w * L⁻¹/³`.
2. `cl_ideal_narrow_vs_frozen_pos`: for the narrow shell `Ioc ⌊x^α⌋ (2 * ⌊x^α⌋)`,
   `∑ v, max 0 (clIdealTotalMeas v - 16 * (1 / clMu) * clFrozenRModK v) ≤ C_err * L⁻¹/³`.
-/

/-- Helper: `L¹` norm of `unifLift (3^a_star) (3^K) f - c * clFrozenRModK` equals the `L¹` norm
    on `Fin (3^a_star)` of `projMod (3^a_star) (3^K) f - c * clFrozenRMeas`! -/
lemma l1_unifLift_sub_frozenRModK_eq (K R a_star : ℕ) (haK : a_star ≤ K)
    (u c : ℝ) (f : Fin (3 ^ K) → ℝ) :
    ∑ v : Fin (3 ^ K), |unifLift (3 ^ a_star) (3 ^ K) f v - c * clFrozenRModK K R a_star u v| =
      ∑ r : Fin (3 ^ a_star), |projMod (3 ^ a_star) (3 ^ K) f r - c * clFrozenRMeas R a_star u r| := by
  have h3a_pos : 0 < 3 ^ a_star := by positivity
  have hsp : 3 ^ K = 3 ^ a_star * 3 ^ (K - a_star) := by rw [← pow_add, Nat.add_sub_of_le haK]
  have hcard : ∀ r : Fin (3 ^ a_star),
      (Finset.univ.filter (fun v : Fin (3 ^ K) => v.1 % 3 ^ a_star = r.1)).card = 3 ^ (K - a_star) := by
    intro r
    let e : Fin (3 ^ (K - a_star)) ≃ {v : Fin (3 ^ K) // v.1 % 3 ^ a_star = r.1} :=
      { toFun := fun t =>
          ⟨⟨t.1 * 3 ^ a_star + r.1, by
            have ht : t.1 + 1 ≤ 3 ^ (K - a_star) := t.2
            have hr : r.1 < 3 ^ a_star := r.2
            nlinarith [hsp]⟩, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]⟩
        invFun := fun v =>
          ⟨v.1.1 / 3 ^ a_star, (Nat.div_lt_iff_lt_mul h3a_pos).mpr (by nlinarith [v.1.2, hsp])⟩
        left_inv := fun t => Fin.ext (by
          dsimp; rw [mul_comm t.1, Nat.mul_add_div h3a_pos, Nat.div_eq_of_lt r.2, add_zero])
        right_inv := fun v => Subtype.ext (Fin.ext (by
          dsimp; have hdm := Nat.div_add_mod v.1.1 (3 ^ a_star); have hv : v.1.1 % 3 ^ a_star = r.1 := v.2; nlinarith)) }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun v : Fin (3 ^ K) => (⟨v.1 % 3 ^ a_star, Nat.mod_lt v.1 h3a_pos⟩ : Fin (3 ^ a_star)))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hfeq : Finset.univ.filter (fun v : Fin (3 ^ K) => (⟨v.1 % 3 ^ a_star, Nat.mod_lt v.1 h3a_pos⟩ : Fin (3 ^ a_star)) = r) =
      Finset.univ.filter (fun v : Fin (3 ^ K) => v.1 % 3 ^ a_star = r.1) := by
    ext v; simp [Fin.ext_iff]
  rw [hfeq]
  have hterm : ∀ v ∈ Finset.univ.filter (fun v : Fin (3 ^ K) => v.1 % 3 ^ a_star = r.1),
      |unifLift (3 ^ a_star) (3 ^ K) f v - c * clFrozenRModK K R a_star u v| =
        (((3 ^ a_star : ℕ) : ℝ) / ((3 ^ K : ℕ) : ℝ)) *
          |projMod (3 ^ a_star) (3 ^ K) f r - c * clFrozenRMeas R a_star u r| := by
    intro v hv
    have hm : v.1 % 3 ^ a_star = r.1 := (Finset.mem_filter.mp hv).2
    rw [unifLift_eq_projMod (3 ^ a_star) (3 ^ K) h3a_pos f v]
    unfold clFrozenRModK
    have hfin : (⟨v.1 % 3 ^ a_star, Nat.mod_lt v.1 h3a_pos⟩ : Fin (3 ^ a_star)) = r := Fin.ext hm
    rw [hfin]
    have hfac : (((3 ^ a_star : ℕ) : ℝ) / ((3 ^ K : ℕ) : ℝ)) * projMod (3 ^ a_star) (3 ^ K) f r -
        c * ((((3 ^ a_star : ℕ) : ℝ) / ((3 ^ K : ℕ) : ℝ)) * clFrozenRMeas R a_star u r) =
        (((3 ^ a_star : ℕ) : ℝ) / ((3 ^ K : ℕ) : ℝ)) *
          (projMod (3 ^ a_star) (3 ^ K) f r - c * clFrozenRMeas R a_star u r) := by ring
    rw [hfac, abs_mul, abs_of_pos (by positivity)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard r, nsmul_eq_mul]
  have hspR : ((3 ^ K : ℕ) : ℝ) = ((3 ^ a_star : ℕ) : ℝ) * ((3 ^ (K - a_star) : ℕ) : ℝ) := by
    exact_mod_cast hsp
  rw [hspR]
  have h1 : ((3 ^ a_star : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((3 ^ (K - a_star) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]

/-- Helper: `L¹` norm of the positive part `max 0 (unifLift f - c * clFrozenRModK)` equals
    `∑ r, max 0 (projMod f r - c * clFrozenRMeas r)`! -/
lemma l1_pos_unifLift_sub_frozenRModK_eq (K R a_star : ℕ) (haK : a_star ≤ K)
    (u c : ℝ) (f : Fin (3 ^ K) → ℝ) :
    ∑ v : Fin (3 ^ K), max 0 (unifLift (3 ^ a_star) (3 ^ K) f v - c * clFrozenRModK K R a_star u v) =
      ∑ r : Fin (3 ^ a_star), max 0 (projMod (3 ^ a_star) (3 ^ K) f r - c * clFrozenRMeas R a_star u r) := by
  have h3a_pos : 0 < 3 ^ a_star := by positivity
  have hsp : 3 ^ K = 3 ^ a_star * 3 ^ (K - a_star) := by rw [← pow_add, Nat.add_sub_of_le haK]
  have hcard : ∀ r : Fin (3 ^ a_star),
      (Finset.univ.filter (fun v : Fin (3 ^ K) => v.1 % 3 ^ a_star = r.1)).card = 3 ^ (K - a_star) := by
    intro r
    let e : Fin (3 ^ (K - a_star)) ≃ {v : Fin (3 ^ K) // v.1 % 3 ^ a_star = r.1} :=
      { toFun := fun t =>
          ⟨⟨t.1 * 3 ^ a_star + r.1, by
            have ht : t.1 + 1 ≤ 3 ^ (K - a_star) := t.2
            have hr : r.1 < 3 ^ a_star := r.2
            nlinarith [hsp]⟩, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]⟩
        invFun := fun v =>
          ⟨v.1.1 / 3 ^ a_star, (Nat.div_lt_iff_lt_mul h3a_pos).mpr (by nlinarith [v.1.2, hsp])⟩
        left_inv := fun t => Fin.ext (by
          dsimp; rw [mul_comm t.1, Nat.mul_add_div h3a_pos, Nat.div_eq_of_lt r.2, add_zero])
        right_inv := fun v => Subtype.ext (Fin.ext (by
          dsimp; have hdm := Nat.div_add_mod v.1.1 (3 ^ a_star); have hv : v.1.1 % 3 ^ a_star = r.1 := v.2; nlinarith)) }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun v : Fin (3 ^ K) => (⟨v.1 % 3 ^ a_star, Nat.mod_lt v.1 h3a_pos⟩ : Fin (3 ^ a_star)))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hfeq : Finset.univ.filter (fun v : Fin (3 ^ K) => (⟨v.1 % 3 ^ a_star, Nat.mod_lt v.1 h3a_pos⟩ : Fin (3 ^ a_star)) = r) =
      Finset.univ.filter (fun v : Fin (3 ^ K) => v.1 % 3 ^ a_star = r.1) := by
    ext v; simp [Fin.ext_iff]
  rw [hfeq]
  have hterm : ∀ v ∈ Finset.univ.filter (fun v : Fin (3 ^ K) => v.1 % 3 ^ a_star = r.1),
      max 0 (unifLift (3 ^ a_star) (3 ^ K) f v - c * clFrozenRModK K R a_star u v) =
        (((3 ^ a_star : ℕ) : ℝ) / ((3 ^ K : ℕ) : ℝ)) *
          max 0 (projMod (3 ^ a_star) (3 ^ K) f r - c * clFrozenRMeas R a_star u r) := by
    intro v hv
    have hm : v.1 % 3 ^ a_star = r.1 := (Finset.mem_filter.mp hv).2
    rw [unifLift_eq_projMod (3 ^ a_star) (3 ^ K) h3a_pos f v]
    unfold clFrozenRModK
    have hfin : (⟨v.1 % 3 ^ a_star, Nat.mod_lt v.1 h3a_pos⟩ : Fin (3 ^ a_star)) = r := Fin.ext hm
    rw [hfin]
    have hfac : (((3 ^ a_star : ℕ) : ℝ) / ((3 ^ K : ℕ) : ℝ)) * projMod (3 ^ a_star) (3 ^ K) f r -
        c * ((((3 ^ a_star : ℕ) : ℝ) / ((3 ^ K : ℕ) : ℝ)) * clFrozenRMeas R a_star u r) =
        (((3 ^ a_star : ℕ) : ℝ) / ((3 ^ K : ℕ) : ℝ)) *
          (projMod (3 ^ a_star) (3 ^ K) f r - c * clFrozenRMeas R a_star u r) := by ring
    rw [hfac, mul_max_of_nonneg _ _ (by positivity), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard r, nsmul_eq_mul]
  have hspR : ((3 ^ K : ℕ) : ℝ) = ((3 ^ a_star : ℕ) : ℝ) * ((3 ^ (K - a_star) : ℕ) : ℝ) := by
    exact_mod_cast hsp
  rw [hspR]
  have h1 : ((3 ^ a_star : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((3 ^ (K - a_star) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]

/-- **Truncation bound for `projMod (3^a_star)` of a single step `n = R + j`:**
    dropping barrier tests `i > R` and restricting to `a_star ≤ listOnes (w.take R)` (when `4 * a_star ≤ R`
    and `1/2 ≤ u`) changes `projMod (3^a_star) (3^K) (clIdealStepMeas (R + j) K ...)` in `L¹(3^a_star)`
    by at most `√2 * (1000 / 34) * (966 / 1000)^R + (3/4)^R * 2^(R/4)`! -/
lemma projMod_step_frozenR_trunc_l1 (R j a_star K : ℕ) (haK : a_star ≤ K)
    (h4a : 4 * a_star ≤ R) (x u z_lo z_hi : ℝ) (hu : 1 / 2 ≤ u) :
    ∑ r : Fin (3 ^ a_star),
      |projMod (3 ^ a_star) (3 ^ K) (clIdealStepMeas (R + j) K x u z_lo z_hi (R + j) (R + j)) r -
       projMod (3 ^ a_star) (3 ^ K)
         (clWordResMeas (R + j) (3 ^ K) (by positivity)
           (fun w => clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧
             clIdealBand x u z_lo z_hi w)) r| ≤
      Real.sqrt 2 * (1000 / 34 : ℝ) * (966 / 1000 : ℝ) ^ R +
        (3 / 4 : ℝ) ^ R * (2 : ℝ) ^ ((R : ℝ) / 4) := by
  classical
  have hproj1 : ∀ r, projMod (3 ^ a_star) (3 ^ K)
      (clIdealStepMeas (R + j) K x u z_lo z_hi (R + j) (R + j)) r =
      clWordResMeas (R + j) (3 ^ a_star) (by positivity)
        (fun w => clIdealBarrier u (R + j) w ∧ clIdealBand x u z_lo z_hi w ∧
          listOnes (List.ofFn w) ≤ R + j) r :=
    fun r => projMod_clWordResMeas (R + j) a_star K haK _ r
  have hproj2 : ∀ r, projMod (3 ^ a_star) (3 ^ K)
      (clWordResMeas (R + j) (3 ^ K) (by positivity)
        (fun w => clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧
          clIdealBand x u z_lo z_hi w)) r =
      clWordResMeas (R + j) (3 ^ a_star) (by positivity)
        (fun w => clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧
          clIdealBand x u z_lo z_hi w) r :=
    fun r => projMod_clWordResMeas (R + j) a_star K haK _ r
  simp_rw [hproj1, hproj2]
  have hstep := clWordResMeas_l1_sub_le (R + j) (3 ^ a_star) (by positivity)
    (fun w => clIdealBarrier u (R + j) w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ R + j)
    (fun w => clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧ clIdealBand x u z_lo z_hi w)
  have hpt : ∀ w : Fin (R + j) → Bool,
      (if ¬ ((clIdealBarrier u (R + j) w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ R + j) ↔
             (clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧ clIdealBand x u z_lo z_hi w))
       then (1 : ℝ) else 0) ≤
      (if 4 * listOnes ((List.ofFn w).take R) ≤ R then (1 : ℝ) else 0) +
      ∑ i ∈ Finset.Ioc R (R + j),
        if 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 then (1 : ℝ) else 0 := by
    intro w
    by_cases h1 : a_star ≤ listOnes ((List.ofFn w).take R)
    · by_cases hbar : ∀ i ∈ Finset.Ioc R (R + j), (3 : ℝ) ^ listOnes ((List.ofFn w).take i) < u * (2 : ℝ) ^ i
      · have heqv :
            (clIdealBarrier u (R + j) w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ R + j) ↔
            (clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧ clIdealBand x u z_lo z_hi w) := by
          have hle_n : listOnes (List.ofFn w) ≤ R + j :=
            le_trans List.count_le_length (by simp)
          constructor
          · rintro ⟨hb, hbd, _⟩
            exact ⟨fun i hi1 hi2 => hb i hi1 (by omega), h1, hbd⟩
          · rintro ⟨hb, _, hbd⟩
            refine ⟨?_, hbd, hle_n⟩
            intro i hi1 hi2
            by_cases hiR : i ≤ R
            · exact hb i hi1 (by omega)
            · exact hbar i (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        simp [heqv]; positivity
      · push_neg at hbar
        rcases hbar with ⟨i, hi_mem, hi_ge⟩
        have hi_nat : 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 := by
          rw [clWordAff_A_eq_pow_three]
          have hR : (2 : ℝ) ^ i ≤ 2 * (3 : ℝ) ^ listOnes ((List.ofFn w).take i) := by
            have h2 := mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ i)
            linarith
          exact_mod_cast hR
        have hterm_ge1 : (1 : ℝ) ≤ ∑ t ∈ Finset.Ioc R (R + j),
            if 2 ^ t ≤ 2 * (clWordAff ((List.ofFn w).take t)).1 then (1 : ℝ) else 0 := by
          calc
            (1 : ℝ) = if 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 then (1 : ℝ) else 0 := by
                  simp [hi_nat]
            _ ≤ _ := Finset.single_le_sum
                  (f := fun t => if 2 ^ t ≤ 2 * (clWordAff ((List.ofFn w).take t)).1 then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) hi_mem
        have hnn : (0 : ℝ) ≤ if 4 * listOnes ((List.ofFn w).take R) ≤ R then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        split_ifs <;> linarith
    · have h1' : 4 * listOnes ((List.ofFn w).take R) ≤ R := by omega
      simp only [h1', ↓reduceIte]
      have hnn : (0 : ℝ) ≤ ∑ i ∈ Finset.Ioc R (R + j),
          if 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 then (1 : ℝ) else 0 :=
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      split_ifs <;> linarith
  -- Marginalize prefix `take i` (`i ≤ R + j`) to `clWordExpect i`:
  have hmarg_take : ∀ (i : ℕ) (hi : i ≤ R + j) (g : (Fin i → Bool) → ℝ),
      clWordExpect (R + j) (fun w => g (fun t => w ⟨t.1, lt_of_lt_of_le t.2 hi⟩)) =
        clWordExpect i g := by
    intro i hi g
    have hsp : R + j = i + (R + j - i) := (Nat.add_sub_of_le hi).symm
    let e : (Fin (R + j) → Bool) ≃ (Fin i → Bool) × (Fin (R + j - i) → Bool) :=
      { toFun := fun w => (fun t => w ⟨t.1, lt_of_lt_of_le t.2 hi⟩, fun t => w ⟨i + t.1, by omega⟩)
        invFun := fun p t => if ht : t.1 < i then p.1 ⟨t.1, ht⟩ else p.2 ⟨t.1 - i, by omega⟩
        left_inv := fun w => by
          funext t; by_cases ht : t.1 < i <;> simp [ht]
          congr 1; ext; dsimp; omega
        right_inv := fun ⟨u, v⟩ => by
          ext t
          · simp [t.2]
          · have : ¬ (i + t.1 < i) := by omega
            simp [this] }
    unfold clWordExpect
    rw [Fintype.sum_equiv e (fun w => g (fun t => w ⟨t.1, lt_of_lt_of_le t.2 hi⟩)) (fun p => g p.1) (fun _ => rfl),
      Fintype.sum_prod_type]
    dsimp only
    have hcz : ∀ u : Fin i → Bool, (∑ _v : Fin (R + j - i) → Bool, g u) = ((2 ^ (R + j - i) : ℕ) : ℝ) * g u := by
      intro u
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hcz, ← Finset.mul_sum]
    have h2 : (2 : ℝ) ^ (R + j) = (2 : ℝ) ^ i * (2 : ℝ) ^ (R + j - i) := by
      conv_lhs => rw [hsp]; rw [pow_add]
    rw [h2]; push_cast
    have hne : (2 : ℝ) ^ (R + j - i) ≠ 0 := by positivity
    field_simp [hne]
  have htake_eq : ∀ (i : ℕ) (hi : i ≤ R + j) (w : Fin (R + j) → Bool),
      (List.ofFn w).take i = List.ofFn (fun t : Fin i => w ⟨t.1, lt_of_lt_of_le t.2 hi⟩) := by
    intro i hi w
    apply List.ext_get (by simp [hi])
    intro t _ _; simp
  have hlow_tail :
      clWordExpect (R + j) (fun w => if 4 * listOnes ((List.ofFn w).take R) ≤ R then (1 : ℝ) else 0) ≤
        (3 / 4 : ℝ) ^ R * (2 : ℝ) ^ ((R : ℝ) / 4) := by
    simp_rw [htake_eq R (by omega)]
    rw [hmarg_take R (by omega) (fun u => if 4 * listOnes (List.ofFn u) ≤ R then (1 : ℝ) else 0)]
    exact cl_ones_lower_tail_le R
  have hbar_tail :
      ∑ i ∈ Finset.Ioc R (R + j),
        clWordExpect (R + j) (fun w => if 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 then (1 : ℝ) else 0) ≤
        Real.sqrt 2 * (1000 / 34 : ℝ) * (966 / 1000 : ℝ) ^ R := by
    have hterm : ∀ i ∈ Finset.Ioc R (R + j),
        clWordExpect (R + j) (fun w => if 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 then (1 : ℝ) else 0) ≤
          Real.sqrt 2 * (966 / 1000 : ℝ) ^ i := by
      intro i hi
      have hin : i ≤ R + j := (Finset.mem_Ioc.mp hi).2
      simp_rw [htake_eq i hin]
      rw [hmarg_take i hin (fun u => if 2 ^ i ≤ 2 * (clWordAff (List.ofFn u)).1 then (1 : ℝ) else 0)]
      exact cl_barrier_tail_le i
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    have hsub : ∑ i ∈ Finset.Ioc R (R + j), (966 / 1000 : ℝ) ^ i ≤
        (966 / 1000 : ℝ) ^ R * ∑ t ∈ Finset.range (j + 1), (966 / 1000 : ℝ) ^ t := by
      have himg : (Finset.Ioc R (R + j)).image (fun i => i - R) ⊆ Finset.range (j + 1) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
        have hi' := Finset.mem_Ioc.mp hi
        exact Finset.mem_range.mpr (by omega)
      have hle_s : ∑ i ∈ Finset.Ioc R (R + j), (966 / 1000 : ℝ) ^ i ≤
          ∑ t ∈ Finset.range (j + 1), (966 / 1000 : ℝ) ^ (R + t) := by
        calc
          ∑ i ∈ Finset.Ioc R (R + j), (966 / 1000 : ℝ) ^ i
              = ∑ i ∈ Finset.Ioc R (R + j), (966 / 1000 : ℝ) ^ (R + (i - R)) :=
                Finset.sum_congr rfl (fun i hi => by
                  rw [Nat.add_sub_of_le (le_of_lt (Finset.mem_Ioc.mp hi).1)])
          _ = ∑ t ∈ (Finset.Ioc R (R + j)).image (fun i => i - R), (966 / 1000 : ℝ) ^ (R + t) := by
                rw [Finset.sum_image]
                intro a ha b hb hab
                have ha' := Finset.mem_Ioc.mp ha
                have hb' := Finset.mem_Ioc.mp hb
                dsimp at hab; omega
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
      simpa [pow_add, ← Finset.mul_sum] using hle_s
    have hgs := geom_sum_le_inv_sub (966 / 1000 : ℝ) (by norm_num) (by norm_num) (j + 1)
    have hinv : (1 : ℝ) / (1 - 966 / 1000 : ℝ) = 1000 / 34 := by norm_num
    rw [hinv] at hgs
    have h1 := mul_le_mul_of_nonneg_left hgs (pow_nonneg (by norm_num : (0 : ℝ) ≤ 966 / 1000) R)
    have h2 := le_trans hsub h1
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 2)
    linarith
  calc
    _ ≤ clWordExpect (R + j) (fun w =>
          if ¬ ((clIdealBarrier u (R + j) w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ R + j) ↔
                (clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧ clIdealBand x u z_lo z_hi w))
          then (1 : ℝ) else 0) := hstep
    _ ≤ clWordExpect (R + j) (fun w =>
          (if 4 * listOnes ((List.ofFn w).take R) ≤ R then (1 : ℝ) else 0) +
          ∑ i ∈ Finset.Ioc R (R + j),
            if 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 then (1 : ℝ) else 0) := by
          unfold clWordExpect
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hpt w)) (by positivity)
    _ = clWordExpect (R + j) (fun w => if 4 * listOnes ((List.ofFn w).take R) ≤ R then (1 : ℝ) else 0) +
        ∑ i ∈ Finset.Ioc R (R + j),
          clWordExpect (R + j) (fun w => if 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 then (1 : ℝ) else 0) := by
          unfold clWordExpect
          rw [Finset.sum_add_distrib, mul_add]; congr 1
          rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ Real.sqrt 2 * (1000 / 34 : ℝ) * (966 / 1000 : ℝ) ^ R +
          (3 / 4 : ℝ) ^ R * (2 : ℝ) ^ ((R : ℝ) / 4) := by linarith

set_option maxHeartbeats 800000 in
/-- **Headline Theorem 1 (Wide-Window Ideal Convergence to `(1 / clMu) * clFrozenRModK`):**
    Conditional on `hFourier : ClAllOrdersTaggedFourierDecay`, there exists `C_w > 0` such that
    for all `x ≥ exp (10^9)`, all `u ∈ [1/2, 1]`, and any integer interval `Ioc a b` with
    `⌊x^α⌋ ≤ a`, `b ≤ ⌊x^(α^3)⌋`, and `log (b / a) ≥ (log x) / 2000` (satisfied by BOTH
    `wideWin1 x` and `wideWin2 x`),
    `‖clIdealTotalMeas - (1 / clMu) * clFrozenRModK‖_{L¹(3^K)} ≤ C_w * (log x)^(-1/3)`. -/
theorem cl_ideal_wide_vs_frozen_l1 (hFourier : ClAllOrdersTaggedFourierDecay) :
    ∃ C_w : ℝ, 0 < C_w ∧
      ∀ (x u : ℝ) (a b : ℕ),
        Real.exp (10 ^ 9) ≤ x → 1 / 2 ≤ u → u ≤ 1 →
        Nat.floor (x ^ clAlpha) ≤ a → b ≤ Nat.floor (x ^ (clAlpha ^ 3)) →
        Real.log x / 2000 ≤ Real.log ((b : ℝ) / (a : ℝ)) →
        ∑ v : Fin (3 ^ clK x),
          |clIdealTotalMeas (clK x) x u (a : ℝ) (b : ℝ) (harmZ (Finset.Ioc a b)) v -
            (1 / clMu) * clFrozenRModK (clK x) (clR x) (clAStar x) u v| ≤
          C_w * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
  classical
  obtain ⟨C_p21, hCp21_pos, hp21⟩ := cl_ideal_total_unifLift_l1 hFourier
  set C_trunc : ℝ := (Real.sqrt 2 * (1000 / 34 : ℝ) + 1) * (24 * 10 ^ 8 : ℝ) * (2000 : ℝ) ^ 4
  refine ⟨C_p21 + 2 * C_trunc + 4000 * 150 + 100, by positivity, ?_⟩
  intro x u a b hx hu_lo hu_hi ha_lo hb_hi hlog_ba
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : (10 ^ 9 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  set K := clK x
  set R := clR x
  set a_star := clAStar x
  set Z := harmZ (Finset.Ioc a b)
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
  have ha_star_le : (a_star : ℝ) ≤ Real.log x / 200000 := Nat.floor_le (by linarith)
  have h4a : 4 * a_star ≤ R := by
    have hR : ((4 * a_star : ℕ) : ℝ) < (R : ℝ) := by push_cast; linarith
    exact le_of_lt (by exact_mod_cast hR)
  have hR_lt_K : R < K := by
    have hR : (R : ℝ) < (K : ℝ) := by linarith
    exact_mod_cast hR
  have haK : a_star ≤ K := by omega
  have hR_ge_L : Real.log x / 2000 ≤ (R : ℝ) := by linarith
  have hR_pos : 1 ≤ R := by
    have hR : (1 : ℝ) < (R : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hR)
  -- Bounds on `a`, `b`, `Z`:
  have hxα_ge : (10 ^ 6 : ℝ) ≤ x ^ clAlpha := by
    rw [Real.rpow_def_of_pos hx_pos]
    have h1 : (10 ^ 6 : ℝ) ≤ Real.log x * clAlpha + 1 := by unfold clAlpha; nlinarith
    exact le_trans h1 (Real.add_one_le_exp _)
  have ha_ge : x ^ clAlpha / 2 ≤ (a : ℝ) := by
    have hfl : x ^ clAlpha - 1 < (Nat.floor (x ^ clAlpha) : ℝ) := by
      have := Nat.lt_floor_add_one (x ^ clAlpha); linarith
    have hle : (Nat.floor (x ^ clAlpha) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_lo
    linarith
  have ha_pos : 1 ≤ a := by
    have hR : (1 : ℝ) < (a : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hR)
  have hb_le : (b : ℝ) ≤ x ^ (clAlpha ^ 3) :=
    le_trans (by exact_mod_cast hb_hi) (Nat.floor_le (by positivity))
  have hab : a ≤ b := by
    by_contra hgt; push Not at hgt
    have hlt1 : (b : ℝ) / (a : ℝ) < 1 := (div_lt_one (by exact_mod_cast ha_pos)).mpr (by exact_mod_cast hgt)
    have hneg : Real.log ((b : ℝ) / (a : ℝ)) ≤ 0 := Real.log_nonpos (by positivity) hlt1.le
    linarith
  have hZ_approx := harmZ_Ioc_sub_log_le a b ha_pos hab
  have h1a_le : 1 / (a : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast ha_pos)]; exact_mod_cast ha_pos
  have hZ_ge : Real.log x / 4000 ≤ Z := by
    rw [abs_le] at hZ_approx; linarith
  have hZ_ge_half : (1 / 2 : ℝ) ≤ Z := by linarith
  have hZ_pos : 0 < Z := by linarith
  -- Step 1: Proposition 2.1 replaces `clIdealTotalMeas` by `unifLift (3^a_star) (3^K) clIdealTotalMeas` (`≤ C_p21 / L^2`).
  have hstep1 := hp21 x u (a : ℝ) (b : ℝ) Z hx hu_lo hu_hi ha_ge hZ_ge_half
  -- Step 2: By `l1_unifLift_sub_frozenRModK_eq`, `‖unifLift - (1/clMu) clFrozenRModK‖₁` equals
  -- `∑ r : Fin (3^a_star), |projMod (clIdealTotalMeas) r - (1/clMu) clFrozenRMeas r|`.
  set F_tot := clIdealTotalMeas K x u (a : ℝ) (b : ℝ) Z
  have hproj_tot : ∀ r : Fin (3 ^ a_star),
      projMod (3 ^ a_star) (3 ^ K) F_tot r =
        (1 / Z) * ∑ j ∈ Finset.Icc 1 (K - R),
          projMod (3 ^ a_star) (3 ^ K) (clIdealStepMeas (R + j) K x u (a : ℝ) (b : ℝ) (R + j) (R + j)) r := by
    intro r
    unfold projMod F_tot clIdealTotalMeas
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    have hdrop :
        ∑ n ∈ Finset.Icc 1 K, ∑ v ∈ Finset.univ.filter (fun v : Fin (3 ^ K) => v.1 % 3 ^ a_star = r.1),
          clIdealStepMeas n K x u (a : ℝ) (b : ℝ) n n v =
        ∑ n ∈ Finset.Ioc R K, ∑ v ∈ Finset.univ.filter (fun v : Fin (3 ^ K) => v.1 % 3 ^ a_star = r.1),
          clIdealStepMeas n K x u (a : ℝ) (b : ℝ) n n v := by
      symm
      apply Finset.sum_subset (fun n hn => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩)
      intro n hn hnot
      have hnR : n ≤ R := by
        simp only [Finset.mem_Ioc, not_and] at hnot
        by_contra hlt
        push Not at hlt
        exact hnot hlt (Finset.mem_Icc.mp hn).2
      refine Finset.sum_eq_zero (fun v _ => ?_)
      exact clIdealStepMeas_eq_zero_of_le_R n K x u (a : ℝ) (b : ℝ)
        (le_trans (Real.exp_le_exp.mpr (by norm_num)) hx) hu_hi ha_ge hnR v
    rw [hdrop]
    refine Finset.sum_bij (fun n _ => n - R) ?_ ?_ ?_ ?_
    · intro n hn; rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro n₁ h1 n₂ h2 heq
      have h1' := (Finset.mem_Ioc.mp h1).1
      have h2' := (Finset.mem_Ioc.mp h2).1
      omega
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      exact ⟨R + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      have hadd : R + (n - R) = n := Nat.add_sub_of_le (le_of_lt (Finset.mem_Ioc.mp hn).1)
      rw [hadd]
  -- Define the frozen-`R` truncated projection `G_fr r`:
  let G_fr : Fin (3 ^ a_star) → ℝ := fun r =>
    (1 / Z) * ∑ j ∈ Finset.Icc 1 (K - R),
      projMod (3 ^ a_star) (3 ^ K)
        (clWordResMeas (R + j) (3 ^ K) (by positivity)
          (fun w => clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧
            clIdealBand x u (a : ℝ) (b : ℝ) w)) r
  -- Step 2a: Truncation error `∑ r, |projMod F_tot r - G_fr r| ≤ 2 * C_trunc / L^3`!
  have htrunc_tot :
      ∑ r : Fin (3 ^ a_star), |projMod (3 ^ a_star) (3 ^ K) F_tot r - G_fr r| ≤
        (2 * C_trunc) / (Real.log x) ^ 3 := by
    have hstep_j : ∀ j ∈ Finset.Icc 1 (K - R),
        ∑ r : Fin (3 ^ a_star),
          |projMod (3 ^ a_star) (3 ^ K) (clIdealStepMeas (R + j) K x u (a : ℝ) (b : ℝ) (R + j) (R + j)) r -
           projMod (3 ^ a_star) (3 ^ K)
             (clWordResMeas (R + j) (3 ^ K) (by positivity)
               (fun w => clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧
                 clIdealBand x u (a : ℝ) (b : ℝ) w)) r| ≤
          C_trunc / (Real.log x) ^ 4 := by
      intro j _
      have h1 := projMod_step_frozenR_trunc_l1 R j a_star K haK h4a x u (a : ℝ) (b : ℝ) hu_lo
      have hlam := lam_pow_le_poly4 R hR_pos
      have hlow := ones_lower_tail_poly4 R hR_pos
      have hden : (Real.log x / 2000) ^ 4 ≤ (R : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hR_ge_L 4
      have hR4 : (24 * 10 ^ 8 : ℝ) / (R : ℝ) ^ 4 ≤ (24 * 10 ^ 8 : ℝ) * (2000 : ℝ) ^ 4 / (Real.log x) ^ 4 := by
        calc
          (24 * 10 ^ 8 : ℝ) / (R : ℝ) ^ 4
              ≤ (24 * 10 ^ 8 : ℝ) / (Real.log x / 2000) ^ 4 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (24 * 10 ^ 8 : ℝ) * (2000 : ℝ) ^ 4 / (Real.log x) ^ 4 := by
                have hLne : Real.log x ≠ 0 := by linarith
                field_simp [hLne]
      have h2 := mul_le_mul_of_nonneg_left (le_trans hlam hR4) (by positivity : (0 : ℝ) ≤ Real.sqrt 2 * (1000 / 34 : ℝ))
      have h3 := le_trans hlow hR4
      dsimp only [C_trunc]
      have heq :
          Real.sqrt 2 * (1000 / 34 : ℝ) * ((24 * 10 ^ 8 : ℝ) * (2000 : ℝ) ^ 4 / (Real.log x) ^ 4) +
            (24 * 10 ^ 8 : ℝ) * (2000 : ℝ) ^ 4 / (Real.log x) ^ 4 =
          (Real.sqrt 2 * (1000 / 34 : ℝ) + 1) * (24 * 10 ^ 8 : ℝ) * (2000 : ℝ) ^ 4 / (Real.log x) ^ 4 := by
        ring
      linarith
    have hinvZ : 1 / Z ≤ 2 := by rw [div_le_iff₀ hZ_pos]; linarith
    have hcard : ((Finset.Icc 1 (K - R)).card : ℝ) ≤ Real.log x := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hle1 : ((K - R : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K R
      linarith
    calc
      ∑ r : Fin (3 ^ a_star), |projMod (3 ^ a_star) (3 ^ K) F_tot r - G_fr r|
          ≤ (1 / Z) * ∑ j ∈ Finset.Icc 1 (K - R), ∑ r : Fin (3 ^ a_star),
              |projMod (3 ^ a_star) (3 ^ K) (clIdealStepMeas (R + j) K x u (a : ℝ) (b : ℝ) (R + j) (R + j)) r -
               projMod (3 ^ a_star) (3 ^ K)
                 (clWordResMeas (R + j) (3 ^ K) (by positivity)
                   (fun w => clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧
                     clIdealBand x u (a : ℝ) (b : ℝ) w)) r| := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_le_sum (fun r _ => ?_)
            dsimp only [G_fr]
            rw [hproj_tot r, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < 1 / Z)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / Z) * ∑ _j ∈ Finset.Icc 1 (K - R), (C_trunc / (Real.log x) ^ 4) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_j) (by positivity)
      _ = (1 / Z) * (((Finset.Icc 1 (K - R)).card : ℝ) * (C_trunc / (Real.log x) ^ 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (Real.log x * (C_trunc / (Real.log x) ^ 4)) :=
            mul_le_mul hinvZ (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity) (by norm_num)
      _ = (2 * C_trunc) / (Real.log x) ^ 3 := by
            have hLne : Real.log x ≠ 0 := by linarith
            field_simp [hLne]
  -- Step 2b: Factor `G_fr r` by `projMod_clWordResMeas_frozenR_factor` and apply `cl_wide_band_sum_approx (K - R)`!
  set M := K - R
  have hM_pos : 1 ≤ M := by omega
  have hM_le : (M : ℝ) ≤ Real.log x / 4 := by
    have h1 : (M : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K R
    linarith
  have hM_ge : Real.log x / 5 ≤ (M : ℝ) := by
    have h1 : (M : ℝ) = (K : ℝ) - (R : ℝ) := Nat.cast_sub hR_lt_K.le
    linarith
  have hM_rpow23 : (M : ℝ) ^ (2 / 3 : ℝ) ≤ (Real.log x) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hL_rpow13 : (1000 : ℝ) ≤ (Real.log x) ^ (1 / 3 : ℝ) := by
    have h1 : (1000 : ℝ) ^ (3 : ℕ) ≤ Real.log x := by linarith
    have h2 : (1000 : ℝ) = ((1000 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hL23_le : (Real.log x) ^ (2 / 3 : ℝ) ≤ Real.log x / 1000 := by
    have hmul : (Real.log x) ^ (2 / 3 : ℝ) * (Real.log x) ^ (1 / 3 : ℝ) = Real.log x := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
    nlinarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < Real.log x) (2 / 3 : ℝ), hL_rpow13, hmul]
  have hband_wR : ∀ w_R : Fin R → Bool,
      |(∑ j ∈ Finset.Icc 1 M,
          clWordExpect j (fun w_old =>
            if Real.log ((a : ℝ) / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
               clLogGain w_old ≤ Real.log ((b : ℝ) / (x * u)) - clLogGain w_R
            then (1 : ℝ) else 0)) -
        Real.log ((b : ℝ) / (a : ℝ)) / clMu| ≤ 150 * (Real.log x) ^ (2 / 3 : ℝ) + 1 := by
    intro w_R
    set A := Real.log ((a : ℝ) / (x * u)) - clLogGain w_R
    set B := Real.log ((b : ℝ) / (x * u)) - clLogGain w_R
    have hBA : B - A = Real.log ((b : ℝ) / (a : ℝ)) := by
      dsimp only [A, B]
      have ha_posR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      have hb_posR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      rw [Real.log_div hb_posR.ne' (by positivity),
        Real.log_div ha_posR.ne' (by positivity),
        Real.log_div hb_posR.ne' ha_posR.ne']
      ring
    have hAB : A ≤ B := by linarith [hBA, hlog_ba]
    have hS_hi : clLogGain w_R ≤ (7 / 10000 : ℝ) * Real.log x := by
      unfold clLogGain
      have h1 : (0 : ℝ) ≤ (listOnes (List.ofFn w_R) : ℝ) * Real.log 3 := mul_nonneg (by positivity) log_three_pos.le
      have h2 := log_two_le_seven_tenths
      have hmul : (R : ℝ) * Real.log 2 ≤ (Real.log x / 1000) * (7 / 10 : ℝ) :=
        mul_le_mul hR_le h2 log_two_pos.le (by positivity)
      linarith
    have hS_lo : -((7 / 10000 : ℝ) * Real.log x) ≤ clLogGain w_R := by
      unfold clLogGain
      have hs_le : (listOnes (List.ofFn w_R) : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast le_trans List.count_le_length (by simp)
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [← Real.log_inv]; norm_num
        linarith
      have hlog3_le := log_three_le_six_fifths
      have h1 : (R : ℝ) * (1 / 2 : ℝ) ≤ (R : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_ge (by positivity)
      have h2 : (listOnes (List.ofFn w_R) : ℝ) * Real.log 3 ≤ (R : ℝ) * (6 / 5 : ℝ) :=
        mul_le_mul hs_le hlog3_le log_three_pos.le (by positivity)
      linarith
    have hA_lo : clMu * (M : ℝ) ^ (2 / 3 : ℝ) ≤ A := by
      have hlog_a : (1 / 1000 : ℝ) * Real.log x - Real.log 2 ≤ Real.log ((a : ℝ) / (x * u)) := by
        have hratio : x ^ (1 / 1000 : ℝ) / 2 ≤ (a : ℝ) / (x * u) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have hxu : x * u ≤ x := by nlinarith [hx_pos, hu_hi]
          have hpow : x ^ (1 / 1000 : ℝ) * x = x ^ clAlpha := by
            calc
              x ^ (1 / 1000 : ℝ) * x = x ^ (1 / 1000 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = x ^ ((1 / 1000 : ℝ) + 1) := (Real.rpow_add hx_pos _ _).symm
              _ = x ^ clAlpha := by congr 1; unfold clAlpha; norm_num
          nlinarith [ha_ge, hxu, hpow, Real.rpow_pos_of_pos hx_pos (1 / 1000 : ℝ)]
        have hlg := Real.log_le_log (by positivity) hratio
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx_pos] at hlg
        linarith
      have hmu_le := clMu_le_one_sixth
      have hlog2_le := log_two_le_seven_tenths
      have hmuM : clMu * (M : ℝ) ^ (2 / 3 : ℝ) ≤ (1 / 6 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ) :=
        mul_le_mul hmu_le hM_rpow23 (by positivity) (by norm_num)
      linarith
    have hB_hi : B + clMu * (M : ℝ) ^ (2 / 3 : ℝ) ≤ clMu * (M : ℝ) := by
      have hlog_b : Real.log ((b : ℝ) / (x * u)) ≤ (clAlpha ^ 3 - 1) * Real.log x + Real.log 2 := by
        have hratio : (b : ℝ) / (x * u) ≤ 2 * x ^ (clAlpha ^ 3 - 1) := by
          rw [div_le_iff₀ (by positivity)]
          have hpow : x ^ (clAlpha ^ 3 - 1) * x = x ^ (clAlpha ^ 3) := by
            calc
              x ^ (clAlpha ^ 3 - 1) * x = x ^ (clAlpha ^ 3 - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = x ^ ((clAlpha ^ 3 - 1) + 1) := (Real.rpow_add hx_pos _ _).symm
              _ = x ^ (clAlpha ^ 3) := by congr 1; ring
          have h1 : (b : ℝ) ≤ x ^ (clAlpha ^ 3 - 1) * x := by linarith [hb_le, hpow]
          have h2 : x ≤ 2 * (x * u) := by nlinarith [hx_pos, hu_lo]
          nlinarith [Real.rpow_pos_of_pos hx_pos (clAlpha ^ 3 - 1)]
        have hb_posR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
        have hlg := Real.log_le_log (div_pos hb_posR (by positivity)) hratio
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx_pos] at hlg
        linarith
      have hmu_ge := clMu_ge_one_eighth
      have hmu_le := clMu_le_one_sixth
      have hlog2_le := log_two_le_seven_tenths
      have hα3 : clAlpha ^ 3 - 1 ≤ 4 / 1000 := by unfold clAlpha; norm_num
      have hαL : (clAlpha ^ 3 - 1) * Real.log x ≤ (4 / 1000 : ℝ) * Real.log x :=
        mul_le_mul_of_nonneg_right hα3 (by linarith)
      have hmuM_lo : (1 / 8 : ℝ) * (Real.log x / 5) ≤ clMu * (M : ℝ) :=
        mul_le_mul hmu_ge hM_ge (by positivity) (by linarith)
      have hmuM_23 : clMu * (M : ℝ) ^ (2 / 3 : ℝ) ≤ (1 / 6 : ℝ) * (Real.log x) ^ (2 / 3 : ℝ) :=
        mul_le_mul hmu_le hM_rpow23 (by positivity) (by norm_num)
      linarith
    have hfull := cl_wide_band_sum_approx M hM_pos A B hAB hA_lo hB_hi
    rw [hBA] at hfull
    -- Note: `range (M + 1) = insert 0 (Icc 1 M)` and the `j = 0` term is in `[0, 1]`!
    have hsplit0 :
        ∑ j ∈ Finset.range (M + 1),
          clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0) =
        clWordExpect 0 (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0) +
        ∑ j ∈ Finset.Icc 1 M,
          clWordExpect j (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0) := by
      have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
    have h0_nn : 0 ≤ clWordExpect 0 (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0) := by
      unfold clWordExpect; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
    have h0_le1 : clWordExpect 0 (fun w => if A ≤ clLogGain w ∧ clLogGain w ≤ B then (1 : ℝ) else 0) ≤ 1 := by
      unfold clWordExpect
      rw [pow_zero, div_one, one_mul, Fintype.sum_unique]
      split_ifs <;> norm_num
    rw [hsplit0] at hfull
    have h150 : 150 * (M : ℝ) ^ (2 / 3 : ℝ) ≤ 150 * (Real.log x) ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hM_rpow23 (by norm_num)
    rw [abs_le] at hfull ⊢
    constructor <;> linarith
  -- Step 2c: Sum `|G_fr r - (log(b/a) / (Z * clMu)) * clFrozenRMeas r|` over `r : Fin (3^a_star)`!
  have hG_vs_log :
      ∑ r : Fin (3 ^ a_star),
        |G_fr r - (Real.log ((b : ℝ) / (a : ℝ)) / (Z * clMu)) * clFrozenRMeas R a_star u r| ≤
        (150 * (Real.log x) ^ (2 / 3 : ℝ) + 1) / Z := by
    have hpt_r : ∀ r : Fin (3 ^ a_star),
        |G_fr r - (Real.log ((b : ℝ) / (a : ℝ)) / (Z * clMu)) * clFrozenRMeas R a_star u r| ≤
          ((150 * (Real.log x) ^ (2 / 3 : ℝ) + 1) / Z) * clFrozenRMeas R a_star u r := by
      intro r
      dsimp only [G_fr]
      have hfac_sum :
          ∑ j ∈ Finset.Icc 1 M,
            projMod (3 ^ a_star) (3 ^ K)
              (clWordResMeas (R + j) (3 ^ K) (by positivity)
                (fun w => clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧
                  clIdealBand x u (a : ℝ) (b : ℝ) w)) r =
          (1 / (2 : ℝ) ^ R) * ∑ w_R : Fin R → Bool,
            if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
                modFin (by positivity : 0 < 3 ^ a_star)
                  (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r then
              ∑ j ∈ Finset.Icc 1 M,
                clWordExpect j (fun w_old =>
                  if Real.log ((a : ℝ) / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
                     clLogGain w_old ≤ Real.log ((b : ℝ) / (x * u)) - clLogGain w_R
                  then (1 : ℝ) else 0)
            else 0 := by
        simp_rw [projMod_clWordResMeas_frozenR_factor R _ a_star K haK x u (a : ℝ) (b : ℝ)
          hx_pos (by linarith) (by exact_mod_cast ha_pos) (by exact_mod_cast (by omega : 0 < b)) r]
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun w_R _ => ?_)
        by_cases hcond : clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
            modFin (by positivity : 0 < 3 ^ a_star)
              (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
        · simp [hcond]
        · simp [hcond]
      have hfr : clFrozenRMeas R a_star u r =
          (1 / (2 : ℝ) ^ R) * ∑ w_R : Fin R → Bool,
            if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
                modFin (by positivity : 0 < 3 ^ a_star)
                  (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
            then (1 : ℝ) else 0 := by
        rw [clFrozenRMeas_eq_sum R a_star u r]
        congr 1
        exact Finset.sum_congr rfl (fun _ _ => by split_ifs <;> rfl)
      rw [hfac_sum, hfr]
      have hrew :
          (1 / Z) * ((1 / (2 : ℝ) ^ R) * ∑ w_R : Fin R → Bool,
            if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
                modFin (by positivity : 0 < 3 ^ a_star)
                  (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r then
              ∑ j ∈ Finset.Icc 1 M,
                clWordExpect j (fun w_old =>
                  if Real.log ((a : ℝ) / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
                     clLogGain w_old ≤ Real.log ((b : ℝ) / (x * u)) - clLogGain w_R
                  then (1 : ℝ) else 0)
            else 0) -
          (Real.log ((b : ℝ) / (a : ℝ)) / (Z * clMu)) *
            ((1 / (2 : ℝ) ^ R) * ∑ w_R : Fin R → Bool,
              if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
                  modFin (by positivity : 0 < 3 ^ a_star)
                    (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
              then (1 : ℝ) else 0) =
          (1 / Z) * ((1 / (2 : ℝ) ^ R) * ∑ w_R : Fin R → Bool,
            if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
                modFin (by positivity : 0 < 3 ^ a_star)
                  (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r then
              (∑ j ∈ Finset.Icc 1 M,
                clWordExpect j (fun w_old =>
                  if Real.log ((a : ℝ) / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
                     clLogGain w_old ≤ Real.log ((b : ℝ) / (x * u)) - clLogGain w_R
                  then (1 : ℝ) else 0)) -
              Real.log ((b : ℝ) / (a : ℝ)) / clMu
            else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun w_R _ => by split_ifs <;> ring)
      rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Z), abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ R)]
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)) (by positivity)) ?_
      have hsum_le :
          ∑ w_R : Fin R → Bool,
            |if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
                modFin (by positivity : 0 < 3 ^ a_star)
                  (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r then
              (∑ j ∈ Finset.Icc 1 M,
                clWordExpect j (fun w_old =>
                  if Real.log ((a : ℝ) / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
                     clLogGain w_old ≤ Real.log ((b : ℝ) / (x * u)) - clLogGain w_R
                  then (1 : ℝ) else 0)) -
              Real.log ((b : ℝ) / (a : ℝ)) / clMu
            else 0| ≤
          (150 * (Real.log x) ^ (2 / 3 : ℝ) + 1) * ∑ w_R : Fin R → Bool,
            if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
                modFin (by positivity : 0 < 3 ^ a_star)
                  (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
            then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun w_R _ => ?_)
        split_ifs
        · simpa [mul_one] using hband_wR w_R
        · simp
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ R))
        (by positivity : (0 : ℝ) ≤ 1 / Z)
      have heq : (1 / Z) * ((1 / (2 : ℝ) ^ R) * ((150 * (Real.log x) ^ (2 / 3 : ℝ) + 1) *
            ∑ w_R : Fin R → Bool,
              if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
                  modFin (by positivity : 0 < 3 ^ a_star)
                    (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
              then (1 : ℝ) else 0)) =
          ((150 * (Real.log x) ^ (2 / 3 : ℝ) + 1) / Z) * ((1 / (2 : ℝ) ^ R) *
            ∑ w_R : Fin R → Bool,
              if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
                  modFin (by positivity : 0 < 3 ^ a_star)
                    (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
              then (1 : ℝ) else 0) := by ring
      linarith only [h2, heq]
    calc
      ∑ r : Fin (3 ^ a_star),
          |G_fr r - (Real.log ((b : ℝ) / (a : ℝ)) / (Z * clMu)) * clFrozenRMeas R a_star u r|
          ≤ ∑ r : Fin (3 ^ a_star),
              ((150 * (Real.log x) ^ (2 / 3 : ℝ) + 1) / Z) * clFrozenRMeas R a_star u r :=
            Finset.sum_le_sum (fun r _ => hpt_r r)
      _ = ((150 * (Real.log x) ^ (2 / 3 : ℝ) + 1) / Z) * ∑ r : Fin (3 ^ a_star), clFrozenRMeas R a_star u r :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((150 * (Real.log x) ^ (2 / 3 : ℝ) + 1) / Z) * 1 :=
            mul_le_mul_of_nonneg_left (sum_clFrozenRMeas_le_one R a_star u) (by positivity)
      _ = (150 * (Real.log x) ^ (2 / 3 : ℝ) + 1) / Z := mul_one _
  -- Step 2d: Replace `log(b/a) / (Z * clMu)` by `1 / clMu` (`≤ 8 / (Z * a) ≤ 1 / L`) and assemble!
  have hZ_diff :
      ∑ r : Fin (3 ^ a_star),
        |(Real.log ((b : ℝ) / (a : ℝ)) / (Z * clMu)) * clFrozenRMeas R a_star u r -
          (1 / clMu) * clFrozenRMeas R a_star u r| ≤ 16 / (Real.log x) := by
    have hcoeff : |Real.log ((b : ℝ) / (a : ℝ)) / (Z * clMu) - 1 / clMu| ≤ 16 / Real.log x := by
      have hmu_pos : 0 < clMu := lt_of_lt_of_le (by norm_num) clMu_ge_one_eighth
      have hrew : Real.log ((b : ℝ) / (a : ℝ)) / (Z * clMu) - 1 / clMu =
          (Real.log ((b : ℝ) / (a : ℝ)) - Z) / (Z * clMu) := by
        field_simp [hZ_pos.ne', hmu_pos.ne']
      rw [hrew, abs_div, abs_of_pos (mul_pos hZ_pos hmu_pos), abs_sub_comm]
      have hden : Real.log x / 32000 ≤ Z * clMu := by
        nlinarith [hZ_ge, clMu_ge_one_eighth]
      calc
        |Z - Real.log ((b : ℝ) / (a : ℝ))| / (Z * clMu)
            ≤ (1 / (a : ℝ)) / (Real.log x / 32000) :=
              div_le_div₀ (by positivity) hZ_approx (by positivity) hden
        _ ≤ (1 / 100000 : ℝ) / (Real.log x / 32000) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              apply one_div_le_one_div_of_le (by norm_num) (by linarith [ha_ge, hxα_ge])
        _ ≤ 16 / Real.log x := by
              rw [div_div_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
              linarith
    have hpt : ∀ r : Fin (3 ^ a_star),
        |(Real.log ((b : ℝ) / (a : ℝ)) / (Z * clMu)) * clFrozenRMeas R a_star u r -
          (1 / clMu) * clFrozenRMeas R a_star u r| ≤
        (16 / Real.log x) * clFrozenRMeas R a_star u r := by
      intro r
      rw [← sub_mul, abs_mul, abs_of_nonneg (clFrozenRMeas_nonneg R a_star u r)]
      exact mul_le_mul_of_nonneg_right hcoeff (clFrozenRMeas_nonneg R a_star u r)
    calc
      _ ≤ ∑ r : Fin (3 ^ a_star), (16 / Real.log x) * clFrozenRMeas R a_star u r :=
            Finset.sum_le_sum (fun r _ => hpt r)
      _ = (16 / Real.log x) * ∑ r : Fin (3 ^ a_star), clFrozenRMeas R a_star u r :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (16 / Real.log x) * 1 :=
            mul_le_mul_of_nonneg_left (sum_clFrozenRMeas_le_one R a_star u) (by positivity)
      _ = 16 / Real.log x := mul_one _
  -- Combine all four pieces into `≤ (C_p21 + 2 * C_trunc + 4000 * 150 + 100) * L^(-1/3)`!
  have hL_inv_le : ∀ k : ℕ, 1 ≤ k → (Real.log x) ^ (-(k : ℝ)) ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    intro k hk
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hL1_le : 1 / Real.log x ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    have h := hL_inv_le 1 le_rfl
    rw [Nat.cast_one, Real.rpow_neg_one, inv_eq_one_div] at h
    exact h
  have hL2_le : 1 / (Real.log x) ^ 2 ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    have h := hL_inv_le 2 (by norm_num)
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast, inv_eq_one_div] at h
    exact h
  have hL3_le : 1 / (Real.log x) ^ 3 ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    have h := hL_inv_le 3 (by norm_num)
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast, inv_eq_one_div] at h
    exact h
  have hL23_div_Z : (150 * (Real.log x) ^ (2 / 3 : ℝ) + 1) / Z ≤
      (4000 * 150 + 4000) * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    -- Wait: `(4000 * 150 + 4000)` vs `4000 * 150 + 100` — `1 / Z ≤ 4000 / L = 4000 * L^-1 ≤ 4 * L^(-1/3)` since `L^(2/3) ≥ 10^6`!
    have h1 : (Real.log x) ^ (2 / 3 : ℝ) / Real.log x = (Real.log x) ^ (-(1 / 3 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_sub (by linarith)]; norm_num
    have hZ_div1 : (150 * (Real.log x) ^ (2 / 3 : ℝ)) / Z ≤ 4000 * 150 * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
      calc
        (150 * (Real.log x) ^ (2 / 3 : ℝ)) / Z
            ≤ (150 * (Real.log x) ^ (2 / 3 : ℝ)) / (Real.log x / 4000) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hZ_ge
        _ = 4000 * 150 * ((Real.log x) ^ (2 / 3 : ℝ) / Real.log x) := by ring
        _ = 4000 * 150 * (Real.log x) ^ (-(1 / 3 : ℝ)) := by rw [h1]
    have hZ_div2 : 1 / Z ≤ 4000 * (1 / Real.log x) := by
      calc
        1 / Z ≤ 1 / (Real.log x / 4000) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hZ_ge
        _ = 4000 * (1 / Real.log x) := by ring
    -- Since `L ≥ 10^9`, `L^(-2/3) ≤ 1 / 10^6`, so `4000 / L ≤ 1 * L^(-1/3)`!
    have h4000 : 4000 * (1 / Real.log x) ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) := by
      have hmul : (Real.log x) ^ (2 / 3 : ℝ) * (Real.log x) ^ (-(1 / 3 : ℝ)) = (Real.log x) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have hL23_ge : (4000 : ℝ) ≤ (Real.log x) ^ (2 / 3 : ℝ) := by
        have h1' : (Real.log x) ^ (1 / 3 : ℝ) * (Real.log x) ^ (1 / 3 : ℝ) = (Real.log x) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add (by linarith)]; norm_num
        nlinarith [hL_rpow13]
      have hdiv_eq : (1 / Real.log x) = (Real.log x) ^ (-(1 / 3 : ℝ)) / (Real.log x) ^ (2 / 3 : ℝ) := by
        rw [eq_div_iff (by positivity)]
        have hadd : (Real.log x) ^ (2 / 3 : ℝ) * (Real.log x) ^ (1 / 3 : ℝ) = Real.log x := by
          rw [← Real.rpow_add (by linarith)]; norm_num
        rw [one_div, inv_mul_eq_iff_eq_mul₀ (by linarith)]
        have hsub : (Real.log x) ^ (-(1 / 3 : ℝ)) * Real.log x = (Real.log x) ^ (2 / 3 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (Real.log x)]
          rw [← Real.rpow_add (by linarith)]; norm_num
        linarith
      rw [hdiv_eq]
      have hle := div_le_one_of_le₀ hL23_ge (by positivity)
      calc
        4000 * ((Real.log x) ^ (-(1 / 3 : ℝ)) / (Real.log x) ^ (2 / 3 : ℝ))
            = (Real.log x) ^ (-(1 / 3 : ℝ)) * (4000 / (Real.log x) ^ (2 / 3 : ℝ)) := by ring
        _ ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) (-(1 / 3 : ℝ))).le
        _ = (Real.log x) ^ (-(1 / 3 : ℝ)) := mul_one _
    rw [add_div]
    have hLpos := Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) (-(1 / 3 : ℝ))
    linarith only [hZ_div1, hZ_div2, h4000, hLpos]
  -- Final triangle inequality on `Fin (3^K)`:
  have htri_K :
      ∑ v : Fin (3 ^ K), |F_tot v - (1 / clMu) * clFrozenRModK K R a_star u v| ≤
        (∑ v : Fin (3 ^ K), |F_tot v - unifLift (3 ^ a_star) (3 ^ K) F_tot v|) +
        (∑ r : Fin (3 ^ a_star), |projMod (3 ^ a_star) (3 ^ K) F_tot r - G_fr r|) +
        (∑ r : Fin (3 ^ a_star), |G_fr r - (Real.log ((b : ℝ) / (a : ℝ)) / (Z * clMu)) * clFrozenRMeas R a_star u r|) +
        (∑ r : Fin (3 ^ a_star), |(Real.log ((b : ℝ) / (a : ℝ)) / (Z * clMu)) * clFrozenRMeas R a_star u r -
          (1 / clMu) * clFrozenRMeas R a_star u r|) := by
    have h1 :
        ∑ v : Fin (3 ^ K), |F_tot v - (1 / clMu) * clFrozenRModK K R a_star u v| ≤
          (∑ v : Fin (3 ^ K), |F_tot v - unifLift (3 ^ a_star) (3 ^ K) F_tot v|) +
          (∑ v : Fin (3 ^ K), |unifLift (3 ^ a_star) (3 ^ K) F_tot v - (1 / clMu) * clFrozenRModK K R a_star u v|) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun v _ => by
        have hsp : F_tot v - (1 / clMu) * clFrozenRModK K R a_star u v =
            (F_tot v - unifLift (3 ^ a_star) (3 ^ K) F_tot v) +
            (unifLift (3 ^ a_star) (3 ^ K) F_tot v - (1 / clMu) * clFrozenRModK K R a_star u v) := by ring
        rw [hsp]; exact abs_add_le _ _)
    rw [l1_unifLift_sub_frozenRModK_eq K R a_star haK u (1 / clMu) F_tot] at h1
    have h2 :
        ∑ r : Fin (3 ^ a_star), |projMod (3 ^ a_star) (3 ^ K) F_tot r - (1 / clMu) * clFrozenRMeas R a_star u r| ≤
          (∑ r : Fin (3 ^ a_star), |projMod (3 ^ a_star) (3 ^ K) F_tot r - G_fr r|) +
          (∑ r : Fin (3 ^ a_star), |G_fr r - (Real.log ((b : ℝ) / (a : ℝ)) / (Z * clMu)) * clFrozenRMeas R a_star u r|) +
          (∑ r : Fin (3 ^ a_star), |(Real.log ((b : ℝ) / (a : ℝ)) / (Z * clMu)) * clFrozenRMeas R a_star u r -
            (1 / clMu) * clFrozenRMeas R a_star u r|) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun r _ => by
        have hsp : projMod (3 ^ a_star) (3 ^ K) F_tot r - (1 / clMu) * clFrozenRMeas R a_star u r =
            (projMod (3 ^ a_star) (3 ^ K) F_tot r - G_fr r) +
            (G_fr r - (Real.log ((b : ℝ) / (a : ℝ)) / (Z * clMu)) * clFrozenRMeas R a_star u r) +
            ((Real.log ((b : ℝ) / (a : ℝ)) / (Z * clMu)) * clFrozenRMeas R a_star u r -
              (1 / clMu) * clFrozenRMeas R a_star u r) := by ring
        rw [hsp]; exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl))
    linarith
  have hterm1 : C_p21 / (Real.log x) ^ 2 ≤ C_p21 * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hL2_le hCp21_pos.le
  have hterm2 : (2 * C_trunc) / (Real.log x) ^ 3 ≤ (2 * C_trunc) * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hL3_le (by positivity)
  have hterm4 : 16 / Real.log x ≤ 16 * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hL1_le (by norm_num)
  -- Adjust `hL23_div_Z` RHS slightly: we proved `≤ (4000 * 150 + 1) * L^(-1/3)`!
  have hL23_tight : (150 * (Real.log x) ^ (2 / 3 : ℝ) + 1) / Z ≤
      (4000 * 150 + 1) * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    -- Reuse the exact same calculation from `hL23_div_Z` above!
    have h1 : (Real.log x) ^ (2 / 3 : ℝ) / Real.log x = (Real.log x) ^ (-(1 / 3 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_sub (by linarith)]; norm_num
    have hZ_div1 : (150 * (Real.log x) ^ (2 / 3 : ℝ)) / Z ≤ 4000 * 150 * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
      calc
        (150 * (Real.log x) ^ (2 / 3 : ℝ)) / Z
            ≤ (150 * (Real.log x) ^ (2 / 3 : ℝ)) / (Real.log x / 4000) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hZ_ge
        _ = 4000 * 150 * ((Real.log x) ^ (2 / 3 : ℝ) / Real.log x) := by ring
        _ = 4000 * 150 * (Real.log x) ^ (-(1 / 3 : ℝ)) := by rw [h1]
    have hZ_div2 : 1 / Z ≤ 4000 * (1 / Real.log x) := by
      calc
        1 / Z ≤ 1 / (Real.log x / 4000) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hZ_ge
        _ = 4000 * (1 / Real.log x) := by ring
    have h4000 : 4000 * (1 / Real.log x) ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) := by
      have hL23_ge : (4000 : ℝ) ≤ (Real.log x) ^ (2 / 3 : ℝ) := by
        have h1' : (Real.log x) ^ (1 / 3 : ℝ) * (Real.log x) ^ (1 / 3 : ℝ) = (Real.log x) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add (by linarith)]; norm_num
        have h2' : (1000 : ℝ) * 1000 ≤ (Real.log x) ^ (1 / 3 : ℝ) * (Real.log x) ^ (1 / 3 : ℝ) :=
          mul_le_mul hL_rpow13 hL_rpow13 (by norm_num) (by linarith)
        linarith only [h1', h2']
      have hdiv_eq : (1 / Real.log x) = (Real.log x) ^ (-(1 / 3 : ℝ)) / (Real.log x) ^ (2 / 3 : ℝ) := by
        rw [eq_div_iff (by positivity), one_div, inv_mul_eq_iff_eq_mul₀ (by linarith)]
        have hsub : (Real.log x) ^ (-(1 / 3 : ℝ)) * Real.log x = (Real.log x) ^ (2 / 3 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (Real.log x)]
          rw [← Real.rpow_add (by linarith)]; norm_num
        linarith only [hsub]
      rw [hdiv_eq]
      have hle := div_le_one_of_le₀ hL23_ge (by positivity)
      calc
        4000 * ((Real.log x) ^ (-(1 / 3 : ℝ)) / (Real.log x) ^ (2 / 3 : ℝ))
            = (Real.log x) ^ (-(1 / 3 : ℝ)) * (4000 / (Real.log x) ^ (2 / 3 : ℝ)) := by ring
        _ ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) (-(1 / 3 : ℝ))).le
        _ = (Real.log x) ^ (-(1 / 3 : ℝ)) := mul_one _
    rw [add_div]; linarith only [hZ_div1, hZ_div2, h4000]
  have hLpos := Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) (-(1 / 3 : ℝ))
  have hcomb :
      C_p21 * (Real.log x) ^ (-(1 / 3 : ℝ)) + 2 * C_trunc * (Real.log x) ^ (-(1 / 3 : ℝ)) +
        (4000 * 150 + 1) * (Real.log x) ^ (-(1 / 3 : ℝ)) + 16 * (Real.log x) ^ (-(1 / 3 : ℝ)) =
      (C_p21 + 2 * C_trunc + 4000 * 150 + 17) * (Real.log x) ^ (-(1 / 3 : ℝ)) := by ring
  linarith only [htri_K, hstep1, htrunc_tot, hG_vs_log, hZ_diff, hterm1, hterm2, hterm4, hL23_tight, hcomb, hLpos]

/-- **Headline Theorem 2 (Narrow-Shell Ideal Dominance by `16 * (1 / clMu) * clFrozenRModK`):**
    Conditional on `hFourier : ClAllOrdersTaggedFourierDecay`, there exists `C_err > 0` such that
    for all `x ≥ exp (10^9)` and all `u ∈ [1/2, 1]`, with `a := ⌊x^α⌋`, `b := 2 * a`,
    `∑ v, max 0 (clIdealTotalMeas v - 16 * (1 / clMu) * clFrozenRModK v) ≤ C_err * (log x)^(-1/3)`. -/
theorem cl_ideal_narrow_vs_frozen_pos (hFourier : ClAllOrdersTaggedFourierDecay) :
    ∃ C_err : ℝ, 0 < C_err ∧
      ∀ (x u : ℝ),
        Real.exp (10 ^ 9) ≤ x → 1 / 2 ≤ u → u ≤ 1 →
        let a := Nat.floor (x ^ clAlpha)
        ∑ v : Fin (3 ^ clK x),
          max 0 (clIdealTotalMeas (clK x) x u (a : ℝ) ((2 * a : ℕ) : ℝ) (harmZ (Finset.Ioc a (2 * a))) v -
            16 * (1 / clMu) * clFrozenRModK (clK x) (clR x) (clAStar x) u v) ≤
          C_err * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
  classical
  obtain ⟨C_p21, hCp21_pos, hp21⟩ := cl_ideal_total_unifLift_l1 hFourier
  set C_trunc : ℝ := (Real.sqrt 2 * (1000 / 34 : ℝ) + 1) * (24 * 10 ^ 8 : ℝ) * (2000 : ℝ) ^ 4
  refine ⟨C_p21 + 2 * C_trunc + 1, by positivity, ?_⟩
  intro x u hx hu_lo hu_hi a
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : (10 ^ 9 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  set K := clK x
  set R := clR x
  set a_star := clAStar x
  set Z := harmZ (Finset.Ioc a (2 * a))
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
  have ha_star_le : (a_star : ℝ) ≤ Real.log x / 200000 := Nat.floor_le (by linarith)
  have h4a : 4 * a_star ≤ R := by
    have hR : ((4 * a_star : ℕ) : ℝ) < (R : ℝ) := by push_cast; linarith
    exact le_of_lt (by exact_mod_cast hR)
  have hR_lt_K : R < K := by
    have hR : (R : ℝ) < (K : ℝ) := by linarith
    exact_mod_cast hR
  have haK : a_star ≤ K := by omega
  have hR_ge_L : Real.log x / 2000 ≤ (R : ℝ) := by linarith
  have hR_pos : 1 ≤ R := by
    have hR : (1 : ℝ) < (R : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hR)
  have hxα_ge : (10 ^ 6 : ℝ) ≤ x ^ clAlpha := by
    rw [Real.rpow_def_of_pos hx_pos]
    have h1 : (10 ^ 6 : ℝ) ≤ Real.log x * clAlpha + 1 := by unfold clAlpha; nlinarith
    exact le_trans h1 (Real.add_one_le_exp _)
  have ha_ge : x ^ clAlpha / 2 ≤ (a : ℝ) := by
    have hfl : x ^ clAlpha - 1 < (a : ℝ) := by have := Nat.lt_floor_add_one (x ^ clAlpha); linarith
    linarith
  have ha_pos : 1 ≤ a := by
    have hR : (1 : ℝ) < (a : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hR)
  have hZ_ge_half : (1 / 2 : ℝ) ≤ Z := by
    unfold Z harmZ
    have hterm : ∀ n ∈ Finset.Ioc a (2 * a), (1 : ℝ) / ((2 * a : ℕ) : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
      intro n hn
      have hn' := Finset.mem_Ioc.mp hn
      exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn'.2)
    calc
      (1 / 2 : ℝ) = (a : ℝ) * ((1 : ℝ) / ((2 * a : ℕ) : ℝ)) := by
            push_cast; have haR : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
            field_simp [haR]
      _ = ∑ _n ∈ Finset.Ioc a (2 * a), (1 : ℝ) / ((2 * a : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ioc, show 2 * a - a = a by omega, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Ioc a (2 * a), (1 : ℝ) / (n : ℝ) := Finset.sum_le_sum hterm
  have hZ_pos : 0 < Z := by linarith
  -- Step 1: Proposition 2.1 (`≤ C_p21 / L^2`).
  set F_tot := clIdealTotalMeas K x u (a : ℝ) ((2 * a : ℕ) : ℝ) Z
  have hstep1 := hp21 x u (a : ℝ) ((2 * a : ℕ) : ℝ) Z hx hu_lo hu_hi ha_ge hZ_ge_half
  -- Step 2: Project to `Fin (3^a_star)` and compare with frozen-`R` truncation `G_fr`:
  set M := K - R
  have hproj_tot : ∀ r : Fin (3 ^ a_star),
      projMod (3 ^ a_star) (3 ^ K) F_tot r =
        (1 / Z) * ∑ j ∈ Finset.Icc 1 M,
          projMod (3 ^ a_star) (3 ^ K)
            (clIdealStepMeas (R + j) K x u (a : ℝ) ((2 * a : ℕ) : ℝ) (R + j) (R + j)) r := by
    intro r
    unfold projMod F_tot clIdealTotalMeas
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    have hdrop :
        ∑ n ∈ Finset.Icc 1 K, ∑ v ∈ Finset.univ.filter (fun v : Fin (3 ^ K) => v.1 % 3 ^ a_star = r.1),
          clIdealStepMeas n K x u (a : ℝ) ((2 * a : ℕ) : ℝ) n n v =
        ∑ n ∈ Finset.Ioc R K, ∑ v ∈ Finset.univ.filter (fun v : Fin (3 ^ K) => v.1 % 3 ^ a_star = r.1),
          clIdealStepMeas n K x u (a : ℝ) ((2 * a : ℕ) : ℝ) n n v := by
      symm
      apply Finset.sum_subset (fun n hn => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩)
      intro n hn hnot
      have hnR : n ≤ R := by
        simp only [Finset.mem_Ioc, not_and] at hnot
        by_contra hlt
        push Not at hlt
        exact hnot hlt (Finset.mem_Icc.mp hn).2
      refine Finset.sum_eq_zero (fun v _ => ?_)
      exact clIdealStepMeas_eq_zero_of_le_R n K x u (a : ℝ) ((2 * a : ℕ) : ℝ)
        (le_trans (Real.exp_le_exp.mpr (by norm_num)) hx) hu_hi ha_ge hnR v
    rw [hdrop]
    refine Finset.sum_bij (fun n _ => n - R) ?_ ?_ ?_ ?_
    · intro n hn; rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro n₁ h1 n₂ h2 heq
      have h1' := (Finset.mem_Ioc.mp h1).1
      have h2' := (Finset.mem_Ioc.mp h2).1
      omega
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      exact ⟨R + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      have hadd : R + (n - R) = n := Nat.add_sub_of_le (le_of_lt (Finset.mem_Ioc.mp hn).1)
      rw [hadd]
  let G_fr : Fin (3 ^ a_star) → ℝ := fun r =>
    (1 / Z) * ∑ j ∈ Finset.Icc 1 M,
      projMod (3 ^ a_star) (3 ^ K)
        (clWordResMeas (R + j) (3 ^ K) (by positivity)
          (fun w => clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧
            clIdealBand x u (a : ℝ) ((2 * a : ℕ) : ℝ) w)) r
  have htrunc_tot :
      ∑ r : Fin (3 ^ a_star), |projMod (3 ^ a_star) (3 ^ K) F_tot r - G_fr r| ≤
        (2 * C_trunc) / (Real.log x) ^ 3 := by
    have hstep_j : ∀ j ∈ Finset.Icc 1 M,
        ∑ r : Fin (3 ^ a_star),
          |projMod (3 ^ a_star) (3 ^ K)
              (clIdealStepMeas (R + j) K x u (a : ℝ) ((2 * a : ℕ) : ℝ) (R + j) (R + j)) r -
           projMod (3 ^ a_star) (3 ^ K)
             (clWordResMeas (R + j) (3 ^ K) (by positivity)
               (fun w => clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧
                 clIdealBand x u (a : ℝ) ((2 * a : ℕ) : ℝ) w)) r| ≤
          C_trunc / (Real.log x) ^ 4 := by
      intro j _
      have h1 := projMod_step_frozenR_trunc_l1 R j a_star K haK h4a x u (a : ℝ) ((2 * a : ℕ) : ℝ) hu_lo
      have hlam := lam_pow_le_poly4 R hR_pos
      have hlow := ones_lower_tail_poly4 R hR_pos
      have hden : (Real.log x / 2000) ^ 4 ≤ (R : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hR_ge_L 4
      have hR4 : (24 * 10 ^ 8 : ℝ) / (R : ℝ) ^ 4 ≤ (24 * 10 ^ 8 : ℝ) * (2000 : ℝ) ^ 4 / (Real.log x) ^ 4 := by
        calc
          (24 * 10 ^ 8 : ℝ) / (R : ℝ) ^ 4
              ≤ (24 * 10 ^ 8 : ℝ) / (Real.log x / 2000) ^ 4 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (24 * 10 ^ 8 : ℝ) * (2000 : ℝ) ^ 4 / (Real.log x) ^ 4 := by
                have hLne : Real.log x ≠ 0 := by linarith
                field_simp [hLne]
      have h2 := mul_le_mul_of_nonneg_left (le_trans hlam hR4) (by positivity : (0 : ℝ) ≤ Real.sqrt 2 * (1000 / 34 : ℝ))
      have h3 := le_trans hlow hR4
      dsimp only [C_trunc]
      have heq :
          Real.sqrt 2 * (1000 / 34 : ℝ) * ((24 * 10 ^ 8 : ℝ) * (2000 : ℝ) ^ 4 / (Real.log x) ^ 4) +
            (24 * 10 ^ 8 : ℝ) * (2000 : ℝ) ^ 4 / (Real.log x) ^ 4 =
          (Real.sqrt 2 * (1000 / 34 : ℝ) + 1) * (24 * 10 ^ 8 : ℝ) * (2000 : ℝ) ^ 4 / (Real.log x) ^ 4 := by
        ring
      linarith
    have hinvZ : 1 / Z ≤ 2 := by rw [div_le_iff₀ hZ_pos]; linarith
    have hcard : ((Finset.Icc 1 M).card : ℝ) ≤ Real.log x := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hle1 : (M : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K R
      linarith
    calc
      ∑ r : Fin (3 ^ a_star), |projMod (3 ^ a_star) (3 ^ K) F_tot r - G_fr r|
          ≤ (1 / Z) * ∑ j ∈ Finset.Icc 1 M, ∑ r : Fin (3 ^ a_star),
              |projMod (3 ^ a_star) (3 ^ K)
                  (clIdealStepMeas (R + j) K x u (a : ℝ) ((2 * a : ℕ) : ℝ) (R + j) (R + j)) r -
               projMod (3 ^ a_star) (3 ^ K)
                 (clWordResMeas (R + j) (3 ^ K) (by positivity)
                   (fun w => clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧
                     clIdealBand x u (a : ℝ) ((2 * a : ℕ) : ℝ) w)) r| := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_le_sum (fun r _ => ?_)
            dsimp only [G_fr]
            rw [hproj_tot r, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < 1 / Z)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / Z) * ∑ _j ∈ Finset.Icc 1 M, (C_trunc / (Real.log x) ^ 4) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_j) (by positivity)
      _ = (1 / Z) * (((Finset.Icc 1 M).card : ℝ) * (C_trunc / (Real.log x) ^ 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (Real.log x * (C_trunc / (Real.log x) ^ 4)) :=
            mul_le_mul hinvZ (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity) (by norm_num)
      _ = (2 * C_trunc) / (Real.log x) ^ 3 := by
            have hLne : Real.log x ≠ 0 := by linarith
            field_simp [hLne]
  -- Step 3: Pointwise dominance `G_fr r ≤ 16 * (1 / clMu) * clFrozenRMeas R a_star u r` via `cl_narrow_band_sum_le_42`!
  have hG_le : ∀ r : Fin (3 ^ a_star),
      G_fr r ≤ 16 * (1 / clMu) * clFrozenRMeas R a_star u r := by
    intro r
    dsimp only [G_fr]
    have hfac_sum :
        ∑ j ∈ Finset.Icc 1 M,
          projMod (3 ^ a_star) (3 ^ K)
            (clWordResMeas (R + j) (3 ^ K) (by positivity)
              (fun w => clIdealBarrier u R w ∧ a_star ≤ listOnes ((List.ofFn w).take R) ∧
                clIdealBand x u (a : ℝ) ((2 * a : ℕ) : ℝ) w)) r =
        (1 / (2 : ℝ) ^ R) * ∑ w_R : Fin R → Bool,
          if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
              modFin (by positivity : 0 < 3 ^ a_star)
                (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r then
            ∑ j ∈ Finset.Icc 1 M,
              clWordExpect j (fun w_old =>
                if Real.log ((a : ℝ) / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
                   clLogGain w_old ≤ Real.log (((2 * a : ℕ) : ℝ) / (x * u)) - clLogGain w_R
                then (1 : ℝ) else 0)
          else 0 := by
      simp_rw [projMod_clWordResMeas_frozenR_factor R _ a_star K haK x u (a : ℝ) ((2 * a : ℕ) : ℝ)
        hx_pos (by linarith) (by exact_mod_cast ha_pos) (by exact_mod_cast (by omega : 0 < 2 * a)) r]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun w_R _ => ?_)
      by_cases hcond : clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
          modFin (by positivity : 0 < 3 ^ a_star)
            (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
      · simp [hcond]
      · simp [hcond]
    rw [hfac_sum, clFrozenRMeas_eq_sum R a_star u r]
    have h42_wR : ∀ w_R : Fin R → Bool,
        ∑ j ∈ Finset.Icc 1 M,
          clWordExpect j (fun w_old =>
            if Real.log ((a : ℝ) / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
               clLogGain w_old ≤ Real.log (((2 * a : ℕ) : ℝ) / (x * u)) - clLogGain w_R
            then (1 : ℝ) else 0) ≤ 42 := by
      intro w_R
      have hlog2a : Real.log (((2 * a : ℕ) : ℝ) / (x * u)) =
          Real.log ((a : ℝ) / (x * u)) + Real.log 2 := by
        push_cast
        rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
        ring
      have hrew : ∀ j : ℕ,
          clWordExpect j (fun w_old =>
            if Real.log ((a : ℝ) / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
               clLogGain w_old ≤ Real.log (((2 * a : ℕ) : ℝ) / (x * u)) - clLogGain w_R
            then (1 : ℝ) else 0) =
          clWordExpect j (fun w_old =>
            if Real.log ((a : ℝ) / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
               clLogGain w_old ≤ (Real.log ((a : ℝ) / (x * u)) - clLogGain w_R) + Real.log 2
            then (1 : ℝ) else 0) := by
        intro j; congr 1; funext w_old; rw [hlog2a]; ring_nf
      simp_rw [hrew]
      have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := by
        intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by
        unfold clWordExpect; exact mul_nonneg (by positivity)
          (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))) ?_
      exact cl_narrow_band_sum_le_42 M (Real.log ((a : ℝ) / (x * u)) - clLogGain w_R)
    have hsum_le :
        (1 / Z) * ((1 / (2 : ℝ) ^ R) * ∑ w_R : Fin R → Bool,
          if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
              modFin (by positivity : 0 < 3 ^ a_star)
                (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r then
            ∑ j ∈ Finset.Icc 1 M,
              clWordExpect j (fun w_old =>
                if Real.log ((a : ℝ) / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
                   clLogGain w_old ≤ Real.log (((2 * a : ℕ) : ℝ) / (x * u)) - clLogGain w_R
                then (1 : ℝ) else 0)
          else 0) ≤
        (42 / Z) * ((1 / (2 : ℝ) ^ R) * ∑ w_R : Fin R → Bool,
          if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
              modFin (by positivity : 0 < 3 ^ a_star)
                (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
          then (1 : ℝ) else 0) := by
      have h1 :
          ∑ w_R : Fin R → Bool,
            (if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
                modFin (by positivity : 0 < 3 ^ a_star)
                  (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r then
              ∑ j ∈ Finset.Icc 1 M,
                clWordExpect j (fun w_old =>
                  if Real.log ((a : ℝ) / (x * u)) - clLogGain w_R ≤ clLogGain w_old ∧
                     clLogGain w_old ≤ Real.log (((2 * a : ℕ) : ℝ) / (x * u)) - clLogGain w_R
                  then (1 : ℝ) else 0)
            else 0) ≤
          42 * ∑ w_R : Fin R → Bool,
            (if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
                modFin (by positivity : 0 < 3 ^ a_star)
                  (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
             then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun w_R _ => ?_)
        split_ifs
        · simpa [mul_one] using h42_wR w_R
        · simp
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ R)) (by positivity : (0 : ℝ) ≤ 1 / Z)
      have heq : (1 / Z) * ((1 / (2 : ℝ) ^ R) * (42 * ∑ w_R : Fin R → Bool,
            if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
                modFin (by positivity : 0 < 3 ^ a_star)
                  (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
            then (1 : ℝ) else 0)) =
          (42 / Z) * ((1 / (2 : ℝ) ^ R) * ∑ w_R : Fin R → Bool,
            if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
                modFin (by positivity : 0 < 3 ^ a_star)
                  (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
            then (1 : ℝ) else 0) := by ring
      linarith
    have h84_le : 42 / Z ≤ 16 * (1 / clMu) := by
      have hmu_pos : 0 < clMu := lt_of_lt_of_le (by norm_num) clMu_ge_one_eighth
      have hmu_le := clMu_le_one_sixth
      have h1 : 42 / Z ≤ 84 := by rw [div_le_iff₀ hZ_pos]; linarith
      have h2 : (96 : ℝ) ≤ 16 * (1 / clMu) := by
        rw [mul_one_div, le_div_iff₀ hmu_pos]; linarith
      linarith
    have hnn : 0 ≤ (1 / (2 : ℝ) ^ R) * ∑ w_R : Fin R → Bool,
        if clIdealBarrier u R w_R ∧ a_star ≤ listOnes (List.ofFn w_R) ∧
            modFin (by positivity : 0 < 3 ^ a_star)
              (inv2PowMod (3 ^ a_star) R * ((clWordAff (List.ofFn w_R)).2 : ℤ)) = r
        then (1 : ℝ) else 0 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
    convert le_trans hsum_le (mul_le_mul_of_nonneg_right h84_le hnn) using 2
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by split_ifs <;> rfl)
  -- Step 4: Combine via `max 0 (A - C) ≤ |A - B| + max 0 (B - C)`!
  have hpos_tri :
      ∑ v : Fin (3 ^ K), max 0 (F_tot v - 16 * (1 / clMu) * clFrozenRModK K R a_star u v) ≤
        (∑ v : Fin (3 ^ K), |F_tot v - unifLift (3 ^ a_star) (3 ^ K) F_tot v|) +
        (∑ r : Fin (3 ^ a_star), |projMod (3 ^ a_star) (3 ^ K) F_tot r - G_fr r|) := by
    have h1 :
        ∑ v : Fin (3 ^ K), max 0 (F_tot v - 16 * (1 / clMu) * clFrozenRModK K R a_star u v) ≤
          (∑ v : Fin (3 ^ K), |F_tot v - unifLift (3 ^ a_star) (3 ^ K) F_tot v|) +
          (∑ v : Fin (3 ^ K), max 0 (unifLift (3 ^ a_star) (3 ^ K) F_tot v - 16 * (1 / clMu) * clFrozenRModK K R a_star u v)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun v _ => by
        have hle1 : F_tot v - unifLift (3 ^ a_star) (3 ^ K) F_tot v ≤ |F_tot v - unifLift (3 ^ a_star) (3 ^ K) F_tot v| :=
          le_abs_self _
        have hnn1 : 0 ≤ |F_tot v - unifLift (3 ^ a_star) (3 ^ K) F_tot v| := abs_nonneg _
        have hnn2 : 0 ≤ max 0 (unifLift (3 ^ a_star) (3 ^ K) F_tot v - 16 * (1 / clMu) * clFrozenRModK K R a_star u v) :=
          le_max_left _ _
        have hle2 : unifLift (3 ^ a_star) (3 ^ K) F_tot v - 16 * (1 / clMu) * clFrozenRModK K R a_star u v ≤
            max 0 (unifLift (3 ^ a_star) (3 ^ K) F_tot v - 16 * (1 / clMu) * clFrozenRModK K R a_star u v) :=
          le_max_right _ _
        exact max_le (by linarith) (by linarith))
    rw [l1_pos_unifLift_sub_frozenRModK_eq K R a_star haK u (16 * (1 / clMu)) F_tot] at h1
    have h2 :
        ∑ r : Fin (3 ^ a_star), max 0 (projMod (3 ^ a_star) (3 ^ K) F_tot r - 16 * (1 / clMu) * clFrozenRMeas R a_star u r) ≤
          ∑ r : Fin (3 ^ a_star), |projMod (3 ^ a_star) (3 ^ K) F_tot r - G_fr r| := by
      refine Finset.sum_le_sum (fun r _ => ?_)
      have hGr := hG_le r
      have hle1 := le_abs_self (projMod (3 ^ a_star) (3 ^ K) F_tot r - G_fr r)
      exact max_le (abs_nonneg _) (by linarith)
    linarith
  have hL2_le : 1 / (Real.log x) ^ 2 ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log x) (by norm_num : -(2 : ℝ) ≤ -(1 / 3 : ℝ))
    rw [Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_eq_one_div] at h
    exact h
  have hL3_le : 1 / (Real.log x) ^ 3 ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log x) (by norm_num : -(3 : ℝ) ≤ -(1 / 3 : ℝ))
    rw [Real.rpow_neg (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_eq_one_div] at h
    exact h
  have hterm1 : C_p21 / (Real.log x) ^ 2 ≤ C_p21 * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hL2_le hCp21_pos.le
  have hterm2 : (2 * C_trunc) / (Real.log x) ^ 3 ≤ (2 * C_trunc) * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hL3_le (by positivity)
  have hLpos := Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) (-(1 / 3 : ℝ))
  nlinarith [hpos_tri, hstep1, htrunc_tot, hterm1, hterm2, hLpos]

end ClassicalNaturalDensity
