/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalLadder

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 3 Section 1: Cemetery Tail & Inverse-Affine Idealization

Pure-kernel Lean 4 formalization (standard Lean axioms only) of Lemma 1.1 of
`classical-stages-3-4-transport-density.md`:
1. Exact harmonic residue-class upper bound `harmSum_modEq_le` on `Finset.Ioc a b`.
2. **Lemma 1.1(1) (`cl_cemetery_tail`):** discharges the `hCem` hypothesis of
   `ClassicalLadder.cl_natural_density_of_wide_narrow_comparison` for both `wideWin1 x` and
   the narrow dyadic shell `Finset.Ioc (Nat.floor (x^α)) (2 * Nat.floor (x^α))`.
3. **Lemma 1.1(2)–(3) (`cl_invVal_le_idealVal`, `cl_invVal_ge_idealVal_mul`):** exact
   inverse-affine vs. ideal product comparison `v_j ≤ g_j` and `g_j * (1 - k / (2 * x)) ≤ v_j`.
-/

/-! ## 1. Harmonic Residue-Class Upper Bound on `Finset.Ioc a b` -/

/-- For any `0 < a`, modulus `M ≥ 1`, and residue `r < M`, the harmonic sum of `n ∈ (a, b]`
    with `n % M = r` is at most `(1 / M) * harmZ (Ioc a b) + 1 / a`. -/
theorem harmSum_modEq_le (a b M r : ℕ) (ha : 0 < a) (hM : 0 < M) :
    ∑ n ∈ (Finset.Ioc a b).filter (fun n => n % M = r), (1 : ℝ) / (n : ℝ) ≤
      (1 / (M : ℝ)) * harmZ (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ) := by
  set S_all := (Finset.Ioc a b).filter (fun n => n % M = r)
  set S_lo := S_all.filter (fun n => n ≤ a + M)
  set S_hi := S_all.filter (fun n => a + M < n)
  have hpart : S_all = S_lo ∪ S_hi := by
    ext n
    by_cases h : n ≤ a + M
    · simp [S_lo, S_hi, h]
    · simp [S_lo, S_hi, h]; intro _; omega
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [S_lo, S_hi, Finset.mem_filter] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  -- Bound `S_lo`: at most 1 element in `(a, a + M]` has `n % M = r`, so sum `≤ 1 / a`.
  have hlo_card : S_lo.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [S_lo, S_all, Finset.mem_filter, Finset.mem_Ioc] at hx hy
    have hmod : x % M = y % M := by omega
    have hdx := Nat.div_add_mod x M
    have hdy := Nat.div_add_mod y M
    have hdiff : x / M = y / M := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : M * (x / M + 1) ≤ M * (y / M) := Nat.mul_le_mul_left M hlt
        nlinarith
      · have : M * (y / M + 1) ≤ M * (x / M) := Nat.mul_le_mul_left M hgt
        nlinarith
    rw [hdiff, hmod] at hdx
    omega
  have hlo_sum : ∑ n ∈ S_lo, (1 : ℝ) / (n : ℝ) ≤ (1 : ℝ) / (a : ℝ) := by
    have hterm : ∀ n ∈ S_lo, (1 : ℝ) / (n : ℝ) ≤ (1 : ℝ) / (a : ℝ) := by
      intro n hn
      simp only [S_lo, S_all, Finset.mem_filter, Finset.mem_Ioc] at hn
      exact one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast le_of_lt hn.1.1.1)
    calc
      ∑ n ∈ S_lo, (1 : ℝ) / (n : ℝ)
          ≤ ∑ _n ∈ S_lo, (1 : ℝ) / (a : ℝ) := Finset.sum_le_sum hterm
      _ = (S_lo.card : ℝ) * ((1 : ℝ) / (a : ℝ)) := by simp
      _ ≤ 1 * ((1 : ℝ) / (a : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlo_card) (by positivity)
      _ = (1 : ℝ) / (a : ℝ) := one_mul _
  -- Bound `S_hi`: each `n ∈ S_hi` owns the disjoint `M`-block `{n - j | j < M} ⊆ Finset.Ioc a b`!
  have hhi_sum : ∑ n ∈ S_hi, (1 : ℝ) / (n : ℝ) ≤ (1 / (M : ℝ)) * harmZ (Finset.Ioc a b) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hblock : ∀ n ∈ S_hi,
        (1 : ℝ) / (n : ℝ) ≤
          (1 / (M : ℝ)) * ∑ m ∈ Finset.Ioc (n - M) n, (1 : ℝ) / (m : ℝ) := by
      intro n hn
      simp only [S_hi, S_all, Finset.mem_filter, Finset.mem_Ioc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hcard : (Finset.Ioc (n - M) n).card = M := by rw [Nat.card_Ioc]; omega
      have hle : ∑ _m ∈ Finset.Ioc (n - M) n, (1 : ℝ) / (n : ℝ) ≤
          ∑ m ∈ Finset.Ioc (n - M) n, (1 : ℝ) / (m : ℝ) := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        have hm' := Finset.mem_Ioc.mp hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        exact one_div_le_one_div_of_le hm_pos (by exact_mod_cast hm'.2)
      simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
      have hcancel : (1 / (M : ℝ)) * ((M : ℝ) * ((1 : ℝ) / (n : ℝ))) = (1 : ℝ) / (n : ℝ) := by
        field_simp [hMpos.ne']
      linarith
    have hpw_disj : Set.PairwiseDisjoint (S_hi : Set ℕ) (fun n => Finset.Ioc (n - M) n) := by
      intro x hx y hy hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro m hmx hmy
      simp only [Finset.mem_coe, S_hi, S_all, Finset.mem_filter, Finset.mem_Ioc] at hx hy
      simp only [Finset.mem_Ioc] at hmx hmy
      have hmod : x % M = y % M := by omega
      have hdx := Nat.div_add_mod x M
      have hdy := Nat.div_add_mod y M
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hdiv_lt : x / M < y / M := by
          by_contra hge; push_neg at hge; nlinarith
        have hstep : M * (x / M + 1) ≤ M * (y / M) := Nat.mul_le_mul_left M hdiv_lt
        have hsub_y : y - M + M = y := Nat.sub_add_cancel (by omega)
        nlinarith
      · have hdiv_gt : y / M < x / M := by
          by_contra hge; push_neg at hge; nlinarith
        have hstep : M * (y / M + 1) ≤ M * (x / M) := Nat.mul_le_mul_left M hdiv_gt
        have hsub_x : x - M + M = x := Nat.sub_add_cancel (by omega)
        nlinarith
    have hsub : S_hi.biUnion (fun n => Finset.Ioc (n - M) n) ⊆ Finset.Ioc a b := by
      intro m hm
      rw [Finset.mem_biUnion] at hm
      rcases hm with ⟨n, hn, hmn⟩
      simp only [S_hi, S_all, Finset.mem_filter, Finset.mem_Ioc] at hn
      simp only [Finset.mem_Ioc] at hmn ⊢
      omega
    calc
      ∑ n ∈ S_hi, (1 : ℝ) / (n : ℝ)
          ≤ ∑ n ∈ S_hi, (1 / (M : ℝ)) * ∑ m ∈ Finset.Ioc (n - M) n, (1 : ℝ) / (m : ℝ) :=
            Finset.sum_le_sum hblock
      _ = (1 / (M : ℝ)) * ∑ n ∈ S_hi, ∑ m ∈ Finset.Ioc (n - M) n, (1 : ℝ) / (m : ℝ) := by
            rw [← Finset.mul_sum]
      _ = (1 / (M : ℝ)) * ∑ m ∈ S_hi.biUnion (fun n => Finset.Ioc (n - M) n), (1 : ℝ) / (m : ℝ) := by
            rw [Finset.sum_biUnion hpw_disj]
      _ ≤ (1 / (M : ℝ)) * harmZ (Finset.Ioc a b) := by
            unfold harmZ
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)
  linarith

/-! ## 2. Lemma 1.1(1): Exponential Cemetery Tail for Wide & Narrow Windows -/

/-- Exact lower bound on `harmZ (Finset.Ioc a b)` when `2 * a ≤ b`: `harmZ (Ioc a b) ≥ 1 / 2`. -/
lemma harmZ_ge_half_of_two_mul_le {a b : ℕ} (ha : 0 < a) (hab : 2 * a ≤ b) :
    (1 / 2 : ℝ) ≤ harmZ (Finset.Ioc a b) := by
  have hsub : Finset.Ioc a (2 * a) ⊆ Finset.Ioc a b := Finset.Ioc_subset_Ioc_right hab
  have h1 : harmZ (Finset.Ioc a (2 * a)) ≤ harmZ (Finset.Ioc a b) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : (1 / 2 : ℝ) ≤ harmZ (Finset.Ioc a (2 * a)) := by
    unfold harmZ
    have hterm : ∀ n ∈ Finset.Ioc a (2 * a), (1 : ℝ) / (2 * (a : ℝ)) ≤ (1 : ℝ) / (n : ℝ) := by
      intro n hn
      have hn' := Finset.mem_Ioc.mp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact one_div_le_one_div_of_le hn_pos (by exact_mod_cast hn'.2)
    have hcard : (Finset.Ioc a (2 * a)).card = a := by rw [Nat.card_Ioc]; omega
    calc
      (1 / 2 : ℝ) = (a : ℝ) * ((1 : ℝ) / (2 * (a : ℝ))) := by
            have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
            field_simp [haR]
      _ = ∑ _n ∈ Finset.Ioc a (2 * a), (1 : ℝ) / (2 * (a : ℝ)) := by
            simp [hcard]
      _ ≤ ∑ n ∈ Finset.Ioc a (2 * a), (1 : ℝ) / (n : ℝ) := Finset.sum_le_sum hterm
  linarith

/-- Every `n ∈ (a, b]` with `firstPassage Tcl x n = none` has `A_K / 2^K ≥ x / (b + 2^K)`. -/
lemma cemetery_implies_word_slope_ge (x K n : ℕ) (hnone : firstPassage Tcl x n = none) :
    2 ^ K * x ≤ (clWordAff (clParityWord n K)).1 * (n + 2 ^ K) := by
  have hgt : x < Tcl^[K] n := by
    by_contra hle
    push_neg at hle
    have hreach : reaches Tcl x n := ⟨K, hle⟩
    unfold firstPassage at hnone
    simp [hreach] at hnone
  have hcorr := clWordAff_correct n K
  dsimp only at hcorr
  have hBle := clWordAff_B_le (clParityWord n K)
  rw [clParityWord_length] at hBle
  have hmul : 2 ^ K * x ≤ 2 ^ K * Tcl^[K] n := Nat.mul_le_mul_left _ hgt.le
  have h2K_pos : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
  have hle : (clWordAff (clParityWord n K)).1 * (2 ^ K - 1) ≤ (clWordAff (clParityWord n K)).1 * 2 ^ K :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith

/-- **Lemma 1.1(1) — Uniform exponential cemetery tail for any interval `(a, b] ⊆ [x^α, x^(α³)]`:**
    Proves `harmCemeteryProb (Nat.floor x) (Finset.Ioc a b) ≤ 10 * x ^ (-(1 / 250 : ℝ))`
    for all sufficiently large `x`. -/
theorem cl_cemetery_tail_interval :
    ∃ x₀ : ℝ, 4 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ a b : ℕ,
        Nat.floor (x ^ clAlpha) ≤ a → 2 * a ≤ b → b ≤ Nat.floor (x ^ (clAlpha ^ 3)) →
        harmCemeteryProb (Nat.floor x) (Finset.Ioc a b) ≤ 10 * x ^ (-(1 / 250 : ℝ)) := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have h2pow_bound : ∀ x : ℝ, 4 ≤ x →
      (2 : ℝ) ^ (Nat.floor (Real.log x / 4)) ≤ x ^ ((1 / 4 : ℝ)) := by
    intro x hx
    have hxpos : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x / 4 := by
      have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      linarith
    have hK_le : (Nat.floor (Real.log x / 4) : ℝ) ≤ Real.log x / 4 := Nat.floor_le hlog_nn
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    calc
      (2 : ℝ) ^ (Nat.floor (Real.log x / 4))
          = Real.exp ((Nat.floor (Real.log x / 4) : ℝ) * Real.log 2) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      _ ≤ Real.exp (Real.log x * (1 / 4 : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have h1 : (Nat.floor (Real.log x / 4) : ℝ) * Real.log 2 ≤ (Real.log x / 4) * 1 :=
                mul_le_mul hK_le hlog2_le1 (Real.log_nonneg (by norm_num)) hlog_nn
              linarith
      _ = x ^ (1 / 4 : ℝ) := (Real.rpow_def_of_pos hxpos (1 / 4)).symm
  -- Choose `x₀ := Real.exp 100` (so `log x ≥ 100`, `x ≥ 4`, `x^α ≥ 2`, `2^K ≤ x^(1/4) ≤ x^(α^3)`).
  refine ⟨Real.exp 100, ?_, ?_⟩
  · have h1 : (4 : ℝ) ≤ 100 + 1 := by norm_num
    exact le_trans h1 (Real.add_one_le_exp 100)
  · intro x hx a b ha_lo hab hb_hi
    have hx_ge4 : 4 ≤ x := le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 100 + 1) (Real.add_one_le_exp 100)) hx
    have hx_pos : 0 < x := by linarith
    have hlogx : 100 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 100) hx
      rwa [Real.log_exp] at this
    set K : ℕ := Nat.floor (Real.log x / 4)
    have hK_ge : (Real.log x / 4) - 1 < (K : ℝ) := by
      have := Nat.lt_floor_add_one (Real.log x / 4)
      linarith
    have hK_pos : 1 ≤ K := by
      have : (24 : ℝ) < (K : ℝ) := by linarith
      have : 24 < K := by exact_mod_cast this
      omega
    have h2K_le : (2 : ℝ) ^ K ≤ x ^ (1 / 4 : ℝ) := h2pow_bound x hx_ge4
    have hxα_ge4 : 4 ≤ x ^ clAlpha := by
      have h1 : x ^ (1 : ℝ) ≤ x ^ clAlpha :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold clAlpha; norm_num)
      rw [Real.rpow_one] at h1; linarith
    have ha_pos : 0 < a := by
      have hfl : 4 ≤ Nat.floor (x ^ clAlpha) := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hxα_ge4)
      omega
    have ha_ge : x ^ clAlpha / 2 ≤ (a : ℝ) := by
      have h1 : x ^ clAlpha - 1 < (Nat.floor (x ^ clAlpha) : ℝ) := by
        have := Nat.lt_floor_add_one (x ^ clAlpha); linarith
      have h2 : (Nat.floor (x ^ clAlpha) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_lo
      linarith
    have hZ_ge : (1 / 2 : ℝ) ≤ harmZ (Finset.Ioc a b) := harmZ_ge_half_of_two_mul_le ha_pos hab
    have hZ_pos : 0 < harmZ (Finset.Ioc a b) := by linarith
    -- Partition cemetery elements in `Finset.Ioc a b` by their residue `r : Fin (2^K)`!
    -- For each `r : Fin (2^K)`, every `n` with `n % 2^K = r.1` has `clParityWord n K = clParityWord r.1 K`.
    set E_cem : Finset ℕ := (Finset.Ioc a b).filter (fun n => firstPassage Tcl (Nat.floor x) n = none)
    set goodR : Finset (Fin (2 ^ K)) :=
      Finset.univ.filter (fun r : Fin (2 ^ K) =>
        2 ^ K * Nat.floor x ≤ (clWordAff (clParityWord r.1 K)).1 * (b + 2 ^ K))
    have hcover : E_cem ⊆ goodR.biUnion (fun r => (Finset.Ioc a b).filter (fun n => n % 2 ^ K = r.1)) := by
      intro n hn
      simp only [E_cem, Finset.mem_filter] at hn
      rw [Finset.mem_biUnion]
      refine ⟨⟨n % 2 ^ K, Nat.mod_lt n (by positivity)⟩, ?_, ?_⟩
      · simp only [goodR, Finset.mem_filter, Finset.mem_univ, true_and]
        have hpw : clParityWord n K = clParityWord (n % 2 ^ K) K := by
          have hdm : n = n % 2 ^ K + 2 ^ K * (n / 2 ^ K) := (Nat.mod_add_div n (2 ^ K)).symm
          conv_lhs => rw [hdm]
          exact clParityWord_add_two_pow (n % 2 ^ K) K (n / 2 ^ K)
        have hslope := cemetery_implies_word_slope_ge (Nat.floor x) K n hn.2
        rw [hpw] at hslope
        have hnb : n ≤ b := (Finset.mem_Ioc.mp hn.1).2
        exact le_trans hslope (Nat.mul_le_mul_left _ (by omega))
      · simp [hn.1]
    have hsum_cem :
        ∑ n ∈ E_cem, (1 : ℝ) / (n : ℝ) ≤
          ∑ r ∈ goodR, ((1 / (2 : ℝ) ^ K) * harmZ (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ)) := by
      calc
        ∑ n ∈ E_cem, (1 : ℝ) / (n : ℝ)
            ≤ ∑ n ∈ goodR.biUnion (fun r => (Finset.Ioc a b).filter (fun n => n % 2 ^ K = r.1)),
                (1 : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
        _ ≤ ∑ r ∈ goodR, ∑ n ∈ (Finset.Ioc a b).filter (fun n => n % 2 ^ K = r.1), (1 : ℝ) / (n : ℝ) := by
              classical
              induction goodR using Finset.induction_on with
              | empty => simp
              | insert r s hrs ih =>
                  rw [Finset.biUnion_insert, Finset.sum_insert hrs]
                  have hunion := Finset.sum_union_inter
                    (s₁ := (Finset.Ioc a b).filter (fun n => n % 2 ^ K = r.1))
                    (s₂ := s.biUnion (fun r => (Finset.Ioc a b).filter (fun n => n % 2 ^ K = r.1)))
                    (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
                  have hinter_nonneg : 0 ≤ ∑ n ∈ ((Finset.Ioc a b).filter (fun n => n % 2 ^ K = r.1)) ∩
                      (s.biUnion (fun r => (Finset.Ioc a b).filter (fun n => n % 2 ^ K = r.1))),
                      (1 : ℝ) / (n : ℝ) :=
                    Finset.sum_nonneg (fun _ _ => by positivity)
                  linarith
        _ ≤ ∑ r ∈ goodR, ((1 / (2 : ℝ) ^ K) * harmZ (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ)) :=
              Finset.sum_le_sum (fun r _ => by
                simpa [Nat.cast_pow, Nat.cast_ofNat] using harmSum_modEq_le a b (2 ^ K) r.1 ha_pos (by positivity))
    -- Divide by `harmZ (Ioc a b)`:
    -- `harmCemeteryProb ≤ (goodR.card / 2^K) + (2^K / (a * harmZ))`!
    have hprob_le :
        harmCemeteryProb (Nat.floor x) (Finset.Ioc a b) ≤
          (goodR.card : ℝ) / (2 : ℝ) ^ K + (2 : ℝ) ^ K / ((a : ℝ) * harmZ (Finset.Ioc a b)) := by
      unfold harmCemeteryProb harmProb
      have hcard_le : (goodR.card : ℝ) ≤ (2 : ℝ) ^ K := by
        have h1 : goodR.card ≤ Fintype.card (Fin (2 ^ K)) := Finset.card_le_univ _
        simpa using (Nat.cast_le (α := ℝ)).mpr h1
      have hsum_cem' :
          ∑ n ∈ @Finset.filter ℕ (fun n => firstPassage Tcl (Nat.floor x) n = none)
              (Classical.decPred _) (Finset.Ioc a b), (1 : ℝ) / (n : ℝ) ≤
            (goodR.card : ℝ) * ((1 / (2 : ℝ) ^ K) * harmZ (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ)) := by
        have heq_f :
            ∑ n ∈ @Finset.filter ℕ (fun n => firstPassage Tcl (Nat.floor x) n = none)
                (Classical.decPred _) (Finset.Ioc a b), (1 : ℝ) / (n : ℝ) =
              ∑ n ∈ E_cem, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_congr (by ext n; simp [E_cem]) (fun _ _ => rfl)
        rw [heq_f]
        calc
          ∑ n ∈ E_cem, (1 : ℝ) / (n : ℝ)
              ≤ ∑ _r ∈ goodR, ((1 / (2 : ℝ) ^ K) * harmZ (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ)) :=
                hsum_cem
          _ = (goodR.card : ℝ) * ((1 / (2 : ℝ) ^ K) * harmZ (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (∑ n ∈ @Finset.filter ℕ (fun n => firstPassage Tcl (Nat.floor x) n = none)
            (Classical.decPred _) (Finset.Ioc a b), (1 : ℝ) / (n : ℝ)) /
            harmZ (Finset.Ioc a b)
            ≤ ((goodR.card : ℝ) * ((1 / (2 : ℝ) ^ K) * harmZ (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ))) /
                harmZ (Finset.Ioc a b) :=
              div_le_div_of_nonneg_right hsum_cem' hZ_pos.le
        _ = (goodR.card : ℝ) / (2 : ℝ) ^ K + (goodR.card : ℝ) / ((a : ℝ) * harmZ (Finset.Ioc a b)) := by
              field_simp [hZ_pos.ne', (by positivity : (2 : ℝ) ^ K ≠ 0), (by exact_mod_cast ha_pos.ne' : (a : ℝ) ≠ 0)]
        _ ≤ (goodR.card : ℝ) / (2 : ℝ) ^ K + (2 : ℝ) ^ K / ((a : ℝ) * harmZ (Finset.Ioc a b)) := by
              gcongr
    -- Bound `(goodR.card : ℝ) / 2^K` via injectivity of `r ↦ clParityWord r.1 K` on `Fin (2^K)` + Markov + `cl_word_fractional_moment_le K`.
    have hpw_inj : Function.Injective (fun r : Fin (2 ^ K) => fun i : Fin K => (clParityWord r.1 K).get ⟨i.1, by rw [clParityWord_length]; exact i.2⟩) := by
      intro r₁ r₂ heq
      have hlist : clParityWord r₁.1 K = clParityWord r₂.1 K := by
        apply List.ext_get (by simp [clParityWord_length])
        intro i h1 h2
        have h := congrFun heq ⟨i, by rw [clParityWord_length] at h1; exact h1⟩
        exact h
      have hc1 := clWordAff_correct r₁.1 K
      have hc2 := clWordAff_correct r₂.1 K
      rw [hlist] at hc1
      set A := (clWordAff (clParityWord r₂.1 K)).1
      set B := (clWordAff (clParityWord r₂.1 K)).2
      have hcop : Nat.Coprime A (2 ^ K) :=
        (Nat.coprime_two_right.mpr (clWordAff_A_odd _)).pow_right K
      have hmod : r₁.1 ≡ r₂.1 [MOD 2 ^ K] := by
        have h1 : (A * r₁.1 + B) % 2 ^ K = 0 := by rw [← hc1]; simp
        have h2 : (A * r₂.1 + B) % 2 ^ K = 0 := by rw [← hc2]; simp
        have hmul : A * r₁.1 ≡ A * r₂.1 [MOD 2 ^ K] :=
          Nat.ModEq.add_right_cancel' B (by rw [Nat.ModEq, h1, h2])
        exact Nat.ModEq.cancel_left_of_coprime hcop.symm hmul
      exact Fin.ext (by
        rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hmod
        exact hmod)
    have hgood_bound :
        (goodR.card : ℝ) / (2 : ℝ) ^ K ≤
          Real.sqrt (2 * x ^ (clAlpha ^ 3) / (x / 2)) * (966 / 1000 : ℝ) ^ K := by
      -- Map `goodR` into `Fin K → Bool` via `hpw_inj`!
      set W_good : Finset (Fin K → Bool) :=
        Finset.univ.filter (fun w : Fin K → Bool =>
          2 ^ K * Nat.floor x ≤ (clWordAff (List.ofFn w)).1 * (b + 2 ^ K))
      have hcard_le : goodR.card ≤ W_good.card := by
        refine Finset.card_le_card_of_injOn
          (fun r : Fin (2 ^ K) => fun i : Fin K => (clParityWord r.1 K).get ⟨i.1, by rw [clParityWord_length]; exact i.2⟩)
          ?_ (fun r₁ _ r₂ _ h => hpw_inj h)
        intro r hr
        simp only [Finset.mem_coe, goodR, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [Finset.mem_coe, W_good, Finset.mem_filter, Finset.mem_univ, true_and]
        have hofFn : List.ofFn (fun i : Fin K => (clParityWord r.1 K).get ⟨i.1, by rw [clParityWord_length]; exact i.2⟩) =
            clParityWord r.1 K := by
          apply List.ext_get (by simp [clParityWord_length])
          intro i h1 h2; simp
        rwa [hofFn]
      have hfl_ge : x / 2 ≤ (Nat.floor x : ℝ) := by
        have := Nat.lt_floor_add_one x; linarith
      have hb2K_le : (b : ℝ) + (2 : ℝ) ^ K ≤ 2 * x ^ (clAlpha ^ 3) := by
        have hb_le : (b : ℝ) ≤ x ^ (clAlpha ^ 3) :=
          le_trans (by exact_mod_cast hb_hi) (Nat.floor_le (by positivity))
        have h14_le : x ^ (1 / 4 : ℝ) ≤ x ^ (clAlpha ^ 3) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold clAlpha; norm_num)
        linarith
      have hmarkov : (W_good.card : ℝ) / (2 : ℝ) ^ K ≤
          Real.sqrt (2 * x ^ (clAlpha ^ 3) / (x / 2)) *
            clWordExpect K (fun w => Real.sqrt (((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ K)) := by
        unfold clWordExpect
        rw [div_eq_mul_inv, mul_comm, ← one_div, mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Finset.mul_sum]
        have hcard_eq : (W_good.card : ℝ) = ∑ w : Fin K → Bool, if w ∈ W_good then (1 : ℝ) else 0 := by
          rw [Finset.sum_boole]; simp
        rw [hcard_eq]
        refine Finset.sum_le_sum (fun w _ => ?_)
        by_cases hw : w ∈ W_good
        · simp only [hw, ↓reduceIte]
          simp only [W_good, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have hwR : (2 : ℝ) ^ K * (Nat.floor x : ℝ) ≤
              ((clWordAff (List.ofFn w)).1 : ℝ) * ((b : ℝ) + (2 : ℝ) ^ K) := by
            exact_mod_cast hw
          have hratio : (x / 2) / (2 * x ^ (clAlpha ^ 3)) ≤
              ((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ K := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : (x / 2) * (2 : ℝ) ^ K ≤ (Nat.floor x : ℝ) * (2 : ℝ) ^ K :=
              mul_le_mul_of_nonneg_right hfl_ge (by positivity)
            have h2 : ((clWordAff (List.ofFn w)).1 : ℝ) * ((b : ℝ) + (2 : ℝ) ^ K) ≤
                ((clWordAff (List.ofFn w)).1 : ℝ) * (2 * x ^ (clAlpha ^ 3)) :=
              mul_le_mul_of_nonneg_left hb2K_le (by positivity)
            linarith
          have hsq := Real.sqrt_le_sqrt hratio
          have hprod1 : Real.sqrt (2 * x ^ (clAlpha ^ 3) / (x / 2)) *
              Real.sqrt ((x / 2) / (2 * x ^ (clAlpha ^ 3))) = 1 := by
            rw [← Real.sqrt_mul (by positivity)]
            have h1 : (2 * x ^ (clAlpha ^ 3) / (x / 2)) * ((x / 2) / (2 * x ^ (clAlpha ^ 3))) = 1 := by
              field_simp [(by positivity : (2 : ℝ) * x ^ (clAlpha ^ 3) ≠ 0), (by positivity : x / 2 ≠ 0)]
            rw [h1, Real.sqrt_one]
          nlinarith [Real.sqrt_nonneg (2 * x ^ (clAlpha ^ 3) / (x / 2)), hsq, hprod1]
        · simp only [hw, ↓reduceIte]; positivity
      calc
        (goodR.card : ℝ) / (2 : ℝ) ^ K
            ≤ (W_good.card : ℝ) / (2 : ℝ) ^ K :=
              div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
        _ ≤ Real.sqrt (2 * x ^ (clAlpha ^ 3) / (x / 2)) *
              clWordExpect K (fun w => Real.sqrt (((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ K)) := hmarkov
        _ ≤ Real.sqrt (2 * x ^ (clAlpha ^ 3) / (x / 2)) * (966 / 1000 : ℝ) ^ K :=
              mul_le_mul_of_nonneg_left (cl_word_fractional_moment_le K) (Real.sqrt_nonneg _)
    -- Combine both terms numerically!
    -- Term 1: `√(4 * x^(α^3 - 1)) * (966/1000)^K ≤ 2 * x^((α^3 - 1)/2) * 2^(-0.049 * K) ≤ 4 * x^(-1/200)`
    have hterm1 : Real.sqrt (2 * x ^ (clAlpha ^ 3) / (x / 2)) * (966 / 1000 : ℝ) ^ K ≤
        5 * x ^ (-(1 / 250 : ℝ)) := by
      have hsq_eq : Real.sqrt (2 * x ^ (clAlpha ^ 3) / (x / 2)) = 2 * x ^ ((clAlpha ^ 3 - 1) / 2) := by
        have h1 : 2 * x ^ (clAlpha ^ 3) / (x / 2) = 4 * x ^ (clAlpha ^ 3 - 1) := by
          rw [Real.rpow_sub hx_pos, Real.rpow_one]; ring
        rw [h1, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,
          Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
        congr 2; ring
      rw [hsq_eq]
      have hlamK : (966 / 1000 : ℝ) ^ K ≤ 2 * x ^ (-(6 / 1000 : ℝ)) := by
        have h1 : (966 / 1000 : ℝ) ^ K ≤ (2 : ℝ) ^ (-(49 / 1000 : ℝ) * (K : ℝ)) := by
          calc
            (966 / 1000 : ℝ) ^ K ≤ ((2 : ℝ) ^ (-(49 / 1000 : ℝ))) ^ K :=
              pow_le_pow_left₀ (by norm_num) cl_lambda_le_two_rpow K
            _ = (2 : ℝ) ^ (-(49 / 1000 : ℝ) * (K : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have h2 : (2 : ℝ) ^ (-(49 / 1000 : ℝ) * (K : ℝ)) ≤
            (2 : ℝ) ^ (49 / 1000 : ℝ) * x ^ (-(49 / 1000 : ℝ) * (Real.log 2 / 4)) := by
          have hexp : -(49 / 1000 : ℝ) * (K : ℝ) ≤ (49 / 1000 : ℝ) - (49 / 1000 : ℝ) * (Real.log x / 4) := by
            linarith
          calc
            (2 : ℝ) ^ (-(49 / 1000 : ℝ) * (K : ℝ))
                ≤ (2 : ℝ) ^ ((49 / 1000 : ℝ) + -(49 / 1000 : ℝ) * (Real.log x / 4)) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = (2 : ℝ) ^ (49 / 1000 : ℝ) * (2 : ℝ) ^ (-(49 / 1000 : ℝ) * (Real.log x / 4)) :=
                  Real.rpow_add (by norm_num) _ _
            _ = (2 : ℝ) ^ (49 / 1000 : ℝ) * x ^ (-(49 / 1000 : ℝ) * (Real.log 2 / 4)) := by
                  congr 1
                  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hx_pos]
                  congr 1; ring
        have h2c : (2 : ℝ) ^ (49 / 1000 : ℝ) ≤ 2 := by
          calc
            (2 : ℝ) ^ (49 / 1000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have hxpow : x ^ (-(49 / 1000 : ℝ) * (Real.log 2 / 4)) ≤ x ^ (-(6 / 1000 : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          linarith
        calc
          (966 / 1000 : ℝ) ^ K ≤ (2 : ℝ) ^ (49 / 1000 : ℝ) * x ^ (-(49 / 1000 : ℝ) * (Real.log 2 / 4)) :=
            le_trans h1 h2
          _ ≤ 2 * x ^ (-(6 / 1000 : ℝ)) :=
            mul_le_mul h2c hxpow (by positivity) (by norm_num)
      calc
        2 * x ^ ((clAlpha ^ 3 - 1) / 2) * (966 / 1000 : ℝ) ^ K
            ≤ 2 * x ^ ((clAlpha ^ 3 - 1) / 2) * (2 * x ^ (-(6 / 1000 : ℝ))) :=
              mul_le_mul_of_nonneg_left hlamK (by positivity)
        _ = 4 * x ^ ((clAlpha ^ 3 - 1) / 2 + -(6 / 1000 : ℝ)) := by
              rw [Real.rpow_add hx_pos]; ring
        _ ≤ 4 * x ^ (-(1 / 250 : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply Real.rpow_le_rpow_of_exponent_le (by linarith)
              unfold clAlpha; norm_num
        _ ≤ 5 * x ^ (-(1 / 250 : ℝ)) := by linarith [Real.rpow_pos_of_pos hx_pos (-(1 / 250 : ℝ))]
    -- Term 2: `2^K / (a * harmZ) ≤ x^(1/4) / ((x^α / 2) * (1/2)) = 4 * x^(1/4 - α) ≤ 5 * x^(-1/250)`
    have hterm2 : (2 : ℝ) ^ K / ((a : ℝ) * harmZ (Finset.Ioc a b)) ≤ 5 * x ^ (-(1 / 250 : ℝ)) := by
      have hden : x ^ clAlpha / 4 ≤ (a : ℝ) * harmZ (Finset.Ioc a b) := by
        nlinarith [ha_ge, hZ_ge]
      calc
        (2 : ℝ) ^ K / ((a : ℝ) * harmZ (Finset.Ioc a b))
            ≤ x ^ (1 / 4 : ℝ) / (x ^ clAlpha / 4) :=
              div_le_div₀ (by positivity) h2K_le (by positivity) hden
        _ = 4 * x ^ ((1 / 4 : ℝ) - clAlpha) := by
              rw [Real.rpow_sub hx_pos]; ring
        _ ≤ 4 * x ^ (-(1 / 250 : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply Real.rpow_le_rpow_of_exponent_le (by linarith)
              unfold clAlpha; norm_num
        _ ≤ 5 * x ^ (-(1 / 250 : ℝ)) := by linarith [Real.rpow_pos_of_pos hx_pos (-(1 / 250 : ℝ))]
    linarith [hprob_le, hgood_bound, hterm1, hterm2]

/-- **Lemma 1.1(1) packaged directly as `hCem` for `ClassicalLadder`:** -/
theorem cl_cemetery_hypothesis :
    ∃ C_cem : ℝ, 0 < C_cem ∧ ∃ c_cem : ℝ, 0 < c_cem ∧ ∃ x₀ : ℝ, 4 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        harmCemeteryProb (Nat.floor x) (wideWin1 x) ≤ C_cem * x ^ (-c_cem) ∧
        harmCemeteryProb (Nat.floor x)
          (Finset.Ioc (Nat.floor (x ^ clAlpha)) (2 * Nat.floor (x ^ clAlpha))) ≤
          C_cem * x ^ (-c_cem) := by
  obtain ⟨x₀, hx₀, hbd⟩ := cl_cemetery_tail_interval
  refine ⟨10, by norm_num, 1 / 250, by norm_num, max x₀ (Real.exp 2000), le_trans hx₀ (le_max_left _ _), ?_⟩
  intro x hx
  have hx₀' : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx_e : Real.exp 2000 ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2000) hx_e
  have hlogx : 2000 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2000) hx_e
    rwa [Real.log_exp] at this
  -- Show `2 * x^α + 2 ≤ x^(α^2)` (since `x^(α^2 - α) = x^(0.001001) ≥ exp(2.002) > 7`!).
  have hgap : 2 * Nat.floor (x ^ clAlpha) ≤ Nat.floor (x ^ (clAlpha ^ 2)) := by
    have hpow : 3 * x ^ clAlpha ≤ x ^ (clAlpha ^ 2) := by
      have hratio : (3 : ℝ) ≤ x ^ (clAlpha ^ 2 - clAlpha) := by
        rw [Real.rpow_def_of_pos hx_pos]
        have h1 : (2 : ℝ) ≤ Real.log x * (clAlpha ^ 2 - clAlpha) := by
          unfold clAlpha; nlinarith
        have h2 : (3 : ℝ) ≤ 2 + 1 := by norm_num
        exact le_trans h2 (le_trans (by linarith) (Real.add_one_le_exp _))
      have hsplit : x ^ (clAlpha ^ 2) = x ^ clAlpha * x ^ (clAlpha ^ 2 - clAlpha) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      rw [hsplit]
      nlinarith [Real.rpow_pos_of_pos hx_pos clAlpha]
    have hfl1 : (Nat.floor (x ^ clAlpha) : ℝ) ≤ x ^ clAlpha := Nat.floor_le (by positivity)
    have hfl2 : x ^ (clAlpha ^ 2) - 1 < (Nat.floor (x ^ (clAlpha ^ 2)) : ℝ) := by
      have := Nat.lt_floor_add_one (x ^ (clAlpha ^ 2)); linarith
    have hxα_ge1 : 1 ≤ x ^ clAlpha := by
      have h1 : (1 : ℝ) ≤ x := by linarith [Real.add_one_le_exp 2000]
      exact Real.one_le_rpow h1 (by unfold clAlpha; norm_num)
    have hR : ((2 * Nat.floor (x ^ clAlpha) : ℕ) : ℝ) < ((Nat.floor (x ^ (clAlpha ^ 2)) + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hlt : 2 * Nat.floor (x ^ clAlpha) < Nat.floor (x ^ (clAlpha ^ 2)) + 1 := by exact_mod_cast hR
    omega
  have hle3 : Nat.floor (x ^ (clAlpha ^ 2)) ≤ Nat.floor (x ^ (clAlpha ^ 3)) := by
    apply Nat.floor_mono
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp 2000])
    unfold clAlpha; norm_num
  constructor
  · exact hbd x hx₀' (Nat.floor (x ^ clAlpha)) (Nat.floor (x ^ (clAlpha ^ 2))) le_rfl hgap hle3
  · exact hbd x hx₀' (Nat.floor (x ^ clAlpha)) (2 * Nat.floor (x ^ clAlpha)) le_rfl le_rfl (le_trans hgap hle3)

/-! ## 3. Lemma 1.1(2)–(3): Exact Inverse-Affine vs. Ideal Product Comparison -/

/-- Exact inverse-affine past value `v_k(y)` along a reverse parity word `w` (newest-first). -/
noncomputable def clInvVal (y : ℝ) : List Bool → ℝ
  | [] => y
  | false :: w => 2 * clInvVal y w
  | true :: w => (2 * clInvVal y w - 1) / 3

/-- Ideal product approximation `g_k(y) = y * 2^|w| / 3^{|w|_1}`. -/
noncomputable def clIdealVal (y : ℝ) : List Bool → ℝ
  | [] => y
  | false :: w => 2 * clIdealVal y w
  | true :: w => (2 / 3 : ℝ) * clIdealVal y w

lemma clIdealVal_pos {y : ℝ} (hy : 0 < y) (w : List Bool) : 0 < clIdealVal y w := by
  induction w with
  | nil => exact hy
  | cons b w ih => cases b <;> simp [clIdealVal] <;> positivity

/-- Unconditional upper bound `v_k(y) ≤ g_k(y)` for all `y` and all words `w`. -/
theorem clInvVal_le_clIdealVal (y : ℝ) (w : List Bool) :
    clInvVal y w ≤ clIdealVal y w := by
  induction w with
  | nil => exact le_rfl
  | cons b w ih =>
    cases b <;> simp [clInvVal, clIdealVal] <;> linarith

/-- **Lemma 1.1(3) exact ratio error:** if `y > 0` and every intermediate ideal value satisfies
    `x ≤ clIdealVal y w'`, then `clIdealVal y w * (1 - w.length / (2 * x)) ≤ clInvVal y w`. -/
theorem clIdealVal_sub_clInvVal_le {y x : ℝ} (hy : 0 < y) (hx : 0 < x) (w : List Bool)
    (hsurv : ∀ i < w.length, x ≤ clIdealVal y (w.drop (w.length - i))) :
    clIdealVal y w - clInvVal y w ≤ clIdealVal y w * ((w.length : ℝ) / (2 * x)) := by
  induction w with
  | nil => simp [clInvVal, clIdealVal]
  | cons b w ih =>
    have hsurv_tail : ∀ i < w.length, x ≤ clIdealVal y (w.drop (w.length - i)) := by
      intro i hi
      have h := hsurv i (by simp; omega)
      have hdrop : (b :: w).drop ((b :: w).length - i) = w.drop (w.length - i) := by
        simp only [List.length_cons]
        rw [show w.length + 1 - i = (w.length - i) + 1 by omega, List.drop_succ_cons]
      rwa [hdrop] at h
    have ih' := ih hsurv_tail
    have hlast : x ≤ clIdealVal y w := by
      have h := hsurv w.length (by simp)
      have hdrop : (b :: w).drop ((b :: w).length - w.length) = w := by simp
      rwa [hdrop] at h
    have hg_pos : 0 < clIdealVal y w := clIdealVal_pos hy w
    cases b
    · simp only [clInvVal, clIdealVal, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [add_div, mul_add]
      have hnonneg : 0 ≤ 2 * clIdealVal y w * (1 / (2 * x)) := by positivity
      linarith
    · simp only [clInvVal, clIdealVal, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [add_div, mul_add]
      have hinv : (1 : ℝ) / 3 ≤ (2 / 3 : ℝ) * clIdealVal y w * (1 / (2 * x)) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        nlinarith
      linarith

end ClassicalNaturalDensity
