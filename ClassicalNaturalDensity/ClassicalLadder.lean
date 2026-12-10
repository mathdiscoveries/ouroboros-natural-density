/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalTransport
public import OuroborosNaturalDensity.Stage4Ladder

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 4: Orbit Minimum, Moving-Origin Harmonic Ladder, and Natural Density One

Pure-kernel Lean 4 formalization (standard Lean axioms only) of Section 4 (and the Section 3
coarse occupation bound `C₁ < 42`) of `classical-stages-3-4-transport-density.md`:
1. Exact orbit minimum `colMin n` (including `k = 0`, i.e. `n` itself) and equivalence
   `colMin n ≤ Y ↔ reaches Tcl Y n`.
2. Exact harmonic first-passage pushforward and telescoping inequality via
   `Stage4Ladder.firstPassage_comp_le`.
3. **Moving-origin harmonic ladder (`cl_natural_density_of_wide_narrow_comparison`):**
   upgrades the Section 1–3 cemetery, wide-vs-wide TV, and narrow-to-wide bounds to full
   **natural density one** (`Filter.Tendsto` along all `N : ℕ`) for every `f : ℕ → ℝ` with
   `Filter.Tendsto f Filter.atTop Filter.atTop`.
4. **Section 3 coarse occupation bound (`cl_narrow_occupation_sum_lt_42`):**
   `1 + ∑_{r = 1}^M √2 * (966 / 1000)^r < 42` for all `M : ℕ`.
-/

/-! ## 1. Exact Orbit Minimum `colMin` -/

/-- Exact minimum of the full forward Classical Collatz (`Tcl`) orbit of `n`, including `n` itself
    (`k = 0`). -/
noncomputable def colMin (n : ℕ) : ℕ :=
  sInf { y : ℕ | ∃ k : ℕ, Tcl^[k] n = y }

lemma colMin_set_nonempty (n : ℕ) : { y : ℕ | ∃ k : ℕ, Tcl^[k] n = y }.Nonempty :=
  ⟨n, 0, rfl⟩

lemma colMin_le_iterate (n k : ℕ) : colMin n ≤ Tcl^[k] n :=
  Nat.sInf_le ⟨k, rfl⟩

lemma colMin_le_self (n : ℕ) : colMin n ≤ n :=
  colMin_le_iterate n 0

lemma colMin_mem (n : ℕ) : ∃ k : ℕ, Tcl^[k] n = colMin n :=
  Nat.sInf_mem (colMin_set_nonempty n)

/-- Exact equivalence between `colMin n ≤ Y` and `reaches Tcl Y n`. -/
theorem colMin_le_iff_reaches (Y n : ℕ) : colMin n ≤ Y ↔ reaches Tcl Y n := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := colMin_mem n
    exact ⟨k, hk.symm ▸ h⟩
  · rintro ⟨k, hk⟩
    exact le_trans (colMin_le_iterate n k) hk

/-! ## 2. Harmonic Measure & First-Passage Telescoping -/

/-- Harmonic normalizer `Z_J = ∑_{n ∈ J} 1 / n`. -/
noncomputable def harmZ (J : Finset ℕ) : ℝ :=
  ∑ n ∈ J, (1 : ℝ) / (n : ℝ)

/-- Normalized harmonic probability `H_J(P) = (∑_{n ∈ J, P n} 1 / n) / Z_J`. -/
noncomputable def harmProb (J : Finset ℕ) (P : ℕ → Prop) : ℝ :=
  letI := Classical.decPred P
  (∑ n ∈ J.filter P, (1 : ℝ) / (n : ℝ)) / harmZ J

/-- First-passage pushforward probability `Pr(P_x(H_J) ∈ B)` for `B : Finset ℕ`. -/
noncomputable def harmFirstPassageProb (x : ℕ) (J B : Finset ℕ) : ℝ :=
  harmProb J (fun n => match firstPassage Tcl x n with | some y => y ∈ B | none => False)

/-- First-passage cemetery probability `Pr(P_x(H_J) = ∂)`. -/
noncomputable def harmCemeteryProb (x : ℕ) (J : Finset ℕ) : ℝ :=
  harmProb J (fun n => firstPassage Tcl x n = none)

lemma harmZ_nonneg (J : Finset ℕ) : 0 ≤ harmZ J :=
  Finset.sum_nonneg (fun n _ => by positivity)

lemma harmProb_nonneg (J : Finset ℕ) (P : ℕ → Prop) :
    0 ≤ harmProb J P :=
  div_nonneg (Finset.sum_nonneg (fun n _ => by positivity)) (harmZ_nonneg J)

lemma harmProb_mono (J : Finset ℕ) {P Q : ℕ → Prop}
    (h : ∀ n ∈ J, P n → Q n) :
    harmProb J P ≤ harmProb J Q := by
  unfold harmProb
  apply div_le_div_of_nonneg_right _ (harmZ_nonneg J)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, h n hn.1 hn.2⟩

/-- Canonical `Finset` of landing values `y ≤ x` that never reach `≤ Y`. -/
noncomputable def missSet (Y x : ℕ) : Finset ℕ :=
  letI := Classical.decPred (fun y : ℕ => ¬ reaches Tcl Y y)
  (Finset.Iic x).filter (fun y => ¬ reaches Tcl Y y)

/-- Exact decomposition of `¬ reaches Tcl Y n` at any intermediate threshold `x ≥ Y`:
    `H_J(¬ reaches Tcl Y) = Pr(P_x(H_J) ∈ missSet Y x) + Pr(P_x(H_J) = ∂)`. -/
theorem harmProb_not_reaches_eq (Y x : ℕ) (hYx : Y ≤ x) (J : Finset ℕ) :
    harmProb J (fun n => ¬ reaches Tcl Y n) =
      harmFirstPassageProb x J (missSet Y x) + harmCemeteryProb x J := by
  unfold harmFirstPassageProb harmCemeteryProb harmProb
  rw [← add_div]
  congr 1
  letI := Classical.decPred (fun n : ℕ => ¬ reaches Tcl Y n)
  letI := Classical.decPred (fun n : ℕ => match firstPassage Tcl x n with
    | some y => y ∈ missSet Y x
    | none => False)
  letI := Classical.decPred (fun n : ℕ => firstPassage Tcl x n = none)
  set S₁ : Finset ℕ := J.filter (fun n => match firstPassage Tcl x n with | some y => y ∈ missSet Y x | none => False)
  set S₂ : Finset ℕ := J.filter (fun n => firstPassage Tcl x n = none)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [S₁, S₂, Finset.mem_filter] at hn₁ hn₂
    rw [hn₂.2] at hn₁
    exact hn₁.2
  have hunion : J.filter (fun n => ¬ reaches Tcl Y n) = S₁ ∪ S₂ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union, S₁, S₂]
    constructor
    · rintro ⟨hnJ, hmiss⟩
      cases hfp : firstPassage Tcl x n with
      | none => exact Or.inr ⟨hnJ, rfl⟩
      | some y =>
        left
        refine ⟨hnJ, ?_⟩
        simp only [missSet, Finset.mem_filter, Finset.mem_Iic]
        refine ⟨firstPassage_le Tcl hfp, ?_⟩
        intro hy_reach
        have hcomp := firstPassage_comp_le Tcl hYx n
        rw [hfp, Option.bind_some] at hcomp
        unfold firstPassage at hcomp
        simp only [hy_reach, ↓reduceDIte] at hcomp
        by_cases hreach : reaches Tcl Y n
        · exact hmiss hreach
        · simp [hreach] at hcomp
    · rintro (⟨hnJ, hhit⟩ | ⟨hnJ, hnone⟩)
      · refine ⟨hnJ, ?_⟩
        cases hfp : firstPassage Tcl x n with
        | none => rw [hfp] at hhit; exact False.elim hhit
        | some y =>
          rw [hfp] at hhit
          simp only [missSet, Finset.mem_filter, Finset.mem_Iic] at hhit
          intro hn_reach
          have hcomp := firstPassage_comp_le Tcl hYx n
          rw [hfp, Option.bind_some] at hcomp
          unfold firstPassage at hcomp
          simp only [hn_reach, ↓reduceDIte] at hcomp
          by_cases hy_reach : reaches Tcl Y y
          · exact hhit.2 hy_reach
          · simp [hy_reach] at hcomp
      · refine ⟨hnJ, ?_⟩
        intro hn_reach
        have hcomp := firstPassage_comp_le Tcl hYx n
        rw [hnone, Option.bind_none] at hcomp
        unfold firstPassage at hcomp
        simp only [hn_reach, ↓reduceDIte] at hcomp
        simp at hcomp
  rw [← Finset.sum_union hdisj]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  exact hunion

/-- **Exact telescoping inequality at threshold `x ≥ Y`:** -/
theorem harmProb_not_reaches_sub_le (Y x : ℕ) (hYx : Y ≤ x) (J₁ J₂ : Finset ℕ) :
    harmProb J₁ (fun n => ¬ reaches Tcl Y n) - harmProb J₂ (fun n => ¬ reaches Tcl Y n) ≤
      |harmFirstPassageProb x J₁ (missSet Y x) - harmFirstPassageProb x J₂ (missSet Y x)| +
      |harmCemeteryProb x J₁ - harmCemeteryProb x J₂| := by
  rw [harmProb_not_reaches_eq Y x hYx J₁, harmProb_not_reaches_eq Y x hYx J₂]
  have h1 := le_abs_self (harmFirstPassageProb x J₁ (missSet Y x) - harmFirstPassageProb x J₂ (missSet Y x))
  have h2 := le_abs_self (harmCemeteryProb x J₁ - harmCemeteryProb x J₂)
  linarith

/-! ## 3. Moving-Origin Harmonic Ladder & Natural Density One (Section 4) -/

/-- Ladder ratio `α = 1001 / 1000`. -/
noncomputable def clAlpha : ℝ := 1001 / 1000

/-- First wide harmonic window `I₀(x) = (⌊x^α⌋, ⌊x^(α²)⌋]`. -/
noncomputable def wideWin1 (x : ℝ) : Finset ℕ :=
  Finset.Ioc (Nat.floor (x ^ clAlpha)) (Nat.floor (x ^ (clAlpha ^ 2)))

/-- Second wide harmonic window `I₁(x) = (⌊x^(α²)⌋, ⌊x^(α³)⌋]`. -/
noncomputable def wideWin2 (x : ℝ) : Finset ℕ :=
  Finset.Ioc (Nat.floor (x ^ (clAlpha ^ 2))) (Nat.floor (x ^ (clAlpha ^ 3)))

/-- Exact window shift identity: `wideWin2 x = wideWin1 (x ^ clAlpha)` for `x > 0`. -/
lemma wideWin2_eq_wideWin1_pow {x : ℝ} (hx : 0 < x) :
    wideWin2 x = wideWin1 (x ^ clAlpha) := by
  unfold wideWin2 wideWin1
  rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le]
  have h2 : clAlpha * clAlpha = clAlpha ^ 2 := by ring
  have h3 : clAlpha * clAlpha ^ 2 = clAlpha ^ 3 := by ring
  rw [h2, h3]

/-- Geometric series bound `∑_{i < j} r^i ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
lemma geom_sum_le_inv_sub (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    ∑ i ∈ Finset.range j, r ^ i ≤ 1 / (1 - r) := by
  rw [geom_sum_eq (ne_of_lt hr1)]
  have hden : 0 < 1 - r := by linarith
  have hnum : r ^ j - 1 = -(1 - r ^ j) := by ring
  have hden2 : r - 1 = -(1 - r) := by ring
  rw [hnum, hden2, neg_div_neg_eq]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 j]) hden.le

/-- **Section 4 Moving-Origin Harmonic Ladder Theorem:**
    Given the Section 1–3 cemetery tail, wide-vs-wide TV bound, and narrow-to-wide comparison,
    the dyadic-shell harmonic probability of missing `[1, Y]` vanishes as `Y → ∞` uniformly in
    large `X`, yielding **natural density one** along ALL `N : ℕ` for EVERY divergent
    `f : ℕ → ℝ` (`Filter.Tendsto f Filter.atTop Filter.atTop`). -/
theorem cl_natural_density_of_wide_narrow_comparison
    (hCem : ∃ C_cem : ℝ, 0 < C_cem ∧ ∃ c_cem : ℝ, 0 < c_cem ∧ ∃ x₀ : ℝ, 4 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        harmCemeteryProb (Nat.floor x) (wideWin1 x) ≤ C_cem * x ^ (-c_cem) ∧
        harmCemeteryProb (Nat.floor x) (Finset.Ioc (Nat.floor (x ^ clAlpha)) (2 * Nat.floor (x ^ clAlpha))) ≤
          C_cem * x ^ (-c_cem))
    (hWideTV : ∃ C_w : ℝ, 0 < C_w ∧ ∃ x₀ : ℝ, 4 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ B : Finset ℕ,
        |harmFirstPassageProb (Nat.floor x) (wideWin1 x) B -
          harmFirstPassageProb (Nat.floor x) (wideWin2 x) B| +
        |harmCemeteryProb (Nat.floor x) (wideWin1 x) -
          harmCemeteryProb (Nat.floor x) (wideWin2 x)| ≤
          C_w * (Real.log x) ^ (-(1 / 3 : ℝ)))
    (hNarrow : ∃ C_n : ℝ, 0 < C_n ∧ ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 4 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ B : Finset ℕ,
        harmFirstPassageProb (Nat.floor x) (Finset.Ioc (Nat.floor (x ^ clAlpha)) (2 * Nat.floor (x ^ clAlpha))) B ≤
          C_n * harmFirstPassageProb (Nat.floor x) (wideWin1 x) B +
          C_err * (Real.log x) ^ (-(1 / 3 : ℝ)))
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∀ ε > 0, ∃ N₀ ≥ 1, ∀ N ≥ N₀,
      letI := Classical.decPred (fun n : ℕ => f n ≤ (colMin n : ℝ))
      (((Finset.Icc 1 N).filter (fun n => f n ≤ (colMin n : ℝ))).card : ℝ) / (N : ℝ) ≤ ε := by
  classical
  obtain ⟨C_cem, hC_cem_pos, c_cem, hc_cem_pos, x₀_c, hx₀_c, hCem_bd⟩ := hCem
  obtain ⟨C_w, hC_w_pos, x₀_w, hx₀_w, hWide_bd⟩ := hWideTV
  obtain ⟨C_n, hC_n_pos, C_err, hC_err_pos, x₀_n, hx₀_n, hNar_bd⟩ := hNarrow
  set x₀ : ℝ := max (max x₀_c x₀_w) x₀_n
  have hx₀_ge4 : 4 ≤ x₀ := le_trans hx₀_c (le_trans (le_max_left _ _) (le_max_left _ _))
  -- Apply `Stage4Ladder.natural_density_zero_of_dyadic_harmonic_vanishing`!
  apply natural_density_zero_of_dyadic_harmonic_vanishing (fun n : ℕ => f n ≤ (colMin n : ℝ))
  intro η hη
  -- Step 1: Choose a large threshold `Y : ℕ` so that all error terms from `Y` are `≤ η`.
  set r_geom : ℝ := clAlpha ^ (-(1 / 3 : ℝ))
  have hα_gt1 : 1 < clAlpha := by unfold clAlpha; norm_num
  have hα_pos : 0 < clAlpha := by linarith
  have hr_pos : 0 < r_geom := Real.rpow_pos_of_pos hα_pos _
  have hr_lt1 : r_geom < 1 := by
    dsimp only [r_geom]
    exact Real.rpow_lt_one_of_one_lt_of_neg hα_gt1 (by norm_num)
  set G_sum : ℝ := 1 / (1 - r_geom)
  have hG_pos : 0 < G_sum := div_pos one_pos (by linarith)
  -- Pick `Y_real ≥ x₀` large enough that:
  -- (a) `C_n * C_cem * Y_real^(-c_cem) ≤ η / 4`
  -- (b) `C_n * C_w * G_sum * (log Y_real)^(-1/3) ≤ η / 4`
  -- (c) `C_err * (log Y_real)^(-1/3) ≤ η / 4`
  -- (d) `C_cem * Y_real^(-c_cem) ≤ η / 4`
  have hlim_pow : Filter.Tendsto (fun y : ℝ => y ^ (-c_cem)) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hc_cem_pos
  have hlim_log : Filter.Tendsto (fun y : ℝ => (Real.log y) ^ (-(1 / 3 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp Real.tendsto_log_atTop
  have hev1 : ∀ᶠ y : ℝ in Filter.atTop, (C_n + 1) * C_cem * y ^ (-c_cem) ≤ η / 2 := by
    have h := (hlim_pow.const_mul ((C_n + 1) * C_cem)).eventually
      (Iic_mem_nhds (by linarith : (C_n + 1) * C_cem * 0 < η / 2))
    exact h
  have hev2 : ∀ᶠ y : ℝ in Filter.atTop, (C_n * C_w * G_sum + C_err) * (Real.log y) ^ (-(1 / 3 : ℝ)) ≤ η / 2 := by
    have h := (hlim_log.const_mul (C_n * C_w * G_sum + C_err)).eventually
      (Iic_mem_nhds (by linarith : (C_n * C_w * G_sum + C_err) * 0 < η / 2))
    exact h
  have hev_all := hev1.and (hev2.and (Filter.eventually_ge_atTop x₀))
  obtain ⟨Y_real, hY1, hY2, hYx₀⟩ := hev_all.exists
  have hY_ge4 : 4 ≤ Y_real := le_trans hx₀_ge4 hYx₀
  -- Choose `Y_top := Nat.ceil (Y_real ^ clAlpha)` and `N_f` so `∀ n ≥ N_f, Y_top < f n`.
  set Y_top : ℕ := Nat.ceil (Y_real ^ clAlpha)
  have hf_ev := hf.eventually (Filter.eventually_ge_atTop ((Y_top : ℝ) + 1))
  rw [Filter.eventually_atTop] at hf_ev
  obtain ⟨N_f, hN_f⟩ := hf_ev
  -- Choose `X₀ := max 1 (max N_f (Nat.ceil (Y_real ^ clAlpha) + 1))`.
  set X₀ : ℕ := max 1 (max N_f (Y_top + 1))
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro X hX
  have hX_pos : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hX_Nf : N_f ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_Ytop : Y_top + 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  -- Define `x := (X : ℝ) ^ (1 / clAlpha)`, so `x ^ clAlpha = X` and `Nat.floor (x ^ clAlpha) = X`!
  set x : ℝ := (X : ℝ) ^ (1 / clAlpha)
  have hX_Rpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hX_Rpos _
  have hx_pow_α : x ^ clAlpha = (X : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_mul hX_Rpos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  have hx_floor : Nat.floor (x ^ clAlpha) = X := by
    rw [hx_pow_α, Nat.floor_natCast]
  have hY_le_x : Y_real ≤ x := by
    have hYα_le_X : Y_real ^ clAlpha ≤ (X : ℝ) := by
      have h1 : Y_real ^ clAlpha ≤ (Y_top : ℝ) := Nat.le_ceil _
      have h2 : (Y_top : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : Y_top ≤ X)
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hYα_le_X (by positivity : (0 : ℝ) ≤ 1 / clAlpha)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have hx_ge_x₀ : x₀ ≤ x := le_trans hYx₀ hY_le_x
  -- Define the ladder depth `j := Nat.floor (Real.log (Real.log x / Real.log Y_real) / Real.log clAlpha)`.
  have hlogY_pos : 0 < Real.log Y_real := Real.log_pos (by linarith)
  have hlogx_ge_logY : Real.log Y_real ≤ Real.log x := Real.log_le_log (by linarith) hY_le_x
  have hratio_ge1 : 1 ≤ Real.log x / Real.log Y_real := (one_le_div hlogY_pos).mpr hlogx_ge_logY
  have hlogα_pos : 0 < Real.log clAlpha := Real.log_pos hα_gt1
  set j : ℕ := Nat.floor (Real.log (Real.log x / Real.log Y_real) / Real.log clAlpha)
  have hj_le : (j : ℝ) ≤ Real.log (Real.log x / Real.log Y_real) / Real.log clAlpha :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) hlogα_pos.le)
  have hj_lt : Real.log (Real.log x / Real.log Y_real) / Real.log clAlpha < (j : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  -- Define ladder rungs `x_r i := x ^ (clAlpha ^ (-(j - i : ℤ)))` for `0 ≤ i ≤ j`.
  let x_r : ℕ → ℝ := fun i => x ^ (clAlpha ^ ((i : ℤ) - (j : ℤ)))
  have hxr_pos : ∀ i, 0 < x_r i := fun i => Real.rpow_pos_of_pos hx_pos _
  have hxr_j : x_r j = x := by simp [x_r]
  have hxr_step : ∀ i, (x_r i) ^ clAlpha = x_r (i + 1) := by
    intro i
    dsimp only [x_r]
    rw [← Real.rpow_mul hx_pos.le, ← zpow_add_one₀ hα_pos.ne']
    congr 2; omega
  have hxr_0_ge_Y : Y_real ≤ x_r 0 := by
    -- `log(x_r 0) = clAlpha^(-j) * log x ≥ log Y_real` because `j ≤ log(log x / log Y) / log α`.
    have hlog_x0 : Real.log Y_real ≤ Real.log (x_r 0) := by
      dsimp only [x_r]
      rw [Real.log_rpow hx_pos]
      have hαj : clAlpha ^ (j : ℝ) ≤ Real.log x / Real.log Y_real := by
        rw [Real.rpow_def_of_pos hα_pos]
        have hmul : Real.log clAlpha * (j : ℝ) ≤ Real.log (Real.log x / Real.log Y_real) := by
          have := (le_div_iff₀ hlogα_pos).mp hj_le
          linarith
        calc
          Real.exp (Real.log clAlpha * (j : ℝ))
              ≤ Real.exp (Real.log (Real.log x / Real.log Y_real)) := Real.exp_le_exp.mpr hmul
          _ = Real.log x / Real.log Y_real := Real.exp_log (by linarith)
      have hzpow : clAlpha ^ (((0 : ℕ) : ℤ) - (j : ℤ)) = (clAlpha ^ (j : ℝ))⁻¹ := by
        rw [Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast, Real.rpow_natCast]
      rw [hzpow]
      have hαj_pos : 0 < clAlpha ^ (j : ℝ) := Real.rpow_pos_of_pos hα_pos _
      rw [inv_mul_eq_div, le_div_iff₀ hαj_pos]
      have := (le_div_iff₀ hlogY_pos).mp hαj
      linarith
    have := Real.exp_le_exp.mpr hlog_x0
    rwa [Real.exp_log (by linarith), Real.exp_log (hxr_pos 0)] at this
  have hxr_0_lt_Yα : x_r 0 < Y_real ^ clAlpha := by
    have hlog_x0 : Real.log (x_r 0) < Real.log (Y_real ^ clAlpha) := by
      dsimp only [x_r]
      rw [Real.log_rpow hx_pos, Real.log_rpow (by linarith : 0 < Y_real)]
      have hαj1 : Real.log x / Real.log Y_real < clAlpha ^ ((j : ℝ) + 1) := by
        rw [Real.rpow_def_of_pos hα_pos]
        have hmul : Real.log (Real.log x / Real.log Y_real) < Real.log clAlpha * ((j : ℝ) + 1) := by
          have := (div_lt_iff₀ hlogα_pos).mp hj_lt
          linarith
        calc
          Real.log x / Real.log Y_real
              = Real.exp (Real.log (Real.log x / Real.log Y_real)) := (Real.exp_log (by linarith)).symm
          _ < Real.exp (Real.log clAlpha * ((j : ℝ) + 1)) := Real.exp_lt_exp.mpr hmul
      have hzpow : clAlpha ^ (((0 : ℕ) : ℤ) - (j : ℤ)) = (clAlpha ^ (j : ℝ))⁻¹ := by
        rw [Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast, Real.rpow_natCast]
      rw [hzpow]
      have hαj_pos : 0 < clAlpha ^ (j : ℝ) := Real.rpow_pos_of_pos hα_pos _
      rw [inv_mul_eq_div, div_lt_iff₀ hαj_pos]
      have hsplit : clAlpha ^ ((j : ℝ) + 1) = clAlpha ^ (j : ℝ) * clAlpha := by
        rw [Real.rpow_add hα_pos, Real.rpow_one]
      rw [hsplit] at hαj1
      have hlt_x := (div_lt_iff₀ hlogY_pos).mp hαj1
      linarith [hlt_x]
    have := Real.exp_lt_exp.mpr hlog_x0
    rwa [Real.exp_log (hxr_pos 0), Real.exp_log (Real.rpow_pos_of_pos (by linarith) _)] at this
  have hxr_mono : ∀ i : ℕ, x_r 0 ≤ x_r i := by
    intro i
    dsimp only [x_r]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
    exact zpow_le_zpow_right₀ hα_gt1.le (by omega)
  -- Telescope `harmProb (wideWin1 (x_r i)) (¬ reaches Tcl Y_0)` from `i = 0` to `i = j`!
  set Y₀ : ℕ := Nat.floor (x_r 0)
  have hY₀_le_xri : ∀ i : ℕ, Y₀ ≤ Nat.floor (x_r i) :=
    fun i => Nat.floor_mono (hxr_mono i)
  have htelescope : ∀ i ≤ j,
      harmProb (wideWin1 (x_r i)) (fun n => ¬ reaches Tcl Y₀ n) ≤
        C_cem * (x_r 0) ^ (-c_cem) +
          ∑ r ∈ Finset.range i, C_w * (Real.log (x_r r)) ^ (-(1 / 3 : ℝ)) := by
    intro i hi
    induction i with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      -- At `i = 0`, `¬ reaches Tcl Y₀ n ↔ firstPassage Tcl Y₀ n = none`!
      have heq_cem : harmProb (wideWin1 (x_r 0)) (fun n => ¬ reaches Tcl Y₀ n) =
          harmCemeteryProb Y₀ (wideWin1 (x_r 0)) := by
        unfold harmCemeteryProb harmProb
        congr 1
        refine Finset.sum_congr (by
          ext n; simp only [Finset.mem_filter, and_congr_right_iff]
          intro _; unfold firstPassage; by_cases h : reaches Tcl Y₀ n <;> simp [h]) (fun _ _ => rfl)
      rw [heq_cem]
      exact (hCem_bd (x_r 0) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hYx₀ hxr_0_ge_Y))).1
    | succ i ih =>
      have ih' := ih (by omega)
      have hstep_sub := harmProb_not_reaches_sub_le Y₀ (Nat.floor (x_r i)) (hY₀_le_xri i)
        (wideWin2 (x_r i)) (wideWin1 (x_r i))
      rw [wideWin2_eq_wideWin1_pow (hxr_pos i), hxr_step i] at hstep_sub
      have hwide_i := hWide_bd (x_r i)
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans hYx₀ (le_trans hxr_0_ge_Y (hxr_mono i))))
        (missSet Y₀ (Nat.floor (x_r i)))
      rw [wideWin2_eq_wideWin1_pow (hxr_pos i), hxr_step i] at hwide_i
      rw [abs_sub_comm (harmFirstPassageProb _ (wideWin1 (x_r i)) _),
        abs_sub_comm (harmCemeteryProb _ (wideWin1 (x_r i)))] at hwide_i
      rw [Finset.sum_range_succ]
      linarith
  have hwide_j := htelescope j le_rfl
  rw [hxr_j] at hwide_j
  -- Bound the geometric sum `∑_{r < j} (log (x_r r))^(-1/3) ≤ G_sum * (log Y_real)^(-1/3)`.
  have hgeom_bd :
      ∑ r ∈ Finset.range j, C_w * (Real.log (x_r r)) ^ (-(1 / 3 : ℝ)) ≤
        C_w * G_sum * (Real.log Y_real) ^ (-(1 / 3 : ℝ)) := by
    have hterm : ∀ r ∈ Finset.range j,
        C_w * (Real.log (x_r r)) ^ (-(1 / 3 : ℝ)) ≤
          C_w * (Real.log Y_real) ^ (-(1 / 3 : ℝ)) * r_geom ^ r := by
      intro r _
      have hlog_eq : Real.log (x_r r) = clAlpha ^ r * Real.log (x_r 0) := by
        dsimp only [x_r]
        rw [Real.log_rpow hx_pos, Real.log_rpow hx_pos]
        have hz : clAlpha ^ ((r : ℤ) - (j : ℤ)) = clAlpha ^ r * clAlpha ^ ((0 : ℤ) - (j : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ hα_pos.ne']
          congr 1; omega
        rw [hz]; ring
      rw [hlog_eq, Real.mul_rpow (pow_nonneg hα_pos.le r) (Real.log_nonneg (by linarith))]
      have hrpow : (clAlpha ^ r) ^ (-(1 / 3 : ℝ)) = r_geom ^ r := by
        dsimp only [r_geom]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hα_pos.le, mul_comm]
      rw [hrpow]
      have hlog0 : (Real.log (x_r 0)) ^ (-(1 / 3 : ℝ)) ≤ (Real.log Y_real) ^ (-(1 / 3 : ℝ)) := by
        have hle := Real.log_le_log (by linarith) hxr_0_ge_Y
        exact Real.rpow_le_rpow_of_nonpos hlogY_pos hle (by norm_num)
      have hnn1 : 0 ≤ C_w * r_geom ^ r := mul_nonneg hC_w_pos.le (pow_nonneg hr_pos.le r)
      nlinarith
    calc
      ∑ r ∈ Finset.range j, C_w * (Real.log (x_r r)) ^ (-(1 / 3 : ℝ))
          ≤ ∑ r ∈ Finset.range j, C_w * (Real.log Y_real) ^ (-(1 / 3 : ℝ)) * r_geom ^ r :=
            Finset.sum_le_sum hterm
      _ = C_w * (Real.log Y_real) ^ (-(1 / 3 : ℝ)) * ∑ r ∈ Finset.range j, r_geom ^ r := by
            rw [← Finset.mul_sum]
      _ ≤ C_w * (Real.log Y_real) ^ (-(1 / 3 : ℝ)) * G_sum :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv_sub r_geom hr_pos.le hr_lt1 j) (by positivity)
      _ = C_w * G_sum * (Real.log Y_real) ^ (-(1 / 3 : ℝ)) := by ring
  -- Final narrow-to-wide step at `x`: `Finset.Ioc X (2 * X)` has `f n ≤ colMin n → ¬ reaches Tcl Y₀ n`!
  have hY₀_le_Ytop : Y₀ ≤ Y_top := Nat.floor_le_ceil _ |>.trans (Nat.ceil_mono hxr_0_lt_Yα.le)
  have hsub_miss :
      (∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => f n ≤ (colMin n : ℝ)), (1 : ℝ) / (n : ℝ)) /
        (∑ n ∈ Finset.Ioc X (2 * X), (1 : ℝ) / (n : ℝ)) ≤
      harmProb (Finset.Ioc X (2 * X)) (fun n => ¬ reaches Tcl Y₀ n) := by
    apply harmProb_mono (Finset.Ioc X (2 * X))
    intro n hn hfn
    have hn_ge_Nf : N_f ≤ n := le_trans hX_Nf (le_of_lt (Finset.mem_Ioc.mp hn).1)
    have hgt : (Y_top : ℝ) + 1 ≤ f n := hN_f n hn_ge_Nf
    intro hreach
    have hcm : colMin n ≤ Y₀ := (colMin_le_iff_reaches Y₀ n).mpr hreach
    have hcmR : (colMin n : ℝ) ≤ (Y_top : ℝ) := by exact_mod_cast le_trans hcm hY₀_le_Ytop
    linarith
  have hY₀_le_x : Y₀ ≤ Nat.floor x := by rw [← hxr_j]; exact hY₀_le_xri j
  have hnar_eq := harmProb_not_reaches_eq Y₀ (Nat.floor x) hY₀_le_x (Finset.Ioc X (2 * X))
  have hnar_bd := hNar_bd x (le_trans (le_max_right _ _) hx_ge_x₀) (missSet Y₀ (Nat.floor x))
  rw [hx_floor] at hnar_bd
  have hcem_nar := (hCem_bd x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx_ge_x₀)).2
  rw [hx_floor] at hcem_nar
  have hfp_le_wide :
      harmFirstPassageProb (Nat.floor x) (wideWin1 x) (missSet Y₀ (Nat.floor x)) ≤
      harmProb (wideWin1 x) (fun n => ¬ reaches Tcl Y₀ n) := by
    rw [harmProb_not_reaches_eq Y₀ (Nat.floor x) hY₀_le_x (wideWin1 x)]
    have hnn : 0 ≤ harmCemeteryProb (Nat.floor x) (wideWin1 x) := harmProb_nonneg _ _
    linarith
  have hx_pow_le : x ^ (-c_cem) ≤ Y_real ^ (-c_cem) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hY_le_x (by linarith)
  have hx0_pow_le : (x_r 0) ^ (-c_cem) ≤ Y_real ^ (-c_cem) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hxr_0_ge_Y (by linarith)
  have hx_log_le : (Real.log x) ^ (-(1 / 3 : ℝ)) ≤ (Real.log Y_real) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hlogY_pos hlogx_ge_logY (by norm_num)
  have hfinal_nar : harmProb (Finset.Ioc X (2 * X)) (fun n => ¬ reaches Tcl Y₀ n) ≤ η := by
    rw [hnar_eq]
    have hA : harmProb (wideWin1 x) (fun n => ¬ reaches Tcl Y₀ n) ≤
        C_cem * Y_real ^ (-c_cem) + C_w * G_sum * (Real.log Y_real) ^ (-(1 / 3 : ℝ)) := by
      have h1 : C_cem * (x_r 0) ^ (-c_cem) ≤ C_cem * Y_real ^ (-c_cem) :=
        mul_le_mul_of_nonneg_left hx0_pow_le hC_cem_pos.le
      linarith [hwide_j, hgeom_bd, h1]
    have h1 : harmFirstPassageProb (Nat.floor x) (Finset.Ioc X (2 * X)) (missSet Y₀ (Nat.floor x)) ≤
        C_n * (C_cem * Y_real ^ (-c_cem) + C_w * G_sum * (Real.log Y_real) ^ (-(1 / 3 : ℝ))) +
        C_err * (Real.log Y_real) ^ (-(1 / 3 : ℝ)) := by
      have h1a : C_n * harmFirstPassageProb (Nat.floor x) (wideWin1 x) (missSet Y₀ (Nat.floor x)) ≤
          C_n * (C_cem * Y_real ^ (-c_cem) + C_w * G_sum * (Real.log Y_real) ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (le_trans hfp_le_wide hA) hC_n_pos.le
      have h1b : C_err * (Real.log x) ^ (-(1 / 3 : ℝ)) ≤ C_err * (Real.log Y_real) ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hx_log_le hC_err_pos.le
      linarith [hnar_bd, h1a, h1b]
    have h2 : harmCemeteryProb (Nat.floor x) (Finset.Ioc X (2 * X)) ≤ C_cem * Y_real ^ (-c_cem) :=
      le_trans hcem_nar (mul_le_mul_of_nonneg_left hx_pow_le hC_cem_pos.le)
    linarith [h1, h2, hY1, hY2]
  exact le_trans hsub_miss hfinal_nar

/-! ## 4. Section 3 Narrow-Shell Coarse Occupation Bound (`C₁ < 42`) -/

/-- **Section 3 narrow-shell coarse occupation bound:**
    For every horizon `M : ℕ`, `1 + ∑_{r = 1}^M √2 * (966 / 1000)^r < 42`
    (combining `cl_barrier_tail_le` with `ClassicalStage12.cl_stage4_C1_lt_42_real`). -/
theorem cl_narrow_occupation_sum_lt_42 (M : ℕ) :
    1 + ∑ r ∈ Finset.Icc 1 M, Real.sqrt 2 * (966 / 1000 : ℝ) ^ r < 42 := by
  have hshift :
      ∑ r ∈ Finset.Icc 1 M, Real.sqrt 2 * (966 / 1000 : ℝ) ^ r =
        Real.sqrt 2 * (966 / 1000 : ℝ) * ∑ k ∈ Finset.range M, (966 / 1000 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr
      exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rw [pow_succ']; ring
  rw [hshift]
  have hgeom := geom_sum_le_inv_sub (966 / 1000 : ℝ) (by norm_num) (by norm_num) M
  have hval : (966 / 1000 : ℝ) * (1 / (1 - 966 / 1000 : ℝ)) = 966 / 34 := by norm_num
  have hle :
      Real.sqrt 2 * (966 / 1000 : ℝ) * ∑ k ∈ Finset.range M, (966 / 1000 : ℝ) ^ k ≤
        Real.sqrt 2 * (966 / 34 : ℝ) := by
    calc
      Real.sqrt 2 * (966 / 1000 : ℝ) * ∑ k ∈ Finset.range M, (966 / 1000 : ℝ) ^ k
          ≤ Real.sqrt 2 * (966 / 1000 : ℝ) * (1 / (1 - 966 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = Real.sqrt 2 * (966 / 34 : ℝ) := by rw [mul_assoc, hval]
  linarith [hle, cl_stage4_C1_lt_42_real]

end ClassicalNaturalDensity
