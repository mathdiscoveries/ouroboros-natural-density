/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosNaturalDensity.Stage4Comparison
public import ClassicalNaturalDensity.ClassicalFourier

@[expose] public section

/-!
# Natural density one of almost-bounded orbits: the four headline statements

This module restates the end-to-end theorems of `OuroborosNaturalDensity`
(decimal Ouroboros maps) and `ClassicalNaturalDensity` (classical `3x + 1`
maps) on four maps written exactly as in the paper, with no auxiliary tables:

* `collatzShortcut n = n / 2` (even `n`), `(3 * n + 1) / 2` (odd `n`);
* `collatzRaw n = n / 2` (even `n`), `3 * n + 1` (odd `n`);
* `ouroShortcut n = n / 2` (even `n`), `((n % 10) * n + 1) / 2` (odd `n`);
* `ouroRaw n = n / 2` (even `n`), `(n % 10) * n + 1` (odd `n`).

Each theorem says: for every `f : ℕ → ℝ` tending to `+∞`, the proportion of
`n ∈ {1, …, N}` having an iterate (time zero included) at most `f n` tends to
`1`. The challenge statements live in `Challenge.lean`. The shipped local
receipt checked all eight specification declarations (four theorem types and
four map definitions) against an internal audit-only specification module
(omitted from the standalone export); external Palomar Comparator checking of `Solution.lean`
against `Challenge.lean` (`4` theorem targets, `0` definition targets in `comparator.json`) remains
pending submission for this export; an earlier version is registered as `PALOMAR-2026-12-13-000027`.
-/

namespace NaturalDensityOne

open OuroborosNaturalDensity ClassicalNaturalDensity

/-- The classical Collatz shortcut map. -/
def collatzShortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The classical Collatz map. -/
def collatzRaw (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The decimal Ouroboros shortcut map: an odd `n` is multiplied by its last
    decimal digit, increased by one and halved. -/
def ouroShortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else ((n % 10) * n + 1) / 2

/-- The decimal Ouroboros map: an odd `n` is multiplied by its last decimal
    digit and increased by one. -/
def ouroRaw (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (n % 10) * n + 1

/-! ## Hand-checked values of the four maps

`7 ↦ 11` and `7 ↦ 22` for the classical maps; `7 ↦ 25` and `7 ↦ 50` for the
decimal maps (the last digit of `7` is `7`, and `7 * 7 + 1 = 50`). The decimal
shortcut map fixes `1` and has the cycle `5 ↦ 13 ↦ 20 ↦ 10 ↦ 5`. -/

theorem collatzShortcut_seven : collatzShortcut 7 = 11 := by decide

theorem collatzRaw_seven : collatzRaw 7 = 22 := by decide

theorem ouroShortcut_seven : ouroShortcut 7 = 25 := by decide

theorem ouroRaw_seven : ouroRaw 7 = 50 := by decide

theorem ouroShortcut_fixes_one : ouroShortcut 1 = 1 := by decide

theorem ouroShortcut_cycle_five : ouroShortcut^[4] 5 = 5 := by decide

/-! ## The four maps are the maps of the two proof libraries -/

theorem collatzShortcut_eq_Tcl : collatzShortcut = Tcl := rfl

theorem collatzRaw_eq_colRaw : collatzRaw = colRaw := rfl

theorem ouroRaw_eq_F10 : ouroRaw = F10 := rfl

theorem ouroShortcut_eq_T10 : ouroShortcut = T10 := by
  funext n
  unfold ouroShortcut T10
  by_cases h : n % 2 = 0
  · simp [h]
  · have h1 : n % 2 = 1 := by omega
    simp only [h, ↓reduceIte, oddDig_eq_mod_ten n h1]

/-! ## From a vanishing exceptional proportion to a proportion tending to one -/

open Classical in
/-- If the proportion of `n ≤ N` all of whose iterates exceed `f n` is
    eventually at most any `ε > 0`, then the proportion of `n ≤ N` with some
    iterate at most `f n` tends to `1`. -/
theorem tendsto_one_of_exceptional_le (T : ℕ → ℕ) (f : ℕ → ℝ)
    (h : ∀ ε > 0, ∃ N₀ ≥ 1, ∀ N ≥ N₀,
      (((Finset.Icc 1 N).filter (fun n => ∀ k : ℕ, f n < (T^[k] n : ℝ))).card : ℝ) /
        (N : ℝ) ≤ ε) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ k : ℕ, (T^[k] n : ℝ) ≤ f n)).card : ℝ) /
          (N : ℝ))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀, hzero⟩ := h (ε / 2) (by linarith)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcompl :
      ((Finset.Icc 1 N).filter (fun n => ∃ k : ℕ, (T^[k] n : ℝ) ≤ f n)).card +
      ((Finset.Icc 1 N).filter (fun n => ∀ k : ℕ, f n < (T^[k] n : ℝ))).card = N := by
    have hnot : (Finset.Icc 1 N).filter (fun n => ∀ k : ℕ, f n < (T^[k] n : ℝ)) =
        (Finset.Icc 1 N).filter (fun n => ¬ ∃ k : ℕ, (T^[k] n : ℝ) ≤ f n) := by
      ext n; simp only [Finset.mem_filter, not_exists, not_le]
    rw [hnot]
    have hdisj : Disjoint
        ((Finset.Icc 1 N).filter (fun n => ∃ k : ℕ, (T^[k] n : ℝ) ≤ f n))
        ((Finset.Icc 1 N).filter (fun n => ¬ ∃ k : ℕ, (T^[k] n : ℝ) ≤ f n)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq, Nat.card_Icc]
    omega
  have hcomplR :
      (((Finset.Icc 1 N).filter (fun n => ∃ k : ℕ, (T^[k] n : ℝ) ≤ f n)).card : ℝ) / (N : ℝ) - 1 =
      -((((Finset.Icc 1 N).filter (fun n => ∀ k : ℕ, f n < (T^[k] n : ℝ))).card : ℝ) /
        (N : ℝ)) := by
    have hcR :
        (((Finset.Icc 1 N).filter (fun n => ∃ k : ℕ, (T^[k] n : ℝ) ≤ f n)).card : ℝ) +
        (((Finset.Icc 1 N).filter (fun n => ∀ k : ℕ, f n < (T^[k] n : ℝ))).card : ℝ) =
          (N : ℝ) := by
      exact_mod_cast hcompl
    field_simp [hN_pos.ne']
    linarith
  rw [Real.dist_eq, hcomplR, abs_neg, abs_of_nonneg (by positivity)]
  have hb := hzero N hN
  linarith

/-! ## Classical Collatz maps -/

/-- The orbit minimum of the raw classical map is attained. -/
theorem colMinRaw_mem (n : ℕ) : ∃ k : ℕ, colRaw^[k] n = colMinRaw n :=
  Nat.sInf_mem (⟨n, 0, rfl⟩ : {y : ℕ | ∃ k : ℕ, colRaw^[k] n = y}.Nonempty)

open Classical in
/-- **Theorem A (classical Collatz shortcut map).** For every `f : ℕ → ℝ`
    tending to `+∞`, the proportion of `n ∈ {1, …, N}` having an iterate
    `collatzShortcut^[k] n ≤ f n` (with `k ≥ 0`) tends to `1`. -/
theorem collatz_shortcut_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter
            (fun n => ∃ k : ℕ, (collatzShortcut^[k] n : ℝ) ≤ f n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  apply tendsto_one_of_exceptional_le
  intro ε hε
  obtain ⟨N₀, hN₀, hbd⟩ := classical_collatz_natural_density_one f hf ε hε
  refine ⟨N₀, hN₀, fun N hN => le_trans ?_ (hbd N hN)⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have hsub :
      (Finset.Icc 1 N).filter (fun n => ∀ k : ℕ, f n < (collatzShortcut^[k] n : ℝ)) ⊆
      (Finset.Icc 1 N).filter (fun n => f n ≤ (colMin n : ℝ)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hall⟩
    obtain ⟨k, hk⟩ := colMin_mem n
    refine Finset.mem_filter.mpr ⟨hI, ?_⟩
    have := hall k
    rw [collatzShortcut_eq_Tcl, hk] at this
    exact this.le
  exact_mod_cast Finset.card_le_card hsub

open Classical in
/-- **Theorem A, raw form (classical Collatz map).** The same statement for
    `collatzRaw`. -/
theorem collatz_raw_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter
            (fun n => ∃ k : ℕ, (collatzRaw^[k] n : ℝ) ≤ f n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  apply tendsto_one_of_exceptional_le
  intro ε hε
  obtain ⟨N₀, hN₀, hbd⟩ := classical_collatz_raw_natural_density_one f hf ε hε
  refine ⟨N₀, hN₀, fun N hN => le_trans ?_ (hbd N hN)⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have hsub :
      (Finset.Icc 1 N).filter (fun n => ∀ k : ℕ, f n < (collatzRaw^[k] n : ℝ)) ⊆
      (Finset.Icc 1 N).filter (fun n => f n ≤ (colMinRaw n : ℝ)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hall⟩
    obtain ⟨k, hk⟩ := colMinRaw_mem n
    refine Finset.mem_filter.mpr ⟨hI, ?_⟩
    have := hall k
    rw [collatzRaw_eq_colRaw, hk] at this
    exact this.le
  exact_mod_cast Finset.card_le_card hsub

/-! ## Decimal Ouroboros maps -/

open Classical in
/-- **Theorem B (decimal Ouroboros shortcut map).** For every `f : ℕ → ℝ`
    tending to `+∞`, the proportion of `n ∈ {1, …, N}` having an iterate
    `ouroShortcut^[k] n ≤ f n` (with `k ≥ 0`) tends to `1`. -/
theorem ouroboros_shortcut_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter
            (fun n => ∃ k : ℕ, (ouroShortcut^[k] n : ℝ) ≤ f n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  rw [ouroShortcut_eq_T10]
  convert decimal_ouroboros_natural_density_one f hf

open Classical in
/-- **Theorem B, raw form (decimal Ouroboros map).** The same statement for
    `ouroRaw`. -/
theorem ouroboros_raw_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter
            (fun n => ∃ k : ℕ, (ouroRaw^[k] n : ℝ) ≤ f n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  rw [ouroRaw_eq_F10]
  convert decimal_ouroboros_raw_natural_density_one f hf

end NaturalDensityOne
