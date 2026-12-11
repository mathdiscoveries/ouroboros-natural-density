/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosNaturalDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Definition sanity and hypothesis-satisfiability witnesses for the challenge statements

Every test is a named theorem about the frozen Spec definitions, proved by
kernel evaluation (`decide`) or from Mathlib, with no `sorry`.

* Hypothesis satisfiability: the single hypothesis of the four Spec theorems, a function
  `f : ℕ → ℝ` tending to `+∞`, is satisfiable. Two witnesses: `f n = n`, for
  which the conclusion is immediate at `k = 0`, and the slowly growing
  `f n = log n`, for which it is not.
* Each of the four maps has hand-checked values it must produce and planted
  wrong values it must reject. The rejected values are the values of the
  neighbouring maps (shortcut against raw, last digit against `3`, last digit
  against `n` itself), so a definition that had been swapped for its
  neighbour would fail here. Each of the two decimal maps is tested at a
  two-digit input for every odd last digit (`11`, `13`, `15`, `27`, `19`),
  where `n % 10` differs from `n`.
-/

namespace NaturalDensityOneSanity

open NaturalDensityOne

/-- The hypothesis shared by the four Spec theorems is satisfiable. -/
theorem diverging_function_exists :
    ∃ (f : ℕ → ℝ), ∃ (_ : Filter.Tendsto f Filter.atTop Filter.atTop), True :=
  ⟨fun n => (n : ℝ), tendsto_natCast_atTop_atTop, trivial⟩

/-- The hypothesis is also satisfied by a slowly growing function, `log n`,
    for which the conclusion of the Spec theorems is not immediate. -/
theorem slow_diverging_function_exists :
    ∃ (f : ℕ → ℝ), ∃ (_ : Filter.Tendsto f Filter.atTop Filter.atTop), True :=
  ⟨fun n => Real.log (n : ℝ),
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop, trivial⟩

/-! ## Classical Collatz shortcut map: `7 ↦ 11`, and the orbit of `7` reaches `1` -/

theorem collatzShortcut_seven : collatzShortcut 7 = 11 := by decide

theorem collatzShortcut_even : collatzShortcut 20 = 10 := by decide

theorem collatzShortcut_orbit_seven : collatzShortcut^[11] 7 = 1 := by decide

/-- Mutant: the shortcut map does not return the raw value `3 * 7 + 1`. -/
theorem collatzShortcut_seven_ne_raw : collatzShortcut 7 ≠ 22 := by decide

/-! ## Classical Collatz map: `7 ↦ 22` -/

theorem collatzRaw_seven : collatzRaw 7 = 22 := by decide

theorem collatzRaw_even : collatzRaw 22 = 11 := by decide

theorem collatzRaw_twenty_seven : collatzRaw 27 = 82 := by decide

theorem collatzRaw_orbit_seven : collatzRaw^[16] 7 = 1 := by decide

/-- Mutant: the raw map does not halve after an odd step. -/
theorem collatzRaw_seven_ne_shortcut : collatzRaw 7 ≠ 11 := by decide

/-- Mutant: at `27` the multiplier is `3`, not the last digit `7`. -/
theorem collatzRaw_twenty_seven_ne_decimal : collatzRaw 27 ≠ 190 := by decide

/-! ## Decimal Ouroboros shortcut map: one value per odd last digit -/

theorem ouroShortcut_digit_one : ouroShortcut 11 = 6 := by decide

theorem ouroShortcut_digit_three : ouroShortcut 13 = 20 := by decide

theorem ouroShortcut_digit_five : ouroShortcut 15 = 38 := by decide

theorem ouroShortcut_digit_seven : ouroShortcut 7 = 25 := by decide

theorem ouroShortcut_digit_seven_two_digit : ouroShortcut 27 = 95 := by decide

theorem ouroShortcut_digit_nine : ouroShortcut 19 = 86 := by decide

theorem ouroShortcut_even : ouroShortcut 20 = 10 := by decide

/-- Two exhibited positive cycles of the decimal map seen from the shortcut map:
    `1` is fixed and `5 ↦ 13 ↦ 20 ↦ 10 ↦ 5` (exhaustiveness among positive starts
    remains open). -/
theorem ouroShortcut_fixes_one : ouroShortcut 1 = 1 := by decide

theorem ouroShortcut_cycle_five : ouroShortcut^[4] 5 = 5 := by decide

/-- Mutant: at `7` the multiplier is the last digit `7`, not `3`. -/
theorem ouroShortcut_seven_ne_collatz : ouroShortcut 7 ≠ 11 := by decide

/-! ## Decimal Ouroboros map: `7 ↦ 50` -/

theorem ouroRaw_seven : ouroRaw 7 = 50 := by decide

theorem ouroRaw_even : ouroRaw 50 = 25 := by decide

/-- Two-digit inputs, one per odd last digit, where `n % 10` differs from `n`. -/
theorem ouroRaw_digit_one : ouroRaw 11 = 12 := by decide

theorem ouroRaw_digit_three : ouroRaw 13 = 40 := by decide

theorem ouroRaw_digit_five : ouroRaw 15 = 76 := by decide

theorem ouroRaw_digit_seven : ouroRaw 27 = 190 := by decide

theorem ouroRaw_digit_nine : ouroRaw 19 = 172 := by decide

/-- The cycle through `5` seen from the raw map:
    `5 ↦ 26 ↦ 13 ↦ 40 ↦ 20 ↦ 10 ↦ 5`. -/
theorem ouroRaw_cycle_five : ouroRaw^[6] 5 = 5 := by decide

/-- Mutant: at `7` the raw decimal map is not the raw `3 * n + 1` map. -/
theorem ouroRaw_seven_ne_collatz : ouroRaw 7 ≠ 22 := by decide

/-- Mutant: at `27` the multiplier is the last digit `7`, not `3`. -/
theorem ouroRaw_twenty_seven_ne_collatz : ouroRaw 27 ≠ 82 := by decide

/-- Mutant: at `13` the multiplier is the last digit `3`, not `n` itself. -/
theorem ouroRaw_thirteen_ne_square : ouroRaw 13 ≠ 170 := by decide

/-- Mutant: the last digit is taken in base ten, not base eight
    (`27 % 8 = 3` would give `82`, `19 % 8 = 3` would give `58`). -/
theorem ouroRaw_nineteen_ne_base_eight : ouroRaw 19 ≠ 58 := by decide

end NaturalDensityOneSanity
