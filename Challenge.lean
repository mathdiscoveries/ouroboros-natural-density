/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Frozen statement specification: natural density one of almost-bounded orbits

Statements only. This file imports Mathlib modules and nothing from the proof
libraries. For the pending Palomar Comparator submission, `comparator.json`
selects only the four theorem targets below (`0` definition targets) for
kernel comparison against `Solution.lean` (which re-exports
`OuroborosNaturalDensity/Main.lean`); the local audit receipt
(`OuroborosNaturalDensity/receipt.json`) checked all eight specification
declarations (four theorem types and four map definitions) against an internal
audit-only specification module (omitted from the standalone export) rather
than hashing `Challenge.lean` directly.

Four maps on the natural numbers:

* `collatzShortcut n = n / 2` (even `n`), `(3 * n + 1) / 2` (odd `n`);
* `collatzRaw n = n / 2` (even `n`), `3 * n + 1` (odd `n`);
* `ouroShortcut n = n / 2` (even `n`), `((n % 10) * n + 1) / 2` (odd `n`);
* `ouroRaw n = n / 2` (even `n`), `(n % 10) * n + 1` (odd `n`).

Four theorems, one per map `T`: for every `f : ℕ → ℝ` tending to `+∞`, the
proportion of `n ∈ {1, …, N}` for which some iterate `T^[k] n` (`k ≥ 0`, so
`n` itself counts) is at most `f n` tends to `1` as `N → ∞`.

Nothing here says that every orbit reaches a bounded set: `f` must tend to
infinity, and the exceptional set is only shown to have natural density zero.

The four statements are qualitative limits. None of them carries a rate of
convergence: the dyadic-shell bound `O((log Y)^(-1/3) + (log X)^(-1/3))`
written after Theorems A and B in the proof dossier is not stated in this
file, for the shortcut maps or for the raw maps.
-/

namespace NaturalDensityOne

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

open Classical in
/-- **Theorem A (classical Collatz shortcut map), the limit statement only;
    no rate of convergence is stated.** -/
theorem collatz_shortcut_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter
            (fun n => ∃ k : ℕ, (collatzShortcut^[k] n : ℝ) ≤ f n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

open Classical in
/-- **Theorem A for the raw classical Collatz map, the limit statement only;
    no rate of convergence is stated.** -/
theorem collatz_raw_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter
            (fun n => ∃ k : ℕ, (collatzRaw^[k] n : ℝ) ≤ f n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

open Classical in
/-- **Theorem B (decimal Ouroboros shortcut map), the limit statement only;
    no rate of convergence is stated.** -/
theorem ouroboros_shortcut_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter
            (fun n => ∃ k : ℕ, (ouroShortcut^[k] n : ℝ) ≤ f n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

open Classical in
/-- **Theorem B for the raw decimal Ouroboros map, the limit statement only;
    no rate of convergence is stated.** -/
theorem ouroboros_raw_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter
            (fun n => ∃ k : ℕ, (ouroRaw^[k] n : ℝ) ≤ f n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end NaturalDensityOne
