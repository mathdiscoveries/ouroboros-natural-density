/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

namespace OuroborosNaturalDensity

/-- Time-zero first passage within `N` steps: returns `some (T^[j] n)` for the
    least `j ≤ N` with `T^[j] n ≤ x`, or `none` (cemetery `∂`) if none exists. -/
def firstPassageWithin (T : ℕ → ℕ) (x : ℕ) : ℕ → ℕ → Option ℕ
  | 0, n => if n ≤ x then some n else none
  | N + 1, n => if n ≤ x then some n else firstPassageWithin T x N (T n)

/-- If `n ≤ x`, time-zero first passage returns `some n` immediately. -/
lemma firstPassageWithin_of_le (T : ℕ → ℕ) (x N n : ℕ) (h : n ≤ x) :
    firstPassageWithin T x N n = some n := by
  cases N <;> simp [firstPassageWithin, h]

/-- Output of `firstPassageWithin` is always `≤ x`. -/
lemma firstPassageWithin_le (T : ℕ → ℕ) (x N n y : ℕ)
    (h : firstPassageWithin T x N n = some y) : y ≤ x := by
  induction N generalizing n with
  | zero =>
    simp only [firstPassageWithin] at h
    split_ifs at h with hle
    · cases h; exact hle
  | succ N ih =>
    simp only [firstPassageWithin] at h
    split_ifs at h with hle
    · cases h; exact hle
    · exact ih (T n) h

/-- Monotonicity of bounded first passage in the step budget: if `firstPassageWithin`
    already lands at `some y` within `N₁` steps, increasing the budget to `N₂ ≥ N₁`
    returns the exact same `some y`. -/
lemma firstPassageWithin_mono_steps (T : ℕ → ℕ) (x : ℕ) {N₁ N₂ n y : ℕ}
    (hN : N₁ ≤ N₂) (h : firstPassageWithin T x N₁ n = some y) :
    firstPassageWithin T x N₂ n = some y := by
  induction N₁ generalizing N₂ n with
  | zero =>
    simp only [firstPassageWithin] at h
    split_ifs at h with hle
    · cases h
      exact firstPassageWithin_of_le T x N₂ _ hle
  | succ N₁ ih =>
    obtain ⟨N₂', rfl⟩ : ∃ N₂', N₂ = N₂' + 1 := ⟨N₂ - 1, by omega⟩
    simp only [firstPassageWithin] at h ⊢
    split_ifs at h ⊢ with hle
    · exact h
    · exact ih (by omega) h

/-- Cemetery monotonicity for bounded first passage at decreasing thresholds `a ≤ b`:
    if `n` fails to hit `b` within `N` steps, then `n` also fails to hit `a` within `N` steps. -/
theorem firstPassageWithin_none_mono (T : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) (N n : ℕ)
    (h : firstPassageWithin T b N n = none) :
    firstPassageWithin T a N n = none := by
  induction N generalizing n with
  | zero =>
    simp only [firstPassageWithin] at h ⊢
    split_ifs at h with hnb
    have hna : ¬ n ≤ a := fun ha => hnb (le_trans ha hab)
    simp [hna]
  | succ N ih =>
    simp only [firstPassageWithin] at h ⊢
    split_ifs at h with hnb
    have hna : ¬ n ≤ a := fun ha => hnb (le_trans ha hab)
    simp only [hna, ↓reduceIte]
    exact ih (T n) h

/-- Bounded-step hit composition at decreasing thresholds `a ≤ b`:
    if `firstPassageWithin T b N n` hits `b` and `firstPassageWithin T a M` then lands at `some z`,
    then `firstPassageWithin T a (N + M) n` lands at the exact same `some z`. -/
theorem firstPassageWithin_comp_some (T : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) (N M n z : ℕ)
    (h : (firstPassageWithin T b N n).bind (firstPassageWithin T a M) = some z) :
    firstPassageWithin T a (N + M) n = some z := by
  induction N generalizing n with
  | zero =>
    simp only [firstPassageWithin, Nat.zero_add] at h ⊢
    split_ifs at h with hnb
    · simpa using h
    · simp at h
  | succ N ih =>
    by_cases hnb : n ≤ b
    · rw [firstPassageWithin_of_le T b (N + 1) n hnb] at h
      simp only [Option.bind_some] at h
      exact firstPassageWithin_mono_steps T a (by omega : M ≤ N + 1 + M) h
    · have hna : ¬ n ≤ a := fun ha => hnb (le_trans ha hab)
      have hstep : firstPassageWithin T b (N + 1) n = firstPassageWithin T b N (T n) := by
        simp [firstPassageWithin, hnb]
      rw [hstep] at h
      have hadd : N + 1 + M = (N + M) + 1 := by omega
      rw [hadd]
      simp only [firstPassageWithin, hna, ↓reduceIte]
      exact ih (T n) h

/-- Exact composition when `n ≤ b` (the `i = 0` ladder rung):
    `P_b(n) = some n`, so `P_a(P_b(n)) = P_a(n)` identically. -/
theorem firstPassageWithin_comp_zero (T : ℕ → ℕ) {a b : ℕ} (N M n : ℕ) (hnb : n ≤ b) :
    (firstPassageWithin T b N n).bind (firstPassageWithin T a M) =
      firstPassageWithin T a M n := by
  rw [firstPassageWithin_of_le T b N n hnb]
  rfl

/-- Exact unbounded time-zero first-passage predicate: `reaches T x n` holds iff
    there exists `k ≥ 0` with `T^[k] n ≤ x`. -/
def reaches (T : ℕ → ℕ) (x n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n ≤ x

/-- Exact composition of reachability through any intermediate threshold `b ≥ a`:
    if no iterate strictly before `k` enters `≤ b`, then `n` reaches `a` iff `T^[k] n`
    reaches `a` (including time zero `k = 0` when `n ≤ b`). -/
theorem reaches_of_firstPassage (T : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b)
    (n k : ℕ) (hmin : ∀ j < k, ¬ T^[j] n ≤ b) :
    reaches T a n ↔ reaches T a (T^[k] n) := by
  constructor
  · rintro ⟨m, hm⟩
    have hkm : k ≤ m := by
      by_contra hlt
      have h1 : m < k := Nat.lt_of_not_ge hlt
      exact hmin m h1 (le_trans hm hab)
    refine ⟨m - k, ?_⟩
    rw [← Function.iterate_add_apply T (m - k) k n, Nat.sub_add_cancel hkm]
    exact hm
  · rintro ⟨m, hm⟩
    refine ⟨m + k, ?_⟩
    rw [Function.iterate_add_apply T m k n]
    exact hm

/-- Exact unbounded time-zero first-passage operator `P_x`: returns `some (T^[k] n)` for the
    least `k ≥ 0` with `T^[k] n ≤ x`, or `none` (cemetery `∂`) if `n` never enters `≤ x`. -/
noncomputable def firstPassage (T : ℕ → ℕ) (x n : ℕ) : Option ℕ :=
  letI := Classical.propDecidable (reaches T x n)
  if h : reaches T x n then some (T^[Nat.find h] n) else none

/-- Time-zero base case for `firstPassage`: if `n ≤ x`, then `P_x(n) = some n`. -/
lemma firstPassage_of_le (T : ℕ → ℕ) {x n : ℕ} (h : n ≤ x) :
    firstPassage T x n = some n := by
  unfold firstPassage
  have hr : reaches T x n := ⟨0, by simpa using h⟩
  simp only [hr, ↓reduceDIte, Option.some.injEq]
  have h0 : Nat.find hr = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hr (by simpa using h))
  rw [h0]; rfl

/-- Soundness of the landing value of `firstPassage`: if `P_x(n) = some y`, then `y ≤ x`. -/
lemma firstPassage_le (T : ℕ → ℕ) {x n y : ℕ} (h : firstPassage T x n = some y) :
    y ≤ x := by
  unfold firstPassage at h
  split_ifs at h with hr
  · simp only [Option.some.injEq] at h
    rw [← h]
    exact Nat.find_spec hr

/-- Exact unbounded time-zero first-passage composition at decreasing thresholds `a ≤ b`
    (`P_a ∘ P_b = P_a` with cemetery `none ↦ none`, matching `UNIFIED-NATURAL-DENSITY-PROOF.md` §4). -/
theorem firstPassage_comp_le (T : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) (n : ℕ) :
    (firstPassage T b n).bind (firstPassage T a) = firstPassage T a n := by
  by_cases hb : reaches T b n
  · set k := Nat.find hb
    have hmin : ∀ j < k, ¬ T^[j] n ≤ b := fun j hj => Nat.find_min hb hj
    have hpb : firstPassage T b n = some (T^[k] n) := by
      unfold firstPassage
      simp only [hb, ↓reduceDIte]; rfl
    rw [hpb, Option.bind_some]
    have hiff := reaches_of_firstPassage T hab n k hmin
    by_cases ha : reaches T a n
    · have ha' : reaches T a (T^[k] n) := hiff.mp ha
      unfold firstPassage
      simp only [ha, ha', ↓reduceDIte, Option.some.injEq]
      set m := Nat.find ha
      set m' := Nat.find ha'
      have hm : T^[m] n ≤ a := Nat.find_spec ha
      have hm' : T^[m'] (T^[k] n) ≤ a := Nat.find_spec ha'
      have hkm : k ≤ m := by
        by_contra hlt
        exact hmin m (Nat.lt_of_not_ge hlt) (le_trans hm hab)
      have hle1 : m' ≤ m - k := by
        apply Nat.find_min' ha'
        rw [← Function.iterate_add_apply T (m - k) k n, Nat.sub_add_cancel hkm]
        exact hm
      have hle2 : m ≤ m' + k := by
        apply Nat.find_min' ha
        rw [Function.iterate_add_apply T m' k n]
        exact hm'
      have heq : m' + k = m := by omega
      rw [← Function.iterate_add_apply T m' k n, heq]
    · have ha' : ¬ reaches T a (T^[k] n) := fun h => ha (hiff.mpr h)
      unfold firstPassage
      simp only [ha, ha', ↓reduceDIte]
  · have ha : ¬ reaches T a n := fun ⟨m, hm⟩ => hb ⟨m, le_trans hm hab⟩
    unfold firstPassage
    simp only [hb, ha, ↓reduceDIte, Option.bind_none]

/-!
### Dyadic Harmonic-to-Natural Reduction (Shell Convention Note)

Throughout this section we use half-open dyadic shells `Finset.Ioc X (2 * X)` (`(X, 2X]`,
cardinality `X`, exact non-overlapping dyadic cover `(X₀, 2^k X₀]`, uniform Radon–Nikodym
constant `2`, yielding `X₀ / N + 4 * η`), whereas `UNIFIED-NATURAL-DENSITY-PROOF.md` writes
closed shells `[X, 2X]` (which differ by the single point `{X}` of harmonic weight `1 / X → 0`).
-/

/-- Exact harmonic-to-natural Radon–Nikodym inequality on any half-open dyadic shell
    `I = Finset.Ioc X (2 * X)` (`X ≥ 1`): for every subset `E ⊆ I`,
    `(|E| : ℝ) / X ≤ 2 * (∑ n ∈ E, (1 : ℝ) / n)`. -/
theorem dyadic_natural_le_two_mul_harmonic_sum (X : ℕ) (hX : 0 < X)
    (E : Finset ℕ) (hE : E ⊆ Finset.Ioc X (2 * X)) :
    (E.card : ℝ) / (X : ℝ) ≤ 2 * ∑ n ∈ E, (1 : ℝ) / (n : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  rw [div_le_iff₀ hXpos, Finset.mul_sum, Finset.sum_mul]
  have hcard : (E.card : ℝ) = ∑ _n ∈ E, (1 : ℝ) := by simp
  rw [hcard]
  apply Finset.sum_le_sum
  intro n hn
  have hmem := Finset.mem_Ioc.mp (hE hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hX hmem.1)
  have hn_le : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hmem.2
  rw [mul_one_div, div_mul_eq_mul_div, one_le_div hn_pos]
  linarith

/-- Exact upper bound on the harmonic normalizer `Z_I = ∑_{n ∈ (X, 2X]} 1/n ≤ 1`
    for every `X ≥ 1`. -/
theorem dyadic_harmonic_normalizer_le_one (X : ℕ) (hX : 0 < X) :
    ∑ n ∈ Finset.Ioc X (2 * X), (1 : ℝ) / (n : ℝ) ≤ 1 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hle : ∑ n ∈ Finset.Ioc X (2 * X), (1 : ℝ) / (n : ℝ) ≤
      ∑ _n ∈ Finset.Ioc X (2 * X), (1 : ℝ) / (X : ℝ) := by
    apply Finset.sum_le_sum
    intro n hn
    have hmem := Finset.mem_Ioc.mp hn
    have hXn : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hmem.1
    exact one_div_le_one_div_of_le hXpos hXn
  calc
    ∑ n ∈ Finset.Ioc X (2 * X), (1 : ℝ) / (n : ℝ)
        ≤ ∑ _n ∈ Finset.Ioc X (2 * X), (1 : ℝ) / (X : ℝ) := hle
    _ = ((Finset.Ioc X (2 * X)).card : ℝ) * ((1 : ℝ) / (X : ℝ)) := by simp
    _ = (X : ℝ) * ((1 : ℝ) / (X : ℝ)) := by
          have hc : (Finset.Ioc X (2 * X)).card = X := by
            rw [Nat.card_Ioc]; omega
          rw [hc]
    _ = 1 := by field_simp

/-- Corollary: on every dyadic shell `(X, 2X]` (`X ≥ 1`), the natural fraction
    `|E| / X` is bounded by `2` times the normalized harmonic probability
    `H_I(E) = (∑_{n ∈ E} 1/n) / Z_I`. -/
theorem dyadic_natural_le_two_mul_harmonic_prob (X : ℕ) (hX : 0 < X)
    (E : Finset ℕ) (hE : E ⊆ Finset.Ioc X (2 * X)) :
    (E.card : ℝ) / (X : ℝ) ≤
      2 * ((∑ n ∈ E, (1 : ℝ) / (n : ℝ)) /
           (∑ n ∈ Finset.Ioc X (2 * X), (1 : ℝ) / (n : ℝ))) := by
  set Z := ∑ n ∈ Finset.Ioc X (2 * X), (1 : ℝ) / (n : ℝ)
  have hZpos : 0 < Z := by
    apply Finset.sum_pos
    · intro n hn
      have hmem := Finset.mem_Ioc.mp hn
      exact one_div_pos.mpr (Nat.cast_pos.mpr (lt_trans hX hmem.1))
    · refine ⟨2 * X, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
  have hZle : Z ≤ 1 := dyadic_harmonic_normalizer_le_one X hX
  have hsum_nonneg : 0 ≤ ∑ n ∈ E, (1 : ℝ) / (n : ℝ) := by
    apply Finset.sum_nonneg
    intro n hn
    exact one_div_nonneg.mpr (Nat.cast_nonneg n)
  have hdiv : ∑ n ∈ E, (1 : ℝ) / (n : ℝ) ≤ (∑ n ∈ E, (1 : ℝ) / (n : ℝ)) / Z := by
    rw [le_div_iff₀ hZpos]
    nlinarith
  exact le_trans (dyadic_natural_le_two_mul_harmonic_sum X hX E hE) (by linarith)

/-- Exact finite-ladder telescoping bound: if the non-reaching probability at
    rung `0` is at most `η₀` and each step `i → i + 1` changes the landing law
    by at most `δ i`, then the non-reaching probability at rung `j` is at most
    `η₀ + ∑_{i < j} δ i`. -/
theorem ladder_telescope_bound (p : ℕ → ℝ) (δ : ℕ → ℝ) (j : ℕ)
    (hstep : ∀ i < j, p (i + 1) ≤ p i + δ i) :
    p j ≤ p 0 + ∑ i ∈ Finset.range j, δ i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' : p j ≤ p 0 + ∑ i ∈ Finset.range j, δ i :=
      ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hlast := hstep j (Nat.lt_succ_self j)
    rw [Finset.sum_range_succ]
    linarith

/-- Geometric-series bound on the moving-origin harmonic ladder sum:
    for `0 < r < 1` (representing `α^(-1/3)`), `∑_{i < j} r^i ≤ 1 / (1 - r)`. -/
theorem ladder_geom_sum_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    ∑ i ∈ Finset.range j, r ^ i ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq (ne_of_lt hr1)]
  have hrj : 0 ≤ r ^ j := pow_nonneg hr0 j
  have hnum : 1 - r ^ j ≤ 1 := by linarith
  have heq : (r ^ j - 1) / (r - 1) = (1 - r ^ j) / (1 - r) := by
    have hne1 : r - 1 ≠ 0 := by linarith
    have hne2 : 1 - r ≠ 0 := by linarith
    field_simp
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right hnum (le_of_lt h1r)

/-- Dyadic-shell induction: if every dyadic shell `(X, 2X]` with `X ≥ X₀` has
    `|(X, 2X] ∩ P| ≤ c * X`, then `|(X₀, 2^k * X₀] ∩ P| ≤ c * ((2^k - 1) * X₀)`. -/
lemma card_filter_Ioc_dyadic_pow_le (P : ℕ → Prop) [DecidablePred P]
    (X₀ : ℕ) (c : ℝ)
    (hshell : ∀ X ≥ X₀, (((Finset.Ioc X (2 * X)).filter P).card : ℝ) ≤ c * (X : ℝ)) :
    ∀ k : ℕ,
      (((Finset.Ioc X₀ (2 ^ k * X₀)).filter P).card : ℝ) ≤
        c * (((2 ^ k - 1) * X₀ : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    set M := 2 ^ k * X₀
    have hX₀M : X₀ ≤ M := Nat.le_mul_of_pos_left X₀ (Nat.one_le_pow _ _ (by omega))
    have hsplit :
        (Finset.Ioc X₀ (2 ^ (k + 1) * X₀)).filter P ⊆
          (Finset.Ioc X₀ M).filter P ∪ (Finset.Ioc M (2 * M)).filter P := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union] at hn ⊢
      have h2M : 2 ^ (k + 1) * X₀ = 2 * M := by
        dsimp [M]; rw [pow_succ]; ring
      rw [h2M] at hn
      by_cases hle : n ≤ M
      · exact Or.inl ⟨⟨hn.1.1, hle⟩, hn.2⟩
      · exact Or.inr ⟨⟨Nat.lt_of_not_ge hle, hn.1.2⟩, hn.2⟩
    have hcard_le :
        ((Finset.Ioc X₀ (2 ^ (k + 1) * X₀)).filter P).card ≤
          ((Finset.Ioc X₀ M).filter P).card + ((Finset.Ioc M (2 * M)).filter P).card :=
      le_trans (Finset.card_le_card hsplit) (Finset.card_union_le _ _)
    have hcard_r :
        (((Finset.Ioc X₀ (2 ^ (k + 1) * X₀)).filter P).card : ℝ) ≤
          (((Finset.Ioc X₀ M).filter P).card : ℝ) +
            (((Finset.Ioc M (2 * M)).filter P).card : ℝ) := by
      exact_mod_cast hcard_le
    have hshellM := hshell M hX₀M
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have hpow2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have hnat : (2 ^ k - 1) * X₀ + 2 ^ k * X₀ = (2 ^ (k + 1) - 1) * X₀ := by
      zify [hpow, hpow2]
      rw [pow_succ]
      ring
    have hreal :
        (((2 ^ k - 1) * X₀ : ℕ) : ℝ) + (M : ℝ) = (((2 ^ (k + 1) - 1) * X₀ : ℕ) : ℝ) := by
      dsimp [M]
      exact_mod_cast hnat
    calc
      (((Finset.Ioc X₀ (2 ^ (k + 1) * X₀)).filter P).card : ℝ)
          ≤ c * (((2 ^ k - 1) * X₀ : ℕ) : ℝ) + c * (M : ℝ) := by linarith
      _ = c * ((((2 ^ k - 1) * X₀ : ℕ) : ℝ) + (M : ℝ)) := by ring
      _ = c * (((2 ^ (k + 1) - 1) * X₀ : ℕ) : ℝ) := by rw [hreal]

/-- End-to-end dyadic-to-natural-density reduction: if every dyadic shell `(X, 2X]`
    with `X ≥ X₀` has normalized harmonic probability of `P` at most `η`, then for
    every `N ≥ X₀`, the natural fraction of `P` in `[1, N]` is at most
    `X₀ / N + 4 * η`. -/
theorem natural_density_le_of_dyadic_harmonic_bound (P : ℕ → Prop) [DecidablePred P]
    (X₀ : ℕ) (hX₀ : 0 < X₀) (η : ℝ) (hη : 0 ≤ η)
    (hharm : ∀ X ≥ X₀,
      (∑ n ∈ (Finset.Ioc X (2 * X)).filter P, (1 : ℝ) / (n : ℝ)) /
        (∑ n ∈ Finset.Ioc X (2 * X), (1 : ℝ) / (n : ℝ)) ≤ η)
    (N : ℕ) (hN : X₀ ≤ N) :
    (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) ≤ (X₀ : ℝ) / (N : ℝ) + 4 * η := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hX₀ hN)
  have hshell : ∀ X ≥ X₀, (((Finset.Ioc X (2 * X)).filter P).card : ℝ) ≤ (2 * η) * (X : ℝ) := by
    intro X hX
    have hXpos : 0 < X := lt_of_lt_of_le hX₀ hX
    have hXr : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hXpos
    have h1 := dyadic_natural_le_two_mul_harmonic_prob X hXpos
      ((Finset.Ioc X (2 * X)).filter P) (Finset.filter_subset _ _)
    have h2 : (((Finset.Ioc X (2 * X)).filter P).card : ℝ) / (X : ℝ) ≤ 2 * η :=
      le_trans h1 (by linarith [hharm X hX])
    exact (div_le_iff₀ hXr).mp h2
  set q := N / X₀
  have hq : 1 ≤ q := Nat.div_pos hN hX₀
  set k := Nat.log 2 q + 1
  have hpow_le : 2 ^ (Nat.log 2 q) ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : q < 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  have hN_lt : N < 2 ^ k * X₀ := by
    have hdiv : N < (q + 1) * X₀ := by
      have hdm : X₀ * q + N % X₀ = N := Nat.div_add_mod N X₀
      have hmlt : N % X₀ < X₀ := Nat.mod_lt N hX₀
      nlinarith
    have hq1 : q + 1 ≤ 2 ^ k := hlt_pow
    nlinarith
  have h2k_le : 2 ^ k * X₀ ≤ 2 * N := by
    have hqX : q * X₀ ≤ N := Nat.div_mul_le_self N X₀
    have hk : 2 ^ k = 2 * 2 ^ (Nat.log 2 q) := by
      dsimp [k]; rw [pow_succ]; ring
    nlinarith
  have hcover :
      (Finset.Icc 1 N).filter P ⊆
        Finset.Icc 1 X₀ ∪ (Finset.Ioc X₀ (2 ^ k * X₀)).filter P := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc] at hn ⊢
    by_cases hle : n ≤ X₀
    · exact Or.inl ⟨hn.1.1, hle⟩
    · exact Or.inr ⟨⟨Nat.lt_of_not_ge hle, le_of_lt (lt_of_le_of_lt hn.1.2 hN_lt)⟩, hn.2⟩
  have hcard :
      ((Finset.Icc 1 N).filter P).card ≤
        X₀ + ((Finset.Ioc X₀ (2 ^ k * X₀)).filter P).card := by
    have h1 := le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
    have h2 : (Finset.Icc 1 X₀).card = X₀ := by rw [Nat.card_Icc]; omega
    omega
  have hcard_r :
      (((Finset.Icc 1 N).filter P).card : ℝ) ≤
        (X₀ : ℝ) + (((Finset.Ioc X₀ (2 ^ k * X₀)).filter P).card : ℝ) := by
    exact_mod_cast hcard
  have hdyad := card_filter_Ioc_dyadic_pow_le P X₀ (2 * η) hshell k
  have h2k_sub : (((2 ^ k - 1) * X₀ : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have hsub : (2 ^ k - 1) * X₀ ≤ 2 * N := le_trans (Nat.mul_le_mul_right X₀ (Nat.sub_le _ _)) h2k_le
    exact_mod_cast hsub
  have hnum : (((Finset.Icc 1 N).filter P).card : ℝ) ≤ (X₀ : ℝ) + (4 * η) * (N : ℝ) := by
    nlinarith
  rw [div_le_iff₀ hNpos]
  have hmul : ((X₀ : ℝ) / (N : ℝ) + 4 * η) * (N : ℝ) = (X₀ : ℝ) + (4 * η) * (N : ℝ) := by
    field_simp
  linarith

/-- Pure-kernel natural-density-zero theorem: if the dyadic-shell harmonic probability
    of `P` vanishes as `X → ∞`, then the natural density of `P` in `[1, N]` vanishes
    as `N → ∞`. -/
theorem natural_density_zero_of_dyadic_harmonic_vanishing (P : ℕ → Prop) [DecidablePred P]
    (hvanish : ∀ η > 0, ∃ X₀ ≥ 1, ∀ X ≥ X₀,
      (∑ n ∈ (Finset.Ioc X (2 * X)).filter P, (1 : ℝ) / (n : ℝ)) /
        (∑ n ∈ Finset.Ioc X (2 * X), (1 : ℝ) / (n : ℝ)) ≤ η) :
    ∀ ε > 0, ∃ N₀ ≥ 1, ∀ N ≥ N₀,
      (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) ≤ ε := by
  intro ε hε
  obtain ⟨X₀, hX₀, hharm⟩ := hvanish (ε / 8) (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * (X₀ : ℝ)) / ε)
  refine ⟨max X₀ (max M 1), le_trans (le_max_right M 1) (le_max_right X₀ _), ?_⟩
  intro N hN
  have hNX₀ : X₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNM : M ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right X₀ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < X₀) hNX₀)
  have hbound := natural_density_le_of_dyadic_harmonic_bound P X₀ (by omega) (ε / 8) (by linarith) hharm N hNX₀
  have hX₀N : (X₀ : ℝ) / (N : ℝ) ≤ ε / 2 := by
    have hM_le : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNM
    have hgt : (2 * (X₀ : ℝ)) / ε < (N : ℝ) := lt_of_lt_of_le hM hM_le
    rw [div_lt_iff₀ hε] at hgt
    rw [div_le_iff₀ hNpos]
    linarith
  linarith

end OuroborosNaturalDensity
