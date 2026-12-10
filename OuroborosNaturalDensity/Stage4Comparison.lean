/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosNaturalDensity.Stage4Coarse

@[expose] public section

namespace OuroborosNaturalDensity
open Classical

/-!
# Stage 4 First-Passage Comparison, Moving-Origin Ladder & Decimal Ouroboros Natural Density One

Pure-kernel Lean 4 formalization (complete proof, standard Lean axioms only) of the
second half of **Section 3** and all of **Section 4** of
`papers/ouroboros/research/natural-density-almost-bounded/stages-3-4-transport-density.md`,
completing the unconditional end-to-end natural-density-one theorem for both the accelerated
decimal Ouroboros map `T10` and the raw unaccelerated map `F10`:

1. Exact inverse-affine first-passage bijection (`firstPassageWithin_eq_some_iff`,
   `invVal_parityWord_eq`, `landingMass_eq_exact_sum`) and harmonic weight replacement
   (`landingProb_l1_exactMeasure`).
2. Length-`Q` block diagonal-vs-period-average bound (`harmonic_diag_vs_period_avg_le`),
   exact cell-jump cardinality (`exactMeasure_jump_card_le`), sup-norm bound
   (`exactMeasure_sup_bound`), and `3150^K / x ≤ x^(-597/1000)` (`threeOneFifty_pow_K_div_x_le`).
3. **Narrow-to-Wide Comparison `(1)`** (`narrow_to_wide_first_passage_comparison`) and
   **Corollary 3.1** (`wide_to_wide_first_passage_tv`) for actual integer landing laws.
4. **Section 4 Moving-Origin Harmonic Ladder** (`moving_origin_ladder_wide_bound`,
   `dyadic_shell_nonreaching_bound`) and the **unconditional main theorems**:
   - `decimal_ouroboros_exceptional_natural_density_zero`
   - `decimal_ouroboros_natural_density_one` (and `decimal_ouroboros_nat_natural_density_one`)
   - `decimal_ouroboros_raw_natural_density_one` (and `decimal_ouroboros_raw_nat_natural_density_one`).
-/

/-! ## 1. Exact First-Passage Bijection and Harmonic Weight Replacement -/

/-- Exact characterization of `firstPassageWithin T B K n = some y` via least hitting time `k ≤ K`. -/
lemma firstPassageWithin_eq_some_iff (T : ℕ → ℕ) (B K n y : ℕ) :
    firstPassageWithin T B K n = some y ↔
      ∃ k ≤ K, T^[k] n = y ∧ y ≤ B ∧ ∀ r < k, B < T^[r] n := by
  induction K generalizing n with
  | zero =>
    simp only [firstPassageWithin]
    by_cases hle : n ≤ B
    · simp only [eq_true hle, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h; exact ⟨0, le_rfl, h, h ▸ hle, fun r hr => by omega⟩
      · rintro ⟨k, hk, hTk, _, _⟩
        have hk0 : k = 0 := by omega
        subst hk0; simpa using hTk
    · simp only [eq_false hle, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨k, hk, hTk, hyB, _⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Function.iterate_zero, id_eq] at hTk
      omega
  | succ K ih =>
    simp only [firstPassageWithin]
    by_cases hle : n ≤ B
    · simp only [eq_true hle, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h; exact ⟨0, Nat.zero_le _, h, h ▸ hle, fun r hr => by omega⟩
      · rintro ⟨k, _, hTk, _, hmin⟩
        have hk0 : k = 0 := by
          by_contra hne
          have h0 := hmin 0 (Nat.pos_of_ne_zero hne)
          simp only [Function.iterate_zero, id_eq] at h0
          omega
        subst hk0; simpa using hTk
    · simp only [eq_false hle, ↓reduceIte]
      rw [ih (T n)]
      constructor
      · rintro ⟨k', hk', hTk', hyB, hmin'⟩
        refine ⟨k' + 1, by omega, ?_, hyB, ?_⟩
        · rw [Function.iterate_succ_apply]; exact hTk'
        · intro r hr
          cases r with
          | zero => simp only [Function.iterate_zero, id_eq]; omega
          | succ r' =>
            rw [Function.iterate_succ_apply]
            exact hmin' r' (by omega)
      · rintro ⟨k, hk, hTk, hyB, hmin⟩
        have hk_pos : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          subst hk0; simp only [Function.iterate_zero, id_eq] at hTk; omega
        refine ⟨k - 1, by omega, ?_, hyB, ?_⟩
        · rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hk_pos]; exact hTk
        · intro r' hr'
          rw [← Function.iterate_succ_apply]
          exact hmin (r' + 1) (by omega)

/-- Any finite bounded-step first passage `firstPassageWithin T B K n = some y` agrees
    identically with the unbounded first-passage operator `firstPassage T B n = some y`. -/
lemma firstPassage_eq_of_firstPassageWithin (T : ℕ → ℕ) (B K n y : ℕ)
    (h : firstPassageWithin T B K n = some y) :
    firstPassage T B n = some y := by
  rcases (firstPassageWithin_eq_some_iff T B K n y).mp h with ⟨k, _, hTk, hyB, hmin⟩
  have hr : reaches T B n := ⟨k, hTk.symm ▸ hyB⟩
  unfold firstPassage
  simp only [hr, ↓reduceDIte, Option.some.injEq]
  have hfind : Nat.find hr = k := by
    apply le_antisymm
    · exact Nat.find_min' hr (hTk.symm ▸ hyB)
    · by_contra hlt
      have hlt' : Nat.find hr < k := Nat.lt_of_not_ge hlt
      have hgt := hmin (Nat.find hr) hlt'
      have hspec := Nat.find_spec hr
      omega
  rw [hfind, hTk]

/-- Characterization of the cemetery output `firstPassage T B n = none ↔ ¬ reaches T B n`. -/
lemma firstPassage_eq_none_iff (T : ℕ → ℕ) (B n : ℕ) :
    firstPassage T B n = none ↔ ¬ reaches T B n := by
  unfold firstPassage
  by_cases hr : reaches T B n
  · simp [hr]
  · simp [hr]

/-- Every finite landing of `T10` from `n > ⌊x⌋` lies in `Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x)`. -/
lemma firstPassageWithin_mem_Ioc_half (x : ℝ) (hx : 0 ≤ x) (K n y : ℕ)
    (hn : Nat.floor x < n) (h : firstPassageWithin T10 (Nat.floor x) K n = some y) :
    y ∈ Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x) := by
  rcases (firstPassageWithin_eq_some_iff T10 (Nat.floor x) K n y).mp h with ⟨k, _, hTk, hyB, hmin⟩
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0; simp only [Function.iterate_zero, id_eq] at hTk; omega
  set v := T10^[k - 1] n
  have hv_gt : Nat.floor x < v := hmin (k - 1) (by omega)
  have hy_eq : T10 v = y := by
    dsimp only [v]
    rw [← Function.iterate_succ_apply' T10 (k - 1) n, Nat.succ_eq_add_one, Nat.sub_add_cancel hk_pos]
    exact hTk
  have hv_le_2y : v ≤ 2 * y := by
    rw [← hy_eq]
    by_cases hpar : v % 2 = 0
    · rw [two_mul_T10_even v hpar]
    · have hpar1 : v % 2 = 1 := by omega
      rw [two_mul_T10_odd v hpar1]
      have hd := oddDig_pos ⟨v % 5, Nat.mod_lt v (by omega)⟩
      have h1 : v ≤ oddDig ⟨v % 5, Nat.mod_lt v (by omega)⟩ * v := Nat.le_mul_of_pos_left v hd
      omega
  have hx_lt_v : x < (v : ℝ) := by
    have hfl := Nat.lt_floor_add_one x
    have hv1 : (Nat.floor x : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hv_gt
    linarith
  have hx2_lt_y : x / 2 < (y : ℝ) := by
    have h2 : (v : ℝ) ≤ 2 * (y : ℝ) := by exact_mod_cast hv_le_2y
    linarith
  have hfl_lt : Nat.floor (x / 2) < y := by
    have h1 : (Nat.floor (x / 2) : ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
    exact_mod_cast (lt_of_le_of_lt h1 hx2_lt_y)
  exact Finset.mem_Ioc.mpr ⟨hfl_lt, hyB⟩

lemma parityWord_drop_eq (n k i : ℕ) (hi : i ≤ k) :
    List.drop i (parityWord n k) = parityWord n (k - i) := by
  induction k generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [parityWord, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
      exact ih i' (by omega)

lemma parityWord_take_eq (n k i : ℕ) (hi : i ≤ k) :
    List.take i (parityWord n k) = parityWord (T10^[k - i] n) i := by
  induction i generalizing k with
  | zero => rfl
  | succ i ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [parityWord, List.take_succ_cons, Nat.succ_sub_succ_eq_sub]
    rw [ih k' (by omega)]
    have hiter : T10^[i] (T10^[k' - i] n) = T10^[k'] n := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega)]
    rw [hiter]

/-- Exact evaluation of `invVal` along a realized `T10`-orbit:
    `invVal ⟨n % 5, _⟩ (parityWord n k) i (T10^[k] n) = T10^[k - i] n` for all `i ≤ k`. -/
lemma invVal_parityWord_eq (n k i : ℕ) (hi : i ≤ k) :
    invVal ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n k) i (T10^[k] n : ℝ) =
      (T10^[k - i] n : ℝ) := by
  unfold invVal
  rw [parityWord_drop_eq n k i hi, parityWord_take_eq n k i hi]
  have hst := (wordAff_correct n (k - i)).1
  rw [← hst]
  have haff := (wordAff_correct (T10^[k - i] n) i).2
  have hiter : T10^[i] (T10^[k - i] n) = T10^[k] n := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hi]
  rw [hiter] at haff
  have haffR : (2 : ℝ) ^ i * (T10^[k] n : ℝ) =
      ((wordAff ⟨T10^[k - i] n % 5, Nat.mod_lt _ (by omega)⟩ (parityWord (T10^[k - i] n) i)).2.1 : ℝ) *
        (T10^[k - i] n : ℝ) +
      ((wordAff ⟨T10^[k - i] n % 5, Nat.mod_lt _ (by omega)⟩ (parityWord (T10^[k - i] n) i)).2.2 : ℝ) := by
    exact_mod_cast haff
  have hA_ne :
      ((wordAff ⟨T10^[k - i] n % 5, Nat.mod_lt _ (by omega)⟩ (parityWord (T10^[k - i] n) i)).2.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (wordAff_A_pos _ _).ne'
  rw [haffR]
  field_simp [hA_ne]
  ring

/-- Normalized bounded-step harmonic landing probability at integer `y` from source `Finset.Ioc a b`. -/
noncomputable def landingProb (x : ℝ) (a b y : ℕ) : ℝ :=
  (1 / harmonicSum (Finset.Ioc a b)) *
    ∑ n ∈ (Finset.Ioc a b).filter (fun n => firstPassageWithin T10 (Nat.floor x) (stageK x) n = some y),
      (1 : ℝ) / (n : ℝ)

/-- Exact finite-sum bijection expressing the harmonic mass landing at `y ∈ (x/2, x]` within `K`
    steps as the sum over admitted words `(k, s, w)` compatible with `y (mod 5 * A_w)`. -/
theorem landingMass_eq_exact_sum (x : ℝ) (hx : 2 ≤ x) (a b : ℕ) (ha : x ≤ (a : ℝ))
    (y : ℕ) (hy : y ∈ Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x)) :
    (∑ n ∈ (Finset.Ioc a b).filter (fun n => firstPassageWithin T10 (Nat.floor x) (stageK x) n = some y),
      (1 : ℝ) / (n : ℝ)) =
    ∑ k ∈ Finset.Icc 1 (stageK x), ∑ s : Fin 5, ∑ w : Fin k → Bool,
      if exactAdmits x (a : ℝ) (b : ℝ) s (List.ofFn w) ((y : ℝ) / x) ∧
         ((5 * (wordAff s (List.ofFn w)).2.1 : ℕ) : ℤ) ∣
           ((2 ^ k : ℤ) * (y : ℤ) -
             (((wordAff s (List.ofFn w)).2.1 : ℤ) * (s.1 : ℤ) +
               ((wordAff s (List.ofFn w)).2.2 : ℤ))) then
        (1 : ℝ) / invVal s (List.ofFn w) k (y : ℝ)
      else 0 := by
  set K := stageK x
  have hx_pos : 0 < x := by linarith
  have hxy : x * ((y : ℝ) / x) = (y : ℝ) := mul_div_cancel₀ _ hx_pos.ne'
  have hyI := Finset.mem_Ioc.mp hy
  have hy_le_x : (y : ℝ) ≤ x :=
    (show (y : ℝ) ≤ (Nat.floor x : ℝ) by exact_mod_cast hyI.2).trans (Nat.floor_le (by linarith))
  -- Flatten RHS into a single filtered Finset over `Σ k : ℕ, Fin 5 × (Fin k → Bool)`
  let U : Finset (Σ k : ℕ, Fin 5 × (Fin k → Bool)) :=
    (Finset.Icc 1 K).sigma (fun k => (Finset.univ : Finset (Fin 5)) ×ˢ (Finset.univ : Finset (Fin k → Bool)))
  let admPred : (Σ k : ℕ, Fin 5 × (Fin k → Bool)) → Prop := fun p =>
    exactAdmits x (a : ℝ) (b : ℝ) p.2.1 (List.ofFn p.2.2) ((y : ℝ) / x) ∧
    ((5 * (wordAff p.2.1 (List.ofFn p.2.2)).2.1 : ℕ) : ℤ) ∣
      ((2 ^ p.1 : ℤ) * (y : ℤ) -
        (((wordAff p.2.1 (List.ofFn p.2.2)).2.1 : ℤ) * (p.2.1.1 : ℤ) +
          ((wordAff p.2.1 (List.ofFn p.2.2)).2.2 : ℤ)))
  have hrhs_flat :
      (∑ k ∈ Finset.Icc 1 K, ∑ s : Fin 5, ∑ w : Fin k → Bool,
        if exactAdmits x (a : ℝ) (b : ℝ) s (List.ofFn w) ((y : ℝ) / x) ∧
           ((5 * (wordAff s (List.ofFn w)).2.1 : ℕ) : ℤ) ∣
             ((2 ^ k : ℤ) * (y : ℤ) -
               (((wordAff s (List.ofFn w)).2.1 : ℤ) * (s.1 : ℤ) +
                 ((wordAff s (List.ofFn w)).2.2 : ℤ))) then
          (1 : ℝ) / invVal s (List.ofFn w) k (y : ℝ)
        else 0) =
      ∑ p ∈ U.filter admPred, (1 : ℝ) / invVal p.2.1 (List.ofFn p.2.2) p.1 (y : ℝ) := by
    rw [Finset.sum_filter]
    dsimp only [U, admPred]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_product]
  rw [hrhs_flat]
  -- Define forward map `i : ℕ → Σ k, Fin 5 × (Fin k → Bool)` on `S := (Ioc a b).filter (...)`
  let S : Finset ℕ :=
    (Finset.Ioc a b).filter (fun n => firstPassageWithin T10 (Nat.floor x) K n = some y)
  let fwd : ℕ → Σ k : ℕ, Fin 5 × (Fin k → Bool) := fun n =>
    if h : reaches T10 (Nat.floor x) n then
      let k := Nat.find h
      ⟨k, ⟨n % 5, Nat.mod_lt n (by omega)⟩,
        fun idx : Fin k => (parityWord n k).get (idx.cast (parityWord_length n k).symm)⟩
    else ⟨0, ⟨0, by decide⟩, fun idx => False.elim (Nat.not_lt_zero idx.1 idx.2)⟩
  -- Define inverse map `j : (Σ k, Fin 5 × (Fin k → Bool)) → ℕ`
  let inv : (Σ k : ℕ, Fin 5 × (Fin k → Bool)) → ℕ := fun p =>
    let aff := wordAff p.2.1 (List.ofFn p.2.2)
    Int.toNat (((2 ^ p.1 : ℤ) * (y : ℤ) - (aff.2.2 : ℤ)) / (aff.2.1 : ℤ))
  apply Finset.sum_nbij' fwd inv
  · -- `fwd` maps `S` into `U.filter admPred`
    intro n hn
    have hn_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    have hn_fp := (Finset.mem_filter.mp hn).2
    rcases (firstPassageWithin_eq_some_iff T10 (Nat.floor x) K n y).mp hn_fp with
      ⟨k, hkK, hTk, hyB, hmin⟩
    have hr : reaches T10 (Nat.floor x) n := ⟨k, hTk.symm ▸ hyB⟩
    have hfind : Nat.find hr = k := by
      apply le_antisymm (Nat.find_min' hr (hTk.symm ▸ hyB))
      by_contra hlt
      have hgt := hmin (Nat.find hr) (Nat.lt_of_not_ge hlt)
      have hspec := Nat.find_spec hr
      omega
    have hn_gt_x : Nat.floor x < n := by
      have h1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
      have h2 : (a : ℝ) < (n : ℝ) := by exact_mod_cast hn_Ioc.1
      exact_mod_cast (lt_of_le_of_lt (h1.trans ha) h2)
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0; simp only [Function.iterate_zero, id_eq] at hTk; omega
    have hlist_ofFn : ∀ (k' : ℕ) (hk' : k' = k),
        List.ofFn (fun idx : Fin k' => (parityWord n k').get (idx.cast (parityWord_length n k').symm)) =
        parityWord n k' := by
      intro k' _
      apply List.ext_getElem
      · simp [parityWord_length]
      · intro idx h1 h2; simp
    have hfwd_eq : fwd n = ⟨k, ⟨n % 5, Nat.mod_lt n (by omega)⟩,
        fun idx : Fin k => (parityWord n k).get (idx.cast (parityWord_length n k).symm)⟩ := by
      dsimp only [fwd]
      simp only [hr, ↓reduceDIte]
      cases hfind
      rfl
    rw [hfwd_eq]
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · dsimp only [U]
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hkK⟩,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    · dsimp only [admPred]
      rw [hlist_ofFn k rfl]
      constructor
      · unfold exactAdmits
        rw [hxy, parityWord_length]
        refine ⟨fun i hi => ?_, ?_, ?_⟩
        · have hi' := Finset.mem_Icc.mp hi
          rw [← hTk, invVal_parityWord_eq n k i hi'.2]
          have hgt := hmin (k - i) (by omega)
          have hfl := Nat.lt_floor_add_one x
          have h1 : (Nat.floor x : ℝ) + 1 ≤ (T10^[k - i] n : ℝ) := by exact_mod_cast hgt
          linarith
        · rw [← hTk, invVal_parityWord_eq n k k le_rfl, Nat.sub_self, Function.iterate_zero, id_eq]
          exact_mod_cast hn_Ioc.1
        · rw [← hTk, invVal_parityWord_eq n k k le_rfl, Nat.sub_self, Function.iterate_zero, id_eq]
          exact_mod_cast hn_Ioc.2
      · have haff := (wordAff_correct n k).2
        rw [hTk] at haff
        refine ⟨(n / 5 : ℕ), ?_⟩
        have hdm : 5 * (n / 5) + n % 5 = n := Nat.div_add_mod n 5
        have haffZ : (2 ^ k : ℤ) * (y : ℤ) =
            ((wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n k)).2.1 : ℤ) * (n : ℤ) +
            ((wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n k)).2.2 : ℤ) := by
          exact_mod_cast haff
        have hdmZ : (n : ℤ) = 5 * ((n / 5 : ℕ) : ℤ) + ((n % 5 : ℕ) : ℤ) := by
          exact_mod_cast hdm.symm
        rw [haffZ, hdmZ]
        push_cast
        ring
  · -- `inv` maps `U.filter admPred` into `S`
    intro p hp
    rcases p with ⟨k, s, w⟩
    have hpU := Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1
    have hk_Icc := Finset.mem_Icc.mp hpU.1
    have hpadm := (Finset.mem_filter.mp hp).2
    dsimp only [admPred] at hpadm
    rcases hpadm with ⟨hadm, hdvd⟩
    rcases hdvd with ⟨q, hq⟩
    set A := (wordAff s (List.ofFn w)).2.1
    set B := (wordAff s (List.ofFn w)).2.2
    have hA_pos : 0 < A := wordAff_A_pos s (List.ofFn w)
    have hA_posZ : (0 : ℤ) < (A : ℤ) := Nat.cast_pos.mpr hA_pos
    have hA_posR : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_pos
    have h2k_eq : (2 ^ k : ℤ) * (y : ℤ) - (B : ℤ) = (A : ℤ) * ((s.1 : ℤ) + 5 * q) := by
      push_cast at hq; linarith
    have hinvVal_full : invVal s (List.ofFn w) k (y : ℝ) = ((s.1 : ℤ) + 5 * q : ℝ) := by
      unfold invVal
      have hdrop : List.drop k (List.ofFn w) = [] := by rw [List.drop_eq_nil_iff]; simp
      have htake : List.take k (List.ofFn w) = List.ofFn w := by rw [List.take_of_length_le]; simp
      rw [hdrop, htake]; simp only [wordAff]
      have h2kR : (2 : ℝ) ^ k * (y : ℝ) - (B : ℝ) = (A : ℝ) * ((s.1 : ℝ) + 5 * (q : ℝ)) := by
        exact_mod_cast h2k_eq
      change ((2 : ℝ) ^ k * (y : ℝ) - (B : ℝ)) / (A : ℝ) = _
      rw [h2kR, mul_div_cancel_left₀ _ hA_posR.ne']
      push_cast; ring
    have ha_lt_val : (a : ℝ) < ((s.1 : ℤ) + 5 * q : ℝ) := by
      have h := hadm.2.1
      rw [List.length_ofFn, hxy, hinvVal_full] at h
      exact h
    have hval_le_b : ((s.1 : ℤ) + 5 * q : ℝ) ≤ (b : ℝ) := by
      have h := hadm.2.2
      rw [List.length_ofFn, hxy, hinvVal_full] at h
      exact h
    have hnn_int : (0 : ℤ) ≤ (s.1 : ℤ) + 5 * q := by
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hposR : (0 : ℝ) < ((s.1 : ℤ) + 5 * q : ℝ) := lt_of_le_of_lt ha_nn ha_lt_val
      have : (0 : ℝ) < (((s.1 : ℤ) + 5 * q : ℤ) : ℝ) := by exact_mod_cast hposR
      exact_mod_cast this.le
    set n := inv ⟨k, s, w⟩
    have hn_eq_int : (n : ℤ) = (s.1 : ℤ) + 5 * q := by
      dsimp only [n, inv]
      change (Int.toNat (((2 ^ k : ℤ) * (y : ℤ) - (B : ℤ)) / (A : ℤ)) : ℤ) = _
      rw [h2k_eq, Int.mul_ediv_cancel_left _ hA_posZ.ne', Int.toNat_of_nonneg hnn_int]
    have hn_eq_real : (n : ℝ) = ((s.1 : ℤ) + 5 * q : ℝ) := by exact_mod_cast hn_eq_int
    have hn_Ioc : n ∈ Finset.Ioc a b := by
      refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
      · exact_mod_cast (hn_eq_real ▸ ha_lt_val)
      · exact_mod_cast (hn_eq_real ▸ hval_le_b)
    have hn_mod5 : n % 5 = s.1 := by
      have hq_nn : 0 ≤ q := by have := s.2; omega
      have hn_nat : n = s.1 + 5 * q.toNat := by omega
      rw [hn_nat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
    have h2ky_nat : 2 ^ k * y = A * n + B := by
      have hZ : (2 ^ k : ℤ) * (y : ℤ) = (A : ℤ) * (n : ℤ) + (B : ℤ) := by
        rw [hn_eq_int]; linarith
      exact_mod_cast hZ
    -- Show `parityWord n k = List.ofFn w` via `parityWord_surj` + CRT + `parityWord_add_five_mul_two_pow`
    have hpw : parityWord n k = List.ofFn w := by
      obtain ⟨n₀, hn₀5, hw₀⟩ := parityWord_surj s (List.ofFn w)
      rw [List.length_ofFn] at hw₀
      have hc₀ := (wordAff_correct n₀ k).2
      have hfin₀ : (⟨n₀ % 5, Nat.mod_lt n₀ (by omega)⟩ : Fin 5) = s := Fin.ext hn₀5
      simp only [hfin₀, hw₀] at hc₀
      have hcopA : Nat.Coprime A (2 ^ k) := (Nat.coprime_two_right.mpr (wordAff_A_odd _ _)).pow_right k
      have hmod2 : n ≡ n₀ [MOD 2 ^ k] := by
        have h1 : (A * n + B) % 2 ^ k = 0 := by rw [← h2ky_nat]; simp
        have h2 : (A * n₀ + B) % 2 ^ k = 0 := by
          rw [← hc₀]; simp
        exact Nat.ModEq.cancel_left_of_coprime hcopA.symm
          (Nat.ModEq.add_right_cancel' B (by rw [Nat.ModEq, h1, h2]))
      have hmod5 : n ≡ n₀ [MOD 5] := by rw [Nat.ModEq, hn_mod5, hn₀5]
      have hcop52 : Nat.Coprime 5 (2 ^ k) := (by decide : Nat.Coprime 5 2).pow_right k
      have hmod : n ≡ n₀ [MOD 5 * 2 ^ k] := (Nat.modEq_and_modEq_iff_modEq_mul hcop52).mp ⟨hmod5, hmod2⟩
      set M := 5 * 2 ^ k
      have hp1 : parityWord n k = parityWord (n % M) k := by
        conv_lhs => rw [← Nat.mod_add_div n M]
        exact parityWord_add_five_mul_two_pow (n % M) k (n / M)
      have hp2 : parityWord n₀ k = parityWord (n₀ % M) k := by
        conv_lhs => rw [← Nat.mod_add_div n₀ M]
        exact parityWord_add_five_mul_two_pow (n₀ % M) k (n₀ / M)
      rw [hp1, hmod, ← hp2, hw₀]
    -- Deduce `T10^[k] n = y` and `firstPassageWithin T10 ⌊x⌋ K n = some y`
    have hTk : T10^[k] n = y := by
      have hc := (wordAff_correct n k).2
      have hfin : (⟨n % 5, Nat.mod_lt n (by omega)⟩ : Fin 5) = s := Fin.ext hn_mod5
      simp only [hfin, hpw] at hc
      have heq : 2 ^ k * T10^[k] n = 2 ^ k * y := hc.trans h2ky_nat.symm
      exact Nat.eq_of_mul_eq_mul_left (by positivity) heq
    have hfp : firstPassageWithin T10 (Nat.floor x) K n = some y := by
      rw [firstPassageWithin_eq_some_iff]
      refine ⟨k, hk_Icc.2, hTk, hyI.2, fun r hr => ?_⟩
      set i := k - r
      have hi_Icc : i ∈ Finset.Icc 1 (List.ofFn w).length := by
        rw [List.length_ofFn]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hbar := hadm.1 i hi_Icc
      rw [hxy] at hbar
      have hfin : (⟨n % 5, Nat.mod_lt n (by omega)⟩ : Fin 5) = s := Fin.ext hn_mod5
      have hinv_eq := invVal_parityWord_eq n k i (by omega)
      simp only [hfin, hpw, hTk] at hinv_eq
      rw [hinv_eq, show k - i = r by omega] at hbar
      have hfl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
      exact_mod_cast (lt_of_le_of_lt hfl hbar)
    exact Finset.mem_filter.mpr ⟨hn_Ioc, hfp⟩
  · -- Left inverse: `inv (fwd n) = n` for `n ∈ S`
    intro n hn
    have hn_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    have hn_fp := (Finset.mem_filter.mp hn).2
    rcases (firstPassageWithin_eq_some_iff T10 (Nat.floor x) K n y).mp hn_fp with
      ⟨k, _, hTk, hyB, hmin⟩
    have hr : reaches T10 (Nat.floor x) n := ⟨k, hTk.symm ▸ hyB⟩
    have hfind : Nat.find hr = k := by
      apply le_antisymm (Nat.find_min' hr (hTk.symm ▸ hyB))
      by_contra hlt
      have hgt := hmin (Nat.find hr) (Nat.lt_of_not_ge hlt)
      have hspec := Nat.find_spec hr
      omega
    have hfwd_eq : fwd n = ⟨k, ⟨n % 5, Nat.mod_lt n (by omega)⟩,
        fun idx : Fin k => (parityWord n k).get (idx.cast (parityWord_length n k).symm)⟩ := by
      dsimp only [fwd]
      simp only [hr, ↓reduceDIte]
      cases hfind
      rfl
    rw [hfwd_eq]
    dsimp only [inv]
    have hlist : List.ofFn (fun idx : Fin k => (parityWord n k).get (idx.cast (parityWord_length n k).symm)) =
        parityWord n k := by
      apply List.ext_getElem
      · simp [parityWord_length]
      · intro idx h1 h2; simp
    rw [hlist]
    have haff := (wordAff_correct n k).2
    rw [hTk] at haff
    have hA_ne : ((wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n k)).2.1 : ℤ) ≠ 0 :=
      Int.natCast_ne_zero.mpr (wordAff_A_pos _ _).ne'
    have hsub : (2 ^ k : ℤ) * (y : ℤ) -
        ((wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n k)).2.2 : ℤ) =
        ((wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n k)).2.1 : ℤ) * (n : ℤ) := by
      have hZ : (2 ^ k : ℤ) * (y : ℤ) =
          ((wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n k)).2.1 : ℤ) * (n : ℤ) +
          ((wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n k)).2.2 : ℤ) := by
        exact_mod_cast haff
      linarith
    rw [hsub, Int.mul_ediv_cancel_left _ hA_ne, Int.toNat_natCast]
  · -- Right inverse: `fwd (inv p) = p` for `p ∈ U.filter admPred`
    intro p hp
    rcases p with ⟨k, s, w⟩
    have hpU := Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1
    have hk_Icc := Finset.mem_Icc.mp hpU.1
    have hpadm := (Finset.mem_filter.mp hp).2
    dsimp only [admPred] at hpadm
    rcases hpadm with ⟨hadm, hdvd⟩
    rcases hdvd with ⟨q, hq⟩
    set A := (wordAff s (List.ofFn w)).2.1
    set B := (wordAff s (List.ofFn w)).2.2
    have hA_pos : 0 < A := wordAff_A_pos s (List.ofFn w)
    have hA_posZ : (0 : ℤ) < (A : ℤ) := Nat.cast_pos.mpr hA_pos
    have hA_posR : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_pos
    have h2k_eq : (2 ^ k : ℤ) * (y : ℤ) - (B : ℤ) = (A : ℤ) * ((s.1 : ℤ) + 5 * q) := by
      push_cast at hq; linarith
    have hinvVal_full : invVal s (List.ofFn w) k (y : ℝ) = ((s.1 : ℤ) + 5 * q : ℝ) := by
      unfold invVal
      have hdrop : List.drop k (List.ofFn w) = [] := by rw [List.drop_eq_nil_iff]; simp
      have htake : List.take k (List.ofFn w) = List.ofFn w := by rw [List.take_of_length_le]; simp
      rw [hdrop, htake]; simp only [wordAff]
      have h2kR : (2 : ℝ) ^ k * (y : ℝ) - (B : ℝ) = (A : ℝ) * ((s.1 : ℝ) + 5 * (q : ℝ)) := by
        exact_mod_cast h2k_eq
      change ((2 : ℝ) ^ k * (y : ℝ) - (B : ℝ)) / (A : ℝ) = _
      rw [h2kR, mul_div_cancel_left₀ _ hA_posR.ne']
      push_cast; ring
    have ha_lt_val : (a : ℝ) < ((s.1 : ℤ) + 5 * q : ℝ) := by
      have h := hadm.2.1; rw [List.length_ofFn, hxy, hinvVal_full] at h; exact h
    have hnn_int : (0 : ℤ) ≤ (s.1 : ℤ) + 5 * q := by
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hposR : (0 : ℝ) < (((s.1 : ℤ) + 5 * q : ℤ) : ℝ) := by
        exact_mod_cast (lt_of_le_of_lt ha_nn ha_lt_val)
      exact_mod_cast hposR.le
    set n := inv ⟨k, s, w⟩
    have hn_eq_int : (n : ℤ) = (s.1 : ℤ) + 5 * q := by
      dsimp only [n, inv]
      change (Int.toNat (((2 ^ k : ℤ) * (y : ℤ) - (B : ℤ)) / (A : ℤ)) : ℤ) = _
      rw [h2k_eq, Int.mul_ediv_cancel_left _ hA_posZ.ne', Int.toNat_of_nonneg hnn_int]
    have hn_mod5 : n % 5 = s.1 := by
      have hq_nn : 0 ≤ q := by have := s.2; omega
      have hn_nat : n = s.1 + 5 * q.toNat := by omega
      rw [hn_nat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
    have h2ky_nat : 2 ^ k * y = A * n + B := by
      have hZ : (2 ^ k : ℤ) * (y : ℤ) = (A : ℤ) * (n : ℤ) + (B : ℤ) := by rw [hn_eq_int]; linarith
      exact_mod_cast hZ
    have hpw : parityWord n k = List.ofFn w := by
      obtain ⟨n₀, hn₀5, hw₀⟩ := parityWord_surj s (List.ofFn w)
      rw [List.length_ofFn] at hw₀
      have hc₀ := (wordAff_correct n₀ k).2
      have hfin₀ : (⟨n₀ % 5, Nat.mod_lt n₀ (by omega)⟩ : Fin 5) = s := Fin.ext hn₀5
      simp only [hfin₀, hw₀] at hc₀
      have hcopA : Nat.Coprime A (2 ^ k) := (Nat.coprime_two_right.mpr (wordAff_A_odd _ _)).pow_right k
      have hmod2 : n ≡ n₀ [MOD 2 ^ k] := by
        have h1 : (A * n + B) % 2 ^ k = 0 := by rw [← h2ky_nat]; simp
        have h2 : (A * n₀ + B) % 2 ^ k = 0 := by rw [← hc₀]; simp
        exact Nat.ModEq.cancel_left_of_coprime hcopA.symm
          (Nat.ModEq.add_right_cancel' B (by rw [Nat.ModEq, h1, h2]))
      have hmod5 : n ≡ n₀ [MOD 5] := by rw [Nat.ModEq, hn_mod5, hn₀5]
      have hcop52 : Nat.Coprime 5 (2 ^ k) := (by decide : Nat.Coprime 5 2).pow_right k
      have hmod : n ≡ n₀ [MOD 5 * 2 ^ k] := (Nat.modEq_and_modEq_iff_modEq_mul hcop52).mp ⟨hmod5, hmod2⟩
      set M := 5 * 2 ^ k
      have hp1 : parityWord n k = parityWord (n % M) k := by
        conv_lhs => rw [← Nat.mod_add_div n M]
        exact parityWord_add_five_mul_two_pow (n % M) k (n / M)
      have hp2 : parityWord n₀ k = parityWord (n₀ % M) k := by
        conv_lhs => rw [← Nat.mod_add_div n₀ M]
        exact parityWord_add_five_mul_two_pow (n₀ % M) k (n₀ / M)
      rw [hp1, hmod, ← hp2, hw₀]
    have hTk : T10^[k] n = y := by
      have hc := (wordAff_correct n k).2
      have hfin : (⟨n % 5, Nat.mod_lt n (by omega)⟩ : Fin 5) = s := Fin.ext hn_mod5
      simp only [hfin, hpw] at hc
      exact Nat.eq_of_mul_eq_mul_left (by positivity) (hc.trans h2ky_nat.symm)
    have hmin : ∀ r < k, Nat.floor x < T10^[r] n := by
      intro r hr
      set i := k - r
      have hi_Icc : i ∈ Finset.Icc 1 (List.ofFn w).length := by
        rw [List.length_ofFn]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hbar := hadm.1 i hi_Icc
      rw [hxy] at hbar
      have hfin : (⟨n % 5, Nat.mod_lt n (by omega)⟩ : Fin 5) = s := Fin.ext hn_mod5
      have hinv_eq := invVal_parityWord_eq n k i (by omega)
      simp only [hfin, hpw, hTk] at hinv_eq
      rw [hinv_eq, show k - i = r by omega] at hbar
      have hfl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
      exact_mod_cast (lt_of_le_of_lt hfl hbar)
    have hr : reaches T10 (Nat.floor x) n := ⟨k, hTk.symm ▸ hyI.2⟩
    have hfind : Nat.find hr = k := by
      apply le_antisymm (Nat.find_min' hr (hTk.symm ▸ hyI.2))
      by_contra hlt
      have hgt := hmin (Nat.find hr) (Nat.lt_of_not_ge hlt)
      have hspec := Nat.find_spec hr
      omega
    dsimp only [fwd]
    simp only [hr, ↓reduceDIte]
    have hst_eq : (⟨n % 5, Nat.mod_lt n (by omega)⟩ : Fin 5) = s := Fin.ext hn_mod5
    have hfun_eq : (fun idx : Fin k => (parityWord n k).get (idx.cast (parityWord_length n k).symm)) = w := by
      funext idx
      have hget : (parityWord n k)[idx.1]'(by rw [parityWord_length]; exact idx.2) =
          (List.ofFn w)[idx.1]'(by simp) := by simp [hpw]
      simpa using hget
    have hmk : ∀ (k' : ℕ) (_hk' : k' = k),
        (⟨k', (⟨n % 5, Nat.mod_lt n (by omega)⟩,
          fun idx : Fin k' => (parityWord n k').get (idx.cast (parityWord_length n k').symm))⟩ :
          Σ k : ℕ, Fin 5 × (Fin k → Bool)) = ⟨k, s, w⟩ := by
      rintro k' rfl
      exact congrArg (Sigma.mk k') (Prod.ext hst_eq hfun_eq)
    exact hmk (Nat.find hr) hfind
  · -- Value equality: `1 / (n : ℝ) = 1 / invVal (fwd n) ... y`
    intro n hn
    have hn_fp := (Finset.mem_filter.mp hn).2
    rcases (firstPassageWithin_eq_some_iff T10 (Nat.floor x) K n y).mp hn_fp with
      ⟨k, _, hTk, hyB, hmin⟩
    have hr : reaches T10 (Nat.floor x) n := ⟨k, hTk.symm ▸ hyB⟩
    have hfind : Nat.find hr = k := by
      apply le_antisymm (Nat.find_min' hr (hTk.symm ▸ hyB))
      by_contra hlt
      have hgt := hmin (Nat.find hr) (Nat.lt_of_not_ge hlt)
      have hspec := Nat.find_spec hr
      omega
    have hfwd_eq : fwd n = ⟨k, ⟨n % 5, Nat.mod_lt n (by omega)⟩,
        fun idx : Fin k => (parityWord n k).get (idx.cast (parityWord_length n k).symm)⟩ := by
      dsimp only [fwd]
      simp only [hr, ↓reduceDIte]
      cases hfind
      rfl
    rw [hfwd_eq]
    have hlist : List.ofFn (fun idx : Fin k => (parityWord n k).get (idx.cast (parityWord_length n k).symm)) =
        parityWord n k := by
      apply List.ext_getElem
      · simp [parityWord_length]
      · intro idx h1 h2; simp
    dsimp only
    rw [hlist, ← hTk, invVal_parityWord_eq n k k le_rfl, Nat.sub_self, Function.iterate_zero, id_eq]

/-- Exact formula expressing `(Q / y) * exactMeasure x a b Z (y / x) (y : ZMod Q)` as the
    slope-weighted sum over admitted words compatible with `y (mod 5 * A_w)`. -/
lemma exactMeasure_diag_eq_slope_sum (x : ℝ) (a b : ℕ) (Z : ℝ) (y : ℕ) :
    ((stageQ x : ℝ) / (y : ℝ)) *
      exactMeasure x (a : ℝ) (b : ℝ) Z ((y : ℝ) / x) (y : ZMod (stageQ x)) =
    (1 / Z) * ∑ k ∈ Finset.Icc 1 (stageK x), ∑ s : Fin 5, ∑ w : Fin k → Bool,
      if exactAdmits x (a : ℝ) (b : ℝ) s (List.ofFn w) ((y : ℝ) / x) ∧
         ((5 * (wordAff s (List.ofFn w)).2.1 : ℕ) : ℤ) ∣
           ((2 ^ k : ℤ) * (y : ℤ) -
             (((wordAff s (List.ofFn w)).2.1 : ℤ) * (s.1 : ℤ) +
               ((wordAff s (List.ofFn w)).2.2 : ℤ))) then
        ((wordAff s (List.ofFn w)).2.1 : ℝ) / ((2 : ℝ) ^ k * (y : ℝ))
      else 0 := by
  set K := stageK x
  let Q := stageQ x
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (stageQ_pos x)
  unfold exactMeasure exactAgeMeasure
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro k hk
  have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro w _
  set A := (wordAff s (List.ofFn w)).2.1
  set B := (wordAff s (List.ofFn w)).2.2
  have h5A_dvd : 5 * A ∣ Q := by
    have h := five_mul_wordAff_A_dvd_stageQ x s (List.ofFn w) (by rw [List.length_ofFn]; exact hkK)
    exact h
  have hdvd_iff :
      (((5 * A : ℕ) : ℤ) ∣ ((2 ^ k : ℤ) * (((y : ZMod Q).val : ℕ) : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ)))) ↔
      (((5 * A : ℕ) : ℤ) ∣ ((2 ^ k : ℤ) * (y : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ)))) := by
    have hval : ((y : ZMod Q).val : ℕ) = y % Q := by rw [ZMod.val_natCast]
    rw [hval]
    have hmodQ : (Q : ℤ) ∣ ((y % Q : ℕ) : ℤ) - (y : ℤ) := by
      refine ⟨-((y / Q : ℕ) : ℤ), ?_⟩
      have hdm : Q * (y / Q) + y % Q = y := Nat.div_add_mod y Q
      have hdmZ : (Q : ℤ) * ((y / Q : ℕ) : ℤ) + ((y % Q : ℕ) : ℤ) = (y : ℤ) := by exact_mod_cast hdm
      linarith
    have h5A_Z : ((5 * A : ℕ) : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr h5A_dvd
    have hdiff_dvd : ((5 * A : ℕ) : ℤ) ∣
        (((2 ^ k : ℤ) * ((y % Q : ℕ) : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ))) -
         ((2 ^ k : ℤ) * (y : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ)))) := by
      have hrew :
          ((2 ^ k : ℤ) * ((y % Q : ℕ) : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ))) -
          ((2 ^ k : ℤ) * (y : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ))) =
          (2 ^ k : ℤ) * (((y % Q : ℕ) : ℤ) - (y : ℤ)) := by ring
      rw [hrew]
      exact dvd_mul_of_dvd_right (h5A_Z.trans hmodQ) _
    constructor
    · intro h1
      have hsub := dvd_sub h1 hdiff_dvd
      have hrew :
          ((2 ^ k : ℤ) * ((y % Q : ℕ) : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ))) -
          (((2 ^ k : ℤ) * ((y % Q : ℕ) : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ))) -
            ((2 ^ k : ℤ) * (y : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ)))) =
          (2 ^ k : ℤ) * (y : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ)) := by ring
      rwa [hrew] at hsub
    · intro h2
      have hadd := dvd_add h2 hdiff_dvd
      have hrew :
          ((2 ^ k : ℤ) * (y : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ))) +
          (((2 ^ k : ℤ) * ((y % Q : ℕ) : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ))) -
            ((2 ^ k : ℤ) * (y : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ)))) =
          (2 ^ k : ℤ) * ((y % Q : ℕ) : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ)) := by ring
      rwa [hrew] at hadd
  by_cases hadm : exactAdmits x (a : ℝ) (b : ℝ) s (List.ofFn w) ((y : ℝ) / x)
  · simp only [eq_true hadm, true_and, ↓reduceIte]
    have hA_pos : 0 < A := wordAff_A_pos _ _
    rw [wordResDist_eq_indicator_of_dvd (stageQ_odd x) k s hA_pos h5A_dvd B (y : ZMod Q)]
    by_cases hd : ((5 * A : ℕ) : ℤ) ∣ ((2 ^ k : ℤ) * (y : ℤ) - ((A : ℤ) * (s.1 : ℤ) + (B : ℤ)))
    · simp only [eq_true (hdvd_iff.mpr hd), eq_true hd, ↓reduceIte]
      push_cast
      rw [show (Q : ℝ) / (y : ℝ) * (1 / (5 * (2 : ℝ) ^ k) * (5 * (A : ℝ) / (Q : ℝ))) =
            ((Q : ℝ) / (Q : ℝ)) * ((A : ℝ) / ((2 : ℝ) ^ k * (y : ℝ))) by ring,
        div_self hQ_pos.ne', one_mul]
    · simp only [eq_false (mt hdvd_iff.mp hd), eq_false hd, ↓reduceIte, mul_zero]
  · simp only [eq_false hadm, false_and, ↓reduceIte, mul_zero]

/-- **Section 3 Weight-Replacement `L^1` Bound:**
    Replacing `1 / v_k` by `A_w / (2^k * y)` across all `y ∈ (x/2, x]` changes the bounded-step
    harmonic landing distribution from `Finset.Ioc a b` by at most `2 * K / x` in `L^1`. -/
theorem landingProb_l1_exactMeasure (x : ℝ) (hx : 2 ≤ x) (a b : ℕ)
    (ha : x ≤ (a : ℝ)) (h2a : 2 * a ≤ b) (hKx : 2 * (stageK x : ℝ) < x) :
    let Z := harmonicSum (Finset.Ioc a b)
    (∑ y ∈ Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x),
      |landingProb x a b y -
        ((stageQ x : ℝ) / (y : ℝ)) *
          exactMeasure x (a : ℝ) (b : ℝ) Z ((y : ℝ) / x) (y : ZMod (stageQ x))|) ≤
    2 * (stageK x : ℝ) / x := by
  dsimp only
  set K := stageK x
  set Z := harmonicSum (Finset.Ioc a b)
  have hx_pos : 0 < x := by linarith
  have ha1 : 1 ≤ a := by exact_mod_cast (show (1 : ℝ) ≤ (a : ℝ) by linarith)
  have hZ_ge : (1 / 2 : ℝ) ≤ Z := harmonicSum_Ioc_ge_half ha1 h2a
  have hZ_pos : 0 < Z := by linarith
  -- Pointwise at each `y ∈ Ioc ⌊x/2⌋ ⌊x⌋`, bound `|landingProb - exactMeasure_diag| ≤ (2*K/x) * landingProb`
  have hpt : ∀ y ∈ Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x),
      |landingProb x a b y -
        ((stageQ x : ℝ) / (y : ℝ)) *
          exactMeasure x (a : ℝ) (b : ℝ) Z ((y : ℝ) / x) (y : ZMod (stageQ x))| ≤
      (2 * (K : ℝ) / x) * landingProb x a b y := by
    intro y hy
    have hyI := Finset.mem_Ioc.mp hy
    have hy_gt : x / 2 < (y : ℝ) := by
      have h1 : x / 2 < (Nat.floor (x / 2) : ℝ) + 1 := Nat.lt_floor_add_one (x / 2)
      have h2 : (Nat.floor (x / 2) : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hyI.1
      linarith
    have hy_le : (y : ℝ) ≤ x :=
      (show (y : ℝ) ≤ (Nat.floor x : ℝ) by exact_mod_cast hyI.2).trans (Nat.floor_le (by linarith))
    have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
    unfold landingProb
    rw [landingMass_eq_exact_sum x hx a b ha y hy, exactMeasure_diag_eq_slope_sum x a b Z y]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Z), mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    by_cases hcond : exactAdmits x (a : ℝ) (b : ℝ) s (List.ofFn w) ((y : ℝ) / x) ∧
        ((5 * (wordAff s (List.ofFn w)).2.1 : ℕ) : ℤ) ∣
          ((2 ^ k : ℤ) * (y : ℤ) -
            (((wordAff s (List.ofFn w)).2.1 : ℤ) * (s.1 : ℤ) +
              ((wordAff s (List.ofFn w)).2.2 : ℤ)))
    · simp only [eq_true hcond, ↓reduceIte]
      have h2k_lt : 2 * ((List.ofFn w).length : ℝ) < x := by
        rw [List.length_ofFn]
        have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
        linarith
      have hwt := (inverse_affine_interval_and_weight x (a : ℝ) (b : ℝ) hx_pos s (List.ofFn w)
        h2k_lt (y : ℝ)).2 hy_gt hy_le hcond.1
      rw [List.length_ofFn] at hwt
      -- Also `A / (2^k * y) ≤ 1 / invVal s (ofFn w) k y` since `0 < invVal ≤ idealVal = y * 2^k / A`
      have hinv_pos : 0 < invVal s (List.ofFn w) k (y : ℝ) := by
        have hgt := hcond.1.2.1
        rw [List.length_ofFn, mul_div_cancel₀ _ hx_pos.ne'] at hgt
        have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
        exact lt_trans ha_pos hgt
      have hinv_le : invVal s (List.ofFn w) k (y : ℝ) ≤
          (y : ℝ) * (2 : ℝ) ^ k / ((wordAff s (List.ofFn w)).2.1 : ℝ) := by
        have hle := invVal_le_idealVal s (List.ofFn w) k (y : ℝ)
        unfold idealVal at hle
        have hdrop : List.drop k (List.ofFn w) = [] := by rw [List.drop_eq_nil_iff]; simp
        have htake : List.take k (List.ofFn w) = List.ofFn w := by rw [List.take_of_length_le]; simp
        rw [hdrop, htake] at hle
        simpa [wordAff] using hle
      have hslope_le : ((wordAff s (List.ofFn w)).2.1 : ℝ) / ((2 : ℝ) ^ k * (y : ℝ)) ≤
          (1 : ℝ) / invVal s (List.ofFn w) k (y : ℝ) := by
        have hA_pos : (0 : ℝ) < ((wordAff s (List.ofFn w)).2.1 : ℝ) :=
          Nat.cast_pos.mpr (wordAff_A_pos _ _)
        have h1 := one_div_le_one_div_of_le hinv_pos hinv_le
        have hrew : (1 : ℝ) / ((y : ℝ) * (2 : ℝ) ^ k / ((wordAff s (List.ofFn w)).2.1 : ℝ)) =
            ((wordAff s (List.ofFn w)).2.1 : ℝ) / ((2 : ℝ) ^ k * (y : ℝ)) := by
          field_simp [hA_pos.ne', hy_pos.ne']
        linarith
      have hk_le : 2 * (k : ℝ) / x ≤ 2 * (K : ℝ) / x := by
        apply div_le_div_of_nonneg_right _ hx_pos.le
        have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
        linarith
      exact hwt.trans (mul_le_mul hk_le hslope_le (by positivity) (by positivity))
    · simp only [eq_false hcond, ↓reduceIte, sub_self, abs_zero, mul_zero, le_rfl]
  -- Sum `landingProb x a b y` over `y ∈ Ioc ⌊x/2⌋ ⌊x⌋`: at most `1`
  have hsum_lp_le1 :
      (∑ y ∈ Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x), landingProb x a b y) ≤ 1 := by
    unfold landingProb
    rw [← Finset.mul_sum, one_div_mul_eq_div, div_le_one hZ_pos]
    have hdisj : Set.PairwiseDisjoint
        (↑(Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x)) : Set ℕ)
        (fun y => (Finset.Ioc a b).filter (fun n => firstPassageWithin T10 (Nat.floor x) K n = some y)) := by
      intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (Option.some.inj (e1.symm.trans e2))
    rw [← Finset.sum_biUnion hdisj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨_, _, hn'⟩
      exact (Finset.mem_filter.mp hn').1
    · intro n _ _; positivity
  calc
    (∑ y ∈ Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x),
        |landingProb x a b y -
          ((stageQ x : ℝ) / (y : ℝ)) *
            exactMeasure x (a : ℝ) (b : ℝ) Z ((y : ℝ) / x) (y : ZMod (stageQ x))|)
        ≤ ∑ y ∈ Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x),
            (2 * (K : ℝ) / x) * landingProb x a b y := Finset.sum_le_sum hpt
    _ = (2 * (K : ℝ) / x) * ∑ y ∈ Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x), landingProb x a b y := by
          rw [← Finset.mul_sum]
    _ ≤ (2 * (K : ℝ) / x) * 1 := mul_le_mul_of_nonneg_left hsum_lp_le1 (by positivity)
    _ = 2 * (K : ℝ) / x := mul_one _

/-! ## 2. Length-`Q` Block Diagonal-vs-Period-Average Bound and Cell Parameters -/

/-- Elementary length-`Q` block comparison between a harmonic-weighted diagonal evaluation
    `∑_{y ∈ (L₀, U₀]} (1/y) * F(y, y mod Q)` and its `Q`-period average:
    error is controlled by the number of integer jump points `J_chg.card` where `F(y, ·) ≠ F(y+1, ·)`
    plus the harmonic variation `U₀ / L₀` across clean full periods. -/
theorem harmonic_diag_vs_period_avg_le {L₀ U₀ Q : ℕ} (hL₀ : 1 ≤ L₀) (hLU : L₀ ≤ U₀)
    [NeZero Q] (F : ℕ → ZMod Q → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ y ∈ Finset.Ioc L₀ U₀, ∀ r : ZMod Q, 0 ≤ F y r ∧ F y r ≤ M) :
    let J_chg := open Classical in
      (Finset.Ioc L₀ U₀).filter (fun y => y < U₀ ∧ ∃ r : ZMod Q, F y r ≠ F (y + 1) r)
    |(∑ y ∈ Finset.Ioc L₀ U₀, ((1 : ℝ) / (y : ℝ)) * F y (y : ZMod Q)) -
     (∑ y ∈ Finset.Ioc L₀ U₀, ((1 : ℝ) / (y : ℝ)) * (((1 : ℝ) / (Q : ℝ)) * ∑ r : ZMod Q, F y r))| ≤
    ((J_chg.card : ℝ) + 1 + (U₀ : ℝ) / (L₀ : ℝ)) * ((Q : ℝ) * M / (L₀ : ℝ)) := by
  classical
  dsimp only
  set J_chg := (Finset.Ioc L₀ U₀).filter (fun y => y < U₀ ∧ ∃ r : ZMod Q, F y r ≠ F (y + 1) r)
  have hQ_posN : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_posN
  have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  set m_max := (U₀ - L₀) / Q
  let blk : ℕ → Finset ℕ := fun m => Finset.Ico (L₀ + 1 + m * Q) (L₀ + 1 + (m + 1) * Q)
  let tail : Finset ℕ := Finset.Ico (L₀ + 1 + m_max * Q) (U₀ + 1)
  have hmQ_le : m_max * Q ≤ U₀ - L₀ := Nat.div_mul_le_self (U₀ - L₀) Q
  have htail_len : U₀ + 1 - (L₀ + 1 + m_max * Q) < Q := by
    have hrem : (U₀ - L₀) % Q < Q := Nat.mod_lt _ hQ_posN
    have hdm : Q * m_max + (U₀ - L₀) % Q = U₀ - L₀ := Nat.div_add_mod (U₀ - L₀) Q
    have hcomm : m_max * Q = Q * m_max := mul_comm m_max Q
    omega
  -- Exact disjoint decomposition `Finset.Ioc L₀ U₀ = ((range m_max).biUnion blk) ∪ tail`
  have hblk_disj : Set.PairwiseDisjoint (↑(Finset.range m_max) : Set ℕ) blk := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun, blk]
    rw [Finset.disjoint_left]
    intro y h1 h2
    have hm1 := Finset.mem_Ico.mp h1
    have hm2 := Finset.mem_Ico.mp h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m₁ + 1) * Q ≤ m₂ * Q := Nat.mul_le_mul_right Q hlt
      omega
    · have : (m₂ + 1) * Q ≤ m₁ * Q := Nat.mul_le_mul_right Q hgt
      omega
  have htail_disj : Disjoint ((Finset.range m_max).biUnion blk) tail := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨m, hm, hym⟩
    have hm_lt : m < m_max := Finset.mem_range.mp hm
    have hy1 := Finset.mem_Ico.mp hym
    have hy2 := Finset.mem_Ico.mp h2
    have : (m + 1) * Q ≤ m_max * Q := Nat.mul_le_mul_right Q hm_lt
    omega
  have hcover : Finset.Ioc L₀ U₀ = (Finset.range m_max).biUnion blk ∪ tail := by
    ext y
    simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, blk, tail,
      Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hlt : y < L₀ + 1 + m_max * Q
      · left
        set m := (y - (L₀ + 1)) / Q
        have hdm : Q * m + (y - (L₀ + 1)) % Q = y - (L₀ + 1) := Nat.div_add_mod _ Q
        have hrem : (y - (L₀ + 1)) % Q < Q := Nat.mod_lt _ hQ_posN
        have hm_lt : m < m_max := by
          have : y - (L₀ + 1) < m_max * Q := by omega
          exact (Nat.div_lt_iff_lt_mul hQ_posN).mpr this
        have hcomm : m * Q = Q * m := mul_comm m Q
        have hsucc : (m + 1) * Q = m * Q + Q := by ring
        exact ⟨m, hm_lt, by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
    · rintro (⟨m, hm, h1, h2⟩ | ⟨h1, h2⟩)
      · have : (m + 1) * Q ≤ m_max * Q := Nat.mul_le_mul_right Q hm
        omega
      · omega
  let Δ_y : ℕ → ℝ := fun y =>
    ((1 : ℝ) / (y : ℝ)) * F y (y : ZMod Q) -
    ((1 : ℝ) / (y : ℝ)) * (((1 : ℝ) / (Q : ℝ)) * ∑ r : ZMod Q, F y r)
  have hsum_decomp :
      (∑ y ∈ Finset.Ioc L₀ U₀, ((1 : ℝ) / (y : ℝ)) * F y (y : ZMod Q)) -
      (∑ y ∈ Finset.Ioc L₀ U₀, ((1 : ℝ) / (y : ℝ)) * (((1 : ℝ) / (Q : ℝ)) * ∑ r : ZMod Q, F y r)) =
      (∑ m ∈ Finset.range m_max, ∑ y ∈ blk m, Δ_y y) + ∑ y ∈ tail, Δ_y y := by
    rw [← Finset.sum_sub_distrib]
    change ∑ y ∈ Finset.Ioc L₀ U₀, Δ_y y = _
    rw [hcover, Finset.sum_union htail_disj, Finset.sum_biUnion hblk_disj]
  -- Trivial bound `|Δ_y y| ≤ M / L₀` for every `y ∈ Ioc L₀ U₀`
  have hΔ_triv : ∀ y ∈ Finset.Ioc L₀ U₀, |Δ_y y| ≤ M / (L₀ : ℝ) := by
    intro y hy
    have hyI := Finset.mem_Ioc.mp hy
    have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1y : (1 : ℝ) / (y : ℝ) ≤ 1 / (L₀ : ℝ) :=
      one_div_le_one_div_of_le hL₀_pos (by exact_mod_cast hyI.1.le)
    have hF1 := hF y hy (y : ZMod Q)
    have havg_nn : 0 ≤ ((1 : ℝ) / (Q : ℝ)) * ∑ r : ZMod Q, F y r :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => (hF y hy r).1))
    have havg_le : ((1 : ℝ) / (Q : ℝ)) * ∑ r : ZMod Q, F y r ≤ M := by
      have hsum : (∑ r : ZMod Q, F y r) ≤ (Q : ℝ) * M := by
        calc (∑ r : ZMod Q, F y r) ≤ ∑ _r : ZMod Q, M := Finset.sum_le_sum (fun r _ => (hF y hy r).2)
          _ = (Q : ℝ) * M := by simp [ZMod.card Q]
      calc ((1 : ℝ) / (Q : ℝ)) * ∑ r : ZMod Q, F y r
          ≤ ((1 : ℝ) / (Q : ℝ)) * ((Q : ℝ) * M) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = M := by field_simp [hQ_pos.ne']
    dsimp only [Δ_y]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (y : ℝ))]
    have habs : |F y (y : ZMod Q) - ((1 : ℝ) / (Q : ℝ)) * ∑ r : ZMod Q, F y r| ≤ M := by
      rw [abs_le]; constructor <;> linarith
    calc (1 / (y : ℝ)) * |F y (y : ZMod Q) - ((1 : ℝ) / (Q : ℝ)) * ∑ r : ZMod Q, F y r|
        ≤ (1 / (L₀ : ℝ)) * M := mul_le_mul h1y habs (abs_nonneg _) (by positivity)
      _ = M / (L₀ : ℝ) := by ring
  -- Tail block bound: `|∑ y ∈ tail, Δ_y y| ≤ Q * M / L₀`
  have htail_bound : |∑ y ∈ tail, Δ_y y| ≤ (Q : ℝ) * M / (L₀ : ℝ) := by
    have hsub : tail ⊆ Finset.Ioc L₀ U₀ := by
      rw [hcover]; exact Finset.subset_union_right
    calc |∑ y ∈ tail, Δ_y y|
        ≤ ∑ y ∈ tail, |Δ_y y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ tail, M / (L₀ : ℝ) := Finset.sum_le_sum (fun y hy => hΔ_triv y (hsub hy))
      _ = (tail.card : ℝ) * (M / (L₀ : ℝ)) := by simp
      _ ≤ (Q : ℝ) * (M / (L₀ : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            dsimp only [tail]
            rw [Nat.card_Ico]
            exact_mod_cast htail_len.le
      _ = (Q : ℝ) * M / (L₀ : ℝ) := by ring
  -- Dirty block bound: `|∑ y ∈ blk m, Δ_y y| ≤ Q * M / L₀` for ANY `m < m_max`
  have hblk_triv : ∀ m ∈ Finset.range m_max, |∑ y ∈ blk m, Δ_y y| ≤ (Q : ℝ) * M / (L₀ : ℝ) := by
    intro m hm
    have hsub : blk m ⊆ Finset.Ioc L₀ U₀ := by
      rw [hcover]
      exact (Finset.subset_biUnion_of_mem blk hm).trans Finset.subset_union_left
    calc |∑ y ∈ blk m, Δ_y y|
        ≤ ∑ y ∈ blk m, |Δ_y y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ blk m, M / (L₀ : ℝ) := Finset.sum_le_sum (fun y hy => hΔ_triv y (hsub hy))
      _ = ((blk m).card : ℝ) * (M / (L₀ : ℝ)) := by simp
      _ = (Q : ℝ) * M / (L₀ : ℝ) := by
            have hc : (blk m).card = Q := by
              dsimp only [blk]; rw [Nat.card_Ico]
              have : (m + 1) * Q = m * Q + Q := by ring
              omega
            rw [hc]; ring
  -- Clean block bound: if `Disjoint (blk m) J_chg`, `|∑ y ∈ blk m, Δ_y y| ≤ Q^2 * M / L₀^2`
  have hblk_clean : ∀ m ∈ Finset.range m_max, Disjoint (blk m) J_chg →
      |∑ y ∈ blk m, Δ_y y| ≤ (Q : ℝ) ^ 2 * M / (L₀ : ℝ) ^ 2 := by
    intro m hm hdisj
    set y₀ := L₀ + 1 + m * Q
    have hm_lt : m < m_max := Finset.mem_range.mp hm
    have hsub : blk m ⊆ Finset.Ioc L₀ U₀ := by
      rw [hcover]
      exact (Finset.subset_biUnion_of_mem blk hm).trans Finset.subset_union_left
    have hy₀_mem : y₀ ∈ Finset.Ioc L₀ U₀ := hsub (Finset.mem_Ico.mpr ⟨le_rfl, by
      have hq : (m + 1) * Q = m * Q + Q := by ring
      omega⟩)
    -- `F (y₀ + t) r = F y₀ r` for all `t < Q` by induction on `t`
    have hconst : ∀ t < Q, ∀ r : ZMod Q, F (y₀ + t) r = F y₀ r := by
      intro t ht
      induction t with
      | zero => intro r; simp
      | succ t ih =>
        intro r
        have hmem_t : y₀ + t ∈ blk m := Finset.mem_Ico.mpr ⟨by omega, by
          have hq : (m + 1) * Q = m * Q + Q := by ring
          omega⟩
        have hnotJ : y₀ + t ∉ J_chg := Finset.disjoint_left.mp hdisj hmem_t
        have hlt_U : y₀ + t < U₀ := by
          have h1 : (m + 1) * Q ≤ m_max * Q := Nat.mul_le_mul_right Q hm_lt
          have h2 : (m + 1) * Q = m * Q + Q := by ring
          omega
        have heq_step : F (y₀ + t) r = F (y₀ + t + 1) r := by
          by_contra hne
          exact hnotJ (Finset.mem_filter.mpr ⟨hsub hmem_t, hlt_U, r, hne⟩)
        rw [show y₀ + (t + 1) = y₀ + t + 1 by omega, ← heq_step]
        exact ih (by omega) r
    -- Reindex `blk m` as `y₀ + t` (`t : Fin Q`)
    have hreindex : ∀ (g : ℕ → ℝ),
        (∑ y ∈ blk m, g y) = ∑ t : Fin Q, g (y₀ + t.1) := by
      intro g
      symm
      apply Finset.sum_nbij (fun t : Fin Q => y₀ + t.1)
      · intro t _
        dsimp only [blk]
        have : (m + 1) * Q = m * Q + Q := by ring
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro t₁ _ t₂ _ heq
        dsimp only at heq; exact Fin.ext (by omega)
      · intro y hy
        have hym := Finset.mem_Ico.mp (Finset.mem_coe.mp hy)
        have hsucc : (m + 1) * Q = m * Q + Q := by ring
        exact ⟨⟨y - y₀, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
      · intro _ _; rfl
    -- Bijection `t : Fin Q ↦ ((y₀ + t.1 : ℕ) : ZMod Q)`
    have hbij : Function.Bijective (fun t : Fin Q => ((y₀ + t.1 : ℕ) : ZMod Q)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp [ZMod.card Q]⟩
      intro t₁ t₂ heq
      have hadd : (y₀ : ZMod Q) + (t₁.1 : ZMod Q) = (y₀ : ZMod Q) + (t₂.1 : ZMod Q) := by
        simpa [Nat.cast_add] using heq
      have hcast : (t₁.1 : ZMod Q) = (t₂.1 : ZMod Q) := add_left_cancel hadd
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt t₁.2, ZMod.val_natCast_of_lt t₂.2] at hval
      exact Fin.ext hval
    set S_y₀ : ℝ := ∑ r : ZMod Q, F y₀ r
    have hS_nn : 0 ≤ S_y₀ := Finset.sum_nonneg (fun r _ => (hF y₀ hy₀_mem r).1)
    have hS_le : S_y₀ ≤ (Q : ℝ) * M := by
      calc S_y₀ ≤ ∑ _r : ZMod Q, M := Finset.sum_le_sum (fun r _ => (hF y₀ hy₀_mem r).2)
        _ = (Q : ℝ) * M := by simp [ZMod.card Q]
    have hdiag_S : (∑ t : Fin Q, F y₀ ((y₀ + t.1 : ℕ) : ZMod Q)) = S_y₀ :=
      Fintype.sum_bijective (fun t : Fin Q => ((y₀ + t.1 : ℕ) : ZMod Q)) hbij _ _ (fun _ => rfl)
    have hinv_diff : ∀ t : Fin Q,
        0 ≤ (1 : ℝ) / (y₀ : ℝ) - (1 : ℝ) / ((y₀ + t.1 : ℕ) : ℝ) ∧
        (1 : ℝ) / (y₀ : ℝ) - (1 : ℝ) / ((y₀ + t.1 : ℕ) : ℝ) ≤ (Q : ℝ) / (L₀ : ℝ) ^ 2 := by
      intro t
      have hy₀_pos : (0 : ℝ) < (y₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hyt_pos : (0 : ℝ) < ((y₀ + t.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle : (y₀ : ℝ) ≤ ((y₀ + t.1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right y₀ t.1
      constructor
      · exact sub_nonneg.mpr (one_div_le_one_div_of_le hy₀_pos hle)
      · have hrew : (1 : ℝ) / (y₀ : ℝ) - (1 : ℝ) / ((y₀ + t.1 : ℕ) : ℝ) =
            (t.1 : ℝ) / ((y₀ : ℝ) * ((y₀ + t.1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hy₀_pos.ne', hyt_pos.ne']; ring
        rw [hrew]
        have htQ : (t.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast t.2.le
        have hden : (L₀ : ℝ) ^ 2 ≤ (y₀ : ℝ) * ((y₀ + t.1 : ℕ) : ℝ) := by
          have hL1 : (L₀ : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast (show L₀ ≤ y₀ by omega)
          have hL2 : (L₀ : ℝ) ≤ ((y₀ + t.1 : ℕ) : ℝ) := by exact_mod_cast (show L₀ ≤ y₀ + t.1 by omega)
          have := mul_le_mul hL1 hL2 hL₀_pos.le hy₀_pos.le
          linarith [sq (L₀ : ℝ)]
        exact div_le_div₀ (by positivity) htQ (pow_pos hL₀_pos 2) hden
    -- Compare both `diag` and `avg` on `blk m` to `(1 / y₀) * S_y₀`
    have hzero_ref :
        (∑ t : Fin Q, ((1 : ℝ) / (y₀ : ℝ)) * F y₀ ((y₀ + t.1 : ℕ) : ZMod Q)) =
        ∑ t : Fin Q, ((1 : ℝ) / (y₀ : ℝ)) * (((1 : ℝ) / (Q : ℝ)) * S_y₀) := by
      rw [← Finset.mul_sum, hdiag_S, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hQ_pos.ne']
    have hrew_blk :
        (∑ y ∈ blk m, Δ_y y) =
        (∑ t : Fin Q, (((1 : ℝ) / ((y₀ + t.1 : ℕ) : ℝ)) - (1 : ℝ) / (y₀ : ℝ)) *
          (F y₀ ((y₀ + t.1 : ℕ) : ZMod Q) - ((1 : ℝ) / (Q : ℝ)) * S_y₀)) := by
      rw [hreindex Δ_y]
      have h1 : (∑ t : Fin Q, Δ_y (y₀ + t.1)) =
          (∑ t : Fin Q, ((1 : ℝ) / ((y₀ + t.1 : ℕ) : ℝ)) * F y₀ ((y₀ + t.1 : ℕ) : ZMod Q)) -
          (∑ t : Fin Q, ((1 : ℝ) / ((y₀ + t.1 : ℕ) : ℝ)) * (((1 : ℝ) / (Q : ℝ)) * S_y₀)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro t _
        dsimp only [Δ_y, S_y₀]
        rw [hconst t.1 t.2]
        congr 2; congr 1
        apply Finset.sum_congr rfl; intro r _
        exact hconst t.1 t.2 r
      rw [h1]
      have h2 :
          (∑ t : Fin Q, (((1 : ℝ) / ((y₀ + t.1 : ℕ) : ℝ)) - (1 : ℝ) / (y₀ : ℝ)) *
            (F y₀ ((y₀ + t.1 : ℕ) : ZMod Q) - ((1 : ℝ) / (Q : ℝ)) * S_y₀)) =
          ((∑ t : Fin Q, ((1 : ℝ) / ((y₀ + t.1 : ℕ) : ℝ)) * F y₀ ((y₀ + t.1 : ℕ) : ZMod Q)) -
           (∑ t : Fin Q, ((1 : ℝ) / ((y₀ + t.1 : ℕ) : ℝ)) * (((1 : ℝ) / (Q : ℝ)) * S_y₀))) -
          ((∑ t : Fin Q, ((1 : ℝ) / (y₀ : ℝ)) * F y₀ ((y₀ + t.1 : ℕ) : ZMod Q)) -
           (∑ t : Fin Q, ((1 : ℝ) / (y₀ : ℝ)) * (((1 : ℝ) / (Q : ℝ)) * S_y₀))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro t _; ring
      rw [h2, hzero_ref, sub_self, sub_zero]
    rw [hrew_blk]
    calc
      |∑ t : Fin Q, (((1 : ℝ) / ((y₀ + t.1 : ℕ) : ℝ)) - (1 : ℝ) / (y₀ : ℝ)) *
          (F y₀ ((y₀ + t.1 : ℕ) : ZMod Q) - ((1 : ℝ) / (Q : ℝ)) * S_y₀)|
          ≤ ∑ t : Fin Q, |(((1 : ℝ) / ((y₀ + t.1 : ℕ) : ℝ)) - (1 : ℝ) / (y₀ : ℝ)) *
              (F y₀ ((y₀ + t.1 : ℕ) : ZMod Q) - ((1 : ℝ) / (Q : ℝ)) * S_y₀)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin Q, ((Q : ℝ) / (L₀ : ℝ) ^ 2) * M := by
            apply Finset.sum_le_sum; intro t _
            rw [abs_mul, abs_sub_comm ((1 : ℝ) / ((y₀ + t.1 : ℕ) : ℝ)),
              abs_of_nonneg (hinv_diff t).1]
            have hF1 := hF y₀ hy₀_mem ((y₀ + t.1 : ℕ) : ZMod Q)
            have havg_nn : 0 ≤ ((1 : ℝ) / (Q : ℝ)) * S_y₀ := by positivity
            have havg_le : ((1 : ℝ) / (Q : ℝ)) * S_y₀ ≤ M := by
              calc ((1 : ℝ) / (Q : ℝ)) * S_y₀ ≤ ((1 : ℝ) / (Q : ℝ)) * ((Q : ℝ) * M) :=
                    mul_le_mul_of_nonneg_left hS_le (by positivity)
                _ = M := by field_simp [hQ_pos.ne']
            have habs : |F y₀ ((y₀ + t.1 : ℕ) : ZMod Q) - ((1 : ℝ) / (Q : ℝ)) * S_y₀| ≤ M := by
              rw [abs_le]; constructor <;> linarith
            exact mul_le_mul (hinv_diff t).2 habs (abs_nonneg _) (by positivity)
      _ = (Q : ℝ) * (((Q : ℝ) / (L₀ : ℝ) ^ 2) * M) := by simp
      _ = (Q : ℝ) ^ 2 * M / (L₀ : ℝ) ^ 2 := by ring
  -- Count dirty blocks: at most `J_chg.card`
  let dirty : Finset ℕ := (Finset.range m_max).filter (fun m => ¬ Disjoint (blk m) J_chg)
  have hdirty_card : dirty.card ≤ J_chg.card := by
    have hex : ∀ m ∈ dirty, (blk m ∩ J_chg).Nonempty := by
      intro m hm
      have hnd := (Finset.mem_filter.mp hm).2
      rw [Finset.disjoint_iff_inter_eq_empty] at hnd
      exact Finset.nonempty_iff_ne_empty.mpr hnd
    let pick : ℕ → ℕ := fun m => if h : (blk m ∩ J_chg).Nonempty then (blk m ∩ J_chg).min' h else 0
    apply Finset.card_le_card_of_injOn pick
    · intro m hm
      have hne := hex m hm
      dsimp only [pick]
      simp only [hne, ↓reduceDIte]
      exact (Finset.mem_inter.mp (Finset.min'_mem _ hne)).2
    · intro m₁ hm₁ m₂ hm₂ heq
      have hne1 := hex m₁ hm₁
      have hne2 := hex m₂ hm₂
      dsimp only [pick] at heq
      simp only [hne1, hne2, ↓reduceDIte] at heq
      set y := (blk m₁ ∩ J_chg).min' hne1
      have hy1 : y ∈ blk m₁ := (Finset.mem_inter.mp (Finset.min'_mem _ hne1)).1
      have hy2 : y ∈ blk m₂ := by
        have := (Finset.mem_inter.mp (Finset.min'_mem _ hne2)).1
        rwa [← heq] at this
      by_contra hne
      have hd := hblk_disj (Finset.mem_coe.mpr (Finset.mem_filter.mp hm₁).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hm₂).1) hne
      exact Finset.disjoint_left.mp hd hy1 hy2
  -- Combine clean blocks, dirty blocks, and tail block
  rw [hsum_decomp]
  refine (abs_add_le _ _).trans ?_
  have hblks_bound :
      |∑ m ∈ Finset.range m_max, ∑ y ∈ blk m, Δ_y y| ≤
      (J_chg.card : ℝ) * ((Q : ℝ) * M / (L₀ : ℝ)) +
      ((U₀ : ℝ) / (L₀ : ℝ)) * ((Q : ℝ) * M / (L₀ : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt_m : ∀ m ∈ Finset.range m_max,
        |∑ y ∈ blk m, Δ_y y| ≤
          (if m ∈ dirty then (Q : ℝ) * M / (L₀ : ℝ) else 0) + (Q : ℝ) ^ 2 * M / (L₀ : ℝ) ^ 2 := by
      intro m hm
      by_cases hd : m ∈ dirty
      · simp only [eq_true hd, ↓reduceIte]
        have h1 := hblk_triv m hm
        have hnn : 0 ≤ (Q : ℝ) ^ 2 * M / (L₀ : ℝ) ^ 2 := by positivity
        linarith
      · simp only [eq_false hd, ↓reduceIte, zero_add]
        have hdisj : Disjoint (blk m) J_chg := by
          by_contra hnd
          exact hd (Finset.mem_filter.mpr ⟨hm, hnd⟩)
        exact hblk_clean m hm hdisj
    refine (Finset.sum_le_sum hpt_m).trans ?_
    rw [Finset.sum_add_distrib]
    have h1 : (∑ m ∈ Finset.range m_max, if m ∈ dirty then (Q : ℝ) * M / (L₀ : ℝ) else 0) ≤
        (J_chg.card : ℝ) * ((Q : ℝ) * M / (L₀ : ℝ)) := by
      have hflt : (Finset.range m_max).filter (fun m => m ∈ dirty) = dirty := by
        ext m; simp only [Finset.mem_filter, dirty]; tauto
      rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdirty_card) (by positivity)
    have h2 : (∑ _m ∈ Finset.range m_max, (Q : ℝ) ^ 2 * M / (L₀ : ℝ) ^ 2) ≤
        ((U₀ : ℝ) / (L₀ : ℝ)) * ((Q : ℝ) * M / (L₀ : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hmQ_R : (m_max : ℝ) * (Q : ℝ) ≤ (U₀ : ℝ) := by
        have : m_max * Q ≤ U₀ := hmQ_le.trans (Nat.sub_le U₀ L₀)
        exact_mod_cast this
      calc (m_max : ℝ) * ((Q : ℝ) ^ 2 * M / (L₀ : ℝ) ^ 2)
          = ((m_max : ℝ) * (Q : ℝ)) * ((Q : ℝ) * M / (L₀ : ℝ) ^ 2) := by ring
        _ ≤ (U₀ : ℝ) * ((Q : ℝ) * M / (L₀ : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hmQ_R (by positivity)
        _ = ((U₀ : ℝ) / (L₀ : ℝ)) * ((Q : ℝ) * M / (L₀ : ℝ)) := by ring
    linarith
  linarith

/-- Bound on the number of integer cell-jump points of `y ↦ exactMeasure x a b Z (y / x)`
    inside `Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x)`: at most `20 * 2^(stageK x)`. -/
lemma exactMeasure_jump_card_le (x : ℝ) (hx : 2 ≤ x) (a b : ℕ) (Z : ℝ)
    (hKx : 2 * (stageK x : ℝ) < x) :
    let J := open Classical in
      (Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x)).filter (fun y =>
        y < Nat.floor x ∧ ∃ r : ZMod (stageQ x),
          exactMeasure x (a : ℝ) (b : ℝ) Z ((y : ℝ) / x) r ≠
          exactMeasure x (a : ℝ) (b : ℝ) Z (((y + 1 : ℕ) : ℝ) / x) r)
    J.card ≤ 20 * 2 ^ stageK x := by
  classical
  dsimp only
  set K := stageK x
  have hx_pos : 0 < x := by linarith
  let Wset : Finset (Σ k : ℕ, Fin 5 × (Fin k → Bool)) :=
    (Finset.Icc 1 K).sigma (fun k => (Finset.univ : Finset (Fin 5)) ×ˢ (Finset.univ : Finset (Fin k → Bool)))
  let endpoints : Finset ℕ :=
    Wset.image (fun p => Nat.floor (exactIntervalLo x (a : ℝ) p.2.1 (List.ofFn p.2.2))) ∪
    Wset.image (fun p => Nat.floor (exactIntervalHi x (b : ℝ) p.2.1 (List.ofFn p.2.2)))
  have hsub :
      (Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x)).filter (fun y =>
        y < Nat.floor x ∧ ∃ r : ZMod (stageQ x),
          exactMeasure x (a : ℝ) (b : ℝ) Z ((y : ℝ) / x) r ≠
          exactMeasure x (a : ℝ) (b : ℝ) Z (((y + 1 : ℕ) : ℝ) / x) r) ⊆ endpoints := by
    intro y hy
    have hyI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
    have hy_lt : y < Nat.floor x := (Finset.mem_filter.mp hy).2.1
    rcases (Finset.mem_filter.mp hy).2.2 with ⟨r, hne⟩
    have hy_gt : x / 2 < (y : ℝ) := by
      have h1 : x / 2 < (Nat.floor (x / 2) : ℝ) + 1 := Nat.lt_floor_add_one (x / 2)
      have h2 : (Nat.floor (x / 2) : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hyI.1
      linarith
    have hy1_le : ((y + 1 : ℕ) : ℝ) ≤ x := by
      have h1 : y + 1 ≤ Nat.floor x := hy_lt
      exact (show ((y + 1 : ℕ) : ℝ) ≤ (Nat.floor x : ℝ) by exact_mod_cast h1).trans (Nat.floor_le (by linarith))
    have hy_le : (y : ℝ) ≤ x := by push_cast at hy1_le; linarith
    have hy1_gt : x / 2 < ((y + 1 : ℕ) : ℝ) := by push_cast; linarith
    -- Some `(k, s, w)` must change `exactAdmits` between `y` and `y + 1`
    have hex : ∃ p ∈ Wset,
        ¬ (exactAdmits x (a : ℝ) (b : ℝ) p.2.1 (List.ofFn p.2.2) ((y : ℝ) / x) ↔
           exactAdmits x (a : ℝ) (b : ℝ) p.2.1 (List.ofFn p.2.2) (((y + 1 : ℕ) : ℝ) / x)) := by
      by_contra hall
      push Not at hall
      apply hne
      unfold exactMeasure exactAgeMeasure
      congr 1
      apply Finset.sum_congr rfl; intro k hk
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro w _
      have hp : (⟨k, s, w⟩ : Σ k : ℕ, Fin 5 × (Fin k → Bool)) ∈ Wset :=
        Finset.mem_sigma.mpr ⟨hk, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      have hiff := hall ⟨k, s, w⟩ hp
      simp only [hiff]
    rcases hex with ⟨⟨k, s, w⟩, hpW, hchg⟩
    have hk_Icc := Finset.mem_Icc.mp (Finset.mem_sigma.mp hpW).1
    have h2k : 2 * ((List.ofFn w).length : ℝ) < x := by
      rw [List.length_ofFn]
      have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_Icc.2
      linarith
    have hiff1 := (inverse_affine_interval_and_weight x (a : ℝ) (b : ℝ) hx_pos s (List.ofFn w)
      h2k (y : ℝ)).1
    have hiff2 := (inverse_affine_interval_and_weight x (a : ℝ) (b : ℝ) hx_pos s (List.ofFn w)
      h2k ((y + 1 : ℕ) : ℝ)).1
    set lo := exactIntervalLo x (a : ℝ) s (List.ofFn w)
    set hi := exactIntervalHi x (b : ℝ) s (List.ofFn w)
    have hlo_ge : x / 2 ≤ lo := by
      unfold lo exactIntervalLo
      have hle_b : ∀ (S : Finset ℕ) (b₀ : ℝ) (f : ℕ → ℝ), b₀ ≤ S.fold max b₀ f := by
        intro S b₀ f
        induction S using Finset.induction_on with
        | empty => simp
        | insert i S hi ih => rw [Finset.fold_insert hi]; exact ih.trans (le_max_right _ _)
      exact (le_max_left _ _).trans (hle_b _ _ _)
    have hlo_nn : 0 ≤ lo := by linarith
    have h1 : exactAdmits x (a : ℝ) (b : ℝ) s (List.ofFn w) ((y : ℝ) / x) ↔ (lo < (y : ℝ) ∧ (y : ℝ) ≤ hi) := by
      rw [← hiff1]; exact ⟨fun h => ⟨hy_gt, hy_le, h⟩, fun h => h.2.2⟩
    have h2 : exactAdmits x (a : ℝ) (b : ℝ) s (List.ofFn w) (((y + 1 : ℕ) : ℝ) / x) ↔
        (lo < ((y + 1 : ℕ) : ℝ) ∧ ((y + 1 : ℕ) : ℝ) ≤ hi) := by
      rw [← hiff2]; exact ⟨fun h => ⟨hy1_gt, hy1_le, h⟩, fun h => h.2.2⟩
    rw [h1, h2] at hchg
    have hor : ((y : ℝ) ≤ lo ∧ lo < ((y + 1 : ℕ) : ℝ)) ∨ ((y : ℝ) ≤ hi ∧ hi < ((y + 1 : ℕ) : ℝ)) := by
      by_contra hneither
      push Not at hneither
      apply hchg
      constructor
      · rintro ⟨hlo1, hhi1⟩
        refine ⟨by push_cast; linarith, ?_⟩
        by_contra hgt
        push Not at hgt
        exact absurd hgt (not_lt.mpr (hneither.2 hhi1))
      · rintro ⟨hlo2, hhi2⟩
        refine ⟨?_, by push_cast at hhi2; linarith⟩
        by_contra hle
        push Not at hle
        exact absurd hlo2 (not_lt.mpr (hneither.1 hle))
    rcases hor with ⟨hlo1, hlo2⟩ | ⟨hhi1, hhi2⟩
    · have hy_fl : y = Nat.floor lo := by
        symm; exact (Nat.floor_eq_iff hlo_nn).mpr ⟨hlo1, by push_cast at hlo2; linarith⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨k, s, w⟩, hpW, hy_fl.symm⟩)
    · have hhi_nn : 0 ≤ hi := le_trans (Nat.cast_nonneg y) hhi1
      have hy_fl : y = Nat.floor hi := by
        symm; exact (Nat.floor_eq_iff hhi_nn).mpr ⟨hhi1, by push_cast at hhi2; linarith⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨k, s, w⟩, hpW, hy_fl.symm⟩)
  have hW_card : Wset.card ≤ 10 * 2 ^ K := by
    dsimp only [Wset]
    rw [Finset.card_sigma]
    have hterm : ∀ k ∈ Finset.Icc 1 K,
        (((Finset.univ : Finset (Fin 5)) ×ˢ (Finset.univ : Finset (Fin k → Bool)))).card = 5 * 2 ^ k := by
      intro k _; simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hpow2 : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, 2 ^ k) ≤ 2 * 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), pow_succ]
        omega
    have := hpow2 K
    omega
  have hend_card : endpoints.card ≤ 20 * 2 ^ K := by
    dsimp only [endpoints]
    calc (Wset.image _ ∪ Wset.image _).card
        ≤ (Wset.image _).card + (Wset.image _).card := Finset.card_union_le _ _
      _ ≤ Wset.card + Wset.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 20 * 2 ^ K := by omega
  exact (Finset.card_le_card hsub).trans hend_card

/-- Sum of `A(s, w)` over all `2^k` binary words of length `k` is at most `10^k`. -/
lemma sum_wordAff_A_le_ten_pow (k : ℕ) (s : Fin 5) :
    (∑ w : Fin k → Bool, ((wordAff s (List.ofFn w)).2.1 : ℝ)) ≤ (10 : ℝ) ^ k := by
  induction k with
  | zero =>
    have h : (∑ w : Fin 0 → Bool, ((wordAff s (List.ofFn w)).2.1 : ℝ)) = 1 := by
      rw [Finset.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)]
      · simp [wordAff]
      · intro w _ hne; exfalso; apply hne; funext i; exact Fin.elim0 i
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h, pow_zero]
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)), Fintype.sum_prod_type]
    have hstep : ∀ (b : Bool) (w' : Fin k → Bool),
        ((wordAff s (List.ofFn (Fin.consEquiv (fun _ : Fin (k + 1) => Bool) (b, w')))).2.1 : ℝ) ≤
          (if b then (9 : ℝ) else 1) * ((wordAff s (List.ofFn w')).2.1 : ℝ) := by
      intro b w'
      have hlist : List.ofFn (Fin.consEquiv (fun _ : Fin (k + 1) => Bool) (b, w')) = b :: List.ofFn w' := by
        simp [Fin.consEquiv, List.ofFn_succ]
      rw [hlist]
      cases b
      · simp [wordAff]
      · simp only [wordAff, ↓reduceIte, Nat.cast_mul]
        have hd : (oddDig (wordAff s (List.ofFn w')).1 : ℝ) ≤ 9 := by
          exact_mod_cast oddDig_le_nine _
        exact mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
    calc
      (∑ b : Bool, ∑ w' : Fin k → Bool,
          ((wordAff s (List.ofFn (Fin.consEquiv (fun _ : Fin (k + 1) => Bool) (b, w')))).2.1 : ℝ))
          ≤ ∑ b : Bool, ∑ w' : Fin k → Bool,
              (if b then (9 : ℝ) else 1) * ((wordAff s (List.ofFn w')).2.1 : ℝ) :=
            Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun w' _ => hstep b w'))
      _ = (∑ b : Bool, if b then (9 : ℝ) else 1) *
            ∑ w' : Fin k → Bool, ((wordAff s (List.ofFn w')).2.1 : ℝ) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro b _
            rw [← Finset.mul_sum]
      _ = 10 * ∑ w' : Fin k → Bool, ((wordAff s (List.ofFn w')).2.1 : ℝ) := by
            simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; norm_num
      _ ≤ 10 * (10 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (10 : ℝ) ^ (k + 1) := by rw [pow_succ']

/-- Sup-norm bound on `Q * exactMeasure`: `0 ≤ Q * exactMeasure x z_- z_+ Z u r ≤ 14 * 5^(stageK x)`
    whenever `1 / 2 ≤ Z`. -/
lemma exactMeasure_sup_bound (x z_minus z_plus Z : ℝ) (hZ : 1 / 2 ≤ Z) (u : ℝ) (r : ZMod (stageQ x)) :
    0 ≤ (stageQ x : ℝ) * exactMeasure x z_minus z_plus Z u r ∧
    (stageQ x : ℝ) * exactMeasure x z_minus z_plus Z u r ≤ 14 * (5 : ℝ) ^ stageK x := by
  classical
  set K := stageK x
  let Q := stageQ x
  have hZ_pos : 0 < Z := by linarith
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (stageQ_pos x)
  constructor
  · unfold exactMeasure exactAgeMeasure
    apply mul_nonneg hQ_pos.le
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg; intro k _
    apply Finset.sum_nonneg; intro s _
    apply Finset.sum_nonneg; intro w _
    split_ifs
    · exact mul_nonneg (by positivity) (wordResDist_nonneg _ _ _ _ _ _)
    · exact le_rfl
  · unfold exactMeasure exactAgeMeasure
    rw [mul_left_comm, Finset.mul_sum]
    have hage : ∀ k ∈ Finset.Icc 1 K,
        (Q : ℝ) * (∑ s : Fin 5, ∑ w : Fin k → Bool,
          if exactAdmits x z_minus z_plus s (List.ofFn w) u then
            ((1 : ℝ) / (5 * (2 : ℝ) ^ k)) *
              wordResDist Q k s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 r
          else 0) ≤ 5 * (5 : ℝ) ^ k := by
      intro k hk
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      rw [Finset.mul_sum]
      calc
        (∑ s : Fin 5, (Q : ℝ) * ∑ w : Fin k → Bool,
            if exactAdmits x z_minus z_plus s (List.ofFn w) u then
              ((1 : ℝ) / (5 * (2 : ℝ) ^ k)) *
                wordResDist Q k s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 r
            else 0)
            ≤ ∑ s : Fin 5, (1 / (2 : ℝ) ^ k) *
                ∑ w : Fin k → Bool, ((wordAff s (List.ofFn w)).2.1 : ℝ) := by
              apply Finset.sum_le_sum; intro s _
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_le_sum; intro w _
              split_ifs
              · have h5A := five_mul_wordAff_A_dvd_stageQ x s (List.ofFn w)
                  (by rw [List.length_ofFn]; exact hkK)
                have hres := wordResDist_eq_indicator_of_dvd (stageQ_odd x) k s
                  (wordAff_A_pos _ _) h5A (wordAff s (List.ofFn w)).2.2 r
                have hle : (Q : ℝ) * wordResDist Q k s (wordAff s (List.ofFn w)).2.1
                    (wordAff s (List.ofFn w)).2.2 r ≤ 5 * ((wordAff s (List.ofFn w)).2.1 : ℝ) := by
                  rw [hres]
                  split_ifs
                  · push_cast; rw [mul_div_cancel₀ _ hQ_pos.ne']
                  · rw [mul_zero]; positivity
                calc (Q : ℝ) * (((1 : ℝ) / (5 * (2 : ℝ) ^ k)) *
                        wordResDist Q k s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 r)
                    = ((1 : ℝ) / (5 * (2 : ℝ) ^ k)) *
                        ((Q : ℝ) * wordResDist Q k s (wordAff s (List.ofFn w)).2.1
                          (wordAff s (List.ofFn w)).2.2 r) := by ring
                  _ ≤ ((1 : ℝ) / (5 * (2 : ℝ) ^ k)) * (5 * ((wordAff s (List.ofFn w)).2.1 : ℝ)) :=
                        mul_le_mul_of_nonneg_left hle (by positivity)
                  _ = (1 / (2 : ℝ) ^ k) * ((wordAff s (List.ofFn w)).2.1 : ℝ) := by ring
              · rw [mul_zero]; positivity
        _ ≤ ∑ _s : Fin 5, (1 / (2 : ℝ) ^ k) * (10 : ℝ) ^ k :=
              Finset.sum_le_sum (fun s _ =>
                mul_le_mul_of_nonneg_left (sum_wordAff_A_le_ten_pow k s) (by positivity))
        _ = 5 * (5 : ℝ) ^ k := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have h10 : (10 : ℝ) ^ k = (2 : ℝ) ^ k * (5 : ℝ) ^ k := by rw [← mul_pow]; norm_num
              rw [h10]
              field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
              ring
    have hsum5 : (∑ k ∈ Finset.Icc 1 K, 5 * (5 : ℝ) ^ k) ≤ 7 * (5 : ℝ) ^ K := by
      have hgeom : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (5 : ℝ) ^ k) ≤ (5 / 4 : ℝ) * (5 : ℝ) ^ n := by
        intro n
        induction n with
        | zero => simp; norm_num
        | succ n ih =>
          have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), pow_succ]
          linarith
      rw [← Finset.mul_sum]
      have := hgeom K
      linarith [show (0 : ℝ) ≤ (5 : ℝ) ^ K by positivity]
    have hsum_le : (∑ k ∈ Finset.Icc 1 K, (Q : ℝ) * exactAgeMeasure Q x z_minus z_plus k u r) ≤
        7 * (5 : ℝ) ^ K := (Finset.sum_le_sum hage).trans hsum5
    have h1Z : 1 / Z ≤ 2 := by rw [div_le_iff₀ hZ_pos]; linarith
    calc (1 / Z) * (∑ k ∈ Finset.Icc 1 K, (Q : ℝ) * exactAgeMeasure Q x z_minus z_plus k u r)
        ≤ 2 * (7 * (5 : ℝ) ^ K) := mul_le_mul h1Z hsum_le (Finset.sum_nonneg (fun k _ => by
          apply mul_nonneg hQ_pos.le
          unfold exactAgeMeasure
          apply Finset.sum_nonneg; intro s _
          apply Finset.sum_nonneg; intro w _
          split_ifs
          · exact mul_nonneg (by positivity) (wordResDist_nonneg _ _ _ _ _ _)
          · exact le_rfl)) (by norm_num)
      _ = 14 * (5 : ℝ) ^ K := by ring

/-- Exact cell-error exponential bound via `param_log_3150_div_20`:
    `3150^(stageK x) / x ≤ x^(-597 / 1000)` for every `x ≥ 1`. -/
lemma threeOneFifty_pow_K_div_x_le (x : ℝ) (hx : 1 ≤ x) :
    (3150 : ℝ) ^ stageK x / x ≤ x ^ (-(597 / 1000 : ℝ)) := by
  have hx_pos : 0 < x := by linarith
  have hK_le : (stageK x : ℝ) ≤ Real.log x / 20 := Nat.floor_le (div_nonneg (Real.log_nonneg hx) (by norm_num))
  have h3150 : (3150 : ℝ) ^ stageK x ≤ x ^ (403 / 1000 : ℝ) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (3150 : ℝ) ^ stageK x),
      Real.rpow_def_of_pos hx_pos, Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hpar := param_log_3150_div_20
    have hlog3150_nn : 0 ≤ Real.log 3150 := Real.log_nonneg (by norm_num)
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have h1 : (stageK x : ℝ) * Real.log 3150 ≤ (Real.log x / 20) * Real.log 3150 :=
      mul_le_mul_of_nonneg_right hK_le hlog3150_nn
    have h2 : Real.log x * (Real.log 3150 / 20) ≤ Real.log x * (403 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hpar.le hlogx_nn
    linarith
  have hsub : x ^ (403 / 1000 : ℝ) / x = x ^ (-(597 / 1000 : ℝ)) := by
    rw [show (-(597 / 1000 : ℝ)) = (403 / 1000 : ℝ) - 1 by norm_num,
      Real.rpow_sub hx_pos, Real.rpow_one]
  rw [← hsub]
  exact div_le_div_of_nonneg_right h3150 hx_pos.le

/-- Helper: for `x ≥ exp(10^50)`, `x^(-1 / 10000) ≤ (Real.log x)^(-1 / 3)`. -/
lemma rpow_neg_ten_thousandth_le_log_m13 {x : ℝ} (hx : Real.exp ((10 : ℝ) ^ 50) ≤ x) :
    x ^ (-(1 / 10000 : ℝ)) ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) := by
  set L := Real.log x
  have hL_ge : (10 : ℝ) ^ 50 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 50 by norm_num]
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  rw [Real.rpow_def_of_pos hx_pos, show L * -(1 / 10000 : ℝ) = -(L / 10000) by ring]
  have hexp := exp_neg_le_24_div_pow4 (by linarith : 0 < L / 10000)
  have h1 : 24 / (L / 10000) ^ 4 ≤ 1 / L := by
    rw [div_pow, div_div_eq_mul_div, div_le_div_iff₀ (pow_pos hL_pos 4) hL_pos]
    have hL3 : (10 : ℝ) ^ 150 ≤ L ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hL_ge 3
      have h150 : ((10 : ℝ) ^ 50) ^ (3 : ℕ) = (10 : ℝ) ^ 150 := by norm_num
      linarith
    have hcoef : (24 * (10000 : ℝ) ^ 4 : ℝ) ≤ (10 : ℝ) ^ 150 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left (hcoef.trans hL3) hL_pos.le
    have hL4 : L * L ^ 3 = L ^ 4 := by ring
    linarith
  have h2 : 1 / L ≤ L ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hL_pos.le, ← one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hL_pos _)
    have hL1 : (1 : ℝ) ≤ L := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num]
    calc L ^ (1 / 3 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  exact (hexp.trans h1).trans h2

/-! ## 3. Narrow-to-Wide Comparison `(1)` and Corollary 3.1 (Wide-vs-Wide TV) -/

/-- Wide harmonic window `(⌊z⌋, ⌊z^α⌋]` used throughout Sections 3 and 4 (`wideWin (x_i^α) = W_i`). -/
noncomputable def wideWin (z : ℝ) : Finset ℕ :=
  Finset.Ioc (Nat.floor z) (Nat.floor (z ^ stageAlpha))

/-- Peeling the single lowest integer `a + 1` from `Finset.Ioc a b` changes any harmonic
    probability by at most `1 / ((a + 1) * harmonicSum (Finset.Ioc (a + 1) b))`. -/
lemma harmonicProb_Ioc_peel_one {a b : ℕ} (ha : 1 ≤ a) (hab : a + 2 ≤ b)
    (P : ℕ → Prop) [DecidablePred P] :
    |harmonicProb (Finset.Ioc a b) P - harmonicProb (Finset.Ioc (a + 1) b) P| ≤
      1 / (((a + 1 : ℕ) : ℝ) * harmonicSum (Finset.Ioc (a + 1) b)) := by
  have hIoc : Finset.Ioc a b = insert (a + 1) (Finset.Ioc (a + 1) b) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hnot : a + 1 ∉ Finset.Ioc (a + 1) b := by simp
  set Z' := harmonicSum (Finset.Ioc (a + 1) b)
  set S' := ∑ n ∈ (Finset.Ioc (a + 1) b).filter P, (1 : ℝ) / (n : ℝ)
  set δ := (1 : ℝ) / ((a + 1 : ℕ) : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hZ'_pos : 0 < Z' := by
    apply Finset.sum_pos
    · intro n hn
      have := Finset.mem_Ioc.mp hn
      exact one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
    · exact ⟨b, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
  have hZ_eq : harmonicSum (Finset.Ioc a b) = Z' + δ := by
    unfold harmonicSum; rw [hIoc, Finset.sum_insert hnot]; dsimp only [Z', δ, harmonicSum]; ring
  have hS'_nn : 0 ≤ S' := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS'_le : S' ≤ Z' := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have hZ_pos : 0 < Z' + δ := by linarith
  unfold harmonicProb
  rw [hZ_eq, hIoc, Finset.filter_insert]
  by_cases hP : P (a + 1)
  · simp only [eq_true hP, ↓reduceIte]
    have hnotF : a + 1 ∉ (Finset.Ioc (a + 1) b).filter P := fun h => hnot (Finset.mem_filter.mp h).1
    rw [Finset.sum_insert hnotF]
    have hdiff : (δ + S') / (Z' + δ) - S' / Z' = δ * (Z' - S') / ((Z' + δ) * Z') := by
      field_simp [hZ_pos.ne', hZ'_pos.ne']; ring
    rw [hdiff, abs_of_nonneg (div_nonneg (mul_nonneg hδ_pos.le (by linarith)) (mul_pos hZ_pos hZ'_pos).le)]
    have hnum : δ * (Z' - S') ≤ δ * Z' := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
    have hden : Z' * Z' ≤ (Z' + δ) * Z' := mul_le_mul_of_nonneg_right (by linarith) hZ'_pos.le
    calc δ * (Z' - S') / ((Z' + δ) * Z')
        ≤ δ * Z' / (Z' * Z') := div_le_div₀ (by positivity) hnum (mul_pos hZ'_pos hZ'_pos) hden
      _ = 1 / (((a + 1 : ℕ) : ℝ) * Z') := by dsimp only [δ]; field_simp [hZ'_pos.ne']
  · simp only [eq_false hP, ↓reduceIte]
    have hdiff : S' / (Z' + δ) - S' / Z' = -(δ * S' / ((Z' + δ) * Z')) := by
      field_simp [hZ_pos.ne', hZ'_pos.ne']; ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hδ_pos.le hS'_nn) (mul_pos hZ_pos hZ'_pos).le)]
    have hnum : δ * S' ≤ δ * Z' := mul_le_mul_of_nonneg_left hS'_le hδ_pos.le
    have hden : Z' * Z' ≤ (Z' + δ) * Z' := mul_le_mul_of_nonneg_right (by linarith) hZ'_pos.le
    calc δ * S' / ((Z' + δ) * Z')
        ≤ δ * Z' / (Z' * Z') := div_le_div₀ (by positivity) hnum (mul_pos hZ'_pos hZ'_pos) hden
      _ = 1 / (((a + 1 : ℕ) : ℝ) * Z') := by dsimp only [δ]; field_simp [hZ'_pos.ne']

/-- Parameter check for peeled wide windows `(⌊z⌋ + 1, ⌊z^α⌋]` when `z ∈ [x^α, x^{α^2}]`
    and `x ≥ exp(10^50)`. -/
lemma wideWin_peeled_params {x z : ℝ} (hx : Real.exp ((10 : ℝ) ^ 50) ≤ x)
    (hz1 : x ^ stageAlpha ≤ z) (hz2 : z ≤ x ^ (stageAlpha ^ 2)) :
    let a' := Nat.floor z + 1
    let b' := Nat.floor (z ^ stageAlpha)
    x ^ stageAlpha ≤ (a' : ℝ) ∧ 2 * a' ≤ b' ∧ (b' : ℝ) ≤ x ^ (stageAlpha ^ 3) ∧
    Real.log x / 20000 ≤ Real.log ((b' : ℝ) / (a' : ℝ)) ∧ 1 ≤ Nat.floor z ∧
    Nat.floor z + 2 ≤ b' := by
  dsimp only
  set L := Real.log x
  have hL_ge : (10 : ℝ) ^ 50 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 50 by norm_num]
  have hx_gt1 : 1 < x := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50)
    have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
    linarith
  have hx_pos : 0 < x := by linarith
  have hα_pos : (0 : ℝ) < stageAlpha := by unfold stageAlpha; norm_num
  have hα_gt1 : (1 : ℝ) < stageAlpha := by unfold stageAlpha; norm_num
  have hx_ge_big : (10 : ℝ) ^ 50 ≤ x := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50); linarith
  have hz_ge_x : x ≤ z := by
    have : x ≤ x ^ stageAlpha := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ stageAlpha := Real.rpow_le_rpow_of_exponent_le hx_gt1.le hα_gt1.le
    exact this.trans hz1
  have hz_pos : 0 < z := by linarith
  have h1 : x ^ stageAlpha ≤ ((Nat.floor z + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.lt_floor_add_one z]
  have h3 : (Nat.floor (z ^ stageAlpha) : ℝ) ≤ x ^ (stageAlpha ^ 3) := by
    have hfl : (Nat.floor (z ^ stageAlpha) : ℝ) ≤ z ^ stageAlpha := Nat.floor_le (by positivity)
    have hza : z ^ stageAlpha ≤ (x ^ (stageAlpha ^ 2)) ^ stageAlpha :=
      Real.rpow_le_rpow hz_pos.le hz2 hα_pos.le
    rw [← Real.rpow_mul hx_pos.le] at hza
    have hpow : stageAlpha ^ 2 * stageAlpha = stageAlpha ^ 3 := by ring
    rw [hpow] at hza
    exact hfl.trans hza
  -- Lower bound `z^(α - 1) ≥ x^(1/10000) ≥ exp(10^46) ≥ 100`
  have hz_gap : Real.exp (L / 10000) ≤ z ^ (stageAlpha - 1) := by
    have hxa : x ^ (stageAlpha - 1) ≤ z ^ (stageAlpha - 1) :=
      Real.rpow_le_rpow hx_pos.le hz_ge_x (by unfold stageAlpha; norm_num)
    rw [Real.rpow_def_of_pos hx_pos] at hxa
    have hrew : L * (stageAlpha - 1) = L / 10000 := by unfold stageAlpha; ring
    rwa [hrew] at hxa
  have hexp_big : (10 : ℝ) ^ 10 ≤ Real.exp (L / 10000) := by
    have h1 := Real.add_one_le_exp (L / 10000)
    linarith [show (10 : ℝ) ^ 50 / 10000 ≥ (10 : ℝ) ^ 10 by norm_num]
  have hz_ratio : z ^ stageAlpha = z * z ^ (stageAlpha - 1) := by
    rw [← Real.rpow_one_add' hz_pos.le (by unfold stageAlpha; norm_num)]
    congr 1; ring
  have hfl_z_le : (Nat.floor z : ℝ) ≤ z := Nat.floor_le hz_pos.le
  have hfl_za_gt : z ^ stageAlpha - 1 < (Nat.floor (z ^ stageAlpha) : ℝ) :=
    Nat.sub_one_lt_floor (z ^ stageAlpha)
  have ha'_le : ((Nat.floor z + 1 : ℕ) : ℝ) ≤ 2 * z := by
    push_cast; linarith [show (1 : ℝ) ≤ z by linarith]
  have hb'_ge : z * Real.exp (L / 10000) / 2 ≤ (Nat.floor (z ^ stageAlpha) : ℝ) := by
    have h1 : z * Real.exp (L / 10000) ≤ z ^ stageAlpha := by
      rw [hz_ratio]; exact mul_le_mul_of_nonneg_left hz_gap hz_pos.le
    have h2 : (2 : ℝ) ≤ z * Real.exp (L / 10000) := by
      have := mul_le_mul (show (1 : ℝ) ≤ z by linarith) (show (2 : ℝ) ≤ Real.exp (L / 10000) by linarith)
        (by norm_num) hz_pos.le
      linarith
    linarith
  have h2 : 2 * (Nat.floor z + 1) ≤ Nat.floor (z ^ stageAlpha) := by
    have hR : (2 * (Nat.floor z + 1) : ℝ) ≤ (Nat.floor (z ^ stageAlpha) : ℝ) := by
      have h4z : 4 * z ≤ z * Real.exp (L / 10000) / 2 := by
        have := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ Real.exp (L / 10000) by linarith) hz_pos.le
        linarith
      linarith
    exact_mod_cast hR
  have h4 : L / 20000 ≤ Real.log ((Nat.floor (z ^ stageAlpha) : ℝ) / ((Nat.floor z + 1 : ℕ) : ℝ)) := by
    have ha'_pos : (0 : ℝ) < ((Nat.floor z + 1 : ℕ) : ℝ) := by positivity
    have hrat : Real.exp (L / 10000) / 4 ≤
        (Nat.floor (z ^ stageAlpha) : ℝ) / ((Nat.floor z + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) ha'_pos]
      have h1 : Real.exp (L / 10000) * ((Nat.floor z + 1 : ℕ) : ℝ) ≤
          Real.exp (L / 10000) * (2 * z) :=
        mul_le_mul_of_nonneg_left ha'_le (Real.exp_pos _).le
      linarith
    have hlog := Real.log_le_log (by positivity) hrat
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [show (10 : ℝ) ^ 50 / 20000 ≥ 3 by norm_num]
  have h5 : 1 ≤ Nat.floor z := Nat.le_floor (by push_cast; linarith)
  have h6 : Nat.floor z + 2 ≤ Nat.floor (z ^ stageAlpha) := by omega
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Harmonic-sum union bound for filtered subsets of `S : Finset ℕ`. -/
lemma harmonicSum_filter_union_le (S : Finset ℕ) (P Q₁ Q₂ : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂]
    (hsub : S.filter P ⊆ S.filter Q₁ ∪ S.filter Q₂) :
    (∑ n ∈ S.filter P, (1 : ℝ) / (n : ℝ)) ≤
      (∑ n ∈ S.filter Q₁, (1 : ℝ) / (n : ℝ)) + (∑ n ∈ S.filter Q₂, (1 : ℝ) / (n : ℝ)) := by
  calc
    (∑ n ∈ S.filter P, (1 : ℝ) / (n : ℝ))
        ≤ ∑ n ∈ S.filter Q₁ ∪ S.filter Q₂, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (∑ n ∈ S.filter Q₁, (1 : ℝ) / (n : ℝ)) + (∑ n ∈ S.filter Q₂, (1 : ℝ) / (n : ℝ)) := by
          have h := Finset.sum_union_inter
            (s₁ := S.filter Q₁) (s₂ := S.filter Q₂) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
          have hi : 0 ≤ ∑ n ∈ S.filter Q₁ ∩ S.filter Q₂, (1 : ℝ) / (n : ℝ) :=
            Finset.sum_nonneg (fun _ _ => by positivity)
          linarith

/-- Predicate-congruence lemma for `harmonicProb` independent of `DecidablePred` instances. -/
lemma harmonicProb_congr_pred {S : Finset ℕ} {P Q : ℕ → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ n ∈ S, P n ↔ Q n) :
    harmonicProb S P = harmonicProb S Q := by
  unfold harmonicProb
  congr 1; congr 1
  ext n; simp only [Finset.mem_filter]
  exact and_congr_right (h n)

/-- Helper: passing from actual integer landing-prob `L^1` difference (with coefficient `c`)
    on `(a₁, b₁]` and `(a₂, b₂]` to the corresponding ideal-measure `L^1` difference on `ZMod (stageQ x)`. -/
lemma landingProb_posPart_le_ideal (x : ℝ) (hx : Real.exp ((10 : ℝ) ^ 50) ≤ x)
    (a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : x ^ stageAlpha ≤ (a₁ : ℝ)) (h2a₁ : 2 * a₁ ≤ b₁)
    (ha₂ : x ^ stageAlpha ≤ (a₂ : ℝ)) (h2a₂ : 2 * a₂ ≤ b₂)
    (c : ℝ) (hc : 0 ≤ c) :
    let Z₁ := harmonicSum (Finset.Ioc a₁ b₁)
    let Z₂ := harmonicSum (Finset.Ioc a₂ b₂)
    (∑ y ∈ Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x),
      max (landingProb x a₁ b₁ y - c * landingProb x a₂ b₂ y) 0) ≤
    (∑ y ∈ Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x),
      ((1 : ℝ) / (y : ℝ)) * ∑ r : ZMod (stageQ x),
        max (idealMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) r -
             c * idealMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) r) 0) +
    (1 + c) * (2 * (stageK x : ℝ) / x + 2400 * ((stageK x : ℝ) ^ 6) / x) +
    (30000 : ℝ) * x ^ (-(597 / 1000 : ℝ)) := by
  dsimp only
  set L := Real.log x
  set K := stageK x
  let Q := stageQ x
  set Z₁ := harmonicSum (Finset.Ioc a₁ b₁)
  set Z₂ := harmonicSum (Finset.Ioc a₂ b₂)
  set L₀ := Nat.floor (x / 2)
  set U₀ := Nat.floor x
  have hL_ge : (10 : ℝ) ^ 50 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 50 by norm_num]
  have hx_ge_big : (10 : ℝ) ^ 50 ≤ x := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50); linarith
  have hx_ge2 : (2 : ℝ) ≤ x := by linarith [show (2 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num]
  have hx_pos : 0 < x := by linarith
  have hx_le_xa : x ≤ x ^ stageAlpha := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ stageAlpha := Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold stageAlpha; norm_num)
  have ha₁_ge_x : x ≤ (a₁ : ℝ) := hx_le_xa.trans ha₁
  have ha₂_ge_x : x ≤ (a₂ : ℝ) := hx_le_xa.trans ha₂
  have ha₁_1 : 1 ≤ a₁ := by exact_mod_cast (show (1 : ℝ) ≤ (a₁ : ℝ) by linarith)
  have ha₂_1 : 1 ≤ a₂ := by exact_mod_cast (show (1 : ℝ) ≤ (a₂ : ℝ) by linarith)
  have hZ₁_ge : (1 / 2 : ℝ) ≤ Z₁ := harmonicSum_Ioc_ge_half ha₁_1 h2a₁
  have hZ₂_ge : (1 / 2 : ℝ) ≤ Z₂ := harmonicSum_Ioc_ge_half ha₂_1 h2a₂
  have hZ₁_pos : 0 < Z₁ := by linarith
  have hZ₂_pos : 0 < Z₂ := by linarith
  have hK1 : 1 ≤ K := by
    apply Nat.le_floor; push_cast; linarith [show (20 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num]
  have hK_le : (K : ℝ) ≤ L / 20 := Nat.floor_le (by linarith)
  have hlogx_le_x : L ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
  have hKx : 2 * (K : ℝ) < x := by linarith
  -- Step 1: Replace `landingProb` by `(Q / y) * exactMeasure ... (y : ZMod Q)`
  let q₁ : ℕ → ℝ := fun y =>
    ((Q : ℝ) / (y : ℝ)) * exactMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) (y : ZMod Q)
  let q₂ : ℕ → ℝ := fun y =>
    ((Q : ℝ) / (y : ℝ)) * exactMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) (y : ZMod Q)
  have hstep1 :
      (∑ y ∈ Finset.Ioc L₀ U₀, max (landingProb x a₁ b₁ y - c * landingProb x a₂ b₂ y) 0) ≤
      (∑ y ∈ Finset.Ioc L₀ U₀, max (q₁ y - c * q₂ y) 0) + (1 + c) * (2 * (K : ℝ) / x) := by
    have hpt : ∀ y ∈ Finset.Ioc L₀ U₀,
        max (landingProb x a₁ b₁ y - c * landingProb x a₂ b₂ y) 0 ≤
        max (q₁ y - c * q₂ y) 0 +
          |landingProb x a₁ b₁ y - q₁ y| + c * |landingProb x a₂ b₂ y - q₂ y| := by
      intro y _
      have h1 : landingProb x a₁ b₁ y - q₁ y ≤ |landingProb x a₁ b₁ y - q₁ y| := le_abs_self _
      have h2 : q₂ y - landingProb x a₂ b₂ y ≤ |landingProb x a₂ b₂ y - q₂ y| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have hm1 : q₁ y - c * q₂ y ≤ max (q₁ y - c * q₂ y) 0 := le_max_left _ _
      have hm0 : 0 ≤ max (q₁ y - c * q₂ y) 0 := le_max_right _ _
      rw [max_le_iff]
      constructor
      · have hcmul := mul_le_mul_of_nonneg_left h2 hc
        linarith
      · have hcn : 0 ≤ c * |landingProb x a₂ b₂ y - q₂ y| := mul_nonneg hc (abs_nonneg _)
        linarith [abs_nonneg (landingProb x a₁ b₁ y - q₁ y)]
    have hlp1 := landingProb_l1_exactMeasure x hx_ge2 a₁ b₁ ha₁_ge_x h2a₁ hKx
    have hlp2 := landingProb_l1_exactMeasure x hx_ge2 a₂ b₂ ha₂_ge_x h2a₂ hKx
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hcm := mul_le_mul_of_nonneg_left hlp2 hc
    linarith
  -- Step 2: Replace diagonal `y mod Q` by period average via `harmonic_diag_vs_period_avg_le`
  let F : ℕ → ZMod Q → ℝ := fun y r =>
    max ((Q : ℝ) * exactMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) r -
         c * ((Q : ℝ) * exactMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) r)) 0
  have hdiag_eq : ∀ y ∈ Finset.Ioc L₀ U₀,
      max (q₁ y - c * q₂ y) 0 = ((1 : ℝ) / (y : ℝ)) * F y (y : ZMod Q) := by
    intro y hy
    have hy_pos : (0 : ℝ) < (y : ℝ) := by
      have hL₀_ge : 1 ≤ L₀ := Nat.le_floor (by linarith)
      have := (Finset.mem_Ioc.mp hy).1
      exact Nat.cast_pos.mpr (by omega)
    dsimp only [q₁, q₂, F]
    rw [show ((Q : ℝ) / (y : ℝ)) * exactMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) (y : ZMod Q) -
        c * (((Q : ℝ) / (y : ℝ)) * exactMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) (y : ZMod Q)) =
        ((1 : ℝ) / (y : ℝ)) *
          ((Q : ℝ) * exactMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) (y : ZMod Q) -
           c * ((Q : ℝ) * exactMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) (y : ZMod Q))) by ring]
    symm
    rw [mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / (y : ℝ)), mul_zero]
  have havg_eq : ∀ y ∈ Finset.Ioc L₀ U₀,
      ((1 : ℝ) / (y : ℝ)) * (((1 : ℝ) / (Q : ℝ)) * ∑ r : ZMod Q, F y r) =
      ((1 : ℝ) / (y : ℝ)) * ∑ r : ZMod Q,
        max (exactMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) r -
             c * exactMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) r) 0 := by
    intro y _
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (stageQ_pos x)
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    dsimp only [F]
    rw [mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / (Q : ℝ)), mul_zero]
    congr 1
    field_simp [hQ_pos.ne']
  have hL₀_ge1 : 1 ≤ L₀ := Nat.le_floor (by linarith)
  have hLU : L₀ ≤ U₀ := Nat.floor_mono (by linarith)
  have hF_bounds : ∀ y ∈ Finset.Ioc L₀ U₀, ∀ r : ZMod Q,
      0 ≤ F y r ∧ F y r ≤ 14 * (5 : ℝ) ^ K := by
    intro y _ r
    have h1 := exactMeasure_sup_bound x (a₁ : ℝ) (b₁ : ℝ) Z₁ hZ₁_ge ((y : ℝ) / x) r
    have h2 := exactMeasure_sup_bound x (a₂ : ℝ) (b₂ : ℝ) Z₂ hZ₂_ge ((y : ℝ) / x) r
    dsimp only [F]
    refine ⟨le_max_right _ _, max_le ?_ (by positivity)⟩
    have hc2 : 0 ≤ c * ((Q : ℝ) * exactMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) r) :=
      mul_nonneg hc h2.1
    linarith
  have hJ_card :
      ((Finset.Ioc L₀ U₀).filter (fun y => y < U₀ ∧ ∃ r : ZMod Q, F y r ≠ F (y + 1) r)).card ≤
      40 * 2 ^ K := by
    let J1 := (Finset.Ioc L₀ U₀).filter (fun y => y < U₀ ∧ ∃ r : ZMod Q,
      exactMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) r ≠
      exactMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ (((y + 1 : ℕ) : ℝ) / x) r)
    let J2 := (Finset.Ioc L₀ U₀).filter (fun y => y < U₀ ∧ ∃ r : ZMod Q,
      exactMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) r ≠
      exactMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ (((y + 1 : ℕ) : ℝ) / x) r)
    have hsub :
        (Finset.Ioc L₀ U₀).filter (fun y => y < U₀ ∧ ∃ r : ZMod Q, F y r ≠ F (y + 1) r) ⊆ J1 ∪ J2 := by
      intro y hy
      have hyI := (Finset.mem_filter.mp hy).1
      have hylt := (Finset.mem_filter.mp hy).2.1
      rcases (Finset.mem_filter.mp hy).2.2 with ⟨r, hne⟩
      by_cases h1 : exactMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) r =
          exactMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ (((y + 1 : ℕ) : ℝ) / x) r
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyI, hylt, r, ?_⟩)
        intro h2
        apply hne
        dsimp only [F]; rw [h1, h2]
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyI, hylt, r, h1⟩)
    have hc1 := exactMeasure_jump_card_le x hx_ge2 a₁ b₁ Z₁ hKx
    have hc2 := exactMeasure_jump_card_le x hx_ge2 a₂ b₂ Z₂ hKx
    change J1.card ≤ 20 * 2 ^ K at hc1
    change J2.card ≤ 20 * 2 ^ K at hc2
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le J1 J2)
    omega
  have hdiag_err := harmonic_diag_vs_period_avg_le hL₀_ge1 hLU F (by positivity : (0 : ℝ) ≤ 14 * (5 : ℝ) ^ K) hF_bounds
  dsimp only at hdiag_err
  have hblock_num :
      (((Finset.Ioc L₀ U₀).filter (fun y => y < U₀ ∧ ∃ r : ZMod Q, F y r ≠ F (y + 1) r)).card : ℝ) +
        1 + (U₀ : ℝ) / (L₀ : ℝ) ≤ 44 * (2 : ℝ) ^ K := by
    have hL₀_ge : x / 3 ≤ (L₀ : ℝ) := by
      have h1 : x / 2 - 1 < (L₀ : ℝ) := Nat.sub_one_lt_floor (x / 2)
      linarith [show (10 : ℝ) ^ 50 ≥ 100 by norm_num]
    have hU₀_le : (U₀ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hUL : (U₀ : ℝ) / (L₀ : ℝ) ≤ 3 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (L₀ : ℝ))]; linarith
    have hJc : (((Finset.Ioc L₀ U₀).filter (fun y => y < U₀ ∧ ∃ r : ZMod Q, F y r ≠ F (y + 1) r)).card : ℝ) ≤
        40 * (2 : ℝ) ^ K := by exact_mod_cast hJ_card
    have h2K_ge : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    linarith
  have hcell_bound :
      ((((Finset.Ioc L₀ U₀).filter (fun y => y < U₀ ∧ ∃ r : ZMod Q, F y r ≠ F (y + 1) r)).card : ℝ) +
        1 + (U₀ : ℝ) / (L₀ : ℝ)) * ((Q : ℝ) * (14 * (5 : ℝ) ^ K) / (L₀ : ℝ)) ≤
      (30000 : ℝ) * x ^ (-(597 / 1000 : ℝ)) := by
    have hL₀_ge : x / 3 ≤ (L₀ : ℝ) := by
      have h1 : x / 2 - 1 < (L₀ : ℝ) := Nat.sub_one_lt_floor (x / 2)
      linarith [show (10 : ℝ) ^ 50 ≥ 100 by norm_num]
    have hQ_eq : (Q : ℝ) = 5 * (315 : ℝ) ^ K := by
      dsimp only [Q, stageQ]; push_cast; ring
    have hQM : (Q : ℝ) * (14 * (5 : ℝ) ^ K) / (L₀ : ℝ) ≤
        210 * ((315 : ℝ) ^ K * (5 : ℝ) ^ K) / x := by
      rw [hQ_eq, div_le_div_iff₀ (by linarith) hx_pos]
      have hnn : 0 ≤ (315 : ℝ) ^ K * (5 : ℝ) ^ K := by positivity
      have h1 := mul_le_mul_of_nonneg_left hL₀_ge hnn
      linarith
    have hmul := mul_le_mul hblock_num hQM (by positivity) (by positivity)
    have h3150 : (44 * (2 : ℝ) ^ K) * (210 * ((315 : ℝ) ^ K * (5 : ℝ) ^ K) / x) =
        9240 * ((3150 : ℝ) ^ K / x) := by
      have hp : (2 : ℝ) ^ K * ((315 : ℝ) ^ K * (5 : ℝ) ^ K) = (3150 : ℝ) ^ K := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc (44 * (2 : ℝ) ^ K) * (210 * ((315 : ℝ) ^ K * (5 : ℝ) ^ K) / x)
          = 9240 * (((2 : ℝ) ^ K * ((315 : ℝ) ^ K * (5 : ℝ) ^ K)) / x) := by ring
        _ = 9240 * ((3150 : ℝ) ^ K / x) := by rw [hp]
    have hpow := threeOneFifty_pow_K_div_x_le x (by linarith)
    have hxr_nn : 0 ≤ x ^ (-(597 / 1000 : ℝ)) := Real.rpow_nonneg hx_pos.le _
    linarith
  have hstep2 :
      (∑ y ∈ Finset.Ioc L₀ U₀, max (q₁ y - c * q₂ y) 0) ≤
      (∑ y ∈ Finset.Ioc L₀ U₀, ((1 : ℝ) / (y : ℝ)) * ∑ r : ZMod Q,
        max (exactMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) r -
             c * exactMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) r) 0) +
      (30000 : ℝ) * x ^ (-(597 / 1000 : ℝ)) := by
    rw [Finset.sum_congr rfl hdiag_eq]
    have h2' := (abs_le.mp hdiag_err).2
    rw [Finset.sum_congr rfl havg_eq] at h2'
    linarith
  -- Step 3: Replace `exactMeasure` by `idealMeasure` via `exact_to_ideal_tv_bound`
  have hstep3 :
      (∑ y ∈ Finset.Ioc L₀ U₀, ((1 : ℝ) / (y : ℝ)) * ∑ r : ZMod Q,
        max (exactMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) r -
             c * exactMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) r) 0) ≤
      (∑ y ∈ Finset.Ioc L₀ U₀, ((1 : ℝ) / (y : ℝ)) * ∑ r : ZMod Q,
        max (idealMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) r -
             c * idealMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) r) 0) +
      (1 + c) * (2400 * ((K : ℝ) ^ 6) / x) := by
    have hpt : ∀ y ∈ Finset.Ioc L₀ U₀,
        ((1 : ℝ) / (y : ℝ)) * ∑ r : ZMod Q,
          max (exactMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) r -
               c * exactMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) r) 0 ≤
        ((1 : ℝ) / (y : ℝ)) * ∑ r : ZMod Q,
          max (idealMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) r -
               c * idealMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) r) 0 +
        ((1 : ℝ) / (y : ℝ)) * l1Dist (exactMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x))
          (idealMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x)) +
        c * (((1 : ℝ) / (y : ℝ)) * l1Dist (exactMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x))
          (idealMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x))) := by
      intro y _
      have hy_nn : (0 : ℝ) ≤ (1 : ℝ) / (y : ℝ) := by positivity
      rw [mul_left_comm c, ← mul_add, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ hy_nn
      unfold l1Dist
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro r _
      set e1 := exactMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) r
      set i1 := idealMeasure x (a₁ : ℝ) (b₁ : ℝ) Z₁ ((y : ℝ) / x) r
      set e2 := exactMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) r
      set i2 := idealMeasure x (a₂ : ℝ) (b₂ : ℝ) Z₂ ((y : ℝ) / x) r
      have h1 : e1 - i1 ≤ |e1 - i1| := le_abs_self _
      have h2 : i2 - e2 ≤ |e2 - i2| := by rw [abs_sub_comm]; exact le_abs_self _
      have hm1 : i1 - c * i2 ≤ max (i1 - c * i2) 0 := le_max_left _ _
      have hm0 : 0 ≤ max (i1 - c * i2) 0 := le_max_right _ _
      rw [max_le_iff]
      constructor
      · have := mul_le_mul_of_nonneg_left h2 hc; linarith
      · have := mul_nonneg hc (abs_nonneg (e2 - i2)); linarith [abs_nonneg (e1 - i1)]
    have htv1 := exact_to_ideal_tv_bound x (a₁ : ℝ) (b₁ : ℝ) Z₁ hx_ge2 hK1 hZ₁_pos
    have htv2 := exact_to_ideal_tv_bound x (a₂ : ℝ) (b₂ : ℝ) Z₂ hx_ge2 hK1 hZ₂_pos
    have hdiv1 : 1200 * (K : ℝ) ^ 6 / (x * Z₁) ≤ 2400 * (K : ℝ) ^ 6 / x := by
      rw [div_le_div_iff₀ (mul_pos hx_pos hZ₁_pos) hx_pos]
      have hnn : 0 ≤ 1200 * (K : ℝ) ^ 6 * x := by positivity
      have := mul_le_mul_of_nonneg_left hZ₁_ge hnn
      linarith
    have hdiv2 : 1200 * (K : ℝ) ^ 6 / (x * Z₂) ≤ 2400 * (K : ℝ) ^ 6 / x := by
      rw [div_le_div_iff₀ (mul_pos hx_pos hZ₂_pos) hx_pos]
      have hnn : 0 ≤ 1200 * (K : ℝ) ^ 6 * x := by positivity
      have := mul_le_mul_of_nonneg_left hZ₂_ge hnn
      linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hcm := mul_le_mul_of_nonneg_left (htv2.trans hdiv2) hc
    linarith
  linarith

/-- Helper: harmonic sum over `Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x)` is at most `1` for `x ≥ 4`. -/
lemma harmonicSum_half_le_one {x : ℝ} (hx : 4 ≤ x) :
    harmonicSum (Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x)) ≤ 1 := by
  have hL₀ : 1 ≤ Nat.floor (x / 2) := Nat.le_floor (by linarith)
  have hLU : Nat.floor (x / 2) ≤ Nat.floor x := Nat.floor_mono (by linarith)
  refine (harmonicSum_Ioc_le_log hL₀ hLU).trans ?_
  have hsub : (Nat.floor x : ℝ) / (Nat.floor (x / 2) : ℝ) ≤ 2 * (4 / 3 : ℝ) := by
    have hfl2 : Nat.floor x ≤ 2 * Nat.floor (x / 2) + 1 := by
      have h1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
      have h2 : x / 2 < (Nat.floor (x / 2) : ℝ) + 1 := Nat.lt_floor_add_one (x / 2)
      have h3 : (Nat.floor x : ℝ) < (2 * Nat.floor (x / 2) + 2 : ℕ) := by push_cast; linarith
      have h4 : Nat.floor x < 2 * Nat.floor (x / 2) + 2 := by exact_mod_cast h3
      omega
    have hge2 : 2 ≤ Nat.floor (x / 2) := Nat.le_floor (by linarith)
    have hge2R : (2 : ℝ) ≤ (Nat.floor (x / 2) : ℝ) := by exact_mod_cast hge2
    have hfl2R : (Nat.floor x : ℝ) ≤ 2 * (Nat.floor (x / 2) : ℝ) + 1 := by exact_mod_cast hfl2
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (Nat.floor (x / 2) : ℝ))]
    linarith
  have he_ge : (2 * (4 / 3 : ℝ)) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    norm_num at h ⊢
    linarith
  have hlog := Real.log_le_log (by
    have hpos1 : (0 : ℝ) < (Nat.floor x : ℝ) := by exact_mod_cast (show 0 < Nat.floor x by omega)
    have hpos2 : (0 : ℝ) < (Nat.floor (x / 2) : ℝ) := by exact_mod_cast (show 0 < Nat.floor (x / 2) by omega)
    exact div_pos hpos1 hpos2) (hsub.trans he_ge)
  rwa [Real.log_exp] at hlog

/-- Helper: elementary `x`-power error terms are bounded by `(Real.log x)^(-1/3)` for `x ≥ exp(10^50)`. -/
lemma stage4_small_errors_le_log_m13 {x : ℝ} (hx : Real.exp ((10 : ℝ) ^ 50) ≤ x) :
    2 * (stageK x : ℝ) / x + 2400 * ((stageK x : ℝ) ^ 6) / x ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) := by
  set L := Real.log x
  have hL_ge : (10 : ℝ) ^ 50 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 50 by norm_num]
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hK_le : (stageK x : ℝ) ≤ L := (Nat.floor_le (by linarith)).trans (by linarith)
  have hK_nn : (0 : ℝ) ≤ (stageK x : ℝ) := Nat.cast_nonneg _
  have hK6 : (stageK x : ℝ) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ hK_nn hK_le 6
  have hnum : 2 * (stageK x : ℝ) + 2400 * (stageK x : ℝ) ^ 6 ≤ 2402 * L ^ 6 := by
    have hL1 : L ≤ L ^ 6 := by
      have h1 : (1 : ℝ) ≤ L := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num]
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 6 := pow_le_pow_right₀ h1 (by omega)
    linarith
  have hx_ge_L8 : 2402 * L ^ 7 ≤ x := by
    have h1 := Real.sum_le_exp_of_nonneg hL_pos.le 9
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    rw [Real.exp_log hx_pos] at h1
    have hL8 : L ^ 8 / 40320 ≤ x := by
      have hnn : 0 ≤ 1 + L + L ^ 2 / 2 + L ^ 3 / 6 + L ^ 4 / 24 + L ^ 5 / 120 + L ^ 6 / 720 + L ^ 7 / 5040 := by
        positivity
      linarith
    have hcoef : 2402 * 40320 ≤ L := by linarith [show (2402 * 40320 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num]
    have hmul := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hL_pos.le 7)
    have hpow8 : L * L ^ 7 = L ^ 8 := by ring
    linarith
  have hdiv : 2 * (stageK x : ℝ) / x + 2400 * ((stageK x : ℝ) ^ 6) / x ≤ 1 / L := by
    rw [← add_div, div_le_div_iff₀ hx_pos hL_pos]
    have hmul := mul_le_mul_of_nonneg_right hnum hL_pos.le
    have hpow7 : 2402 * L ^ 6 * L = 2402 * L ^ 7 := by ring
    linarith
  have h1L : 1 / L ≤ L ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hL_pos.le, ← one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hL_pos _)
    have hL1 : (1 : ℝ) ≤ L := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num]
    calc L ^ (1 / 3 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  exact hdiv.trans h1L

/-- **Section 3 Narrow-to-Wide Comparison `(1)`:**
    Uniformly over all `x ≥ x₀`, all narrow dyadic shells `I = Finset.Ioc X (2 * X)` inside
    `[x^α, x^{α^3}]`, and ALL subsets `B : ℕ → Prop`, the first-passage probability into `B`
    from `I` is bounded by `C` times the first-passage probability into `B` from the wide
    window `wideWin (x^α) = (⌊x^α⌋, ⌊x^{α^2}⌋]` plus `C_err * (Real.log x)^(-(1/3 : ℝ))`. -/
theorem narrow_to_wide_first_passage_comparison :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ C_err : ℝ, 0 ≤ C_err ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧
      ∀ (x : ℝ), x₀ ≤ x →
        ∀ (X : ℕ), x ^ stageAlpha ≤ (X : ℝ) → (2 * X : ℝ) ≤ x ^ (stageAlpha ^ 3) →
          ∀ (B : ℕ → Prop),
            harmonicProb (Finset.Ioc X (2 * X))
              (fun n => ∃ y : ℕ, firstPassage T10 (Nat.floor x) n = some y ∧ B y) ≤
            C * harmonicProb (wideWin (x ^ stageAlpha))
              (fun n => ∃ y : ℕ, firstPassage T10 (Nat.floor x) n = some y ∧ B y) +
            C_err * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
  rcases ideal_narrow_to_wide_l1 with ⟨C_id, hC_id_nn, x₀_id, hx₀_id_exp, hId⟩
  rcases cemetery_tail_within_K with ⟨C_cem, hC_cem_nn, x₀_cem, _, hCem⟩
  refine ⟨32460, by norm_num, C_id + C_cem + 32461 + 30000 + 32460 * 2, by positivity,
    max x₀_id x₀_cem, le_trans (by
      have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50)
      have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
      linarith) (le_trans hx₀_id_exp (le_max_left _ _)), ?_⟩
  intro x hx X hX_lo hX_hi B
  have hx_id : x₀_id ≤ x := le_trans (le_max_left _ _) hx
  have hx_cem : x₀_cem ≤ x := le_trans (le_max_right _ _) hx
  have hx_exp : Real.exp ((10 : ℝ) ^ 50) ≤ x := le_trans hx₀_id_exp hx_id
  have hx_ge4 : 4 ≤ x := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50)
    have h2 : (3 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
    linarith
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set K := stageK x
  set L₀ := Nat.floor (x / 2)
  set U₀ := Nat.floor x
  -- Peeled wide window `I₀' = Finset.Ioc a' b'`
  set a₀ := Nat.floor (x ^ stageAlpha)
  set a' := a₀ + 1
  set b' := Nat.floor ((x ^ stageAlpha) ^ stageAlpha)
  have hwp := wideWin_peeled_params hx_exp le_rfl (by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    unfold stageAlpha; norm_num)
  dsimp only at hwp
  rcases hwp with ⟨ha'_lo, h2a', hb'_hi, hwidth, ha₀_1, ha₀_lt⟩
  -- Step 1: Pass from unbounded `firstPassage` to `firstPassageWithin ... K` on `I = Ioc X (2*X)`
  have hX_ge_x : x ≤ (X : ℝ) := by
    have : x ≤ x ^ stageAlpha := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ stageAlpha := Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold stageAlpha; norm_num)
    exact this.trans hX_lo
  have hX1 : 1 ≤ X := by exact_mod_cast (show (1 : ℝ) ≤ (X : ℝ) by linarith)
  have hZ_I_pos : 0 < harmonicSum (Finset.Ioc X (2 * X)) :=
    lt_of_lt_of_le (by norm_num) (harmonicSum_Ioc_ge_half hX1 le_rfl)
  have hI_split :
      harmonicProb (Finset.Ioc X (2 * X))
        (fun n => ∃ y : ℕ, firstPassage T10 U₀ n = some y ∧ B y) ≤
      (∑ y ∈ (Finset.Ioc L₀ U₀).filter B, landingProb x X (2 * X) y) +
      harmonicProb (Finset.Ioc X (2 * X)) (fun n => firstPassageWithin T10 U₀ K n = none) := by
    -- Express `∑ y ∈ (Ioc L₀ U₀).filter B, landingProb` as `harmonicProb` of bounded-step hit in `B`
    have hlp_sum :
        (∑ y ∈ (Finset.Ioc L₀ U₀).filter B, landingProb x X (2 * X) y) =
        harmonicProb (Finset.Ioc X (2 * X))
          (fun n => ∃ y : ℕ, firstPassageWithin T10 U₀ K n = some y ∧ B y) := by
      unfold landingProb harmonicProb
      rw [← Finset.mul_sum, one_div_mul_eq_div]
      congr 1
      have hdisj : Set.PairwiseDisjoint (↑((Finset.Ioc L₀ U₀).filter B) : Set ℕ)
          (fun y => (Finset.Ioc X (2 * X)).filter (fun n => firstPassageWithin T10 U₀ K n = some y)) := by
        intro y₁ _ y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro n h1 h2
        exact hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      rw [← Finset.sum_biUnion hdisj]
      congr 1
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨_, hBy⟩, hnI, hfp⟩; exact ⟨hnI, y, hfp, hBy⟩
      · rintro ⟨hnI, y, hfp, hBy⟩
        have hn_gt : U₀ < n := by
          have h1 : (U₀ : ℝ) ≤ x := Nat.floor_le hx_pos.le
          have h2 : (X : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hnI).1
          exact_mod_cast (lt_of_le_of_lt (h1.trans hX_ge_x) h2)
        have hy_mem := firstPassageWithin_mem_Ioc_half x hx_pos.le K n y hn_gt hfp
        exact ⟨y, ⟨hy_mem, hBy⟩, hnI, hfp⟩
    rw [hlp_sum]
    unfold harmonicProb
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hZ_I_pos.le
    have hsub :
        (Finset.Ioc X (2 * X)).filter (fun n => ∃ y : ℕ, firstPassage T10 U₀ n = some y ∧ B y) ⊆
        (Finset.Ioc X (2 * X)).filter (fun n => ∃ y : ℕ, firstPassageWithin T10 U₀ K n = some y ∧ B y) ∪
        (Finset.Ioc X (2 * X)).filter (fun n => firstPassageWithin T10 U₀ K n = none) := by
      intro n hn
      have hnI := (Finset.mem_filter.mp hn).1
      rcases (Finset.mem_filter.mp hn).2 with ⟨y, hfp, hBy⟩
      cases hK : firstPassageWithin T10 U₀ K n with
      | none => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, hK⟩)
      | some y' =>
        have hEq := firstPassage_eq_of_firstPassageWithin T10 U₀ K n y' hK
        have hy' : y' = y := Option.some.inj (hEq.symm.trans hfp)
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, y', hK, hy' ▸ hBy⟩)
    exact harmonicSum_filter_union_le _ _ _ _ hsub
  -- Step 2: Bounded-step hit in `B` on `I₀' = Ioc a' b'` is `≤` unbounded hit in `B` on `I₀'`
  have hI0'_mono :
      (∑ y ∈ (Finset.Ioc L₀ U₀).filter B, landingProb x a' b' y) ≤
      harmonicProb (Finset.Ioc a' b') (fun n => ∃ y : ℕ, firstPassage T10 U₀ n = some y ∧ B y) := by
    have ha'_ge_x : x ≤ (a' : ℝ) := by
      have : x ≤ x ^ stageAlpha := by
        calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
          _ ≤ x ^ stageAlpha := Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold stageAlpha; norm_num)
      exact this.trans ha'_lo
    have hZ0'_pos : 0 < harmonicSum (Finset.Ioc a' b') :=
      lt_of_lt_of_le (by norm_num) (harmonicSum_Ioc_ge_half (by omega) h2a')
    unfold landingProb harmonicProb
    rw [← Finset.mul_sum, one_div_mul_eq_div]
    apply div_le_div_of_nonneg_right _ hZ0'_pos.le
    have hdisj : Set.PairwiseDisjoint (↑((Finset.Ioc L₀ U₀).filter B) : Set ℕ)
        (fun y => (Finset.Ioc a' b').filter (fun n => firstPassageWithin T10 U₀ K n = some y)) := by
      intro y₁ _ y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro n h1 h2
      exact hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    rw [← Finset.sum_biUnion hdisj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨y, hyB, hnf⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnf).1, y,
        firstPassage_eq_of_firstPassageWithin T10 U₀ K n y (Finset.mem_filter.mp hnf).2,
        (Finset.mem_filter.mp hyB).2⟩
    · intro _ _ _; positivity
  -- Step 3: Peel `I₀ = wideWin (x^α)` to `I₀' = Ioc a' b'`
  have hpeel :
      harmonicProb (Finset.Ioc a' b') (fun n => ∃ y : ℕ, firstPassage T10 U₀ n = some y ∧ B y) ≤
      harmonicProb (wideWin (x ^ stageAlpha)) (fun n => ∃ y : ℕ, firstPassage T10 U₀ n = some y ∧ B y) +
      2 * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    have hp := harmonicProb_Ioc_peel_one ha₀_1 (by omega : a₀ + 2 ≤ b')
      (fun n => ∃ y : ℕ, firstPassage T10 U₀ n = some y ∧ B y)
    have hZ'_ge : (1 / 2 : ℝ) ≤ harmonicSum (Finset.Ioc a' b') :=
      harmonicSum_Ioc_ge_half (by omega) h2a'
    have h1a : 1 / ((a' : ℝ) * harmonicSum (Finset.Ioc a' b')) ≤ 2 * x ^ (-(1 / 10000 : ℝ)) := by
      have ha'_pos : (0 : ℝ) < (a' : ℝ) := by positivity
      have hx_le : x ^ (1 / 10000 : ℝ) ≤ (a' : ℝ) := by
        have : x ^ (1 / 10000 : ℝ) ≤ x ^ stageAlpha :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold stageAlpha; norm_num)
        exact this.trans ha'_lo
      have hmul : x ^ (1 / 10000 : ℝ) / 2 ≤ (a' : ℝ) * harmonicSum (Finset.Ioc a' b') := by
        have := mul_le_mul hx_le hZ'_ge (by norm_num) ha'_pos.le
        linarith
      calc 1 / ((a' : ℝ) * harmonicSum (Finset.Ioc a' b'))
          ≤ 1 / (x ^ (1 / 10000 : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hmul
        _ = 2 * x ^ (-(1 / 10000 : ℝ)) := by
            rw [Real.rpow_neg hx_pos.le]; field_simp [(Real.rpow_pos_of_pos hx_pos _).ne']
    have h2r := rpow_neg_ten_thousandth_le_log_m13 hx_exp
    have hpeel_le := (abs_le.mp hp).1
    unfold wideWin
    change harmonicProb (Finset.Ioc a' b') _ ≤ harmonicProb (Finset.Ioc a₀ b') _ + _
    linarith
  -- Step 4: Compare `∑_{y ∈ (Ioc L₀ U₀).filter B} landingProb x X (2*X) y` against `32460 * ∑ ... landingProb x a' b' y`
  have hdiff_B :
      (∑ y ∈ (Finset.Ioc L₀ U₀).filter B, landingProb x X (2 * X) y) -
      32460 * (∑ y ∈ (Finset.Ioc L₀ U₀).filter B, landingProb x a' b' y) ≤
      ∑ y ∈ Finset.Ioc L₀ U₀, max (landingProb x X (2 * X) y - 32460 * landingProb x a' b' y) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc (∑ y ∈ (Finset.Ioc L₀ U₀).filter B, (landingProb x X (2 * X) y - 32460 * landingProb x a' b' y))
        ≤ ∑ y ∈ (Finset.Ioc L₀ U₀).filter B,
            max (landingProb x X (2 * X) y - 32460 * landingProb x a' b' y) 0 :=
          Finset.sum_le_sum (fun y _ => le_max_left _ _)
      _ ≤ ∑ y ∈ Finset.Ioc L₀ U₀,
            max (landingProb x X (2 * X) y - 32460 * landingProb x a' b' y) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => le_max_right _ _)
  have hpos_ideal := landingProb_posPart_le_ideal x hx_exp X (2 * X) a' b' hX_lo le_rfl ha'_lo h2a' 32460 (by norm_num)
  dsimp only at hpos_ideal
  -- Step 5: Apply `ideal_narrow_to_wide_l1` at every `y ∈ Ioc L₀ U₀`
  have hideal_sum :
      (∑ y ∈ Finset.Ioc L₀ U₀,
        ((1 : ℝ) / (y : ℝ)) * ∑ r : ZMod (stageQ x),
          max (idealMeasure x (X : ℝ) ((2 * X : ℕ) : ℝ) (harmonicSum (Finset.Ioc X (2 * X))) ((y : ℝ) / x) r -
               32460 * idealMeasure x (a' : ℝ) (b' : ℝ) (harmonicSum (Finset.Ioc a' b')) ((y : ℝ) / x) r) 0) ≤
      C_id * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    have hpt_y : ∀ y ∈ Finset.Ioc L₀ U₀,
        ((1 : ℝ) / (y : ℝ)) * ∑ r : ZMod (stageQ x),
          max (idealMeasure x (X : ℝ) ((2 * X : ℕ) : ℝ) (harmonicSum (Finset.Ioc X (2 * X))) ((y : ℝ) / x) r -
               32460 * idealMeasure x (a' : ℝ) (b' : ℝ) (harmonicSum (Finset.Ioc a' b')) ((y : ℝ) / x) r) 0 ≤
        ((1 : ℝ) / (y : ℝ)) * (C_id * (Real.log x) ^ (-(1 / 3 : ℝ))) := by
      intro y hy
      have hyI := Finset.mem_Ioc.mp hy
      have hy_gt : x / 2 < (y : ℝ) := by
        have h1 : x / 2 < (Nat.floor (x / 2) : ℝ) + 1 := Nat.lt_floor_add_one (x / 2)
        have h2 : (Nat.floor (x / 2) : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hyI.1
        linarith
      have hy_le : (y : ℝ) ≤ x :=
        (show (y : ℝ) ≤ (Nat.floor x : ℝ) by exact_mod_cast hyI.2).trans (Nat.floor_le hx_pos.le)
      have hu1 : 1 / 2 < (y : ℝ) / x := by rw [div_lt_div_iff₀ (by norm_num) hx_pos]; linarith
      have hu2 : (y : ℝ) / x ≤ 1 := (div_le_one hx_pos).mpr hy_le
      have h := hId x hx_id X a' b' hX_lo hX_hi ha'_lo h2a' hb'_hi hwidth ((y : ℝ) / x) hu1 hu2
      dsimp only at h
      have hcast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
      rw [hcast]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    calc _ ≤ ∑ y ∈ Finset.Ioc L₀ U₀, ((1 : ℝ) / (y : ℝ)) * (C_id * (Real.log x) ^ (-(1 / 3 : ℝ))) :=
            Finset.sum_le_sum hpt_y
      _ = harmonicSum (Finset.Ioc L₀ U₀) * (C_id * (Real.log x) ^ (-(1 / 3 : ℝ))) := by
            unfold harmonicSum; rw [Finset.sum_mul]
      _ ≤ 1 * (C_id * (Real.log x) ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_right (harmonicSum_half_le_one hx_ge4) (by positivity)
      _ = C_id * (Real.log x) ^ (-(1 / 3 : ℝ)) := one_mul _
  -- Step 6: Combine all error terms into `C_err * (Real.log x)^(-1/3)`
  have hcem_I := hCem x hx_cem X (2 * X) hX_lo le_rfl (by push_cast; exact hX_hi)
  have hrpow1 := rpow_neg_ten_thousandth_le_log_m13 hx_exp
  have hrpow2 : x ^ (-(597 / 1000 : ℝ)) ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    have hle : x ^ (-(597 / 1000 : ℝ)) ≤ x ^ (-(1 / 10000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact hle.trans hrpow1
  have hsmall := stage4_small_errors_le_log_m13 hx_exp
  have hcem_le : harmonicProb (Finset.Ioc X (2 * X)) (fun n => firstPassageWithin T10 U₀ K n = none) ≤
      C_cem * (Real.log x) ^ (-(1 / 3 : ℝ)) :=
    hcem_I.trans (mul_le_mul_of_nonneg_left hrpow1 hC_cem_nn)
  linarith

/-- **Corollary 3.1 (Wide-vs-Wide Total-Variation Stabilization):**
    For the two adjacent wide windows `wideWin (x^α) = (⌊x^α⌋, ⌊x^{α^2}⌋]` and
    `wideWin (x^{α^2}) = (⌊x^{α^2}⌋, ⌊x^{α^3}⌋]`, the actual integer landing laws of
    `firstPassage T10 (Nat.floor x)` (including cemetery `none`) agree in total variation
    up to `C_tv * (Real.log x)^(-(1/3 : ℝ))`, uniformly over ALL events `E : Option ℕ → Prop`. -/
theorem wide_to_wide_first_passage_tv :
    ∃ C_tv : ℝ, 0 ≤ C_tv ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧
      ∀ (x : ℝ), x₀ ≤ x →
        ∀ (E : Option ℕ → Prop),
          |harmonicProb (wideWin (x ^ stageAlpha)) (fun n => E (firstPassage T10 (Nat.floor x) n)) -
           harmonicProb (wideWin (x ^ (stageAlpha ^ 2))) (fun n => E (firstPassage T10 (Nat.floor x) n))| ≤
          C_tv * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
  rcases ideal_wide_to_wide_l1 with ⟨C_id, hC_id_nn, x₀_id, hx₀_id_exp, hId⟩
  rcases cemetery_tail_within_K with ⟨C_cem, hC_cem_nn, x₀_cem, _, hCem⟩
  refine ⟨C_id + 2 * C_cem + 30006, by positivity, max x₀_id x₀_cem, le_trans (by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50)
    have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
    linarith) (le_trans hx₀_id_exp (le_max_left _ _)), ?_⟩
  intro x hx E
  have hx_id : x₀_id ≤ x := le_trans (le_max_left _ _) hx
  have hx_cem : x₀_cem ≤ x := le_trans (le_max_right _ _) hx
  have hx_exp : Real.exp ((10 : ℝ) ^ 50) ≤ x := le_trans hx₀_id_exp hx_id
  have hx_ge4 : 4 ≤ x := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50)
    have h2 : (3 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
    linarith
  have hx_pos : 0 < x := by linarith
  set K := stageK x
  set L₀ := Nat.floor (x / 2)
  set U₀ := Nat.floor x
  set a1₀ := Nat.floor (x ^ stageAlpha)
  set a1 := a1₀ + 1
  set b1 := Nat.floor ((x ^ stageAlpha) ^ stageAlpha)
  set a2₀ := Nat.floor (x ^ (stageAlpha ^ 2))
  set a2 := a2₀ + 1
  set b2 := Nat.floor ((x ^ (stageAlpha ^ 2)) ^ stageAlpha)
  have hwp1 := wideWin_peeled_params hx_exp le_rfl (by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith); unfold stageAlpha; norm_num)
  have hwp2 := wideWin_peeled_params hx_exp (by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith); unfold stageAlpha; norm_num) le_rfl
  dsimp only at hwp1 hwp2
  rcases hwp1 with ⟨ha1_lo, h2a1, hb1_hi, hw1, ha1₀_1, _⟩
  rcases hwp2 with ⟨ha2_lo, h2a2, hb2_hi, hw2, ha2₀_1, _⟩
  -- Prove one-sided bound for ANY `E' : Option ℕ → Prop` and ANY order `(a, b, a', b')` of the two peeled windows
  have hone_side : ∀ (a b a' b' : ℕ),
      x ^ stageAlpha ≤ (a : ℝ) → 2 * a ≤ b → (b : ℝ) ≤ x ^ (stageAlpha ^ 3) →
      Real.log x / 20000 ≤ Real.log ((b : ℝ) / (a : ℝ)) →
      x ^ stageAlpha ≤ (a' : ℝ) → 2 * a' ≤ b' → (b' : ℝ) ≤ x ^ (stageAlpha ^ 3) →
      Real.log x / 20000 ≤ Real.log ((b' : ℝ) / (a' : ℝ)) →
      ∀ (E' : Option ℕ → Prop),
        harmonicProb (Finset.Ioc a b) (fun n => E' (firstPassage T10 U₀ n)) -
        harmonicProb (Finset.Ioc a' b') (fun n => E' (firstPassage T10 U₀ n)) ≤
        (C_id + 2 * C_cem + 30002) * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    intro a b a' b' ha h2a hb hw ha' h2a' hb' hw' E'
    have hx_le_xa : x ≤ x ^ stageAlpha := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ stageAlpha := Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold stageAlpha; norm_num)
    have ha1_ge : 1 ≤ a := by exact_mod_cast (show (1 : ℝ) ≤ (a : ℝ) by linarith)
    have ha'1_ge : 1 ≤ a' := by exact_mod_cast (show (1 : ℝ) ≤ (a' : ℝ) by linarith)
    have hZ_pos : 0 < harmonicSum (Finset.Ioc a b) :=
      lt_of_lt_of_le (by norm_num) (harmonicSum_Ioc_ge_half ha1_ge h2a)
    have hZ'_pos : 0 < harmonicSum (Finset.Ioc a' b') :=
      lt_of_lt_of_le (by norm_num) (harmonicSum_Ioc_ge_half ha'1_ge h2a')
    -- Direct bounded-step / cemetery split on any peeled window `(u, v]`
    have hdirect_split : ∀ (u v : ℕ), x ^ stageAlpha ≤ (u : ℝ) → 2 * u ≤ v → (v : ℝ) ≤ x ^ (stageAlpha ^ 3) →
        (∑ y ∈ (Finset.Ioc L₀ U₀).filter (fun y => E' (some y)), landingProb x u v y) ≤
          harmonicProb (Finset.Ioc u v) (fun n => E' (firstPassage T10 U₀ n)) ∧
        harmonicProb (Finset.Ioc u v) (fun n => E' (firstPassage T10 U₀ n)) ≤
          (∑ y ∈ (Finset.Ioc L₀ U₀).filter (fun y => E' (some y)), landingProb x u v y) +
          C_cem * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
      intro u v hu h2u hv
      have hu1 : 1 ≤ u := by exact_mod_cast (show (1 : ℝ) ≤ (u : ℝ) by linarith)
      have hZu_pos : 0 < harmonicSum (Finset.Ioc u v) :=
        lt_of_lt_of_le (by norm_num) (harmonicSum_Ioc_ge_half hu1 h2u)
      have hdisj : Set.PairwiseDisjoint (↑((Finset.Ioc L₀ U₀).filter (fun y => E' (some y))) : Set ℕ)
          (fun y => (Finset.Ioc u v).filter (fun n => firstPassageWithin T10 U₀ K n = some y)) := by
        intro y₁ _ y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro n h1 h2
        exact hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      have hbi_eq :
          (∑ y ∈ (Finset.Ioc L₀ U₀).filter (fun y => E' (some y)), landingProb x u v y) =
          harmonicProb (Finset.Ioc u v)
            (fun n => ∃ y : ℕ, firstPassageWithin T10 U₀ K n = some y ∧ E' (some y)) := by
        unfold landingProb harmonicProb
        rw [← Finset.mul_sum, one_div_mul_eq_div, ← Finset.sum_biUnion hdisj]
        congr 1; congr 1; ext n
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨y, ⟨_, hEy⟩, hnI, hK⟩; exact ⟨hnI, y, hK, hEy⟩
        · rintro ⟨hnI, y, hK, hEy⟩
          have hn_gt : U₀ < n := by
            have h1 : (U₀ : ℝ) ≤ x := Nat.floor_le hx_pos.le
            have h2 : (u : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hnI).1
            exact_mod_cast (lt_of_le_of_lt (h1.trans (hx_le_xa.trans hu)) h2)
          exact ⟨y, ⟨firstPassageWithin_mem_Ioc_half x hx_pos.le K n y hn_gt hK, hEy⟩, hnI, hK⟩
      rw [hbi_eq]
      constructor
      · unfold harmonicProb
        apply div_le_div_of_nonneg_right _ hZu_pos.le
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rcases (Finset.mem_filter.mp hn).2 with ⟨y, hK, hEy⟩
          have hEq := firstPassage_eq_of_firstPassageWithin T10 U₀ K n y hK
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, by rwa [hEq]⟩
        · intro _ _ _; positivity
      · have hcem_u := (hCem x hx_cem u v hu h2u hv).trans
          (mul_le_mul_of_nonneg_left (rpow_neg_ten_thousandth_le_log_m13 hx_exp) hC_cem_nn)
        suffices h :
            harmonicProb (Finset.Ioc u v) (fun n => E' (firstPassage T10 U₀ n)) ≤
            harmonicProb (Finset.Ioc u v)
              (fun n => ∃ y : ℕ, firstPassageWithin T10 U₀ K n = some y ∧ E' (some y)) +
            harmonicProb (Finset.Ioc u v) (fun n => firstPassageWithin T10 U₀ K n = none) by
          linarith
        unfold harmonicProb
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hZu_pos.le
        have hsub :
            (Finset.Ioc u v).filter (fun n => E' (firstPassage T10 U₀ n)) ⊆
            (Finset.Ioc u v).filter (fun n => ∃ y : ℕ, firstPassageWithin T10 U₀ K n = some y ∧ E' (some y)) ∪
            (Finset.Ioc u v).filter (fun n => firstPassageWithin T10 U₀ K n = none) := by
          intro n hn
          have hnI := (Finset.mem_filter.mp hn).1
          have hE := (Finset.mem_filter.mp hn).2
          cases hK : firstPassageWithin T10 U₀ K n with
          | none => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, hK⟩)
          | some y =>
            have hEq := firstPassage_eq_of_firstPassageWithin T10 U₀ K n y hK
            rw [hEq] at hE
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, y, hK, hE⟩)
        exact harmonicSum_filter_union_le _ _ _ _ hsub
    have hsp1 := hdirect_split a b ha h2a hb
    have hsp2 := hdirect_split a' b' ha' h2a' hb'
    have hdiff_lp :
        (∑ y ∈ (Finset.Ioc L₀ U₀).filter (fun y => E' (some y)), landingProb x a b y) -
        (∑ y ∈ (Finset.Ioc L₀ U₀).filter (fun y => E' (some y)), landingProb x a' b' y) ≤
        ∑ y ∈ Finset.Ioc L₀ U₀, max (landingProb x a b y - 1 * landingProb x a' b' y) 0 := by
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ y ∈ (Finset.Ioc L₀ U₀).filter (fun y => E' (some y)),
              max (landingProb x a b y - 1 * landingProb x a' b' y) 0 :=
            Finset.sum_le_sum (fun y _ => by rw [one_mul]; exact le_max_left _ _)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => le_max_right _ _)
    have hpos := landingProb_posPart_le_ideal x hx_exp a b a' b' ha h2a ha' h2a' 1 (by norm_num)
    dsimp only at hpos
    have hideal_sum :
        (∑ y ∈ Finset.Ioc L₀ U₀,
          ((1 : ℝ) / (y : ℝ)) * ∑ r : ZMod (stageQ x),
            max (idealMeasure x (a : ℝ) (b : ℝ) (harmonicSum (Finset.Ioc a b)) ((y : ℝ) / x) r -
                 1 * idealMeasure x (a' : ℝ) (b' : ℝ) (harmonicSum (Finset.Ioc a' b')) ((y : ℝ) / x) r) 0) ≤
        C_id * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
      have hpt_y : ∀ y ∈ Finset.Ioc L₀ U₀,
          ((1 : ℝ) / (y : ℝ)) * ∑ r : ZMod (stageQ x),
            max (idealMeasure x (a : ℝ) (b : ℝ) (harmonicSum (Finset.Ioc a b)) ((y : ℝ) / x) r -
                 1 * idealMeasure x (a' : ℝ) (b' : ℝ) (harmonicSum (Finset.Ioc a' b')) ((y : ℝ) / x) r) 0 ≤
          ((1 : ℝ) / (y : ℝ)) * (C_id * (Real.log x) ^ (-(1 / 3 : ℝ))) := by
        intro y hy
        have hyI := Finset.mem_Ioc.mp hy
        have hy_gt : x / 2 < (y : ℝ) := by
          have h1 : x / 2 < (Nat.floor (x / 2) : ℝ) + 1 := Nat.lt_floor_add_one (x / 2)
          have h2 : (Nat.floor (x / 2) : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hyI.1
          linarith
        have hy_le : (y : ℝ) ≤ x :=
          (show (y : ℝ) ≤ (Nat.floor x : ℝ) by exact_mod_cast hyI.2).trans (Nat.floor_le hx_pos.le)
        have hu1 : 1 / 2 < (y : ℝ) / x := by rw [div_lt_div_iff₀ (by norm_num) hx_pos]; linarith
        have hu2 : (y : ℝ) / x ≤ 1 := (div_le_one hx_pos).mpr hy_le
        have h := hId x hx_id a b a' b' ha h2a hb hw ha' h2a' hb' hw' ((y : ℝ) / x) hu1 hu2
        dsimp only at h
        have hmax_le_l1 :
            (∑ r : ZMod (stageQ x),
              max (idealMeasure x (a : ℝ) (b : ℝ) (harmonicSum (Finset.Ioc a b)) ((y : ℝ) / x) r -
                   1 * idealMeasure x (a' : ℝ) (b' : ℝ) (harmonicSum (Finset.Ioc a' b')) ((y : ℝ) / x) r) 0) ≤
            l1Dist (idealMeasure x (a : ℝ) (b : ℝ) (harmonicSum (Finset.Ioc a b)) ((y : ℝ) / x))
                   (idealMeasure x (a' : ℝ) (b' : ℝ) (harmonicSum (Finset.Ioc a' b')) ((y : ℝ) / x)) := by
          unfold l1Dist
          apply Finset.sum_le_sum; intro r _
          rw [one_mul, max_le_iff]
          exact ⟨le_abs_self _, abs_nonneg _⟩
        exact mul_le_mul_of_nonneg_left (hmax_le_l1.trans h) (by positivity)
      calc _ ≤ ∑ y ∈ Finset.Ioc L₀ U₀, ((1 : ℝ) / (y : ℝ)) * (C_id * (Real.log x) ^ (-(1 / 3 : ℝ))) :=
              Finset.sum_le_sum hpt_y
        _ = harmonicSum (Finset.Ioc L₀ U₀) * (C_id * (Real.log x) ^ (-(1 / 3 : ℝ))) := by
              unfold harmonicSum; rw [Finset.sum_mul]
        _ ≤ 1 * (C_id * (Real.log x) ^ (-(1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_right (harmonicSum_half_le_one hx_ge4)
                (mul_nonneg hC_id_nn (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))
        _ = C_id * (Real.log x) ^ (-(1 / 3 : ℝ)) := one_mul _
    have hrpow2 : x ^ (-(597 / 1000 : ℝ)) ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans
        (rpow_neg_ten_thousandth_le_log_m13 hx_exp)
    have hsmall := stage4_small_errors_le_log_m13 hx_exp
    have hcem_nn : 0 ≤ C_cem * (Real.log x) ^ (-(1 / 3 : ℝ)) :=
      mul_nonneg hC_cem_nn (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    linarith
  -- Apply `hone_side` in both directions and peel each wide window by 1 integer (`≤ 2 * L^(-1/3)` each)
  have hpeel_bound : ∀ (a₀ b : ℕ), 1 ≤ a₀ → x ^ stageAlpha ≤ ((a₀ + 1 : ℕ) : ℝ) → 2 * (a₀ + 1) ≤ b →
      |harmonicProb (Finset.Ioc a₀ b) (fun n => E (firstPassage T10 U₀ n)) -
       harmonicProb (Finset.Ioc (a₀ + 1) b) (fun n => E (firstPassage T10 U₀ n))| ≤
      2 * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    intro a₀ b ha₀1 ha'lo h2a'
    have hp := harmonicProb_Ioc_peel_one ha₀1 (by omega : a₀ + 2 ≤ b)
      (fun n => E (firstPassage T10 U₀ n))
    have hZ'_ge : (1 / 2 : ℝ) ≤ harmonicSum (Finset.Ioc (a₀ + 1) b) :=
      harmonicSum_Ioc_ge_half (by omega) h2a'
    have h1a : 1 / (((a₀ + 1 : ℕ) : ℝ) * harmonicSum (Finset.Ioc (a₀ + 1) b)) ≤
        2 * x ^ (-(1 / 10000 : ℝ)) := by
      have ha'_pos : (0 : ℝ) < ((a₀ + 1 : ℕ) : ℝ) := by positivity
      have hx_le : x ^ (1 / 10000 : ℝ) ≤ ((a₀ + 1 : ℕ) : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold stageAlpha; norm_num)).trans ha'lo
      have hmul : x ^ (1 / 10000 : ℝ) / 2 ≤ ((a₀ + 1 : ℕ) : ℝ) * harmonicSum (Finset.Ioc (a₀ + 1) b) := by
        have := mul_le_mul hx_le hZ'_ge (by norm_num) ha'_pos.le
        linarith
      calc 1 / (((a₀ + 1 : ℕ) : ℝ) * harmonicSum (Finset.Ioc (a₀ + 1) b))
          ≤ 1 / (x ^ (1 / 10000 : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hmul
        _ = 2 * x ^ (-(1 / 10000 : ℝ)) := by
            rw [Real.rpow_neg hx_pos.le]; field_simp [(Real.rpow_pos_of_pos hx_pos _).ne']
    exact hp.trans (h1a.trans (by linarith [rpow_neg_ten_thousandth_le_log_m13 hx_exp]))
  have hp1 := hpeel_bound a1₀ b1 ha1₀_1 ha1_lo h2a1
  have hp2 := hpeel_bound a2₀ b2 ha2₀_1 ha2_lo h2a2
  have hs12 := hone_side a1 b1 a2 b2 ha1_lo h2a1 hb1_hi hw1 ha2_lo h2a2 hb2_hi hw2 E
  have hs21 := hone_side a2 b2 a1 b1 ha2_lo h2a2 hb2_hi hw2 ha1_lo h2a1 hb1_hi hw1 E
  have hpeeled_abs :
      |harmonicProb (Finset.Ioc a1 b1) (fun n => E (firstPassage T10 U₀ n)) -
       harmonicProb (Finset.Ioc a2 b2) (fun n => E (firstPassage T10 U₀ n))| ≤
      (C_id + 2 * C_cem + 30002) * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    rw [abs_le]; constructor <;> linarith
  have htri1 := abs_sub_le
    (harmonicProb (Finset.Ioc a1₀ b1) (fun n => E (firstPassage T10 U₀ n)))
    (harmonicProb (Finset.Ioc a1 b1) (fun n => E (firstPassage T10 U₀ n)))
    (harmonicProb (Finset.Ioc a2₀ b2) (fun n => E (firstPassage T10 U₀ n)))
  have htri2 := abs_sub_le
    (harmonicProb (Finset.Ioc a1 b1) (fun n => E (firstPassage T10 U₀ n)))
    (harmonicProb (Finset.Ioc a2 b2) (fun n => E (firstPassage T10 U₀ n)))
    (harmonicProb (Finset.Ioc a2₀ b2) (fun n => E (firstPassage T10 U₀ n)))
  rw [abs_sub_comm (harmonicProb (Finset.Ioc a2 b2) _)] at htri2
  unfold wideWin
  change |harmonicProb (Finset.Ioc a1₀ b1) _ - harmonicProb (Finset.Ioc a2₀ b2) _| ≤ _
  linarith

/-! ## 4. Moving-Origin Harmonic Ladder & Unconditional Natural Density One -/

/-- **Section 4 Moving-Origin Wide-Window Ladder:**
    For every `Y ≥ Y₀` and EVERY `x ≥ Y`, there exists a moving origin `Y_X ∈ [Y, Y^α)`
    such that the harmonic probability on `wideWin (x^α)` of never reaching `[1, ⌊Y_X⌋]` under
    `T10` is at most `C_wlad * (Real.log Y)^(-(1/3 : ℝ))`, uniformly in `x`. -/
theorem moving_origin_ladder_wide_bound :
    ∃ C_wlad : ℝ, 0 ≤ C_wlad ∧ ∃ Y₀ : ℝ, Real.exp ((10 : ℝ) ^ 50) ≤ Y₀ ∧
      ∀ (Y : ℝ), Y₀ ≤ Y → ∀ (x : ℝ), Y ≤ x →
        ∃ Y_X : ℝ, Y ≤ Y_X ∧ Y_X < Y ^ stageAlpha ∧
          harmonicProb (wideWin (x ^ stageAlpha)) (fun n => ¬ reaches T10 (Nat.floor Y_X) n) ≤
            C_wlad * (Real.log Y) ^ (-(1 / 3 : ℝ)) := by
  rcases wide_to_wide_first_passage_tv with ⟨C_tv, hC_tv_nn, x₀_tv, _, hTV⟩
  rcases cemetery_tail_within_K with ⟨C_cem, hC_cem_nn, x₀_cem, _, hCem⟩
  set r : ℝ := stageAlpha ^ (-(1 / 3 : ℝ))
  have hα_gt1 : (1 : ℝ) < stageAlpha := by unfold stageAlpha; norm_num
  have hα_pos : (0 : ℝ) < stageAlpha := by linarith
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hα_pos.le _
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    rw [Real.rpow_neg hα_pos.le, inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow hα_gt1 (by norm_num)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  refine ⟨C_cem + 2 + C_tv / (1 - r), by positivity,
    max (Real.exp ((10 : ℝ) ^ 50)) (max x₀_tv x₀_cem), le_max_left _ _, ?_⟩
  intro Y hY x hxY
  have hY_exp : Real.exp ((10 : ℝ) ^ 50) ≤ Y := le_trans (le_max_left _ _) hY
  have hY_tv : x₀_tv ≤ Y := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hY)
  have hY_cem : x₀_cem ≤ Y := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hY)
  have hY_gt1 : 1 < Y := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50)
    have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
    linarith
  have hY_pos : 0 < Y := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos hY_gt1
  have hlogx_ge : Real.log Y ≤ Real.log x := Real.log_le_log hY_pos hxY
  have hlogα_pos : 0 < Real.log stageAlpha := Real.log_pos hα_gt1
  -- Choose rung count `j = ⌊log(log x / log Y) / log α⌋` and moving origin `Y_X = exp(log x / α^j)`
  have hrat_ge1 : 1 ≤ Real.log x / Real.log Y := (one_le_div hlogY_pos).mpr hlogx_ge
  set j : ℕ := Nat.floor (Real.log (Real.log x / Real.log Y) / Real.log stageAlpha)
  have hj_le : (j : ℝ) * Real.log stageAlpha ≤ Real.log (Real.log x / Real.log Y) := by
    have h1 : (j : ℝ) ≤ Real.log (Real.log x / Real.log Y) / Real.log stageAlpha :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hrat_ge1) hlogα_pos.le)
    exact (le_div_iff₀ hlogα_pos).mp h1
  have hj_gt : Real.log (Real.log x / Real.log Y) < ((j : ℝ) + 1) * Real.log stageAlpha := by
    have h1 := Nat.lt_floor_add_one (Real.log (Real.log x / Real.log Y) / Real.log stageAlpha)
    exact (div_lt_iff₀ hlogα_pos).mp h1
  have hαj_le : stageAlpha ^ j ≤ Real.log x / Real.log Y := by
    have h1 := Real.exp_le_exp.mpr hj_le
    rw [Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log hα_pos] at h1
    exact h1
  have hαj_gt : Real.log x / Real.log Y < stageAlpha ^ (j + 1) := by
    have h1 := Real.exp_lt_exp.mpr hj_gt
    rw [Real.exp_log (by linarith), show ((j : ℝ) + 1) * Real.log stageAlpha =
      ((j + 1 : ℕ) : ℝ) * Real.log stageAlpha by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hα_pos] at h1
    exact h1
  set Y_X : ℝ := Real.exp (Real.log x / stageAlpha ^ j)
  have hlogYX : Real.log Y_X = Real.log x / stageAlpha ^ j := Real.log_exp _
  have hY_le_YX : Y ≤ Y_X := by
    have hlog_le : Real.log Y ≤ Real.log Y_X := by
      rw [hlogYX, le_div_iff₀ (pow_pos hα_pos j)]
      have h1 := (le_div_iff₀ hlogY_pos).mp hαj_le
      linarith
    have h1 := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log hY_pos, Real.exp_log (Real.exp_pos _)] at h1
  have hYX_lt : Y_X < Y ^ stageAlpha := by
    have hlog_lt : Real.log Y_X < stageAlpha * Real.log Y := by
      rw [hlogYX, div_lt_iff₀ (pow_pos hα_pos j)]
      have h1 := (div_lt_iff₀ hlogY_pos).mp hαj_gt
      rw [pow_succ'] at h1
      linarith
    have h1 := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (Real.exp_pos _), mul_comm, ← Real.rpow_def_of_pos hY_pos] at h1
    exact h1
  refine ⟨Y_X, hY_le_YX, hYX_lt, ?_⟩
  -- Define ladder points `xi i = exp(Real.log Y_X * stageAlpha ^ i)` and rung probabilities `p i`
  let xi : ℕ → ℝ := fun i => Real.exp (Real.log Y_X * stageAlpha ^ i)
  have hlog_xi : ∀ i : ℕ, Real.log (xi i) = Real.log Y_X * stageAlpha ^ i := fun i => Real.log_exp _
  have hxi_pos : ∀ i : ℕ, 0 < xi i := fun i => Real.exp_pos _
  have hxi_ge_YX : ∀ i : ℕ, Y_X ≤ xi i := by
    intro i
    have h1 : Real.log Y_X ≤ Real.log Y_X * stageAlpha ^ i := by
      have hlogYX_pos : 0 < Real.log Y_X := lt_of_lt_of_le hlogY_pos (Real.log_le_log hY_pos hY_le_YX)
      have hpow : (1 : ℝ) ≤ stageAlpha ^ i := one_le_pow₀ hα_gt1.le
      nlinarith
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (Real.exp_pos _)] at h2
  have hxi_step : ∀ i : ℕ, (xi i) ^ stageAlpha = xi (i + 1) := by
    intro i
    dsimp only [xi]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, pow_succ]
    congr 1; ring
  have hxi_step2 : ∀ i : ℕ, (xi i) ^ (stageAlpha ^ 2) = (xi (i + 1)) ^ stageAlpha := by
    intro i
    rw [← hxi_step i, ← Real.rpow_mul (hxi_pos i).le]
    congr 1; ring
  have hxi_0 : xi 0 = Y_X := by dsimp only [xi]; rw [pow_zero, mul_one, Real.exp_log (Real.exp_pos _)]
  have hxi_j : xi j = x := by
    dsimp only [xi]
    rw [hlogYX, div_mul_cancel₀ _ (pow_pos hα_pos j).ne', Real.exp_log hx_pos]
  let p : ℕ → ℝ := fun i =>
    harmonicProb (wideWin ((xi i) ^ stageAlpha)) (fun n => ¬ reaches T10 (Nat.floor Y_X) n)
  let δ : ℕ → ℝ := fun i => C_tv * (Real.log Y_X) ^ (-(1 / 3 : ℝ)) * r ^ i
  -- Base rung `p 0 ≤ (C_cem + 2) * (Real.log Y)^(-1/3)` via `cemetery_tail_within_K`
  have hp0 : p 0 ≤ (C_cem + 2) * (Real.log Y) ^ (-(1 / 3 : ℝ)) := by
    dsimp only [p]
    rw [hxi_0]
    have hYX_exp : Real.exp ((10 : ℝ) ^ 50) ≤ Y_X := hY_exp.trans hY_le_YX
    have hYX_cem : x₀_cem ≤ Y_X := hY_cem.trans hY_le_YX
    have hwp := wideWin_peeled_params hYX_exp le_rfl (by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith); unfold stageAlpha; norm_num)
    dsimp only at hwp
    rcases hwp with ⟨ha'_lo, h2a', hb'_hi, _, ha₀_1, _⟩
    set a₀ := Nat.floor (Y_X ^ stageAlpha)
    set b' := Nat.floor ((Y_X ^ stageAlpha) ^ stageAlpha)
    have hpeel := harmonicProb_Ioc_peel_one ha₀_1 (by omega : a₀ + 2 ≤ b')
      (fun n => ¬ reaches T10 (Nat.floor Y_X) n)
    have hZ'_ge : (1 / 2 : ℝ) ≤ harmonicSum (Finset.Ioc (a₀ + 1) b') :=
      harmonicSum_Ioc_ge_half (by omega) h2a'
    have hYX_pos : 0 < Y_X := Real.exp_pos _
    have h1a : 1 / (((a₀ + 1 : ℕ) : ℝ) * harmonicSum (Finset.Ioc (a₀ + 1) b')) ≤
        2 * (Real.log Y_X) ^ (-(1 / 3 : ℝ)) := by
      have ha'_pos : (0 : ℝ) < ((a₀ + 1 : ℕ) : ℝ) := by positivity
      have hx_le : Y_X ^ (1 / 10000 : ℝ) ≤ ((a₀ + 1 : ℕ) : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold stageAlpha; norm_num)).trans ha'_lo
      have hmul : Y_X ^ (1 / 10000 : ℝ) / 2 ≤ ((a₀ + 1 : ℕ) : ℝ) * harmonicSum (Finset.Ioc (a₀ + 1) b') := by
        have := mul_le_mul hx_le hZ'_ge (by norm_num) ha'_pos.le
        linarith
      have h1 : 1 / (((a₀ + 1 : ℕ) : ℝ) * harmonicSum (Finset.Ioc (a₀ + 1) b')) ≤
          2 * Y_X ^ (-(1 / 10000 : ℝ)) := by
        calc _ ≤ 1 / (Y_X ^ (1 / 10000 : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hmul
          _ = 2 * Y_X ^ (-(1 / 10000 : ℝ)) := by
              rw [Real.rpow_neg hYX_pos.le]; field_simp [(Real.rpow_pos_of_pos hYX_pos _).ne']
      exact h1.trans (by linarith [rpow_neg_ten_thousandth_le_log_m13 hYX_exp])
    have hsub_cem :
        harmonicProb (Finset.Ioc (a₀ + 1) b') (fun n => ¬ reaches T10 (Nat.floor Y_X) n) ≤
        harmonicProb (Finset.Ioc (a₀ + 1) b')
          (fun n => firstPassageWithin T10 (Nat.floor Y_X) (stageK Y_X) n = none) := by
      unfold harmonicProb
      apply div_le_div_of_nonneg_right _ (by linarith)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, ?_⟩
        have hnr := (Finset.mem_filter.mp hn).2
        cases hK : firstPassageWithin T10 (Nat.floor Y_X) (stageK Y_X) n with
        | none => rfl
        | some y =>
          have hfp := firstPassage_eq_of_firstPassageWithin T10 (Nat.floor Y_X) (stageK Y_X) n y hK
          exfalso
          have := (firstPassage_eq_none_iff T10 (Nat.floor Y_X) n).mpr hnr
          rw [this] at hfp; cases hfp
      · intro _ _ _; positivity
    have hcem0 := (hCem Y_X hYX_cem (a₀ + 1) b' ha'_lo h2a' hb'_hi).trans
      (mul_le_mul_of_nonneg_left (rpow_neg_ten_thousandth_le_log_m13 hYX_exp) hC_cem_nn)
    have hlog_mono : (Real.log Y_X) ^ (-(1 / 3 : ℝ)) ≤ (Real.log Y) ^ (-(1 / 3 : ℝ)) := by
      have hle : Real.log Y ≤ Real.log Y_X := Real.log_le_log hY_pos hY_le_YX
      rw [Real.rpow_neg (by linarith), Real.rpow_neg hlogY_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlogY_pos _)
        (Real.rpow_le_rpow hlogY_pos.le hle (by norm_num))
    have hp_le := (abs_le.mp hpeel).2
    have hpeel_Y : harmonicProb (wideWin (Y_X ^ stageAlpha)) (fun n => ¬ reaches T10 (Nat.floor Y_X) n) ≤
        (C_cem + 2) * (Real.log Y_X) ^ (-(1 / 3 : ℝ)) := by
      unfold wideWin
      change harmonicProb (Finset.Ioc a₀ b') _ ≤ _
      linarith
    exact hpeel_Y.trans (mul_le_mul_of_nonneg_left hlog_mono (by positivity))
  -- Step `i → i + 1`: `p (i + 1) ≤ p i + δ i` via `firstPassage_comp_le` + `wide_to_wide_first_passage_tv`
  have hstep : ∀ i < j, p (i + 1) ≤ p i + δ i := by
    intro i _
    have hxi_tv : x₀_tv ≤ xi i := (hY_tv.trans hY_le_YX).trans (hxi_ge_YX i)
    let E0 : Option ℕ → Prop := fun o => o.bind (firstPassage T10 (Nat.floor Y_X)) = none
    have hcomp_iff : ∀ n : ℕ,
        E0 (firstPassage T10 (Nat.floor (xi i)) n) ↔ ¬ reaches T10 (Nat.floor Y_X) n := by
      intro n
      dsimp only [E0]
      have hfl_le : Nat.floor Y_X ≤ Nat.floor (xi i) := Nat.floor_mono (hxi_ge_YX i)
      rw [firstPassage_comp_le T10 hfl_le n, firstPassage_eq_none_iff]
    have htv_i := hTV (xi i) hxi_tv E0
    have hcongr_E0 : ∀ (S : Finset ℕ) (inst : DecidablePred (fun n => E0 (firstPassage T10 (Nat.floor (xi i)) n))),
        @harmonicProb S (fun n => E0 (firstPassage T10 (Nat.floor (xi i)) n)) inst =
        harmonicProb S (fun n => ¬ reaches T10 (Nat.floor Y_X) n) :=
      fun S inst => @harmonicProb_congr_pred S _ _ inst _ (fun n _ => hcomp_iff n)
    rw [hcongr_E0, hcongr_E0, hxi_step2 i] at htv_i
    change |p i - p (i + 1)| ≤ C_tv * (Real.log (xi i)) ^ (-(1 / 3 : ℝ)) at htv_i
    have hlog_pow : (Real.log (xi i)) ^ (-(1 / 3 : ℝ)) = (Real.log Y_X) ^ (-(1 / 3 : ℝ)) * r ^ i := by
      rw [hlog_xi i]
      have hlogYX_pos : 0 < Real.log Y_X := lt_of_lt_of_le hlogY_pos (Real.log_le_log hY_pos hY_le_YX)
      rw [Real.mul_rpow hlogYX_pos.le (pow_nonneg hα_pos.le i)]
      congr 1
      dsimp only [r]
      rw [← Real.rpow_natCast stageAlpha i, ← Real.rpow_mul hα_pos.le, ← Real.rpow_natCast _ i,
        ← Real.rpow_mul hα_pos.le, mul_comm]
    rw [hlog_pow] at htv_i
    have hle := (abs_le.mp htv_i).1
    dsimp only [δ]
    linarith
  -- Telescope via `ladder_telescope_bound` and `ladder_geom_sum_le`
  have htel := ladder_telescope_bound p δ j hstep
  have hsum_δ : (∑ i ∈ Finset.range j, δ i) ≤ (C_tv / (1 - r)) * (Real.log Y) ^ (-(1 / 3 : ℝ)) := by
    dsimp only [δ]
    rw [← Finset.mul_sum]
    have hgeo := ladder_geom_sum_le r hr_nn hr_lt1 j
    have hlog_mono : (Real.log Y_X) ^ (-(1 / 3 : ℝ)) ≤ (Real.log Y) ^ (-(1 / 3 : ℝ)) := by
      have hle : Real.log Y ≤ Real.log Y_X := Real.log_le_log hY_pos hY_le_YX
      rw [Real.rpow_neg (by linarith), Real.rpow_neg hlogY_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlogY_pos _)
        (Real.rpow_le_rpow hlogY_pos.le hle (by norm_num))
    calc C_tv * (Real.log Y_X) ^ (-(1 / 3 : ℝ)) * ∑ i ∈ Finset.range j, r ^ i
        ≤ C_tv * (Real.log Y) ^ (-(1 / 3 : ℝ)) * (1 / (1 - r)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_mono hC_tv_nn) hgeo
            (Finset.sum_nonneg (fun i _ => pow_nonneg hr_nn i))
            (mul_nonneg hC_tv_nn (Real.rpow_nonneg hlogY_pos.le _))
      _ = (C_tv / (1 - r)) * (Real.log Y) ^ (-(1 / 3 : ℝ)) := by ring
  have hpj : p j = harmonicProb (wideWin (x ^ stageAlpha)) (fun n => ¬ reaches T10 (Nat.floor Y_X) n) := by
    dsimp only [p]; rw [hxi_j]
  rw [← hpj]
  linarith

/-- **Section 4 Dyadic-Shell Non-Reaching Bound:**
    For every `Y ≥ Y₀` and all sufficiently large `X`, the harmonic probability on the narrow
    dyadic shell `Finset.Ioc X (2 * X)` of never reaching `[1, ⌈Y^α⌉]` under `T10` is at most
    `C_lad * ((Real.log Y)^(-(1/3 : ℝ)) + (Real.log (X : ℝ))^(-(1/3 : ℝ)))`. -/
theorem dyadic_shell_nonreaching_bound :
    ∃ C_lad : ℝ, 0 ≤ C_lad ∧ ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧
      ∀ (Y : ℝ), Y₀ ≤ Y → ∃ X₀ : ℕ, 1 ≤ X₀ ∧
        ∀ (X : ℕ), X₀ ≤ X →
          harmonicProb (Finset.Ioc X (2 * X))
            (fun n => ¬ reaches T10 (Nat.ceil (Y ^ stageAlpha)) n) ≤
          C_lad * ((Real.log Y) ^ (-(1 / 3 : ℝ)) + (Real.log (X : ℝ)) ^ (-(1 / 3 : ℝ))) := by
  rcases moving_origin_ladder_wide_bound with ⟨C_wlad, hC_wlad_nn, Y₀_lad, hY₀_exp, hLad⟩
  rcases narrow_to_wide_first_passage_comparison with ⟨C_nw, hC_nw_nn, C_err, hC_err_nn, x₀_nw, _, hNW⟩
  rcases cemetery_tail_within_K with ⟨C_cem, hC_cem_nn, x₀_cem, _, hCem⟩
  set Y₀ := max Y₀_lad (max x₀_nw x₀_cem)
  have hY₀_ge_exp : Real.exp ((10 : ℝ) ^ 50) ≤ Y₀ := hY₀_exp.trans (le_max_left _ _)
  have hY₀_ge2 : 2 ≤ Y₀ := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50)
    have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
    linarith
  refine ⟨max (C_nw * C_wlad) (2 * (C_err + C_cem)), by positivity, Y₀, hY₀_ge2, ?_⟩
  intro Y hY
  have hY_lad : Y₀_lad ≤ Y := le_trans (le_max_left _ _) hY
  have hY_nw : x₀_nw ≤ Y := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hY)
  have hY_cem : x₀_cem ≤ Y := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hY)
  have hY_exp : Real.exp ((10 : ℝ) ^ 50) ≤ Y := hY₀_ge_exp.trans hY
  have hY_gt1 : 1 < Y := by linarith
  have hY_pos : 0 < Y := by linarith
  have hα_pos : (0 : ℝ) < stageAlpha := by unfold stageAlpha; norm_num
  have hα_gt1 : (1 : ℝ) < stageAlpha := by unfold stageAlpha; norm_num
  -- Choose `X₀` large enough that `x = X^(1/α) ≥ max (Y^α + 1) Y`
  set M_Y : ℕ := Nat.ceil (Y ^ stageAlpha)
  set X_req : ℝ := ((M_Y : ℝ) + Y + 2) ^ stageAlpha
  refine ⟨max (Nat.ceil X_req) 1, le_max_right _ _, ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX_ge_req : X_req ≤ (X : ℝ) :=
    (Nat.le_ceil X_req).trans (by exact_mod_cast le_trans (le_max_left _ _) hX)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := (X : ℝ) ^ (1 / stageAlpha)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hX_pos _
  have hx_pow_α : x ^ stageAlpha = (X : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_mul hX_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  have hx_ge_M : (M_Y : ℝ) + Y + 2 ≤ x := by
    have h1 := Real.rpow_le_rpow (by positivity) hX_ge_req (by positivity : (0 : ℝ) ≤ 1 / stageAlpha)
    dsimp only [X_req] at h1
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα_pos.ne', Real.rpow_one] at h1
    exact h1
  have hx_ge_Y : Y ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) M_Y]
  have hMY_le_flx : M_Y ≤ Nat.floor x := Nat.le_floor (by linarith)
  have hx_exp : Real.exp ((10 : ℝ) ^ 50) ≤ x := hY_exp.trans hx_ge_Y
  have hx_nw : x₀_nw ≤ x := hY_nw.trans hx_ge_Y
  have hx_cem : x₀_cem ≤ x := hY_cem.trans hx_ge_Y
  -- Verify `2 * X ≤ x^(α^3)` (since `x^(α^3 - α) ≥ 2` for `x ≥ exp(10^50)`)
  have h2X_le : (2 * X : ℝ) ≤ x ^ (stageAlpha ^ 3) := by
    have hdiff : x ^ (stageAlpha ^ 3) = (X : ℝ) * x ^ (stageAlpha ^ 3 - stageAlpha) := by
      rw [← hx_pow_α, ← Real.rpow_add hx_pos]; congr 1; ring
    rw [hdiff]
    have hgap : (2 : ℝ) ≤ x ^ (stageAlpha ^ 3 - stageAlpha) := by
      have hexp_ge : 1 ≤ (stageAlpha ^ 3 - stageAlpha) * Real.log x := by
        have hL_ge : (10 : ℝ) ^ 50 ≤ Real.log x := by
          have h1 := Real.log_le_log (Real.exp_pos _) hx_exp; rwa [Real.log_exp] at h1
        have hα3 : (1 / 10000 : ℝ) ≤ stageAlpha ^ 3 - stageAlpha := by unfold stageAlpha; norm_num
        have := mul_le_mul hα3 hL_ge (by positivity) (by positivity)
        linarith [show (1 / 10000 : ℝ) * (10 : ℝ) ^ 50 ≥ 1 by norm_num]
      rw [Real.rpow_def_of_pos hx_pos]
      have h1 := Real.add_one_le_exp (Real.log x * (stageAlpha ^ 3 - stageAlpha))
      linarith
    have := mul_le_mul_of_nonneg_left hgap hX_pos.le
    linarith
  -- Apply moving-origin ladder at `(Y, x)` to obtain `Y_X ∈ [Y, Y^α)`
  obtain ⟨Y_X, hY_le_YX, hYX_lt, hwide_bound⟩ := hLad Y hY_lad x hx_ge_Y
  have hflYX_le_MY : Nat.floor Y_X ≤ M_Y := by
    have h1 : (Nat.floor Y_X : ℝ) ≤ Y_X := Nat.floor_le (by linarith)
    have h2 : Y ^ stageAlpha ≤ (M_Y : ℝ) := Nat.le_ceil _
    exact_mod_cast (h1.trans (hYX_lt.le.trans h2))
  -- Split `¬ reaches T10 M_Y n` on `I = Ioc X (2*X)` into `(firstPassage = some y ∧ ¬ reaches T10 M_Y y)` + cemetery
  let B : ℕ → Prop := fun y => ¬ reaches T10 M_Y y
  have hZ_I_pos : 0 < harmonicSum (Finset.Ioc X (2 * X)) :=
    lt_of_lt_of_le (by norm_num) (harmonicSum_Ioc_ge_half hX1 le_rfl)
  have hsplit_I :
      harmonicProb (Finset.Ioc X (2 * X)) (fun n => ¬ reaches T10 M_Y n) ≤
      harmonicProb (Finset.Ioc X (2 * X)) (fun n => ∃ y : ℕ, firstPassage T10 (Nat.floor x) n = some y ∧ B y) +
      harmonicProb (Finset.Ioc X (2 * X)) (fun n => firstPassageWithin T10 (Nat.floor x) (stageK x) n = none) := by
    unfold harmonicProb
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hZ_I_pos.le
    have hsub :
        (Finset.Ioc X (2 * X)).filter (fun n => ¬ reaches T10 M_Y n) ⊆
        (Finset.Ioc X (2 * X)).filter (fun n => ∃ y : ℕ, firstPassage T10 (Nat.floor x) n = some y ∧ B y) ∪
        (Finset.Ioc X (2 * X)).filter (fun n => firstPassageWithin T10 (Nat.floor x) (stageK x) n = none) := by
      intro n hn
      have hnI := (Finset.mem_filter.mp hn).1
      have hnr := (Finset.mem_filter.mp hn).2
      cases hK : firstPassageWithin T10 (Nat.floor x) (stageK x) n with
      | none => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, hK⟩)
      | some y =>
        have hfp := firstPassage_eq_of_firstPassageWithin T10 (Nat.floor x) (stageK x) n y hK
        have hBy : B y := by
          dsimp only [B]
          rw [← firstPassage_eq_none_iff]
          have hc := firstPassage_comp_le T10 hMY_le_flx n
          rw [hfp, Option.bind_some] at hc
          rw [hc, firstPassage_eq_none_iff]
          exact hnr
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, y, hfp, hBy⟩)
    exact harmonicSum_filter_union_le _ _ _ _ hsub
  -- Apply Narrow-to-Wide Comparison `(1)` to `B`
  have hnw_B := hNW x hx_nw X (hx_pow_α.le) h2X_le B
  -- On `wideWin (x^α)`, landing at `y` with `¬ reaches T10 M_Y y` implies `¬ reaches T10 ⌊Y_X⌋ n`
  have hwide_mono :
      harmonicProb (wideWin (x ^ stageAlpha))
        (fun n => ∃ y : ℕ, firstPassage T10 (Nat.floor x) n = some y ∧ B y) ≤
      harmonicProb (wideWin (x ^ stageAlpha)) (fun n => ¬ reaches T10 (Nat.floor Y_X) n) := by
    unfold harmonicProb
    apply div_le_div_of_nonneg_right _ (harmonicSum_nonneg _)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have hnI := (Finset.mem_filter.mp hn).1
      rcases (Finset.mem_filter.mp hn).2 with ⟨y, hfp, hBy⟩
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      have hnrM : ¬ reaches T10 M_Y n := by
        rw [← firstPassage_eq_none_iff, ← firstPassage_comp_le T10 hMY_le_flx n, hfp, Option.bind_some,
          firstPassage_eq_none_iff]
        exact hBy
      intro ⟨k, hk⟩
      exact hnrM ⟨k, hk.trans hflYX_le_MY⟩
    · intro _ _ _; positivity
  have hcem_I := (hCem x hx_cem X (2 * X) hx_pow_α.le le_rfl (by push_cast; exact h2X_le)).trans
    (mul_le_mul_of_nonneg_left (rpow_neg_ten_thousandth_le_log_m13 hx_exp) hC_cem_nn)
  -- Compare `(Real.log x)^(-1/3)` with `2 * (Real.log (X : ℝ))^(-1/3)` (since `log X = α * log x ≤ 2 * log x`)
  have hlog_x_X : (Real.log x) ^ (-(1 / 3 : ℝ)) ≤ 2 * (Real.log (X : ℝ)) ^ (-(1 / 3 : ℝ)) := by
    have hlogX : Real.log (X : ℝ) = stageAlpha * Real.log x := by
      rw [← hx_pow_α, Real.log_rpow hx_pos]
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by
      have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50)
      have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
      linarith)
    rw [hlogX, Real.mul_rpow hα_pos.le hlogx_pos.le]
    have hα_m13 : (1 / 2 : ℝ) ≤ stageAlpha ^ (-(1 / 3 : ℝ)) := by
      rw [Real.rpow_neg hα_pos.le]
      have hle2 : stageAlpha ^ (1 / 3 : ℝ) ≤ 2 := by
        have hα_le2 : stageAlpha ≤ 2 := by unfold stageAlpha; norm_num
        calc stageAlpha ^ (1 / 3 : ℝ) ≤ stageAlpha ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hα_gt1.le (by norm_num)
          _ = stageAlpha := Real.rpow_one _
          _ ≤ 2 := hα_le2
      have := inv_anti₀ (Real.rpow_pos_of_pos hα_pos _) hle2
      linarith
    have hrp_nn : 0 ≤ (Real.log x) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hlogx_pos.le _
    nlinarith
  have hC1 : C_nw * C_wlad ≤ max (C_nw * C_wlad) (2 * (C_err + C_cem)) := le_max_left _ _
  have hC2 : 2 * (C_err + C_cem) ≤ max (C_nw * C_wlad) (2 * (C_err + C_cem)) := le_max_right _ _
  have hLY_nn : 0 ≤ (Real.log Y) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Real.log_nonneg hY_gt1.le) _
  have hLX_nn : 0 ≤ (Real.log (X : ℝ)) ^ (-(1 / 3 : ℝ)) := by
    apply Real.rpow_nonneg
    apply Real.log_nonneg
    exact_mod_cast hX1
  have h1 := mul_le_mul_of_nonneg_left (hwide_mono.trans hwide_bound) hC_nw_nn
  have h2 := mul_le_mul_of_nonneg_right hC1 hLY_nn
  have h3 := mul_le_mul_of_nonneg_right hC2 hLX_nn
  have h4 := mul_le_mul_of_nonneg_left hlog_x_X (add_nonneg hC_err_nn hC_cem_nn)
  have h1' : C_nw * harmonicProb (wideWin (x ^ stageAlpha))
        (fun n => ∃ y : ℕ, firstPassage T10 (Nat.floor x) n = some y ∧ B y) ≤
      C_nw * C_wlad * (Real.log Y) ^ (-(1 / 3 : ℝ)) := by linarith [h1]
  have h4' : C_err * (Real.log x) ^ (-(1 / 3 : ℝ)) + C_cem * (Real.log x) ^ (-(1 / 3 : ℝ)) ≤
      2 * (C_err + C_cem) * (Real.log (X : ℝ)) ^ (-(1 / 3 : ℝ)) := by linarith [h4]
  have hcem_I' :
      harmonicProb (Finset.Ioc X (2 * X)) (fun n => firstPassageWithin T10 (Nat.floor x) (stageK x) n = none) ≤
      C_cem * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    rw [harmonicProb_congr_pred (fun _ _ => Iff.rfl)]
    exact hcem_I
  have hnw_B' :
      harmonicProb (Finset.Ioc X (2 * X)) (fun n => ∃ y : ℕ, firstPassage T10 (Nat.floor x) n = some y ∧ B y) ≤
      C_nw * harmonicProb (wideWin (x ^ stageAlpha)) (fun n => ∃ y : ℕ, firstPassage T10 (Nat.floor x) n = some y ∧ B y) +
      C_err * (Real.log x) ^ (-(1 / 3 : ℝ)) := by
    have h1 : harmonicProb (Finset.Ioc X (2 * X)) (fun n => ∃ y : ℕ, firstPassage T10 (Nat.floor x) n = some y ∧ B y) =
        @harmonicProb (Finset.Ioc X (2 * X)) (fun n => ∃ y : ℕ, firstPassage T10 (Nat.floor x) n = some y ∧ B y)
          (fun a => @Option.decidableExistsMem ℕ B (fun a => Classical.propDecidable (B a)) (firstPassage T10 (Nat.floor x) a)) := by
      unfold harmonicProb; congr 1; congr 1; ext n; simp only [Finset.mem_filter]
    have h2 : harmonicProb (wideWin (x ^ stageAlpha)) (fun n => ∃ y : ℕ, firstPassage T10 (Nat.floor x) n = some y ∧ B y) =
        @harmonicProb (wideWin (x ^ stageAlpha)) (fun n => ∃ y : ℕ, firstPassage T10 (Nat.floor x) n = some y ∧ B y)
          (fun a => @Option.decidableExistsMem ℕ B (fun a => Classical.propDecidable (B a)) (firstPassage T10 (Nat.floor x) a)) := by
      unfold harmonicProb; congr 1; congr 1; ext n; simp only [Finset.mem_filter]
    rw [h1, h2]
    exact hnw_B
  calc harmonicProb (Finset.Ioc X (2 * X)) (fun n => ¬ reaches T10 M_Y n)
      ≤ harmonicProb (Finset.Ioc X (2 * X)) (fun n => ∃ y : ℕ, firstPassage T10 (Nat.floor x) n = some y ∧ B y) +
        harmonicProb (Finset.Ioc X (2 * X)) (fun n => firstPassageWithin T10 (Nat.floor x) (stageK x) n = none) :=
          hsplit_I
    _ ≤ (C_nw * harmonicProb (wideWin (x ^ stageAlpha))
          (fun n => ∃ y : ℕ, firstPassage T10 (Nat.floor x) n = some y ∧ B y) +
        C_err * (Real.log x) ^ (-(1 / 3 : ℝ))) + C_cem * (Real.log x) ^ (-(1 / 3 : ℝ)) :=
          add_le_add hnw_B' hcem_I'
    _ ≤ C_nw * C_wlad * (Real.log Y) ^ (-(1 / 3 : ℝ)) +
        2 * (C_err + C_cem) * (Real.log (X : ℝ)) ^ (-(1 / 3 : ℝ)) := by linarith [h1', h4']
    _ ≤ max (C_nw * C_wlad) (2 * (C_err + C_cem)) * (Real.log Y) ^ (-(1 / 3 : ℝ)) +
        max (C_nw * C_wlad) (2 * (C_err + C_cem)) * (Real.log (X : ℝ)) ^ (-(1 / 3 : ℝ)) :=
          add_le_add h2 h3
    _ = max (C_nw * C_wlad) (2 * (C_err + C_cem)) *
        ((Real.log Y) ^ (-(1 / 3 : ℝ)) + (Real.log (X : ℝ)) ^ (-(1 / 3 : ℝ))) := by ring

/-- **UNCONDITIONAL MAIN THEOREM 1 (Exceptional Set Has Natural Density Zero):**
    For EVERY function `f : ℕ → ℝ` with `f(n) → +∞` (`Filter.Tendsto f Filter.atTop Filter.atTop`),
    the exceptional set `{n ∈ [1, N] : ∀ k : ℕ, f n < (T10^[k] n : ℝ)}` has natural density `0`. -/
theorem decimal_ouroboros_exceptional_natural_density_zero (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∀ ε > 0, ∃ N₀ ≥ 1, ∀ N ≥ N₀,
      (((Finset.Icc 1 N).filter (fun n => ∀ k : ℕ, f n < (T10^[k] n : ℝ))).card : ℝ) / (N : ℝ) ≤ ε := by
  apply natural_density_zero_of_dyadic_harmonic_vanishing
  rcases dyadic_shell_nonreaching_bound with ⟨C_lad, hC_lad_nn, Y₀, hY₀_ge2, hShell⟩
  intro η hη
  -- Choose `Y ≥ Y₀` large enough that `C_lad * (Real.log Y)^(-1/3) ≤ η / 2`
  set A : ℝ := (2 * (C_lad + 1) / η) ^ (3 : ℕ)
  set Y : ℝ := max Y₀ (Real.exp A)
  have hY_ge_Y₀ : Y₀ ≤ Y := le_max_left _ _
  have hY_ge_expA : Real.exp A ≤ Y := le_max_right _ _
  have hA_pos : 0 < A := by positivity
  have hlogY_ge : A ≤ Real.log Y := by
    have h1 := Real.log_le_log (Real.exp_pos A) hY_ge_expA
    rwa [Real.log_exp] at h1
  have hlogY_pos : 0 < Real.log Y := lt_of_lt_of_le hA_pos hlogY_ge
  have hY_err : C_lad * (Real.log Y) ^ (-(1 / 3 : ℝ)) ≤ η / 2 := by
    have h1 : (2 * (C_lad + 1) / η) ≤ (Real.log Y) ^ (1 / 3 : ℝ) := by
      have hrp := Real.rpow_le_rpow hA_pos.le hlogY_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
      dsimp only [A] at hrp
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)] at hrp
      norm_num at hrp
      exact hrp
    have hinv : (Real.log Y) ^ (-(1 / 3 : ℝ)) ≤ η / (2 * (C_lad + 1)) := by
      rw [Real.rpow_neg hlogY_pos.le]
      have h2 := inv_anti₀ (by positivity : 0 < 2 * (C_lad + 1) / η) h1
      rwa [inv_div] at h2
    calc C_lad * (Real.log Y) ^ (-(1 / 3 : ℝ))
        ≤ C_lad * (η / (2 * (C_lad + 1))) := mul_le_mul_of_nonneg_left hinv hC_lad_nn
      _ ≤ (C_lad + 1) * (η / (2 * (C_lad + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = η / 2 := by field_simp [show C_lad + 1 ≠ 0 by linarith]
  -- Obtain threshold `X₁` from `hShell Y`, `X₂` from `f → ∞`, and `X₃` from `C_lad * (log X)^(-1/3) ≤ η / 2`
  obtain ⟨X₁, hX₁_ge1, hX₁⟩ := hShell Y hY_ge_Y₀
  set M_Y : ℕ := Nat.ceil (Y ^ stageAlpha)
  have hf_ev := (Filter.tendsto_atTop.mp hf) (M_Y : ℝ)
  rcases Filter.eventually_atTop.mp hf_ev with ⟨X₂, hX₂⟩
  set X₃ : ℕ := Nat.ceil (Real.exp A)
  refine ⟨max X₁ (max X₂ (max X₃ 1)), le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro X hX
  have hX_X₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX_X₂ : X₂ ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hX_X₃ : X₃ ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
  have hX_expA : Real.exp A ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hX_X₃)
  have hlogX_ge : A ≤ Real.log (X : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos A) hX_expA
    rwa [Real.log_exp] at h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le hA_pos hlogX_ge
  have hX_err : C_lad * (Real.log (X : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ η / 2 := by
    have h1 : (2 * (C_lad + 1) / η) ≤ (Real.log (X : ℝ)) ^ (1 / 3 : ℝ) := by
      have hrp := Real.rpow_le_rpow hA_pos.le hlogX_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
      dsimp only [A] at hrp
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)] at hrp
      norm_num at hrp
      exact hrp
    have hinv : (Real.log (X : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ η / (2 * (C_lad + 1)) := by
      rw [Real.rpow_neg hlogX_pos.le]
      have h2 := inv_anti₀ (by positivity : 0 < 2 * (C_lad + 1) / η) h1
      rwa [inv_div] at h2
    calc C_lad * (Real.log (X : ℝ)) ^ (-(1 / 3 : ℝ))
        ≤ C_lad * (η / (2 * (C_lad + 1))) := mul_le_mul_of_nonneg_left hinv hC_lad_nn
      _ ≤ (C_lad + 1) * (η / (2 * (C_lad + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = η / 2 := by field_simp [show C_lad + 1 ≠ 0 by linarith]
  -- Every `n ∈ (X, 2X]` with `∀ k, f n < T10^[k] n` satisfies `¬ reaches T10 M_Y n`
  have hmono :
      (∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => ∀ k : ℕ, f n < (T10^[k] n : ℝ)), (1 : ℝ) / (n : ℝ)) /
        (∑ n ∈ Finset.Ioc X (2 * X), (1 : ℝ) / (n : ℝ)) ≤
      harmonicProb (Finset.Ioc X (2 * X)) (fun n => ¬ reaches T10 M_Y n) := by
    unfold harmonicProb harmonicSum
    apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => by positivity))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have hnI := (Finset.mem_filter.mp hn).1
      have hgt := (Finset.mem_filter.mp hn).2
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      intro ⟨k, hk⟩
      have hn_ge : X₂ ≤ n := le_trans hX_X₂ (Finset.mem_Ioc.mp hnI).1.le
      have hf_ge : (M_Y : ℝ) ≤ f n := hX₂ n hn_ge
      have hTk_le : (T10^[k] n : ℝ) ≤ (M_Y : ℝ) := by exact_mod_cast hk
      linarith [hgt k]
    · intro _ _ _; positivity
  have hsh := hX₁ X hX_X₁
  linarith

/-- **UNCONDITIONAL MAIN THEOREM 2 (Decimal Ouroboros `T10` Natural Density One):**
    For EVERY function `f : ℕ → ℝ` with `f(n) → +∞`, almost all positive integers `n` (in
    natural density) have an iterate `T10^[k] n ≤ f(n)`:
    `(1 / N) * #{n ∈ [1, N] : ∃ k : ℕ, (T10^[k] n : ℝ) ≤ f n} → 1` as `N → ∞`. -/
theorem decimal_ouroboros_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ k : ℕ, (T10^[k] n : ℝ) ≤ f n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀, hzero⟩ := decimal_ouroboros_exceptional_natural_density_zero f hf (ε / 2) (by linarith)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcompl :
      ((Finset.Icc 1 N).filter (fun n => ∃ k : ℕ, (T10^[k] n : ℝ) ≤ f n)).card +
      ((Finset.Icc 1 N).filter (fun n => ∀ k : ℕ, f n < (T10^[k] n : ℝ))).card = N := by
    have hnot : (Finset.Icc 1 N).filter (fun n => ∀ k : ℕ, f n < (T10^[k] n : ℝ)) =
        (Finset.Icc 1 N).filter (fun n => ¬ ∃ k : ℕ, (T10^[k] n : ℝ) ≤ f n) := by
      ext n; simp only [Finset.mem_filter, not_exists, not_le]
    rw [hnot]
    have hdisj : Disjoint
        ((Finset.Icc 1 N).filter (fun n => ∃ k : ℕ, (T10^[k] n : ℝ) ≤ f n))
        ((Finset.Icc 1 N).filter (fun n => ¬ ∃ k : ℕ, (T10^[k] n : ℝ) ≤ f n)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq, Nat.card_Icc]
    omega
  have hcomplR :
      (((Finset.Icc 1 N).filter (fun n => ∃ k : ℕ, (T10^[k] n : ℝ) ≤ f n)).card : ℝ) / (N : ℝ) - 1 =
      -((((Finset.Icc 1 N).filter (fun n => ∀ k : ℕ, f n < (T10^[k] n : ℝ))).card : ℝ) / (N : ℝ)) := by
    have hcR :
        (((Finset.Icc 1 N).filter (fun n => ∃ k : ℕ, (T10^[k] n : ℝ) ≤ f n)).card : ℝ) +
        (((Finset.Icc 1 N).filter (fun n => ∀ k : ℕ, f n < (T10^[k] n : ℝ))).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hcompl
    field_simp [hN_pos.ne']
    linarith
  rw [Real.dist_eq, hcomplR, abs_neg, abs_of_nonneg (by positivity)]
  have hb := hzero N hN
  linarith

/-- Specialization of `decimal_ouroboros_natural_density_one` to `ℕ`-valued diverging functions `f : ℕ → ℕ`. -/
theorem decimal_ouroboros_nat_natural_density_one (f : ℕ → ℕ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ k : ℕ, T10^[k] n ≤ f n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  have hfR : Filter.Tendsto (fun n : ℕ => (f n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hf
  have h := decimal_ouroboros_natural_density_one (fun n => (f n : ℝ)) hfR
  refine h.congr (fun N => ?_)
  have hfilt : (Finset.Icc 1 N).filter (fun n => ∃ k : ℕ, (T10^[k] n : ℝ) ≤ (f n : ℝ)) =
      (Finset.Icc 1 N).filter (fun n => ∃ k : ℕ, T10^[k] n ≤ f n) := by
    ext n; simp only [Finset.mem_filter, Nat.cast_le]
  rw [hfilt]

/-- The unaccelerated raw decimal Ouroboros map `F10`:
    `F10(n) = n / 2` for even `n`, and `F10(n) = (n % 10) * n + 1` for odd `n`. -/
def F10 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (n % 10) * n + 1

/-- One step of the accelerated shortcut map `T10` is either 1 or 2 steps of the raw map `F10`. -/
lemma T10_eq_F10_iter (n : ℕ) :
    T10 n = F10 n ∨ T10 n = F10 (F10 n) := by
  by_cases hpar : n % 2 = 0
  · left; simp [T10, F10, hpar]
  · right
    have hpar1 : n % 2 = 1 := by omega
    have hdig : oddDig ⟨n % 5, Nat.mod_lt n (by omega)⟩ = n % 10 := oddDig_eq_mod_ten n hpar1
    have hF1 : F10 n = (n % 10) * n + 1 := by simp [F10, hpar]
    have hev : ((n % 10) * n + 1) % 2 = 0 := by
      have h10 : (n % 10) % 2 = 1 := by omega
      have hmul : ((n % 10) * n) % 2 = 1 := by rw [Nat.mul_mod, h10, hpar1]
      omega
    rw [hF1]
    simp only [T10, F10, hpar, hev, ↓reduceIte, hdig]

/-- Every iterate `T10^[k] n` of the accelerated map appears in the orbit of the raw map `F10`. -/
theorem T10_iter_subset_F10_iter (k n : ℕ) :
    ∃ m : ℕ, F10^[m] n = T10^[k] n := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rcases T10_eq_F10_iter n with h1 | h2
    · obtain ⟨m, hm⟩ := ih (T10 n)
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← h1, hm]
    · obtain ⟨m, hm⟩ := ih (T10 n)
      refine ⟨m + 2, ?_⟩
      rw [show m + 2 = m + 1 + 1 by omega, Function.iterate_succ_apply, Function.iterate_succ_apply,
        Function.iterate_succ_apply, ← h2, hm]

/-- **UNCONDITIONAL MAIN THEOREM 3 (Raw Unaccelerated Decimal Ouroboros `F10` Natural Density One):**
    For EVERY function `f : ℕ → ℝ` with `f(n) → +∞`, almost all positive integers `n` (in
    natural density) satisfy `∃ m : ℕ, (F10^[m] n : ℝ) ≤ f n`:
    `(1 / N) * #{n ∈ [1, N] : ∃ m : ℕ, (F10^[m] n : ℝ) ≤ f n} → 1` as `N → ∞`. -/
theorem decimal_ouroboros_raw_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ m : ℕ, (F10^[m] n : ℝ) ≤ f n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  have hT := decimal_ouroboros_natural_density_one f hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hT tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    apply div_le_div_of_nonneg_right _ hN_pos.le
    have hsub :
        (Finset.Icc 1 N).filter (fun n => ∃ k : ℕ, (T10^[k] n : ℝ) ≤ f n) ⊆
        (Finset.Icc 1 N).filter (fun n => ∃ m : ℕ, (F10^[m] n : ℝ) ≤ f n) := by
      intro n hn
      rcases (Finset.mem_filter.mp hn).2 with ⟨k, hk⟩
      obtain ⟨m, hm⟩ := T10_iter_subset_F10_iter k n
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, m, hm.symm ▸ hk⟩
    exact_mod_cast Finset.card_le_card hsub
  · refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_one hN_pos]
    have hc : ((Finset.Icc 1 N).filter (fun n => ∃ m : ℕ, (F10^[m] n : ℝ) ≤ f n)).card ≤ N := by
      have h1 := Finset.card_filter_le (Finset.Icc 1 N) (fun n => ∃ m : ℕ, (F10^[m] n : ℝ) ≤ f n)
      rw [Nat.card_Icc] at h1; omega
    exact_mod_cast hc

/-- Specialization of `decimal_ouroboros_raw_natural_density_one` to `ℕ`-valued diverging functions `f : ℕ → ℕ`. -/
theorem decimal_ouroboros_raw_nat_natural_density_one (f : ℕ → ℕ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ m : ℕ, F10^[m] n ≤ f n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  have hfR : Filter.Tendsto (fun n : ℕ => (f n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hf
  have h := decimal_ouroboros_raw_natural_density_one (fun n => (f n : ℝ)) hfR
  refine h.congr (fun N => ?_)
  have hfilt : (Finset.Icc 1 N).filter (fun n => ∃ m : ℕ, (F10^[m] n : ℝ) ≤ (f n : ℝ)) =
      (Finset.Icc 1 N).filter (fun n => ∃ m : ℕ, F10^[m] n ≤ f n) := by
    ext n; simp only [Finset.mem_filter, Nat.cast_le]
  rw [hfilt]

end OuroborosNaturalDensity
