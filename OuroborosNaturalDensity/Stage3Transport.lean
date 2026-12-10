/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosNaturalDensity.Stage3Markov
public import OuroborosNaturalDensity.Stage4Ladder

@[expose] public section

namespace OuroborosNaturalDensity

/-!
# Stage 3 First-Passage Transport, Lemma 1.1, and Proposition 2.1

Pure-kernel Lean 4 formalization (complete proof, standard Lean axioms only) of **Sections 1 and 2**
of `papers/ouroboros/research/natural-density-almost-bounded/stages-3-4-transport-density.md`:

1. Shared Stage 3/4 parameters (`stageL`, `stageK`, `stageR`, `stageQ`, `stageQn`, `stageJStar`,
   `stageQStar`), harmonic normalizers on integer intervals `Finset.Ioc a b` (compatible with
   `Stage4Ladder`), residue measures, marginals, isometric uniform lifts, and `wordResDist`.
2. **Lemma 1.1 (Cemetery tail and idealization error):**
   - `cemetery_tail_within_K`: harmonic probability of failing to land in `(x/2, x]` within `K`
     steps is `O(x^{-1/10000})` uniformly across wide windows and narrow dyadic shells.
   - `inverse_affine_interval_and_weight`: exact inverse values `invVal` form strictly increasing
     affine functions cutting out a single interval `(exactLo, exactHi] ⊆ (x/2, x]` on which
     `|1 / v_k - A / (2^k * y)| ≤ (2 * k / x) * (A / (2^k * y))`.
   - `exact_to_ideal_tv_bound`: replacing exact inverse values by ideal products changes the
     harmonic-weighted endpoint law on `ZMod (stageQ x)` by `O(K^6 / (x * Z_J))` in `L^1`.
3. Finite abelian Parseval on `ZMod q`, residue-multiplicity bound (eq. 3.3) via
   `Stage1Moment.wordAff_unique_of_s_A_B`, and exact factorization bridging directly to
   `Stage2Fourier.all_orders_tagged_fourier_decay`.
4. **Proposition 2.1 (`stage3_fine_residue_elimination`):** iterating the `≤ N_cuts = 256`
   isometric modulus cuts from `Q_n` down to `stageQStar x` replaces `idealMeasure` by the uniform
   lift of its `stageQStar x`-marginal at `O((Real.log x)^{-2})` cost in `L^1(ZMod (stageQ x))`,
   uniformly in `u ∈ (1/2, 1]` and across both wide and narrow sources.
-/

/-! ## 1. Shared Stage 3/4 Parameters, Harmonic Normalizers, and `ZMod q` Measures -/

/-- Stage 3/4 logarithmic scale `L = log x`. -/
noncomputable def stageL (x : ℝ) : ℝ := Real.log x

/-- Stage 3/4 step budget `K = ⌊log x / 20⌋`. -/
noncomputable def stageK (x : ℝ) : ℕ := Nat.floor (Real.log x / 20)

/-- Stage 4 frozen-suffix length `R = ⌊log x / 10^5⌋`. -/
noncomputable def stageR (x : ℝ) : ℕ := Nat.floor (Real.log x / 100000)

/-- Stage 3/4 ambient residue modulus `Q = 5 * 315^K`. -/
noncomputable def stageQ (x : ℝ) : ℕ := 5 * 315 ^ stageK x

/-- Age-`n` modulus `Q_n = 5 * 3^{e_3(n)} * 5^{e_5(n)} * 7^{e_7(n)}`. -/
def stageQn (n : ℕ) : ℕ :=
  5 * 3 ^ decCutE3 n * 5 ^ decCutE5 n * 7 ^ decCutE7 n

lemma stageQ_pos (x : ℝ) : 0 < stageQ x := by
  unfold stageQ; positivity

instance instNeZeroStageQ (x : ℝ) : NeZero (stageQ x) := ⟨(stageQ_pos x).ne'⟩

lemma stageQ_odd (x : ℝ) : Odd (stageQ x) := by
  unfold stageQ
  exact (by decide : Odd 5).mul ((by decide : Odd 315).pow)

lemma five_dvd_stageQ (x : ℝ) : 5 ∣ stageQ x :=
  ⟨315 ^ stageK x, rfl⟩

lemma isSmooth357_pow_prime {p : ℕ} (hp : p = 3 ∨ p = 5 ∨ p = 7) (k : ℕ) :
    IsSmooth357 (p ^ k) := by
  refine ⟨by rcases hp with rfl | rfl | rfl <;> positivity, ?_⟩
  intro q hq hdvd
  have hqp : q ∣ p := hq.dvd_of_dvd_pow hdvd
  rcases hp with rfl | rfl | rfl
  · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqp; omega
  · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqp; omega
  · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqp; omega

lemma stageQ_isSmooth357 (x : ℝ) : IsSmooth357 (stageQ x) := by
  unfold stageQ
  have h315 : (315 : ℕ) = 3 ^ 2 * 5 * 7 := by decide
  rw [h315, mul_pow, mul_pow, ← pow_mul]
  exact isSmooth357_mul (isSmooth357_pow_prime (Or.inr (Or.inl rfl)) 1)
    (isSmooth357_mul
      (isSmooth357_mul (isSmooth357_pow_prime (Or.inl rfl) _)
        (isSmooth357_pow_prime (Or.inr (Or.inl rfl)) _))
      (isSmooth357_pow_prime (Or.inr (Or.inr rfl)) _))

lemma stageQStar_pos (x : ℝ) : 0 < stageQStar x := by
  unfold stageQStar; positivity

instance instNeZeroStageQStar (x : ℝ) : NeZero (stageQStar x) := ⟨(stageQStar_pos x).ne'⟩

lemma stageQStar_isSmooth357 (x : ℝ) : IsSmooth357 (stageQStar x) := by
  unfold stageQStar
  exact isSmooth357_mul
    (isSmooth357_mul (isSmooth357_pow_prime (Or.inl rfl) _)
      (isSmooth357_pow_prime (Or.inr (Or.inl rfl)) _))
    (isSmooth357_pow_prime (Or.inr (Or.inr rfl)) _)

lemma stageQStar_odd (x : ℝ) : Odd (stageQStar x) := by
  unfold stageQStar
  exact (((by decide : Odd 3).pow).mul ((by decide : Odd 5).pow)).mul ((by decide : Odd 7).pow)

lemma five_dvd_stageQStar {x : ℝ} (hJ : 1 ≤ stageJStar x) : 5 ∣ stageQStar x := by
  unfold stageQStar
  have he5 : 1 ≤ decCutE5 (stageJStar x) := by unfold decCutE5; omega
  have h5 : 5 ∣ 5 ^ decCutE5 (stageJStar x) := dvd_pow_self 5 (by omega)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5 _) _

lemma stageQn_isSmooth357 (n : ℕ) : IsSmooth357 (stageQn n) := by
  unfold stageQn
  exact isSmooth357_mul
    (isSmooth357_mul
      (isSmooth357_mul (isSmooth357_pow_prime (Or.inr (Or.inl rfl)) 1)
        (isSmooth357_pow_prime (Or.inl rfl) _))
      (isSmooth357_pow_prime (Or.inr (Or.inl rfl)) _))
    (isSmooth357_pow_prime (Or.inr (Or.inr rfl)) _)

instance instNeZeroStageQn (n : ℕ) : NeZero (stageQn n) := ⟨(stageQn_isSmooth357 n).1.ne'⟩

instance instNeZeroCutModStep (qStar q : ℕ) : NeZero (cutModStep qStar q) :=
  ⟨(cutModStep_isSmooth357 qStar q).1.ne'⟩

lemma stageQn_odd (n : ℕ) : Odd (stageQn n) := by
  unfold stageQn
  exact (((by decide : Odd 5).mul ((by decide : Odd 3).pow)).mul
    ((by decide : Odd 5).pow)).mul ((by decide : Odd 7).pow)

lemma five_dvd_stageQn (n : ℕ) : 5 ∣ stageQn n := by
  unfold stageQn
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 5 _) _) _

lemma stageQStar_dvd_stageQ (x : ℝ) : stageQStar x ∣ stageQ x := by
  unfold stageQStar stageQ
  have h315 : 5 * 315 ^ stageK x = 3 ^ (2 * stageK x) * 5 ^ (stageK x + 1) * 7 ^ stageK x := by
    have h1 : (315 : ℕ) = 3 ^ 2 * 5 * 7 := by decide
    rw [h1, mul_pow, mul_pow, ← pow_mul, pow_succ]
    ring
  rw [h315]
  have hJK : stageJStar x ≤ stageK x := by
    unfold stageJStar stageK
    by_cases hlog : 0 ≤ Real.log x
    · exact Nat.floor_mono (by linarith)
    · have h1 : Real.log x / 1000000000 ≤ 0 := by linarith
      rw [Nat.floor_eq_zero.mpr (by linarith)]
      exact Nat.zero_le _
  have he3 : decCutE3 (stageJStar x) ≤ 2 * stageK x := by unfold decCutE3; omega
  have he5 : decCutE5 (stageJStar x) ≤ stageK x + 1 := by unfold decCutE5; omega
  have he7 : decCutE7 (stageJStar x) ≤ stageK x := by unfold decCutE7; omega
  exact mul_dvd_mul
    (mul_dvd_mul (Nat.pow_dvd_pow 3 he3) (Nat.pow_dvd_pow 5 he5))
    (Nat.pow_dvd_pow 7 he7)

lemma stageQn_dvd_stageQ {x : ℝ} {n : ℕ} (hn : n ≤ stageK x) :
    stageQn n ∣ stageQ x := by
  unfold stageQn stageQ
  have h315 : 5 * 315 ^ stageK x = 3 ^ (2 * stageK x) * 5 ^ (stageK x + 1) * 7 ^ stageK x := by
    have h1 : (315 : ℕ) = 3 ^ 2 * 5 * 7 := by decide
    rw [h1, mul_pow, mul_pow, ← pow_mul, pow_succ]
    ring
  have hqn : 5 * 3 ^ decCutE3 n * 5 ^ decCutE5 n * 7 ^ decCutE7 n =
      3 ^ decCutE3 n * 5 ^ (decCutE5 n + 1) * 7 ^ decCutE7 n := by
    rw [pow_succ]; ring
  rw [h315, hqn]
  have he3 : decCutE3 n ≤ 2 * stageK x := by unfold decCutE3; omega
  have he5 : decCutE5 n + 1 ≤ stageK x + 1 := by unfold decCutE5; omega
  have he7 : decCutE7 n ≤ stageK x := by unfold decCutE7; omega
  exact mul_dvd_mul
    (mul_dvd_mul (Nat.pow_dvd_pow 3 he3) (Nat.pow_dvd_pow 5 he5))
    (Nat.pow_dvd_pow 7 he7)

lemma wordAff_A_factorization_le (s : Fin 5) (w : List Bool) :
    (wordAff s w).2.1.factorization 3 ≤ 2 * w.length ∧
    (wordAff s w).2.1.factorization 5 ≤ w.length ∧
    (wordAff s w).2.1.factorization 7 ≤ w.length := by
  induction w with
  | nil => simp [wordAff]
  | cons b w ih =>
    rcases ih with ⟨h3, h5, h7⟩
    cases b
    · have hA : (wordAff s (false :: w)).2.1 = (wordAff s w).2.1 := by simp [wordAff]
      rw [hA, List.length_cons]
      exact ⟨by omega, by omega, by omega⟩
    · simp only [wordAff, ↓reduceIte, List.length_cons]
      have hd : oddDig (wordAff s w).1 ≠ 0 := (oddDig_pos _).ne'
      have hA : (wordAff s w).2.1 ≠ 0 := (wordAff_A_pos s w).ne'
      rw [Nat.factorization_mul hd hA, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
      have hdig : ∀ s' : Fin 5,
          (oddDig s').factorization 3 ≤ 2 ∧
          (oddDig s').factorization 5 ≤ 1 ∧
          (oddDig s').factorization 7 ≤ 1 := by
        intro s'
        have h93 : (9 : ℕ).factorization 3 = 2 := by
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.Prime.factorization_pow (by decide)]; simp
        have h33 : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self (by decide)
        have h55 : (5 : ℕ).factorization 5 = 1 := Nat.Prime.factorization_self (by decide)
        have h77 : (7 : ℕ).factorization 7 = 1 := Nat.Prime.factorization_self (by decide)
        fin_cases s' <;> simp [oddDig]
        · refine ⟨?_, by omega, ?_⟩
          · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
          · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
        · refine ⟨?_, ?_, by omega⟩
          · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
          · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
        · refine ⟨by omega, ?_, ?_⟩
          · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
          · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
        · refine ⟨by omega, ?_, ?_⟩
          · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
          · rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; omega
      have hds := hdig (wordAff s w).1
      omega

lemma five_mul_wordAff_A_dvd_stageQ (x : ℝ) (s : Fin 5) (w : List Bool)
    (hw : w.length ≤ stageK x) :
    5 * (wordAff s w).2.1 ∣ stageQ x := by
  have hsm := wordAff_A_isSmooth357 s w
  have hfac := wordAff_A_factorization_le s w
  rw [isSmooth357_eq_pow_prod hsm]
  unfold stageQ
  have h315 : 5 * 315 ^ stageK x = 3 ^ (2 * stageK x) * 5 ^ (stageK x + 1) * 7 ^ stageK x := by
    have h1 : (315 : ℕ) = 3 ^ 2 * 5 * 7 := by decide
    rw [h1, mul_pow, mul_pow, ← pow_mul, pow_succ]; ring
  have hlhs : 5 * (3 ^ (wordAff s w).2.1.factorization 3 *
      5 ^ (wordAff s w).2.1.factorization 5 * 7 ^ (wordAff s w).2.1.factorization 7) =
      3 ^ (wordAff s w).2.1.factorization 3 *
      5 ^ ((wordAff s w).2.1.factorization 5 + 1) * 7 ^ (wordAff s w).2.1.factorization 7 := by
    rw [pow_succ]; ring
  rw [h315, hlhs]
  exact mul_dvd_mul
    (mul_dvd_mul (Nat.pow_dvd_pow 3 (by omega)) (Nat.pow_dvd_pow 5 (by omega)))
    (Nat.pow_dvd_pow 7 (by omega))

/-- Finite harmonic normalizer `Z_J = ∑_{n ∈ J} 1 / n`. -/
noncomputable def harmonicSum (J : Finset ℕ) : ℝ :=
  ∑ n ∈ J, (1 : ℝ) / (n : ℝ)

/-- Finite harmonic probability `H_J(P) = (∑_{n ∈ J, P n} 1 / n) / Z_J`. -/
noncomputable def harmonicProb (J : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  (∑ n ∈ J.filter P, (1 : ℝ) / (n : ℝ)) / harmonicSum J

lemma harmonicSum_nonneg (J : Finset ℕ) : 0 ≤ harmonicSum J :=
  Finset.sum_nonneg (fun _ _ => by positivity)

lemma harmonicSum_Ioc_ge_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b : ℝ) + 1) / ((a : ℝ) + 1)) ≤ harmonicSum (Finset.Ioc a b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hlt : a ≤ b
    · have hIoc : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : b + 1 ∉ Finset.Ioc a b := by simp
      unfold harmonicSum at ih ⊢
      rw [hIoc, Finset.sum_insert hnot]
      have hstep : Real.log (((b + 1 : ℕ) + 1 : ℝ) / ((b : ℝ) + 1)) ≤ (1 : ℝ) / ((b + 1 : ℕ) : ℝ) := by
        have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
        have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((b : ℝ) + 2) / ((b : ℝ) + 1))
        have hrew : ((b : ℝ) + 2) / ((b : ℝ) + 1) - 1 = 1 / ((b : ℝ) + 1) := by
          field_simp [hb1.ne']; ring
        push_cast at h1 ⊢
        rw [hrew] at h1
        have h2 : ((b : ℝ) + 1 + 1) = (b : ℝ) + 2 := by ring
        rw [h2]; exact h1
      have htel :
          Real.log (((b + 1 : ℕ) : ℝ) + 1) - Real.log ((a : ℝ) + 1) =
          (Real.log (((b + 1 : ℕ) : ℝ) + 1) - Real.log ((b : ℝ) + 1)) +
          (Real.log ((b : ℝ) + 1) - Real.log ((a : ℝ) + 1)) := by ring
      have hih := ih hlt
      have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
      have hb2 : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [Real.log_div hb2.ne' ha1.ne']
      rw [Real.log_div hb1.ne' ha1.ne'] at hih
      rw [Real.log_div (by positivity) hb1.ne'] at hstep
      have hcast_eq : (((b + 1 : ℕ) : ℝ) + 1) = (b : ℝ) + 1 + 1 := by push_cast; ring
      rw [hcast_eq] at htel ⊢
      have hcast2 : (((b + 1 : ℕ) + 1 : ℝ)) = (b : ℝ) + 1 + 1 := by push_cast; ring
      rw [hcast2] at hstep
      linarith
    · have heq : a = b + 1 := by omega
      subst heq
      simp [harmonicSum]

lemma harmonicSum_Ioc_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    harmonicSum (Finset.Ioc a b) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hlt : a ≤ b
    · have hIoc : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : b + 1 ∉ Finset.Ioc a b := by simp
      unfold harmonicSum at ih ⊢
      rw [hIoc, Finset.sum_insert hnot]
      have hih := ih hlt
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hstep : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hb_pos hb1_pos)
        have hinv : Real.log ((b : ℝ) / ((b + 1 : ℕ) : ℝ)) =
            -Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
          rw [Real.log_div hb_pos.ne' hb1_pos.ne', Real.log_div hb1_pos.ne' hb_pos.ne']; ring
        have hrew : (b : ℝ) / ((b + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((b + 1 : ℕ) : ℝ)) := by
          have hb1_ne : (b : ℝ) + 1 ≠ 0 := by positivity
          push_cast; field_simp [hb1_ne]; ring
        rw [hinv, hrew] at h1
        linarith
      rw [Real.log_div hb1_pos.ne' ha_pos.ne']
      rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hih
      rw [Real.log_div hb1_pos.ne' hb_pos.ne'] at hstep
      linarith
    · have heq : a = b + 1 := by omega
      subst heq
      simp [harmonicSum]

lemma harmonicSum_Ioc_ge_half {a b : ℕ} (ha : 1 ≤ a) (h2a : 2 * a ≤ b) :
    (1 / 2 : ℝ) ≤ harmonicSum (Finset.Ioc a b) := by
  have hsub : Finset.Ioc a (2 * a) ⊆ Finset.Ioc a b := by
    intro n hn; simp only [Finset.mem_Ioc] at hn ⊢; omega
  have hle1 : harmonicSum (Finset.Ioc a (2 * a)) ≤ harmonicSum (Finset.Ioc a b) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hle2 : (1 / 2 : ℝ) ≤ harmonicSum (Finset.Ioc a (2 * a)) := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    calc
      (1 / 2 : ℝ) = ((Finset.Ioc a (2 * a)).card : ℝ) * ((1 : ℝ) / (2 * (a : ℝ))) := by
            have hc : (Finset.Ioc a (2 * a)).card = a := by rw [Nat.card_Ioc]; omega
            rw [hc]; field_simp [ha_pos.ne']
      _ = ∑ _n ∈ Finset.Ioc a (2 * a), (1 : ℝ) / (2 * (a : ℝ)) := by simp
      _ ≤ ∑ n ∈ Finset.Ioc a (2 * a), (1 : ℝ) / (n : ℝ) := by
            apply Finset.sum_le_sum; intro n hn
            have hmem := Finset.mem_Ioc.mp hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hn_le : (n : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hmem.2
            exact one_div_le_one_div_of_le hn_pos hn_le
  exact hle2.trans hle1

/-- Harmonic weight of a single residue class `n ≡ r [MOD M]` inside `Finset.Ioc a b`:
    bounded by `(1 / M) * harmonicSum (Finset.Ioc a b) + 1 / a`. -/
theorem harmonicSum_modClass_le {M r a b : ℕ} (hM : 1 ≤ M) (ha : 1 ≤ a) :
    (∑ n ∈ (Finset.Ioc a b).filter (fun n => n % M = r), (1 : ℝ) / (n : ℝ)) ≤
      ((1 : ℝ) / (M : ℝ)) * harmonicSum (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ) := by
  set S := (Finset.Ioc a b).filter (fun n => n % M = r)
  by_cases hne : S.Nonempty
  · set n₀ := S.min' hne
    have hn₀_mem : n₀ ∈ S := Finset.min'_mem S hne
    have hn₀_Ioc : n₀ ∈ Finset.Ioc a b := (Finset.mem_filter.mp hn₀_mem).1
    have hn₀_mod : n₀ % M = r := (Finset.mem_filter.mp hn₀_mem).2
    have hsplit : (∑ n ∈ S, (1 : ℝ) / (n : ℝ)) =
        (1 : ℝ) / (n₀ : ℝ) + ∑ n ∈ S.erase n₀, (1 : ℝ) / (n : ℝ) :=
      (Finset.add_sum_erase S (fun n => (1 : ℝ) / (n : ℝ)) hn₀_mem).symm
    have h1 : (1 : ℝ) / (n₀ : ℝ) ≤ (1 : ℝ) / (a : ℝ) := by
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have ha_le : (a : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₀_Ioc).1.le
      exact one_div_le_one_div_of_le ha_pos ha_le
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hblock : ∀ n ∈ S.erase n₀,
        (M : ℝ) * ((1 : ℝ) / (n : ℝ)) ≤ ∑ m ∈ Finset.Ioc (n - M) n, (1 : ℝ) / (m : ℝ) := by
      intro n hn
      have hnS : n ∈ S := Finset.mem_of_mem_erase hn
      have hlt : n₀ < n := lt_of_le_of_ne (Finset.min'_le S n hnS) (Ne.symm (Finset.ne_of_mem_erase hn))
      have hn_mod : n % M = r := (Finset.mem_filter.mp hnS).2
      have hstep : n₀ + M ≤ n := by
        have hdiv : M ∣ (n - n₀) :=
          (Nat.modEq_iff_dvd' hlt.le).mp (show n₀ ≡ n [MOD M] by rw [Nat.ModEq, hn₀_mod, hn_mod])
        rcases hdiv with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          by_contra h0
          have : q = 0 := by omega
          subst this; omega
        have hM_le : M ≤ M * q := Nat.le_mul_of_pos_right M (by omega)
        omega
      have hcard : (Finset.Ioc (n - M) n).card = M := by rw [Nat.card_Ioc]; omega
      calc
        (M : ℝ) * ((1 : ℝ) / (n : ℝ)) = ∑ _m ∈ Finset.Ioc (n - M) n, (1 : ℝ) / (n : ℝ) := by
              simp [hcard]
        _ ≤ ∑ m ∈ Finset.Ioc (n - M) n, (1 : ℝ) / (m : ℝ) := by
              apply Finset.sum_le_sum; intro m hm
              have hmm := Finset.mem_Ioc.mp hm
              have hm_pos : (0 : ℝ) < (m : ℝ) := by
                have := (Finset.mem_Ioc.mp hn₀_Ioc).1
                exact_mod_cast (by omega : 0 < m)
              exact one_div_le_one_div_of_le hm_pos (by exact_mod_cast hmm.2)
    have hdisj : Set.PairwiseDisjoint (↑(S.erase n₀) : Set ℕ) (fun n => Finset.Ioc (n - M) n) := by
      intro n₁ hn₁ n₂ hn₂ hne12
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      have hm1 := Finset.mem_Ioc.mp hm₁
      have hm2 := Finset.mem_Ioc.mp hm₂
      have hn1S : n₁ ∈ S := Finset.mem_of_mem_erase hn₁
      have hn2S : n₂ ∈ S := Finset.mem_of_mem_erase hn₂
      have hmod1 : n₁ % M = r := (Finset.mem_filter.mp hn1S).2
      have hmod2 : n₂ % M = r := (Finset.mem_filter.mp hn2S).2
      rcases lt_or_gt_of_ne hne12 with hlt | hgt
      · have hdiv : M ∣ (n₂ - n₁) :=
          (Nat.modEq_iff_dvd' hlt.le).mp (show n₁ ≡ n₂ [MOD M] by rw [Nat.ModEq, hmod1, hmod2])
        rcases hdiv with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq
          omega
        have hM_le : M ≤ M * q := Nat.le_mul_of_pos_right M (by omega)
        omega
      · have hdiv : M ∣ (n₁ - n₂) :=
          (Nat.modEq_iff_dvd' hgt.le).mp (show n₂ ≡ n₁ [MOD M] by rw [Nat.ModEq, hmod2, hmod1])
        rcases hdiv with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq
          omega
        have hM_le : M ≤ M * q := Nat.le_mul_of_pos_right M (by omega)
        omega
    have hsub : (S.erase n₀).biUnion (fun n => Finset.Ioc (n - M) n) ⊆ Finset.Ioc a b := by
      intro m hm
      rcases Finset.mem_biUnion.mp hm with ⟨n, hn, hmn⟩
      have hnS : n ∈ S := Finset.mem_of_mem_erase hn
      have hnI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hnS).1
      have hlt : n₀ < n := lt_of_le_of_ne (Finset.min'_le S n hnS) (Ne.symm (Finset.ne_of_mem_erase hn))
      have hn_mod : n % M = r := (Finset.mem_filter.mp hnS).2
      have hdiv : M ∣ (n - n₀) :=
        (Nat.modEq_iff_dvd' hlt.le).mp (show n₀ ≡ n [MOD M] by rw [Nat.ModEq, hn₀_mod, hn_mod])
      rcases hdiv with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        omega
      have hM_le : M ≤ M * q := Nat.le_mul_of_pos_right M (by omega)
      have hn₀I := Finset.mem_Ioc.mp hn₀_Ioc
      have hmnI := Finset.mem_Ioc.mp hmn
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have h2 : (M : ℝ) * (∑ n ∈ S.erase n₀, (1 : ℝ) / (n : ℝ)) ≤ harmonicSum (Finset.Ioc a b) := by
      calc
        (M : ℝ) * (∑ n ∈ S.erase n₀, (1 : ℝ) / (n : ℝ))
            = ∑ n ∈ S.erase n₀, (M : ℝ) * ((1 : ℝ) / (n : ℝ)) := by rw [Finset.mul_sum]
        _ ≤ ∑ n ∈ S.erase n₀, ∑ m ∈ Finset.Ioc (n - M) n, (1 : ℝ) / (m : ℝ) :=
              Finset.sum_le_sum hblock
        _ = ∑ m ∈ (S.erase n₀).biUnion (fun n => Finset.Ioc (n - M) n), (1 : ℝ) / (m : ℝ) :=
              (Finset.sum_biUnion hdisj).symm
        _ ≤ harmonicSum (Finset.Ioc a b) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2' : (∑ n ∈ S.erase n₀, (1 : ℝ) / (n : ℝ)) ≤
        ((1 : ℝ) / (M : ℝ)) * harmonicSum (Finset.Ioc a b) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hM_pos, mul_comm]
      exact h2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hhs := harmonicSum_nonneg (Finset.Ioc a b)
    positivity

/-- Marginal projection of a measure `μ : ZMod q → ℝ` onto `ZMod q₀` (`q₀ ∣ q`). -/
def modMarginal {q₀ q : ℕ} [NeZero q₀] [NeZero q] (hdvd : q₀ ∣ q)
    (μ : ZMod q → ℝ) (a₀ : ZMod q₀) : ℝ :=
  ∑ a : ZMod q, if ZMod.castHom hdvd (ZMod q₀) a = a₀ then μ a else 0

/-- Uniform lift of a measure `ν : ZMod q₀ → ℝ` up to `ZMod q` (`q₀ ∣ q`). -/
noncomputable def uniformLift {q₀ q : ℕ} [NeZero q₀] [NeZero q] (hdvd : q₀ ∣ q)
    (ν : ZMod q₀ → ℝ) (a : ZMod q) : ℝ :=
  ((q₀ : ℝ) / (q : ℝ)) * ν (ZMod.castHom hdvd (ZMod q₀) a)

/-- Total `L^1` distance `∑_{a : ZMod q} |μ a - ν a|` on `ZMod q`. -/
def l1Dist {q : ℕ} [NeZero q] (μ ν : ZMod q → ℝ) : ℝ :=
  ∑ a : ZMod q, abs (μ a - ν a)

lemma l1Dist_nonneg {q : ℕ} [NeZero q] (μ ν : ZMod q → ℝ) : 0 ≤ l1Dist μ ν :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma l1Dist_comm {q : ℕ} [NeZero q] (μ ν : ZMod q → ℝ) : l1Dist μ ν = l1Dist ν μ := by
  unfold l1Dist
  apply Finset.sum_congr rfl; intro a _; exact abs_sub_comm _ _

lemma l1Dist_triangle {q : ℕ} [NeZero q] (μ₁ μ₂ μ₃ : ZMod q → ℝ) :
    l1Dist μ₁ μ₃ ≤ l1Dist μ₁ μ₂ + l1Dist μ₂ μ₃ := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun a _ => abs_sub_le (μ₁ a) (μ₂ a) (μ₃ a))

lemma l1Dist_sum_le {ι : Type*} {q : ℕ} [NeZero q] (S : Finset ι)
    (μ ν : ι → ZMod q → ℝ) :
    l1Dist (fun a => ∑ i ∈ S, μ i a) (fun a => ∑ i ∈ S, ν i a) ≤
      ∑ i ∈ S, l1Dist (μ i) (ν i) := by
  unfold l1Dist
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro a _
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

lemma l1Dist_smul {q : ℕ} [NeZero q] {c : ℝ} (hc : 0 ≤ c) (μ ν : ZMod q → ℝ) :
    l1Dist (fun a => c * μ a) (fun a => c * ν a) = c * l1Dist μ ν := by
  unfold l1Dist
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]

lemma card_zmod_castHom_fiber {q₀ q : ℕ} [NeZero q₀] [NeZero q] (hdvd : q₀ ∣ q)
    (a₀ : ZMod q₀) :
    (Finset.univ.filter (fun a : ZMod q => ZMod.castHom hdvd (ZMod q₀) a = a₀)).card = q / q₀ := by
  have hq₀_pos : 0 < q₀ := Nat.pos_of_ne_zero (NeZero.ne q₀)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hmul : q₀ * (q / q₀) = q := Nat.mul_div_cancel' hdvd
  let f : Fin (q / q₀) → ZMod q := fun t => ((a₀.val + q₀ * t.1 : ℕ) : ZMod q)
  have hfinj : Function.Injective f := by
    intro t₁ t₂ h
    dsimp [f] at h
    have hlt1 : a₀.val + q₀ * t₁.1 < q := by
      have ha : a₀.val < q₀ := a₀.val_lt
      have ht : t₁.1 + 1 ≤ q / q₀ := t₁.isLt
      nlinarith
    have hlt2 : a₀.val + q₀ * t₂.1 < q := by
      have ha : a₀.val < q₀ := a₀.val_lt
      have ht : t₂.1 + 1 ≤ q / q₀ := t₂.isLt
      nlinarith
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    ext
    exact Nat.eq_of_mul_eq_mul_left hq₀_pos (by omega)
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun a : ZMod q => ZMod.castHom hdvd (ZMod q₀) a = a₀) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨t, rfl⟩
      dsimp [f]
      rw [ZMod.cast_natCast hdvd, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · intro ha
      have hmod : a.val % q₀ = a₀.val := by
        have h1 : ((a.val : ℕ) : ZMod q₀) = a₀ := by
          simpa [ZMod.natCast_zmod_val] using ha
        have h2 := congrArg ZMod.val h1
        rwa [ZMod.val_natCast] at h2
      have ht_lt : a.val / q₀ < q / q₀ := by
        have ha_lt : a.val < q := a.val_lt
        exact Nat.div_lt_of_lt_mul (by rwa [hmul])
      refine ⟨⟨a.val / q₀, ht_lt⟩, ?_⟩
      dsimp [f]
      have hdiv : a₀.val + q₀ * (a.val / q₀) = a.val := by
        rw [← hmod, add_comm]
        exact Nat.div_add_mod a.val q₀
      rw [hdiv, ZMod.natCast_zmod_val]
  rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_fin]

lemma modMarginal_uniformLift {q₀ q : ℕ} [NeZero q₀] [NeZero q] (hdvd : q₀ ∣ q)
    (ν : ZMod q₀ → ℝ) (a₀ : ZMod q₀) :
    modMarginal hdvd (uniformLift hdvd ν) a₀ = ν a₀ := by
  unfold modMarginal uniformLift
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₀))
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hdiv : ((q / q₀ : ℕ) : ℝ) = (q : ℝ) / (q₀ : ℝ) := by
    have hmul : q₀ * (q / q₀) = q := Nat.mul_div_cancel' hdvd
    have hmulR : (q₀ : ℝ) * ((q / q₀ : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hmul
    field_simp [hq₀_pos.ne']
    linarith
  calc
    (∑ a : ZMod q, if ZMod.castHom hdvd (ZMod q₀) a = a₀ then
        ((q₀ : ℝ) / (q : ℝ)) * ν (ZMod.castHom hdvd (ZMod q₀) a) else 0)
        = ∑ a ∈ Finset.univ.filter (fun a : ZMod q => ZMod.castHom hdvd (ZMod q₀) a = a₀),
            ((q₀ : ℝ) / (q : ℝ)) * ν a₀ := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro a _
          split_ifs with h
          · rw [h]
          · rfl
    _ = ((Finset.univ.filter (fun a : ZMod q => ZMod.castHom hdvd (ZMod q₀) a = a₀)).card : ℝ) *
          (((q₀ : ℝ) / (q : ℝ)) * ν a₀) := by simp
    _ = ((q / q₀ : ℕ) : ℝ) * (((q₀ : ℝ) / (q : ℝ)) * ν a₀) := by rw [card_zmod_castHom_fiber]
    _ = ν a₀ := by rw [hdiv]; field_simp [hq₀_pos.ne', hq_pos.ne']

lemma uniformLift_trans {q₀ q₁ q₂ : ℕ} [NeZero q₀] [NeZero q₁] [NeZero q₂]
    (h₀₁ : q₀ ∣ q₁) (h₁₂ : q₁ ∣ q₂) (ν : ZMod q₀ → ℝ) (a : ZMod q₂) :
    uniformLift (dvd_trans h₀₁ h₁₂) ν a = uniformLift h₁₂ (uniformLift h₀₁ ν) a := by
  unfold uniformLift
  have hq₁ : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₁)
  have hcomp : ZMod.castHom h₀₁ (ZMod q₀) (ZMod.castHom h₁₂ (ZMod q₁) a) =
      ZMod.castHom (dvd_trans h₀₁ h₁₂) (ZMod q₀) a := by
    rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast, map_natCast]
  rw [hcomp]
  field_simp [hq₁]

lemma modMarginal_trans {q₀ q₁ q₂ : ℕ} [NeZero q₀] [NeZero q₁] [NeZero q₂]
    (h₀₁ : q₀ ∣ q₁) (h₁₂ : q₁ ∣ q₂) (μ : ZMod q₂ → ℝ) (a₀ : ZMod q₀) :
    modMarginal (dvd_trans h₀₁ h₁₂) μ a₀ = modMarginal h₀₁ (modMarginal h₁₂ μ) a₀ := by
  unfold modMarginal
  trans (∑ a₁ : ZMod q₁, ∑ a₂ : ZMod q₂,
      if ZMod.castHom h₀₁ (ZMod q₀) a₁ = a₀ ∧ ZMod.castHom h₁₂ (ZMod q₁) a₂ = a₁ then μ a₂ else 0)
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a₂ _
    rw [Finset.sum_eq_single (ZMod.castHom h₁₂ (ZMod q₁) a₂)]
    · have hcomp : ZMod.castHom h₀₁ (ZMod q₀) (ZMod.castHom h₁₂ (ZMod q₁) a₂) =
          ZMod.castHom (dvd_trans h₀₁ h₁₂) (ZMod q₀) a₂ := by
        rw [← ZMod.natCast_zmod_val a₂, map_natCast, map_natCast, map_natCast]
      simp only [and_true, hcomp]
    · intro a₁ _ hne
      have hne' : ¬ (ZMod.castHom h₁₂ (ZMod q₁) a₂ = a₁) := fun h => hne h.symm
      simp only [hne', and_false, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_congr rfl; intro a₁ _
    by_cases h : ZMod.castHom h₀₁ (ZMod q₀) a₁ = a₀
    · simp only [h, true_and, ↓reduceIte]
    · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]

/-- Uniform lift is an exact `L^1` isometry. -/
theorem l1Dist_uniformLift {q₀ q : ℕ} [NeZero q₀] [NeZero q] (hdvd : q₀ ∣ q)
    (ν₁ ν₂ : ZMod q₀ → ℝ) :
    l1Dist (uniformLift hdvd ν₁) (uniformLift hdvd ν₂) = l1Dist ν₁ ν₂ := by
  unfold l1Dist uniformLift
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₀))
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hdiv : ((q / q₀ : ℕ) : ℝ) = (q : ℝ) / (q₀ : ℝ) := by
    have hmul : q₀ * (q / q₀) = q := Nat.mul_div_cancel' hdvd
    have hmulR : (q₀ : ℝ) * ((q / q₀ : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hmul
    field_simp [hq₀_pos.ne']; linarith
  rw [← Finset.sum_fiberwise_of_maps_to (g := ZMod.castHom hdvd (ZMod q₀))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro a₀ _
  calc
    (∑ a ∈ Finset.univ.filter (fun a : ZMod q => ZMod.castHom hdvd (ZMod q₀) a = a₀),
        |((q₀ : ℝ) / (q : ℝ)) * ν₁ (ZMod.castHom hdvd (ZMod q₀) a) -
         ((q₀ : ℝ) / (q : ℝ)) * ν₂ (ZMod.castHom hdvd (ZMod q₀) a)|)
        = ∑ _a ∈ Finset.univ.filter (fun a : ZMod q => ZMod.castHom hdvd (ZMod q₀) a = a₀),
            ((q₀ : ℝ) / (q : ℝ)) * |ν₁ a₀ - ν₂ a₀| := by
          apply Finset.sum_congr rfl; intro a ha
          rw [(Finset.mem_filter.mp ha).2, ← mul_sub, abs_mul, abs_of_pos (div_pos hq₀_pos hq_pos)]
    _ = ((q / q₀ : ℕ) : ℝ) * (((q₀ : ℝ) / (q : ℝ)) * |ν₁ a₀ - ν₂ a₀|) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_zmod_castHom_fiber]
    _ = |ν₁ a₀ - ν₂ a₀| := by rw [hdiv]; field_simp [hq₀_pos.ne', hq_pos.ne']

/-- Marginal projection is a `1`-Lipschitz `L^1` contraction. -/
theorem l1Dist_modMarginal_le {q₀ q : ℕ} [NeZero q₀] [NeZero q] (hdvd : q₀ ∣ q)
    (μ₁ μ₂ : ZMod q → ℝ) :
    l1Dist (modMarginal hdvd μ₁) (modMarginal hdvd μ₂) ≤ l1Dist μ₁ μ₂ := by
  unfold l1Dist modMarginal
  calc
    (∑ a₀ : ZMod q₀,
        |(∑ a : ZMod q, if ZMod.castHom hdvd (ZMod q₀) a = a₀ then μ₁ a else 0) -
         (∑ a : ZMod q, if ZMod.castHom hdvd (ZMod q₀) a = a₀ then μ₂ a else 0)|)
        ≤ ∑ a₀ : ZMod q₀, ∑ a : ZMod q,
            if ZMod.castHom hdvd (ZMod q₀) a = a₀ then |μ₁ a - μ₂ a| else 0 := by
          apply Finset.sum_le_sum; intro a₀ _
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
          intro a _; split_ifs <;> simp
    _ = ∑ a : ZMod q, |μ₁ a - μ₂ a| := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_eq_single (ZMod.castHom hdvd (ZMod q₀) a)]
          · simp
          · intro a₀ _ hne
            have hne' : ¬ (ZMod.castHom hdvd (ZMod q₀) a = a₀) := fun h => hne h.symm
            simp only [hne', ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h

/-- Uniform lift distribution on `ZMod q` (`5 ∣ q`, `q` odd) of a length-`n` word `(s, D, B)`
    via `U_s = s + 5 * W` (`W : Fin (q / 5)`). -/
noncomputable def wordResDist (q n : ℕ) [NeZero q] (s : Fin 5) (D B : ℕ) (a : ZMod q) : ℝ :=
  ((1 : ℝ) / ((q / 5 : ℕ) : ℝ)) *
    ((Finset.univ.filter fun W : Fin (q / 5) =>
      ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a).card : ℝ)

lemma wordResDist_nonneg (q n : ℕ) [NeZero q] (s : Fin 5) (D B : ℕ) (a : ZMod q) :
    0 ≤ wordResDist q n s D B a := by
  unfold wordResDist; positivity

lemma wordResDist_sum_eq_one {q : ℕ} [NeZero q] (h5 : 5 ∣ q) (n : ℕ) (s : Fin 5) (D B : ℕ) :
    (∑ a : ZMod q, wordResDist q n s D B a) = 1 := by
  unfold wordResDist
  rw [← Finset.mul_sum]
  have hq5_pos : 0 < q / 5 := by
    have hq := Nat.pos_of_ne_zero (NeZero.ne q)
    rcases h5 with ⟨m, rfl⟩
    have : 0 < m := by omega
    simp [this]
  have hsum_card :
      (∑ a : ZMod q,
        ((Finset.univ.filter fun W : Fin (q / 5) =>
          ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a).card : ℝ)) =
      ((q / 5 : ℕ) : ℝ) := by
    have hnat :
        (∑ a : ZMod q,
          (Finset.univ.filter fun W : Fin (q / 5) =>
            ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a).card) =
        q / 5 := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ)
        (g := fun W : Fin (q / 5) =>
          ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q))
      simpa using hfib
    exact_mod_cast hnat
  rw [hsum_card]
  have hne : ((q / 5 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq5_pos.ne'
  field_simp [hne]

lemma inv2PowMod_modEq_of_dvd {q₀ q : ℕ} (hq : Odd q) (hdvd : q₀ ∣ q) (n : ℕ) :
    inv2PowMod q n ≡ inv2PowMod q₀ n [ZMOD (q₀ : ℤ)] := by
  have hq₀ : Odd q₀ := hq.of_dvd_nat hdvd
  have h1 : (2 ^ n : ℤ) * inv2PowMod q n ≡ 1 [ZMOD (q₀ : ℤ)] :=
    (two_pow_mul_inv2PowMod_modEq hq n).of_dvd (Int.natCast_dvd_natCast.mpr hdvd)
  have h2 := two_pow_mul_inv2PowMod_modEq hq₀ n
  have hmul : inv2PowMod q₀ n * ((2 ^ n : ℤ) * inv2PowMod q n) ≡
      inv2PowMod q₀ n * 1 [ZMOD (q₀ : ℤ)] := (Int.ModEq.refl _).mul h1
  have hmul2 : ((2 ^ n : ℤ) * inv2PowMod q₀ n) * inv2PowMod q n ≡
      1 * inv2PowMod q n [ZMOD (q₀ : ℤ)] := h2.mul (Int.ModEq.refl _)
  have hrew : inv2PowMod q₀ n * ((2 ^ n : ℤ) * inv2PowMod q n) =
      ((2 ^ n : ℤ) * inv2PowMod q₀ n) * inv2PowMod q n := by ring
  rw [hrew] at hmul
  rw [mul_one] at hmul
  rw [one_mul] at hmul2
  exact hmul2.symm.trans hmul

/-- `wordResDist` commutes EXACTLY with `modMarginal` for all odd `q` and `5 ∣ q₀ ∣ q`. -/
theorem modMarginal_wordResDist {q₀ q : ℕ} [NeZero q₀] [NeZero q]
    (hq : Odd q) (h5 : 5 ∣ q₀) (hdvd : q₀ ∣ q) (n : ℕ) (s : Fin 5) (D B : ℕ) (a₀ : ZMod q₀) :
    modMarginal hdvd (wordResDist q n s D B) a₀ = wordResDist q₀ n s D B a₀ := by
  have hq₀_pos : 0 < q₀ := Nat.pos_of_ne_zero (NeZero.ne q₀)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rcases h5 with ⟨r₀, hr₀⟩
  rcases hdvd with ⟨m, hm⟩
  have hr₀_pos : 0 < r₀ := by omega
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm
    omega
  have hq5 : q / 5 = r₀ * m := by
    have : q = 5 * (r₀ * m) := by rw [hm, hr₀]; ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hq05 : q₀ / 5 = r₀ := by
    rw [hr₀, Nat.mul_div_cancel_left _ (by omega)]
  have hinv := inv2PowMod_modEq_of_dvd hq ⟨m, hm⟩ n
  have hcast_eq : ∀ W : Fin (q / 5),
      ZMod.castHom ⟨m, hm⟩ (ZMod q₀)
        ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) =
      ((inv2PowMod q₀ n * ((D : ℤ) * ((s.1 : ℤ) + 5 * ((W.1 % r₀ : ℕ) : ℤ)) + (B : ℤ)) : ℤ) : ZMod q₀) := by
    intro W
    rw [map_intCast]
    rw [ZMod.intCast_eq_intCast_iff]
    have hWmod : (W.1 : ℤ) ≡ ((W.1 % r₀ : ℕ) : ℤ) [ZMOD (r₀ : ℤ)] := by
      have : W.1 ≡ W.1 % r₀ [MOD r₀] := (Nat.mod_modEq W.1 r₀).symm
      exact Int.natCast_modEq_iff.mpr this
    have h5W : 5 * (W.1 : ℤ) ≡ 5 * ((W.1 % r₀ : ℕ) : ℤ) [ZMOD (q₀ : ℤ)] := by
      rw [hr₀, Nat.cast_mul, Nat.cast_ofNat]
      rcases Int.modEq_iff_dvd.mp hWmod with ⟨k, hk⟩
      exact Int.modEq_iff_dvd.mpr ⟨k, by linarith⟩
    have hlin : (D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ) ≡
        (D : ℤ) * ((s.1 : ℤ) + 5 * ((W.1 % r₀ : ℕ) : ℤ)) + (B : ℤ) [ZMOD (q₀ : ℤ)] :=
      (((Int.ModEq.refl _).add h5W).mul_left (D : ℤ)).add (Int.ModEq.refl _)
    exact hinv.mul hlin
  unfold modMarginal wordResDist
  have hpull :
      (∑ a : ZMod q, if ZMod.castHom ⟨m, hm⟩ (ZMod q₀) a = a₀ then
          ((1 : ℝ) / ((q / 5 : ℕ) : ℝ)) *
            ((Finset.univ.filter fun W : Fin (q / 5) =>
              ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a).card : ℝ)
        else 0) =
      ((1 : ℝ) / ((q / 5 : ℕ) : ℝ)) *
        ((Finset.univ.filter fun W : Fin (q / 5) =>
          ZMod.castHom ⟨m, hm⟩ (ZMod q₀)
            ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a₀).card : ℝ) := by
    have hnat :
        (∑ a : ZMod q, if ZMod.castHom ⟨m, hm⟩ (ZMod q₀) a = a₀ then
            (Finset.univ.filter fun W : Fin (q / 5) =>
              ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a).card
          else 0) =
        (Finset.univ.filter fun W : Fin (q / 5) =>
          ZMod.castHom ⟨m, hm⟩ (ZMod q₀)
            ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a₀).card := by
      let g : Fin (q / 5) → ZMod q := fun W =>
        ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q)
      rw [← Finset.sum_filter]
      refine (Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
        (t := Finset.univ.filter (fun a : ZMod q => ZMod.castHom ⟨m, hm⟩ (ZMod q₀) a = a₀))
        (g := g)).trans ?_
      congr 1
      ext W
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have hcast_nat :
        (∑ a : ZMod q, ((if ZMod.castHom ⟨m, hm⟩ (ZMod q₀) a = a₀ then
            (Finset.univ.filter fun W : Fin (q / 5) =>
              ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a).card
          else 0 : ℕ) : ℝ)) =
        ((Finset.univ.filter fun W : Fin (q / 5) =>
          ZMod.castHom ⟨m, hm⟩ (ZMod q₀)
            ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a₀).card : ℝ) := by
      exact_mod_cast hnat
    rw [← hcast_nat, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    split_ifs <;> simp
  rw [hpull]
  -- Count `W ∈ Fin (r₀ * m)` with `W % r₀` in the good set: exactly `m` times the count in `Fin r₀`
  have hcard_mul :
      (Finset.univ.filter fun W : Fin (q / 5) =>
        ZMod.castHom ⟨m, hm⟩ (ZMod q₀)
          ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a₀).card =
      m * (Finset.univ.filter fun W₀ : Fin (q₀ / 5) =>
        ((inv2PowMod q₀ n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W₀.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q₀) = a₀).card := by
    let e : Fin (q₀ / 5) × Fin m ≃ Fin (q / 5) := {
      toFun := fun p => ⟨p.1.1 + r₀ * p.2.1, by
        rw [hq5]; have h1 : p.1.1 < r₀ := by rw [← hq05]; exact p.1.isLt
        have h2 : p.2.1 + 1 ≤ m := p.2.isLt; nlinarith⟩
      invFun := fun W => (⟨W.1 % r₀, by rw [hq05]; exact Nat.mod_lt _ hr₀_pos⟩,
        ⟨W.1 / r₀, by
          have hW : W.1 < r₀ * m := hq5 ▸ W.isLt
          exact Nat.div_lt_of_lt_mul hW⟩)
      left_inv := fun p => by
        rcases p with ⟨w₀, t⟩
        have hw : w₀.1 < r₀ := by rw [← hq05]; exact w₀.isLt
        apply Prod.ext <;> ext <;> dsimp
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
        · rw [Nat.add_mul_div_left _ _ hr₀_pos, Nat.div_eq_of_lt hw, zero_add]
      right_inv := fun W => by
        ext; dsimp; rw [add_comm]; exact Nat.div_add_mod W.1 r₀
    }
    have hpred : ∀ p : Fin (q₀ / 5) × Fin m,
        (((inv2PowMod q₀ n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (p.1.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q₀) = a₀) ↔
        (ZMod.castHom ⟨m, hm⟩ (ZMod q₀)
          ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * ((e p).1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a₀) := by
      intro p
      rw [hcast_eq (e p)]
      have hw : p.1.1 < r₀ := by rw [← hq05]; exact p.1.isLt
      have hmod : (e p).1 % r₀ = p.1.1 := by
        dsimp [e]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
      rw [hmod]
    have hcard_e := Fintype.card_congr (Equiv.subtypeEquiv e
      (p := fun p : Fin (q₀ / 5) × Fin m =>
        ((inv2PowMod q₀ n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (p.1.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q₀) = a₀)
      (q := fun W : Fin (q / 5) =>
        ZMod.castHom ⟨m, hm⟩ (ZMod q₀)
          ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a₀)
      hpred)
    simp only [Fintype.card_subtype] at hcard_e
    rw [← hcard_e]
    have hprod :
        (Finset.univ.filter fun p : Fin (q₀ / 5) × Fin m =>
          ((inv2PowMod q₀ n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (p.1.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q₀) = a₀) =
        (Finset.univ.filter fun W₀ : Fin (q₀ / 5) =>
          ((inv2PowMod q₀ n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W₀.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q₀) = a₀) ×ˢ
        (Finset.univ : Finset (Fin m)) := by
      ext p; simp
    rw [hprod, Finset.card_product, Finset.card_fin, mul_comm]
  rw [hcard_mul, hq5, hq05]
  push_cast
  have hr₀_ne : (r₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr₀_pos.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  field_simp [hr₀_ne, hm_ne]

/-- Exact indicator characterization of `wordResDist` whenever `5 * D ∣ q` (`Odd q`):
    each residue class compatible with `2^n * a ≡ D * s + B [ZMOD 5 * D]` receives exact
    uniform lift weight `(5 * D) / q`. -/
theorem wordResDist_eq_indicator_of_dvd {q : ℕ} [NeZero q] (hq : Odd q) (n : ℕ)
    (s : Fin 5) {D : ℕ} (hD_pos : 0 < D) (h5D : 5 * D ∣ q) (B : ℕ) (a : ZMod q) :
    wordResDist q n s D B a =
      if ((5 * D : ℕ) : ℤ) ∣ ((2 ^ n : ℤ) * (a.val : ℤ) - ((D : ℤ) * (s.1 : ℤ) + (B : ℤ))) then
        ((5 * D : ℕ) : ℝ) / (q : ℝ)
      else 0 := by
  rcases h5D with ⟨m, hm⟩
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm; omega
  have hq5 : q / 5 = D * m := by
    have : q = 5 * (D * m) := by rw [hm]; ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  set R : ℤ := (2 ^ n : ℤ) * (a.val : ℤ) - ((D : ℤ) * (s.1 : ℤ) + (B : ℤ))
  have hiff : ∀ W : Fin (q / 5),
      (((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a) ↔
      (q : ℤ) ∣ ((5 * D : ℕ) : ℤ) * (W.1 : ℤ) - R := by
    intro W
    have hinv := two_pow_mul_inv2PowMod_modEq hq n
    have hcast : (((a.val : ℤ) : ZMod q)) = a := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.intCast_eq_intCast_iff]
    constructor
    · intro hmod
      have hmul : (2 ^ n : ℤ) * (inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ))) ≡
          (2 ^ n : ℤ) * (a.val : ℤ) [ZMOD (q : ℤ)] := hmod.mul_left (2 ^ n : ℤ)
      have h1 : ((2 ^ n : ℤ) * inv2PowMod q n) * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) ≡
          1 * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) [ZMOD (q : ℤ)] :=
        hinv.mul (Int.ModEq.refl _)
      rw [← mul_assoc] at hmul
      rw [one_mul] at h1
      have h2 := h1.symm.trans hmul
      rcases Int.modEq_iff_dvd.mp h2.symm with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      dsimp [R]; linarith
    · intro hdvd
      rcases hdvd with ⟨k, hk⟩
      have h2 : ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) ≡ (2 ^ n : ℤ) * (a.val : ℤ) [ZMOD (q : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-k, ?_⟩
        dsimp [R] at hk; linarith
      have hmul := h2.mul_left (inv2PowMod q n)
      have h1 : (inv2PowMod q n * (2 ^ n : ℤ)) * (a.val : ℤ) ≡ 1 * (a.val : ℤ) [ZMOD (q : ℤ)] := by
        rw [mul_comm (inv2PowMod q n) (2 ^ n : ℤ)]
        exact hinv.mul (Int.ModEq.refl _)
      rw [← mul_assoc] at hmul
      rw [one_mul] at h1
      exact hmul.trans h1
  unfold wordResDist
  by_cases hdvd : ((5 * D : ℕ) : ℤ) ∣ R
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨r₀, hr₀⟩
    have hiff2 : ∀ W : Fin (q / 5),
        (((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a) ↔
        W.1 % m = Int.toNat (r₀ % (m : ℤ)) := by
      intro W
      rw [hiff W, hr₀]
      have hqZ : (q : ℤ) = ((5 * D : ℕ) : ℤ) * (m : ℤ) := by
        rw [hm]; push_cast; ring
      have h5D_ne : ((5 * D : ℕ) : ℤ) ≠ 0 := by positivity
      have hrew : ((5 * D : ℕ) : ℤ) * (W.1 : ℤ) - ((5 * D : ℕ) : ℤ) * r₀ =
          ((5 * D : ℕ) : ℤ) * ((W.1 : ℤ) - r₀) := by ring
      rw [hqZ, hrew, mul_dvd_mul_iff_left h5D_ne]
      have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm_pos
      have hnn : 0 ≤ r₀ % (m : ℤ) := Int.emod_nonneg r₀ hmZ.ne'
      constructor
      · intro h
        have hmod : (W.1 : ℤ) ≡ r₀ [ZMOD (m : ℤ)] := Int.modEq_iff_dvd.mpr (by
          rcases h with ⟨k, hk⟩; exact ⟨-k, by linarith⟩)
        have heq : ((W.1 % m : ℕ) : ℤ) = r₀ % (m : ℤ) := by
          rw [Int.natCast_emod]; exact hmod
        have hto := congrArg Int.toNat heq
        simpa only [Int.toNat_natCast] using hto
      · intro h
        have heq : ((W.1 % m : ℕ) : ℤ) = r₀ % (m : ℤ) := by
          rw [h, Int.toNat_of_nonneg hnn]
        have hmod : (W.1 : ℤ) ≡ r₀ [ZMOD (m : ℤ)] := by
          change (W.1 : ℤ) % (m : ℤ) = r₀ % (m : ℤ)
          rw [← heq, Int.natCast_emod]
        rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨k, hk⟩
        exact ⟨k, by linarith⟩
    set c := Int.toNat (r₀ % (m : ℤ))
    have hc_lt : c < m := by
      have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm_pos
      have hlt : r₀ % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos r₀ hmZ
      have hnn : 0 ≤ r₀ % (m : ℤ) := Int.emod_nonneg r₀ hmZ.ne'
      have : (c : ℤ) < (m : ℤ) := by dsimp [c]; rw [Int.toNat_of_nonneg hnn]; exact hlt
      exact_mod_cast this
    have hcard :
        (Finset.univ.filter fun W : Fin (q / 5) =>
          ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a).card = D := by
      let g : Fin D → Fin (q / 5) := fun j => ⟨c + m * j.1, by
        rw [hq5]; have hj : j.1 + 1 ≤ D := j.isLt; nlinarith⟩
      have hginj : Function.Injective g := by
        intro j₁ j₂ h
        have hv := congrArg Fin.val h
        dsimp [g] at hv
        ext; exact Nat.eq_of_mul_eq_mul_left hm_pos (by omega)
      have himg : Finset.univ.image g = Finset.univ.filter (fun W : Fin (q / 5) =>
          ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a) := by
        ext W
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, hiff2]
        constructor
        · rintro ⟨j, rfl⟩
          dsimp [g]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc_lt]
        · intro hW
          have hj_lt : W.1 / m < D := by
            have hWlt : W.1 < m * D := by rw [mul_comm]; exact hq5 ▸ W.isLt
            exact Nat.div_lt_of_lt_mul hWlt
          refine ⟨⟨W.1 / m, hj_lt⟩, ?_⟩
          ext; dsimp [g]; rw [← hW, add_comm]; exact Nat.div_add_mod W.1 m
      rw [← himg, Finset.card_image_of_injective _ hginj, Finset.card_fin]
    rw [hcard, hq5]
    have hqR : (q : ℝ) = ((5 * D : ℕ) : ℝ) * (m : ℝ) := by rw [hm]; push_cast; ring
    rw [hqR]
    push_cast
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp [hD_ne, hm_ne]
  · simp only [hdvd, ↓reduceIte]
    have hempty :
        (Finset.univ.filter fun W : Fin (q / 5) =>
          ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) = a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro W _ hW
      have h1 := (hiff W).mp hW
      have h5Dq : ((5 * D : ℕ) : ℤ) ∣ (q : ℤ) := ⟨(m : ℤ), by rw [hm]; push_cast; ring⟩
      have h2 := dvd_trans h5Dq h1
      exact hdvd (by
        rcases h2 with ⟨k, hk⟩
        refine ⟨(W.1 : ℤ) - k, ?_⟩; linarith)
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- Exact lift invariance: if `5 * D ∣ q₀ ∣ q` (`Odd q`), then `wordResDist q` is identically the
    uniform lift of `wordResDist q₀`. -/
theorem wordResDist_eq_uniformLift_of_dvd {q₀ q : ℕ} [NeZero q₀] [NeZero q]
    (hq : Odd q) (hdvd : q₀ ∣ q) (n : ℕ) (s : Fin 5) {D : ℕ} (hD_pos : 0 < D)
    (h5D : 5 * D ∣ q₀) (B : ℕ) (a : ZMod q) :
    wordResDist q n s D B a = uniformLift hdvd (wordResDist q₀ n s D B) a := by
  have hq₀ : Odd q₀ := hq.of_dvd_nat hdvd
  rw [wordResDist_eq_indicator_of_dvd hq n s hD_pos (dvd_trans h5D hdvd) B a]
  unfold uniformLift
  rw [wordResDist_eq_indicator_of_dvd hq₀ n s hD_pos h5D B (ZMod.castHom hdvd (ZMod q₀) a)]
  have hiff :
      ((5 * D : ℕ) : ℤ) ∣ ((2 ^ n : ℤ) * (a.val : ℤ) - ((D : ℤ) * (s.1 : ℤ) + (B : ℤ))) ↔
      ((5 * D : ℕ) : ℤ) ∣ ((2 ^ n : ℤ) * ((ZMod.castHom hdvd (ZMod q₀) a).val : ℤ) -
        ((D : ℤ) * (s.1 : ℤ) + (B : ℤ))) := by
    have hval : (ZMod.castHom hdvd (ZMod q₀) a).val = a.val % q₀ := by
      have h1 : ZMod.castHom hdvd (ZMod q₀) a = ((a.val : ℕ) : ZMod q₀) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val a]
        rw [map_natCast]
      rw [h1, ZMod.val_natCast]
    rw [hval]
    have hdiff : ((5 * D : ℕ) : ℤ) ∣ ((a.val : ℤ) - ((a.val % q₀ : ℕ) : ℤ)) := by
      have hq0_dvd : (q₀ : ℤ) ∣ ((a.val : ℤ) - ((a.val % q₀ : ℕ) : ℤ)) := by
        refine ⟨(a.val / q₀ : ℕ), ?_⟩
        have := Nat.div_add_mod a.val q₀
        omega
      exact dvd_trans (Int.natCast_dvd_natCast.mpr h5D) hq0_dvd
    have hmul : ((5 * D : ℕ) : ℤ) ∣ (2 ^ n : ℤ) * ((a.val : ℤ) - ((a.val % q₀ : ℕ) : ℤ)) :=
      dvd_mul_of_dvd_right hdiff _
    rcases hmul with ⟨k, hk⟩
    constructor <;> rintro ⟨t, ht⟩
    · exact ⟨t - k, by linarith⟩
    · exact ⟨t + k, by linarith⟩
  have hq₀_ne : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₀)
  by_cases h : ((5 * D : ℕ) : ℤ) ∣ ((2 ^ n : ℤ) * (a.val : ℤ) - ((D : ℤ) * (s.1 : ℤ) + (B : ℤ)))
  · simp only [h, hiff.mp h, ↓reduceIte]
    field_simp [hq₀_ne]
  · have h2 : ¬ ((5 * D : ℕ) : ℤ) ∣ ((2 ^ n : ℤ) * ((ZMod.castHom hdvd (ZMod q₀) a).val : ℤ) -
        ((D : ℤ) * (s.1 : ℤ) + (B : ℤ))) := mt hiff.mpr h
    simp only [h, h2, ↓reduceIte, mul_zero]

/-! ## 2. Exact & Ideal Inverse-Affine Functions, Measures, and Lemma 1.1 -/

/-- Exact inverse-affine past value `v_i(y) = (2^i * y - B_i) / D_i` along the newest `i` bits of `w`. -/
noncomputable def invVal (s : Fin 5) (w : List Bool) (i : ℕ) (y : ℝ) : ℝ :=
  let aff := wordAff (wordAff s (List.drop i w)).1 (List.take i w)
  ((2 : ℝ) ^ i * y - (aff.2.2 : ℝ)) / (aff.2.1 : ℝ)

/-- Ideal multiplicative past value `g_i(y) = y * 2^i / D_i` along the newest `i` bits of `w`. -/
noncomputable def idealVal (s : Fin 5) (w : List Bool) (i : ℕ) (y : ℝ) : ℝ :=
  let aff := wordAff (wordAff s (List.drop i w)).1 (List.take i w)
  y * (2 : ℝ) ^ i / (aff.2.1 : ℝ)

/-- Ideal admissibility predicate (eq. 3.1) at scaled landing `u = y / x ∈ (1/2, 1]`. -/
def idealAdmits (x z_minus z_plus : ℝ) (s : Fin 5) (w : List Bool) (u : ℝ) : Prop :=
  (∀ i ∈ Finset.Icc 1 w.length, x < idealVal s w i (x * u)) ∧
    z_minus < idealVal s w w.length (x * u) ∧ idealVal s w w.length (x * u) ≤ z_plus

/-- Exact inverse-affine admissibility predicate at scaled landing `u = y / x ∈ (1/2, 1]`. -/
def exactAdmits (x z_minus z_plus : ℝ) (s : Fin 5) (w : List Bool) (u : ℝ) : Prop :=
  (∀ i ∈ Finset.Icc 1 w.length, x < invVal s w i (x * u)) ∧
    z_minus < invVal s w w.length (x * u) ∧ invVal s w w.length (x * u) ≤ z_plus

/-- Single-age ideal endpoint measure on `ZMod q` (reproducing eq. 3.1 with weight `2^{-n} / 5`). -/
noncomputable def idealAgeMeasure (q : ℕ) [NeZero q] (x z_minus z_plus : ℝ)
    (n : ℕ) (u : ℝ) (a : ZMod q) : ℝ :=
  open Classical in
  ∑ s : Fin 5, ∑ w : Fin n → Bool,
    if idealAdmits x z_minus z_plus s (List.ofFn w) u then
      ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) *
        wordResDist q n s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a
    else 0

/-- Single-age exact-admissibility endpoint measure on `ZMod q`. -/
noncomputable def exactAgeMeasure (q : ℕ) [NeZero q] (x z_minus z_plus : ℝ)
    (n : ℕ) (u : ℝ) (a : ZMod q) : ℝ :=
  open Classical in
  ∑ s : Fin 5, ∑ w : Fin n → Bool,
    if exactAdmits x z_minus z_plus s (List.ofFn w) u then
      ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) *
        wordResDist q n s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a
    else 0

/-- Normalized ideal endpoint measure `G_J(u)` on `ZMod (stageQ x)` (eq. 3.1). -/
noncomputable def idealMeasure (x z_minus z_plus Z : ℝ) (u : ℝ) :
    ZMod (stageQ x) → ℝ :=
  fun a => (1 / Z) * ∑ n ∈ Finset.Icc 1 (stageK x),
    idealAgeMeasure (stageQ x) x z_minus z_plus n u a

/-- Normalized exact-admissibility endpoint measure on `ZMod (stageQ x)`. -/
noncomputable def exactMeasure (x z_minus z_plus Z : ℝ) (u : ℝ) :
    ZMod (stageQ x) → ℝ :=
  fun a => (1 / Z) * ∑ n ∈ Finset.Icc 1 (stageK x),
    exactAgeMeasure (stageQ x) x z_minus z_plus n u a

lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ s.biUnion t, f a) ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion : (∑ a ∈ t i ∪ s.biUnion t, f a) ≤ (∑ a ∈ t i, f a) + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg (fun a _ => hf a)
      linarith
    linarith

/-- **Lemma 1.1(1) (Cemetery tail within `K` steps):** for both wide windows and narrow dyadic
    shells `J = Finset.Ioc a b` inside `[x^α, x^{α^3}]` (with `2a ≤ b`), the harmonic probability
    that `firstPassageWithin T10 ⌊x⌋ (stageK x) n = none` is `O(x^{-1/10000})`. -/
theorem cemetery_tail_within_K :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧
      ∀ (x : ℝ), x₀ ≤ x →
        ∀ (a b : ℕ), x ^ stageAlpha ≤ (a : ℝ) → 2 * a ≤ b → (b : ℝ) ≤ x ^ (stageAlpha ^ 3) →
          harmonicProb (Finset.Ioc a b)
            (fun n => firstPassageWithin T10 (Nat.floor x) (stageK x) n = none) ≤
            C * x ^ (-(1 / 10000 : ℝ)) := by
  refine ⟨15, by norm_num, Real.exp 100, by
    have h1 := Real.add_one_le_exp (100 : ℝ)
    linarith, ?_⟩
  intro x hx a b ha h2a hb
  have hx_ge2 : (2 : ℝ) ≤ x := by
    have h1 := Real.add_one_le_exp (100 : ℝ); linarith
  have hx_pos : 0 < x := by linarith
  have hL_ge100 : 100 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 100) hx
    rwa [Real.log_exp] at this
  have ha1 : 1 ≤ a := by
    have hxa : (1 : ℝ) ≤ x ^ stageAlpha := Real.one_le_rpow (by linarith) (by unfold stageAlpha; norm_num)
    have : (1 : ℝ) ≤ (a : ℝ) := hxa.trans ha
    exact_mod_cast this
  set K := stageK x
  set M := 5 * 2 ^ K
  have hZ_ge : (1 / 2 : ℝ) ≤ harmonicSum (Finset.Ioc a b) := harmonicSum_Ioc_ge_half ha1 h2a
  have hZ_pos : 0 < harmonicSum (Finset.Ioc a b) := by linarith
  -- Bound `2^K ≤ x^(1/20) < x < a`
  have h2K_le : ((2 : ℝ) ^ K) ≤ x ^ (1 / 20 : ℝ) := by
    have hK_le : (K : ℝ) ≤ Real.log x / 20 := Nat.floor_le (by linarith)
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
      _ ≤ Real.exp ((Real.log x / 20) * 1) :=
            Real.exp_le_exp.mpr (mul_le_mul hK_le hlog2 (Real.log_nonneg (by norm_num)) (by linarith))
      _ = x ^ (1 / 20 : ℝ) := by rw [Real.rpow_def_of_pos hx_pos]; ring_nf
  have h2K_lt_x : (2 : ℝ) ^ K ≤ x :=
    h2K_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num) |>.trans_eq (Real.rpow_one x))
  have hx_le_a : x ≤ (a : ℝ) :=
    (Real.rpow_one x).symm.le.trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold stageAlpha; norm_num)).trans ha)
  -- Key inclusion: `firstPassageWithin = none` implies `T10^[K] n > ⌊x⌋`, hence `A_K / 2^K > x^(1 - α^3) / 2`
  have hnone_gt : ∀ n ∈ Finset.Ioc a b,
      firstPassageWithin T10 (Nat.floor x) K n = none →
      x ^ (1 - stageAlpha ^ 3) / 2 <
        ((wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n K)).2.1 : ℝ) / (2 : ℝ) ^ K := by
    intro n hn hnone
    have hT_gt : Nat.floor x < T10^[K] n := by
      -- Induction: `firstPassageWithin T B k m = none → B < T^[k] m`
      have hgen : ∀ (k m : ℕ), firstPassageWithin T10 (Nat.floor x) k m = none →
          Nat.floor x < T10^[k] m := by
        intro k
        induction k with
        | zero =>
          intro m h
          simp only [firstPassageWithin] at h
          split_ifs at h with hle
          simp only [Function.iterate_zero, id_eq]
          omega
        | succ k ih =>
          intro m h
          simp only [firstPassageWithin] at h
          split_ifs at h with hle
          rw [Function.iterate_succ_apply]
          exact ih (T10 m) h
      exact hgen K n hnone
    have hT_gtR : x < (T10^[K] n : ℝ) := by
      have h1 : (Nat.floor x : ℝ) + 1 ≤ (T10^[K] n : ℝ) := by exact_mod_cast hT_gt
      linarith [Nat.lt_floor_add_one x]
    have hcor := (wordAff_correct n K).2
    have hBle := wordAff_B_le ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n K)
    rw [parityWord_length] at hBle
    set A := (wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n K)).2.1
    set B := (wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n K)).2.2
    have h2K_T : (2 : ℝ) ^ K * (T10^[K] n : ℝ) ≤ (A : ℝ) * ((n : ℝ) + (2 : ℝ) ^ K) := by
      have hnat : 2 ^ K * T10^[K] n ≤ A * (n + 2 ^ K) := by
        have h1 : B ≤ A * 2 ^ K := hBle.trans (Nat.mul_le_mul_left A (Nat.sub_le _ 1))
        linarith
      exact_mod_cast hnat
    have hn_le : (n : ℝ) ≤ x ^ (stageAlpha ^ 3) :=
      (by exact_mod_cast (Finset.mem_Ioc.mp hn).2 : (n : ℝ) ≤ (b : ℝ)).trans hb
    have h2K_le_n : (2 : ℝ) ^ K ≤ (n : ℝ) := by
      have han : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le
      exact h2K_lt_x.trans (hx_le_a.trans han)
    have hbound : (2 : ℝ) ^ K * x < (A : ℝ) * (2 * x ^ (stageAlpha ^ 3)) := by
      have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast wordAff_A_pos _ _
      have h1 : (2 : ℝ) ^ K * x < (2 : ℝ) ^ K * (T10^[K] n : ℝ) :=
        mul_lt_mul_of_pos_left hT_gtR (by positivity)
      have h2 : (A : ℝ) * ((n : ℝ) + (2 : ℝ) ^ K) ≤ (A : ℝ) * (2 * x ^ (stageAlpha ^ 3)) :=
        mul_le_mul_of_nonneg_left (by linarith) hA_pos.le
      linarith
    have hdiv : x / (2 * x ^ (stageAlpha ^ 3)) = x ^ (1 - stageAlpha ^ 3) / 2 := by
      rw [Real.rpow_sub hx_pos, Real.rpow_one]
      ring
    rw [← hdiv, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  -- Partition `n ∈ Finset.Ioc a b` by residue class `r = n % M` (`M = 5 * 2^K`)
  let isBadRes : Fin M → Prop := fun r =>
    x ^ (1 - stageAlpha ^ 3) / 2 <
      ((wordAff ⟨r.1 % 5, Nat.mod_lt r.1 (by omega)⟩ (parityWord r.1 K)).2.1 : ℝ) / (2 : ℝ) ^ K
  classical
  have hM_pos : 0 < M := by
    dsimp [M]; have : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by omega); omega
  have hfilter_sub :
      (Finset.Ioc a b).filter (fun n => firstPassageWithin T10 (Nat.floor x) K n = none) ⊆
      (Finset.univ.filter isBadRes).biUnion (fun r : Fin M =>
        (Finset.Ioc a b).filter (fun n => n % M = r.1)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnone⟩
    have hlt : n % M < M := Nat.mod_lt n hM_pos
    refine Finset.mem_biUnion.mpr ⟨⟨n % M, hlt⟩, ?_, Finset.mem_filter.mpr ⟨hnI, rfl⟩⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [isBadRes]
    have hmod5 : (n % M) % 5 = n % 5 := by
      dsimp [M]; rw [Nat.mod_mul_right_mod]
    have hpw : parityWord (n % M) K = parityWord n K := by
      have hdiv : n = n % M + 5 * 2 ^ K * (n / M) := by
        dsimp [M]; rw [add_comm]; exact (Nat.div_add_mod n (5 * 2 ^ K)).symm
      conv_rhs => rw [hdiv]
      exact (parityWord_add_five_mul_two_pow (n % M) K (n / M)).symm
    have hs_eq : (⟨(n % M) % 5, Nat.mod_lt (n % M) (by omega)⟩ : Fin 5) =
        ⟨n % 5, Nat.mod_lt n (by omega)⟩ := Fin.ext hmod5
    rw [hs_eq, hpw]
    exact hnone_gt n hnI hnone
  -- Bijection `Fin M ≃ Fin 5 × (Fin K → Bool)` via `(s, w) ↦ unique r < 5 * 2^K`
  have hbad_card_le :
      ((Finset.univ.filter isBadRes).card : ℝ) / (M : ℝ) ≤
        2 * (1000000 / 837748 : ℝ) * x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1)) *
          (996423 / 1000000 : ℝ) ^ K := by
    let φ : Fin M → Fin 5 × (Fin K → Bool) := fun r =>
      (⟨r.1 % 5, Nat.mod_lt r.1 (by omega)⟩,
        fun i => (parityWord r.1 K).get ⟨i.1, by rw [parityWord_length]; exact i.isLt⟩)
    have hφ_inj : Function.Injective φ := by
      intro r₁ r₂ h
      have hs : r₁.1 % 5 = r₂.1 % 5 := congrArg (fun p => p.1.1) h
      have hpw : parityWord r₁.1 K = parityWord r₂.1 K := by
        apply List.ext_getElem
        · rw [parityWord_length, parityWord_length]
        · intro i h1 h2
          have hi : i < K := by rwa [parityWord_length] at h1
          have := congrFun (congrArg Prod.snd h) ⟨i, hi⟩
          simpa [φ] using this
      have h1 := wordAff_correct r₁.1 K
      have h2 := wordAff_correct r₂.1 K
      have hs_fin : (⟨r₁.1 % 5, Nat.mod_lt r₁.1 (by omega)⟩ : Fin 5) =
          ⟨r₂.1 % 5, Nat.mod_lt r₂.1 (by omega)⟩ := Fin.ext hs
      have hA_eq : (wordAff ⟨r₁.1 % 5, Nat.mod_lt r₁.1 (by omega)⟩ (parityWord r₁.1 K)).2.1 =
          (wordAff ⟨r₂.1 % 5, Nat.mod_lt r₂.1 (by omega)⟩ (parityWord r₂.1 K)).2.1 := by
        rw [hs_fin, hpw]
      have hB_eq : (wordAff ⟨r₁.1 % 5, Nat.mod_lt r₁.1 (by omega)⟩ (parityWord r₁.1 K)).2.2 =
          (wordAff ⟨r₂.1 % 5, Nat.mod_lt r₂.1 (by omega)⟩ (parityWord r₂.1 K)).2.2 := by
        rw [hs_fin, hpw]
      set A := (wordAff ⟨r₁.1 % 5, Nat.mod_lt r₁.1 (by omega)⟩ (parityWord r₁.1 K)).2.1
      set B := (wordAff ⟨r₁.1 % 5, Nat.mod_lt r₁.1 (by omega)⟩ (parityWord r₁.1 K)).2.2
      have hc1 : 2 ^ K * T10^[K] r₁.1 = A * r₁.1 + B := h1.2
      have hc2 : 2 ^ K * T10^[K] r₂.1 = A * r₂.1 + B := by rw [hA_eq, hB_eq]; exact h2.2
      have hcop2 : Nat.Coprime A (2 ^ K) :=
        (Nat.coprime_two_right.mpr (wordAff_A_odd _ _)).pow_right K
      have hmod2 : r₁.1 ≡ r₂.1 [MOD 2 ^ K] := by
        have hmul : A * r₁.1 ≡ A * r₂.1 [MOD 2 ^ K] := by
          have ha1 : (A * r₁.1 + B) % 2 ^ K = 0 := by rw [← hc1]; simp
          have ha2 : (A * r₂.1 + B) % 2 ^ K = 0 := by rw [← hc2]; simp
          exact Nat.ModEq.add_right_cancel' B (by rw [Nat.ModEq, ha1, ha2])
        exact Nat.ModEq.cancel_left_of_coprime hcop2.symm hmul
      have hcop52 : Nat.Coprime 5 (2 ^ K) := (by decide : Nat.Coprime 5 2).pow_right K
      have hmodM : r₁.1 ≡ r₂.1 [MOD M] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop52).mp ⟨hs, hmod2⟩
      ext
      rw [← Nat.mod_eq_of_lt r₁.isLt, ← Nat.mod_eq_of_lt r₂.isLt]
      exact hmodM
    have hcard_le_sum :
        ((Finset.univ.filter isBadRes).card : ℝ) ≤
          ∑ s : Fin 5, ∑ w : Fin K → Bool,
            if x ^ (1 - stageAlpha ^ 3) / 2 < ((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ K
            then (1 : ℝ) else 0 := by
      have hnat :
          (Finset.univ.filter isBadRes).card ≤
          (Finset.univ.filter fun p : Fin 5 × (Fin K → Bool) =>
            x ^ (1 - stageAlpha ^ 3) / 2 < ((wordAff p.1 (List.ofFn p.2)).2.1 : ℝ) / (2 : ℝ) ^ K).card := by
        rw [← Finset.card_image_of_injective (Finset.univ.filter isBadRes) hφ_inj]
        apply Finset.card_le_card
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
        have hbad := (Finset.mem_filter.mp hr).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hlist : List.ofFn (φ r).2 = parityWord r.1 K := by
          apply List.ext_getElem
          · simp [parityWord_length]
          · intro i h1 h2; simp [φ]
        rw [hlist]; exact hbad
      have hcast : ((Finset.univ.filter isBadRes).card : ℝ) ≤
          ((Finset.univ.filter fun p : Fin 5 × (Fin K → Bool) =>
            x ^ (1 - stageAlpha ^ 3) / 2 < ((wordAff p.1 (List.ofFn p.2)).2.1 : ℝ) / (2 : ℝ) ^ K).card : ℝ) := by
        exact_mod_cast hnat
      refine hcast.trans_eq ?_
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro w _
      split_ifs <;> simp
    have hmarkov_s : ∀ s : Fin 5,
        ((1 : ℝ) / (2 : ℝ) ^ K) *
          (∑ w : Fin K → Bool,
            if x ^ (1 - stageAlpha ^ 3) / 2 < ((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ K
            then (1 : ℝ) else 0) ≤
        2 * x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1)) * fwdFractionalMoment K s := by
      intro s
      unfold fwdFractionalMoment
      have hthr_pos : 0 < x ^ (1 - stageAlpha ^ 3) / 2 := by positivity
      have hinv : (x ^ (1 - stageAlpha ^ 3) / 2) ^ (11 / 100 : ℝ) *
          (2 * x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1))) ≥ 1 := by
        rw [Real.div_rpow (Real.rpow_nonneg hx_pos.le _) (by norm_num),
            ← Real.rpow_mul hx_pos.le]
        have h2le : (2 : ℝ) ^ (11 / 100 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (11 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have hprod : x ^ ((1 - stageAlpha ^ 3) * (11 / 100 : ℝ)) *
            x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1)) = 1 := by
          rw [← Real.rpow_add hx_pos]
          have : (1 - stageAlpha ^ 3) * (11 / 100 : ℝ) + (11 / 100 : ℝ) * (stageAlpha ^ 3 - 1) = 0 := by ring
          rw [this, Real.rpow_zero]
        have hrew : x ^ ((1 - stageAlpha ^ 3) * (11 / 100 : ℝ)) / (2 : ℝ) ^ (11 / 100 : ℝ) *
            (2 * x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1))) =
            2 / (2 : ℝ) ^ (11 / 100 : ℝ) := by
          have : x ^ ((1 - stageAlpha ^ 3) * (11 / 100 : ℝ)) / (2 : ℝ) ^ (11 / 100 : ℝ) *
              (2 * x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1))) =
              (x ^ ((1 - stageAlpha ^ 3) * (11 / 100 : ℝ)) *
                x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1))) * (2 / (2 : ℝ) ^ (11 / 100 : ℝ)) := by ring
          rw [this, hprod, one_mul]
        rw [hrew, ge_iff_le, one_le_div (by positivity)]
        exact h2le
      have hterm : ∀ w : Fin K → Bool,
          (if x ^ (1 - stageAlpha ^ 3) / 2 < ((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ K
           then (1 : ℝ) else 0) ≤
          (2 * x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1))) *
            (((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ K) ^ (11 / 100 : ℝ) := by
        intro w
        split_ifs with hgt
        · have hrp := Real.rpow_le_rpow hthr_pos.le hgt.le (by norm_num : (0 : ℝ) ≤ 11 / 100)
          have hmul := mul_le_mul_of_nonneg_right hrp (by positivity : (0 : ℝ) ≤ 2 * x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1)))
          linarith
        · positivity
      calc
        ((1 : ℝ) / (2 : ℝ) ^ K) *
            (∑ w : Fin K → Bool,
              if x ^ (1 - stageAlpha ^ 3) / 2 < ((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ K
              then (1 : ℝ) else 0)
            ≤ ((1 : ℝ) / (2 : ℝ) ^ K) *
                (∑ w : Fin K → Bool,
                  (2 * x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1))) *
                    (((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ K) ^ (11 / 100 : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hterm w)) (by positivity)
        _ = 2 * x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1)) *
              (((1 : ℝ) / (2 : ℝ) ^ K) *
                ∑ w : Fin K → Bool,
                  (((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ K) ^ (11 / 100 : ℝ)) := by
              rw [← Finset.mul_sum]; ring
    have hM_cast : (M : ℝ) = 5 * (2 : ℝ) ^ K := by dsimp [M]; push_cast; rfl
    calc
      ((Finset.univ.filter isBadRes).card : ℝ) / (M : ℝ)
          ≤ (∑ s : Fin 5, ∑ w : Fin K → Bool,
              if x ^ (1 - stageAlpha ^ 3) / 2 < ((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ K
              then (1 : ℝ) else 0) / (5 * (2 : ℝ) ^ K) := by
            rw [hM_cast]; exact div_le_div_of_nonneg_right hcard_le_sum (by positivity)
      _ = (1 / 5 : ℝ) * ∑ s : Fin 5,
            ((1 : ℝ) / (2 : ℝ) ^ K) *
              (∑ w : Fin K → Bool,
                if x ^ (1 - stageAlpha ^ 3) / 2 < ((wordAff s (List.ofFn w)).2.1 : ℝ) / (2 : ℝ) ^ K
                then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum, Finset.sum_div]
            apply Finset.sum_congr rfl; intro s _; ring
      _ ≤ (1 / 5 : ℝ) * ∑ s : Fin 5,
            (2 * x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1)) *
              ((1000000 / 837748 : ℝ) * (996423 / 1000000 : ℝ) ^ K)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Finset.sum_le_sum; intro s _
            exact (hmarkov_s s).trans
              (mul_le_mul_of_nonneg_left (forward_fractional_moment_le K s) (by positivity))
      _ = 2 * (1000000 / 837748 : ℝ) * x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1)) *
            (996423 / 1000000 : ℝ) ^ K := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
  -- Combine harmonic weights over bad residue classes
  have hprob_le :
      harmonicProb (Finset.Ioc a b)
        (fun n => firstPassageWithin T10 (Nat.floor x) K n = none) ≤
      ((Finset.univ.filter isBadRes).card : ℝ) / (M : ℝ) +
        (2 * (M : ℝ)) / (a : ℝ) := by
    unfold harmonicProb
    have hsum_le :
        (∑ n ∈ (Finset.Ioc a b).filter (fun n => firstPassageWithin T10 (Nat.floor x) K n = none),
            (1 : ℝ) / (n : ℝ)) ≤
        ∑ r ∈ Finset.univ.filter isBadRes,
          (((1 : ℝ) / (M : ℝ)) * harmonicSum (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ)) := by
      calc
        _ ≤ ∑ n ∈ (Finset.univ.filter isBadRes).biUnion (fun r : Fin M =>
              (Finset.Ioc a b).filter (fun n => n % M = r.1)), (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hfilter_sub (fun _ _ _ => by positivity)
        _ ≤ ∑ r ∈ Finset.univ.filter isBadRes,
              ∑ n ∈ (Finset.Ioc a b).filter (fun n => n % M = r.1), (1 : ℝ) / (n : ℝ) :=
            sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
        _ ≤ ∑ r ∈ Finset.univ.filter isBadRes,
              (((1 : ℝ) / (M : ℝ)) * harmonicSum (Finset.Ioc a b) + (1 : ℝ) / (a : ℝ)) :=
            Finset.sum_le_sum (fun r _ => harmonicSum_modClass_le hM_pos ha1)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    rw [div_le_iff₀ hZ_pos]
    have hcard_leM : ((Finset.univ.filter isBadRes).card : ℝ) ≤ (M : ℝ) := by
      have : (Finset.univ.filter isBadRes).card ≤ M :=
        (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin M)
      exact_mod_cast this
    have h1 : ((Finset.univ.filter isBadRes).card : ℝ) * ((1 : ℝ) / (a : ℝ)) ≤
        (2 * (M : ℝ) / (a : ℝ)) * harmonicSum (Finset.Ioc a b) := by
      have hdiv_le : ((Finset.univ.filter isBadRes).card : ℝ) * ((1 : ℝ) / (a : ℝ)) ≤
          (M : ℝ) / (a : ℝ) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hcard_leM (by positivity)
      have hM_nn : 0 ≤ (M : ℝ) / (a : ℝ) := by positivity
      have h2Z : (M : ℝ) / (a : ℝ) ≤ (2 * (M : ℝ) / (a : ℝ)) * harmonicSum (Finset.Ioc a b) := by
        have : (2 * (M : ℝ) / (a : ℝ)) * harmonicSum (Finset.Ioc a b) =
            ((M : ℝ) / (a : ℝ)) * (2 * harmonicSum (Finset.Ioc a b)) := by ring
        rw [this]
        nlinarith
      exact hdiv_le.trans h2Z
    have h2 : ((Finset.univ.filter isBadRes).card : ℝ) * (((1 : ℝ) / (M : ℝ)) * harmonicSum (Finset.Ioc a b)) =
        (((Finset.univ.filter isBadRes).card : ℝ) / (M : ℝ)) * harmonicSum (Finset.Ioc a b) := by ring
    linarith
  -- Bound the two terms by `5 * x^(-1/10000)` and `10 * x^(-1/10000)`
  have hterm1 :
      2 * (1000000 / 837748 : ℝ) * x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1)) *
        (996423 / 1000000 : ℝ) ^ K ≤ 5 * x ^ (-(1 / 10000 : ℝ)) := by
    have hK_ge : Real.log x / 20 - 1 ≤ (K : ℝ) := (Nat.sub_one_lt_floor _).le
    have hlam_pos : (0 : ℝ) < 996423 / 1000000 := by norm_num
    have hlog_lam_neg : Real.log (996423 / 1000000 : ℝ) < 0 :=
      Real.log_neg hlam_pos (by norm_num)
    have hlam_K : (996423 / 1000000 : ℝ) ^ K ≤
        (1000000 / 996423 : ℝ) * x ^ (Real.log (996423 / 1000000 : ℝ) / 20) := by
      have hexp : (K : ℝ) * Real.log (996423 / 1000000 : ℝ) ≤
          (Real.log x / 20 - 1) * Real.log (996423 / 1000000 : ℝ) :=
        mul_le_mul_of_nonpos_right hK_ge hlog_lam_neg.le
      calc
        (996423 / 1000000 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log (996423 / 1000000 : ℝ)) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlam_pos, mul_comm]
        _ ≤ Real.exp ((Real.log x / 20 - 1) * Real.log (996423 / 1000000 : ℝ)) :=
              Real.exp_le_exp.mpr hexp
        _ = Real.exp (-Real.log (996423 / 1000000 : ℝ)) *
              Real.exp ((Real.log (996423 / 1000000 : ℝ) / 20) * Real.log x) := by
              rw [← Real.exp_add]; congr 1; ring
        _ = (1000000 / 996423 : ℝ) * x ^ (Real.log (996423 / 1000000 : ℝ) / 20) := by
              rw [Real.exp_neg, Real.exp_log hlam_pos,
                mul_comm (Real.log (996423 / 1000000 : ℝ) / 20), ← Real.rpow_def_of_pos hx_pos]
              norm_num
    have hexp_le : (11 / 100 : ℝ) * (stageAlpha ^ 3 - 1) +
        Real.log (996423 / 1000000 : ℝ) / 20 ≤ -(1 / 10000 : ℝ) := by
      have h := param_alpha_cemetery_margin; linarith
    have hxpow : x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1)) *
        x ^ (Real.log (996423 / 1000000 : ℝ) / 20) ≤ x ^ (-(1 / 10000 : ℝ)) := by
      rw [← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
    calc
      2 * (1000000 / 837748 : ℝ) * x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1)) *
          (996423 / 1000000 : ℝ) ^ K
          ≤ 2 * (1000000 / 837748 : ℝ) * x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1)) *
              ((1000000 / 996423 : ℝ) * x ^ (Real.log (996423 / 1000000 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_left hlam_K (by positivity)
      _ = (2 * (1000000 / 837748 : ℝ) * (1000000 / 996423 : ℝ)) *
            (x ^ ((11 / 100 : ℝ) * (stageAlpha ^ 3 - 1)) *
              x ^ (Real.log (996423 / 1000000 : ℝ) / 20)) := by ring
      _ ≤ 5 * x ^ (-(1 / 10000 : ℝ)) := by
            have hc : 2 * (1000000 / 837748 : ℝ) * (1000000 / 996423 : ℝ) ≤ 5 := by norm_num
            exact mul_le_mul hc hxpow (by positivity) (by norm_num)
  have hterm2 : (2 * (M : ℝ)) / (a : ℝ) ≤ 10 * x ^ (-(1 / 10000 : ℝ)) := by
    have hM_cast : (M : ℝ) = 5 * (2 : ℝ) ^ K := by dsimp [M]; push_cast; rfl
    rw [hM_cast]
    have hx_sub : x ^ (1 / 20 : ℝ) / x = x ^ (-(19 / 20 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_sub hx_pos]
      norm_num
    calc
      2 * (5 * (2 : ℝ) ^ K) / (a : ℝ)
          ≤ (10 * x ^ (1 / 20 : ℝ)) / x := by
            apply div_le_div₀ (by positivity) (by linarith) hx_pos hx_le_a
      _ = 10 * x ^ (-(19 / 20 : ℝ)) := by
            rw [mul_div_assoc, hx_sub]
      _ ≤ 10 * x ^ (-(1 / 10000 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)
  linarith

/-- Exact inverse-affine difference (`stages-3-4-transport-density.md`, Lemma 1.1(3)):
    `idealVal s w j y - invVal s w j y = B_j / D_j`. -/
lemma invVal_sub_idealVal (s : Fin 5) (w : List Bool) (j : ℕ) (y : ℝ) :
    idealVal s w j y - invVal s w j y =
      ((wordAff (wordAff s (List.drop j w)).1 (List.take j w)).2.2 : ℝ) /
      ((wordAff (wordAff s (List.drop j w)).1 (List.take j w)).2.1 : ℝ) := by
  unfold idealVal invVal
  have hA : ((wordAff (wordAff s (List.drop j w)).1 (List.take j w)).2.1 : ℝ) ≠ 0 := by
    exact_mod_cast (wordAff_A_pos _ _).ne'
  field_simp [hA]
  ring

lemma invVal_le_idealVal (s : Fin 5) (w : List Bool) (j : ℕ) (y : ℝ) :
    invVal s w j y ≤ idealVal s w j y := by
  unfold idealVal invVal
  have hA : (0 : ℝ) < ((wordAff (wordAff s (List.drop j w)).1 (List.take j w)).2.1 : ℝ) := by
    exact_mod_cast wordAff_A_pos _ _
  rw [div_le_div_iff_of_pos_right hA]
  have hB : (0 : ℝ) ≤ ((wordAff (wordAff s (List.drop j w)).1 (List.take j w)).2.2 : ℝ) :=
    Nat.cast_nonneg _
  linarith

/-- On ideal barrier survival (`∀ 1 ≤ m < j, idealVal > x` and `y > x / 2`), the offset ratio
    `B_j / 2^j` satisfies `B_j / 2^j ≤ j * (y / x)`! -/
lemma wordAff_B_div_two_pow_le_of_ideal_barrier (s : Fin 5) (w : List Bool) (x y : ℝ)
    (hx : 0 < x) (hy : x / 2 < y) (j : ℕ) (hj : j ≤ w.length)
    (hbar : ∀ m ∈ Finset.Ico 1 j, x < idealVal s w m y) :
    ((wordAff (wordAff s (List.drop j w)).1 (List.take j w)).2.2 : ℝ) / (2 : ℝ) ^ j ≤
      (j : ℝ) * (y / x) := by
  have hpref := wordAff_B_div_le_prefix_sum (wordAff s (List.drop j w)).1 (List.take j w)
  have hlen : (List.take j w).length = j := List.length_take_of_le hj
  rw [hlen] at hpref
  have hterm : ∀ m ∈ Finset.range j,
      ((wordAff (wordAff (wordAff s (List.drop j w)).1 (List.drop m (List.take j w))).1
        (List.take m (List.take j w))).2.1 : ℝ) / (2 : ℝ) ^ m ≤ 2 * (y / x) := by
    intro m hm
    have hmj : m < j := Finset.mem_range.mp hm
    have htake : List.take m (List.take j w) = List.take m w := by
      rw [List.take_take, min_eq_left hmj.le]
    have hst : (wordAff (wordAff s (List.drop j w)).1 (List.drop m (List.take j w))).1 =
        (wordAff s (List.drop m w)).1 := by
      rw [← (wordAff_append s (List.drop m (List.take j w)) (List.drop j w)).1]
      have hconcat : List.drop m (List.take j w) ++ List.drop j w = List.drop m w := by
        rw [← List.drop_append_of_le_length (by rw [List.length_take_of_le hj]; omega)]
        rw [List.take_append_drop]
      rw [hconcat]
    rw [htake, hst]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [List.take_zero, wordAff, Nat.cast_one, pow_zero, div_one]
      have h1 : (1 : ℝ) ≤ 2 * (y / x) := by rw [← mul_div_assoc, one_le_div hx]; linarith
      exact h1
    · have hm_mem : m ∈ Finset.Ico 1 j := Finset.mem_Ico.mpr ⟨by omega, hmj⟩
      have hid := hbar m hm_mem
      unfold idealVal at hid
      have hA_pos : (0 : ℝ) < ((wordAff (wordAff s (List.drop m w)).1 (List.take m w)).2.1 : ℝ) := by
        exact_mod_cast wordAff_A_pos _ _
      rw [lt_div_iff₀ hA_pos] at hid
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
      have h1 : ((wordAff (wordAff s (List.drop m w)).1 (List.take m w)).2.1 : ℝ) ≤
          (y / x) * (2 : ℝ) ^ m := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hx]; linarith
      have hy_pos : 0 < y := by linarith
      have h2 : (0 : ℝ) ≤ (y / x) * (2 : ℝ) ^ m := by positivity
      linarith
  calc
    ((wordAff (wordAff s (List.drop j w)).1 (List.take j w)).2.2 : ℝ) / (2 : ℝ) ^ j
        ≤ (1 / 2 : ℝ) * ∑ m ∈ Finset.range j,
            ((wordAff (wordAff (wordAff s (List.drop j w)).1 (List.drop m (List.take j w))).1
              (List.take m (List.take j w))).2.1 : ℝ) / (2 : ℝ) ^ m := hpref
    _ ≤ (1 / 2 : ℝ) * ∑ _m ∈ Finset.range j, (2 * (y / x)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
    _ = (j : ℝ) * (y / x) := by simp; ring

/-- Exact interval lower bound `exactIntervalLo` in `y` for a word `(s, w)` of length `k`. -/
noncomputable def exactIntervalLo (x z_minus : ℝ) (s : Fin 5) (w : List Bool) : ℝ :=
  (Finset.Icc 1 w.length).fold max
    (max (x / 2) ((((wordAff s w).2.1 : ℝ) * z_minus + ((wordAff s w).2.2 : ℝ)) / (2 : ℝ) ^ w.length))
    (fun i =>
      let aff := wordAff (wordAff s (List.drop i w)).1 (List.take i w)
      ((aff.2.1 : ℝ) * x + (aff.2.2 : ℝ)) / (2 : ℝ) ^ i)

/-- Exact interval upper bound `exactIntervalHi` in `y` for a word `(s, w)` of length `k`. -/
noncomputable def exactIntervalHi (x z_plus : ℝ) (s : Fin 5) (w : List Bool) : ℝ :=
  min x ((((wordAff s w).2.1 : ℝ) * z_plus + ((wordAff s w).2.2 : ℝ)) / (2 : ℝ) ^ w.length)

/-- **Lemma 1.1(2) (Inverse-affine interval and harmonic weight error):**
    For any `1 ≤ k`, length-`k` word `(s, w)`, and `x > 2 * k`:
    1. `y ∈ (x / 2, x]` satisfies `exactAdmits x z_minus z_plus s w (y / x)` iff `y` lies in the
       single half-open interval `(exactIntervalLo x z_minus s w, exactIntervalHi x z_plus s w]`.
    2. For every such `y`, the starting value `v_k = invVal s w k y` satisfies
       `|1 / v_k - (A / (2^k * y))| ≤ (2 * k / x) * (A / (2^k * y))`. -/
theorem inverse_affine_interval_and_weight (x z_minus z_plus : ℝ) (hx : 0 < x)
    (s : Fin 5) (w : List Bool) (hk : 2 * (w.length : ℝ) < x) (y : ℝ) :
    ((x / 2 < y ∧ y ≤ x ∧ exactAdmits x z_minus z_plus s w (y / x)) ↔
      (exactIntervalLo x z_minus s w < y ∧ y ≤ exactIntervalHi x z_plus s w)) ∧
    (x / 2 < y → y ≤ x → exactAdmits x z_minus z_plus s w (y / x) →
      |(1 : ℝ) / invVal s w w.length y -
        ((wordAff s w).2.1 : ℝ) / ((2 : ℝ) ^ w.length * y)| ≤
      (2 * (w.length : ℝ) / x) * (((wordAff s w).2.1 : ℝ) / ((2 : ℝ) ^ w.length * y))) := by
  have hxy : x * (y / x) = y := mul_div_cancel₀ y hx.ne'
  have htake_full : List.take w.length w = w := List.take_length
  have hdrop_full : List.drop w.length w = [] := List.drop_length
  have haff_full : wordAff (wordAff s (List.drop w.length w)).1 (List.take w.length w) = wordAff s w := by
    simp [hdrop_full, htake_full, wordAff]
  have hfold_lt : ∀ (S : Finset ℕ) (b : ℝ) (f : ℕ → ℝ),
      S.fold max b f < y ↔ b < y ∧ ∀ i ∈ S, f i < y := by
    intro S b f
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.fold_insert ha, max_lt_iff, ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h2, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hS
        · exact h1
        · exact h3 i hS
      · rintro ⟨h2, h3⟩
        exact ⟨h3 a (Finset.mem_insert_self a S), h2, fun i hi => h3 i (Finset.mem_insert_of_mem hi)⟩
  constructor
  · unfold exactAdmits exactIntervalLo exactIntervalHi
    rw [hxy, hfold_lt, max_lt_iff, le_min_iff]
    have hinv_gt : ∀ i : ℕ, ∀ t : ℝ,
        t < invVal s w i y ↔
        (((wordAff (wordAff s (List.drop i w)).1 (List.take i w)).2.1 : ℝ) * t +
          ((wordAff (wordAff s (List.drop i w)).1 (List.take i w)).2.2 : ℝ)) / (2 : ℝ) ^ i < y := by
      intro i t
      unfold invVal
      have hA : (0 : ℝ) < ((wordAff (wordAff s (List.drop i w)).1 (List.take i w)).2.1 : ℝ) := by
        exact_mod_cast wordAff_A_pos _ _
      rw [lt_div_iff₀ hA, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ i)]
      constructor <;> intro h <;> linarith
    have hinv_le : ∀ t : ℝ,
        invVal s w w.length y ≤ t ↔
        y ≤ (((wordAff s w).2.1 : ℝ) * t + ((wordAff s w).2.2 : ℝ)) / (2 : ℝ) ^ w.length := by
      intro t
      unfold invVal
      rw [haff_full]
      have hA : (0 : ℝ) < ((wordAff s w).2.1 : ℝ) := by exact_mod_cast wordAff_A_pos _ _
      rw [div_le_iff₀ hA, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ w.length)]
      constructor <;> intro h <;> linarith
    have hinv_gt_full : z_minus < invVal s w w.length y ↔
        (((wordAff s w).2.1 : ℝ) * z_minus + ((wordAff s w).2.2 : ℝ)) / (2 : ℝ) ^ w.length < y := by
      have h := hinv_gt w.length z_minus
      rwa [haff_full] at h
    constructor
    · rintro ⟨hy1, hy2, hbar, hlo, hhi⟩
      exact ⟨⟨⟨hy1, hinv_gt_full.mp hlo⟩, fun i hi => (hinv_gt i x).mp (hbar i hi)⟩,
        ⟨hy2, (hinv_le z_plus).mp hhi⟩⟩
    · rintro ⟨⟨⟨hy1, hlo⟩, hbar⟩, ⟨hy2, hhi⟩⟩
      exact ⟨hy1, hy2, fun i hi => (hinv_gt i x).mpr (hbar i hi),
        hinv_gt_full.mpr hlo, (hinv_le z_plus).mpr hhi⟩
  · intro hy1 hy2 hadm
    have hbar_ideal : ∀ m ∈ Finset.Ico 1 w.length, x < idealVal s w m y := by
      intro m hm
      have hmIcc : m ∈ Finset.Icc 1 w.length := by
        have := Finset.mem_Ico.mp hm; exact Finset.mem_Icc.mpr ⟨this.1, this.2.le⟩
      have h1 := hadm.1 m hmIcc
      rw [hxy] at h1
      exact lt_of_lt_of_le h1 (invVal_le_idealVal s w m y)
    have hB_le := wordAff_B_div_two_pow_le_of_ideal_barrier s w x y hx hy1 w.length le_rfl hbar_ideal
    rw [haff_full] at hB_le
    set A : ℝ := ((wordAff s w).2.1 : ℝ)
    set B : ℝ := ((wordAff s w).2.2 : ℝ)
    set P2 : ℝ := (2 : ℝ) ^ w.length
    have hA_pos : 0 < A := Nat.cast_pos.mpr (wordAff_A_pos s w)
    have hP2_pos : 0 < P2 := by positivity
    have hy_pos : 0 < y := by linarith
    have hv_eq : invVal s w w.length y = (P2 * y - B) / A := by
      unfold invVal; rw [haff_full]
    have hB_small : B / (P2 * y) ≤ (w.length : ℝ) / x := by
      rw [div_le_iff₀ (mul_pos hP2_pos hy_pos)]
      have h1 : B ≤ (w.length : ℝ) * (y / x) * P2 := (div_le_iff₀ hP2_pos).mp hB_le
      calc B ≤ (w.length : ℝ) * (y / x) * P2 := h1
        _ = (w.length : ℝ) / x * (P2 * y) := by ring
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (w.length : ℝ) / x := by
      have : (w.length : ℝ) / x < 1 / 2 := (div_lt_div_iff₀ hx (by norm_num)).mpr (by linarith)
      linarith
    have hv_pos : (P2 * y / A) * (1 / 2) ≤ invVal s w w.length y := by
      rw [hv_eq]
      have h1 : P2 * y - B = P2 * y * (1 - B / (P2 * y)) := by
        field_simp [hP2_pos.ne', hy_pos.ne']
      have h2 : (P2 * y - B) / A = (P2 * y / A) * (1 - B / (P2 * y)) := by
        rw [h1, mul_div_right_comm]
      rw [h2]
      exact mul_le_mul_of_nonneg_left (by linarith)
        (div_nonneg (mul_nonneg hP2_pos.le hy_pos.le) hA_pos.le)
    have hv_pos' : 0 < invVal s w w.length y := lt_of_lt_of_le (by positivity) hv_pos
    have hv_le : invVal s w w.length y ≤ P2 * y / A := by
      have hle := invVal_le_idealVal s w w.length y
      unfold idealVal at hle; rw [haff_full] at hle
      dsimp only [P2, A]
      have : y * (2 : ℝ) ^ w.length / ((wordAff s w).2.1 : ℝ) =
          (2 : ℝ) ^ w.length * y / ((wordAff s w).2.1 : ℝ) := by ring
      linarith
    have hdiff_nn : 0 ≤ (1 : ℝ) / invVal s w w.length y - A / (P2 * y) := by
      have hrec : A / (P2 * y) = (1 : ℝ) / (P2 * y / A) := by field_simp [hA_pos.ne', hP2_pos.ne', hy_pos.ne']
      rw [hrec]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hv_pos' hv_le)
    rw [abs_of_nonneg hdiff_nn]
    have hexact : (1 : ℝ) / invVal s w w.length y - A / (P2 * y) =
        (B / (P2 * y)) * ((1 : ℝ) / invVal s w w.length y) := by
      rw [hv_eq]
      have hnum_ne : P2 * y - B ≠ 0 := by
        intro h0; rw [hv_eq, h0, zero_div] at hv_pos'; linarith
      field_simp [hA_pos.ne', hP2_pos.ne', hy_pos.ne', hnum_ne]
      ring
    rw [hexact]
    have hinv_le : (1 : ℝ) / invVal s w w.length y ≤ 2 * (A / (P2 * y)) := by
      have h1 := one_div_le_one_div_of_le (by positivity : 0 < (P2 * y / A) * (1 / 2)) hv_pos
      have h2 : (1 : ℝ) / ((P2 * y / A) * (1 / 2)) = 2 * (A / (P2 * y)) := by
        field_simp [hA_pos.ne', hP2_pos.ne', hy_pos.ne']
      linarith
    calc
      (B / (P2 * y)) * ((1 : ℝ) / invVal s w w.length y)
          ≤ ((w.length : ℝ) / x) * (2 * (A / (P2 * y))) :=
            mul_le_mul hB_small hinv_le (by positivity) (by positivity)
      _ = (2 * (w.length : ℝ) / x) * (A / (P2 * y)) := by ring

/-- **Lemma 1.1(3) (Exact-to-ideal total-variation bound):**
    Replacing exact inverse values `v_i` by ideal products `g_i` changes the harmonic-weighted
    endpoint law on `ZMod (stageQ x)` by at most `C * (stageK x)^6 / (x * Z)` in `L^1`
    (for every `x ≥ 2` with `stageK x ≥ 1`). -/
theorem exact_to_ideal_tv_bound (x z_minus z_plus Z : ℝ) (hx : 2 ≤ x)
    (hK1 : 1 ≤ stageK x) (hZ : 0 < Z) :
    (∑ y ∈ Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x),
      ((1 : ℝ) / (y : ℝ)) *
        l1Dist (exactMeasure x z_minus z_plus Z ((y : ℝ) / x))
               (idealMeasure x z_minus z_plus Z ((y : ℝ) / x))) ≤
    (1200 : ℝ) * ((stageK x : ℝ) ^ 6) / (x * Z) := by
  have hx_pos : 0 < x := by linarith
  set K := stageK x
  -- Construct the finite set of boundary centers `w₀ * D / 2^i` (`w₀ ∈ {x, z_minus, z_plus}`, `1 ≤ i ≤ K`, `D = 3^a 5^b 7^c`)
  let centerSet : Finset ℝ :=
    (({x, z_minus, z_plus} : Finset ℝ) ×ˢ
      (Finset.Icc 1 K ×ˢ (Finset.range (2 * K + 1) ×ˢ (Finset.range (K + 1) ×ˢ Finset.range (K + 1))))).image
      (fun p => p.1 * ((3 ^ p.2.2.1 * 5 ^ p.2.2.2.1 * 7 ^ p.2.2.2.2 : ℕ) : ℝ) / (2 : ℝ) ^ p.2.1)
  have hcenter_card : (centerSet.card : ℝ) ≤ 36 * (K : ℝ) ^ 4 := by
    have h1 : centerSet.card ≤
        ({x, z_minus, z_plus} : Finset ℝ).card *
        ((Finset.Icc 1 K).card * ((2 * K + 1) * ((K + 1) * (K + 1)))) := by
      refine Finset.card_image_le.trans ?_
      simp only [Finset.card_product, Finset.card_range]
      exact le_rfl
    have h3 : ({x, z_minus, z_plus} : Finset ℝ).card ≤ 3 := by
      calc ({x, z_minus, z_plus} : Finset ℝ).card
          ≤ ({z_minus, z_plus} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({z_plus} : Finset ℝ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    have hIcc : (Finset.Icc 1 K).card = K := by simp
    rw [hIcc] at h1
    have hnat : centerSet.card ≤ 3 * (K * ((2 * K + 1) * ((K + 1) * (K + 1)))) :=
      h1.trans (Nat.mul_le_mul_right _ h3)
    have hcast : (centerSet.card : ℝ) ≤
        3 * ((K : ℝ) * ((2 * (K : ℝ) + 1) * (((K : ℝ) + 1) * ((K : ℝ) + 1)))) := by
      exact_mod_cast hnat
    have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have h12 : (2 * (K : ℝ) + 1) * (((K : ℝ) + 1) * ((K : ℝ) + 1)) ≤ 12 * (K : ℝ) ^ 3 := by
      have ha : 2 * (K : ℝ) + 1 ≤ 3 * (K : ℝ) := by linarith
      have hb : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by linarith
      have hsq : ((K : ℝ) + 1) * ((K : ℝ) + 1) ≤ (2 * (K : ℝ)) * (2 * (K : ℝ)) :=
        mul_le_mul hb hb (by positivity) (by positivity)
      have hcube := mul_le_mul ha hsq (by positivity) (by positivity)
      linarith
    have hmulK : (K : ℝ) * ((2 * (K : ℝ) + 1) * (((K : ℝ) + 1) * ((K : ℝ) + 1))) ≤
        (K : ℝ) * (12 * (K : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left h12 (by positivity)
    linarith
  let badY : Finset ℕ :=
    (Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x)).filter
      (fun y => ∃ c ∈ centerSet, c < (y : ℝ) ∧ (y : ℝ) ≤ c + (K : ℝ))
  -- Every integer `y ∈ (x/2, x]` outside `badY` has identical exact and ideal measures
  have hagree : ∀ y ∈ Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x),
      y ∉ badY →
      exactMeasure x z_minus z_plus Z ((y : ℝ) / x) =
      idealMeasure x z_minus z_plus Z ((y : ℝ) / x) := by
    intro y hy hnot
    have hyI := Finset.mem_Ioc.mp hy
    have hy_gt : x / 2 < (y : ℝ) := by
      have : (Nat.floor (x / 2) : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hyI.1
      linarith [Nat.lt_floor_add_one (x / 2)]
    have hy_le : (y : ℝ) ≤ x := by
      have : (y : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hyI.2
      exact this.trans (Nat.floor_le hx_pos.le)
    have hxy : x * ((y : ℝ) / x) = (y : ℝ) := mul_div_cancel₀ (y : ℝ) hx_pos.ne'
    have hno_c : ∀ c ∈ centerSet, ¬ (c < (y : ℝ) ∧ (y : ℝ) ≤ c + (K : ℝ)) := by
      intro c hc hmem
      exact hnot (Finset.mem_filter.mpr ⟨hy, ⟨c, hc, hmem⟩⟩)
    have hcenter_mem : ∀ (w₀ : ℝ), w₀ ∈ ({x, z_minus, z_plus} : Finset ℝ) →
        ∀ (i : ℕ), 1 ≤ i → i ≤ K → ∀ (s' : Fin 5) (l : List Bool), l.length = i →
        w₀ * ((wordAff s' l).2.1 : ℝ) / (2 : ℝ) ^ i ∈ centerSet := by
      intro w₀ hw₀ i hi1 hiK s' l hlen
      have hsm := wordAff_A_isSmooth357 s' l
      have hfac := wordAff_A_factorization_le s' l
      rw [Finset.mem_image]
      refine ⟨(w₀, (i, ((wordAff s' l).2.1.factorization 3,
          ((wordAff s' l).2.1.factorization 5, (wordAff s' l).2.1.factorization 7)))), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
        exact ⟨hw₀, ⟨⟨hi1, hiK⟩, ⟨by omega, ⟨by omega, by omega⟩⟩⟩⟩
      · dsimp; rw [← isSmooth357_eq_pow_prod hsm]
    -- Show `exactAdmits ↔ idealAdmits` for every `n ∈ Icc 1 K`, `s`, `w`
    have hiff_adm : ∀ n ∈ Finset.Icc 1 K, ∀ (s : Fin 5) (w : Fin n → Bool),
        exactAdmits x z_minus z_plus s (List.ofFn w) ((y : ℝ) / x) ↔
        idealAdmits x z_minus z_plus s (List.ofFn w) ((y : ℝ) / x) := by
      intro n hn s w
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hnK := (Finset.mem_Icc.mp hn).2
      set l := List.ofFn w
      have hllen : l.length = n := List.length_ofFn
      have hfull_eq : wordAff (wordAff s (List.drop n l)).1 (List.take n l) = wordAff s l := by
        rw [← hllen, List.drop_length, List.take_length]; simp [wordAff]
      unfold exactAdmits idealAdmits
      rw [hxy, hllen]
      constructor
      · rintro ⟨hbar, hlo, hhi⟩
        have hbar_id : ∀ i ∈ Finset.Icc 1 n, x < idealVal s l i (y : ℝ) :=
          fun i hi => lt_of_lt_of_le (hbar i hi) (invVal_le_idealVal s l i (y : ℝ))
        have hlo_id : z_minus < idealVal s l n (y : ℝ) :=
          lt_of_lt_of_le hlo (invVal_le_idealVal s l n (y : ℝ))
        have hhi_id : idealVal s l n (y : ℝ) ≤ z_plus := by
          by_contra hgt
          push Not at hgt
          have hbar_lt : ∀ m ∈ Finset.Ico 1 n, x < idealVal s l m (y : ℝ) := fun m hm =>
            hbar_id m (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩)
          have hB := wordAff_B_div_two_pow_le_of_ideal_barrier s l x (y : ℝ) hx_pos hy_gt n
            hllen.ge hbar_lt
          rw [hfull_eq] at hB
          have hB_leK : ((wordAff s l).2.2 : ℝ) / (2 : ℝ) ^ n ≤ (K : ℝ) := by
            have hyx : (y : ℝ) / x ≤ 1 := (div_le_one hx_pos).mpr hy_le
            have hnKR : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hnK
            nlinarith
          have hA_pos : (0 : ℝ) < ((wordAff s l).2.1 : ℝ) := by exact_mod_cast wordAff_A_pos s l
          have hc_lt : z_plus * ((wordAff s l).2.1 : ℝ) / (2 : ℝ) ^ n < (y : ℝ) := by
            unfold idealVal at hgt; rw [hfull_eq] at hgt
            rw [lt_div_iff₀ hA_pos] at hgt
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]; linarith
          have hy_le_c : (y : ℝ) ≤ z_plus * ((wordAff s l).2.1 : ℝ) / (2 : ℝ) ^ n + (K : ℝ) := by
            unfold invVal at hhi; rw [hfull_eq] at hhi
            rw [div_le_iff₀ hA_pos] at hhi
            have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
            have h1 : (y : ℝ) ≤ (z_plus * ((wordAff s l).2.1 : ℝ) + ((wordAff s l).2.2 : ℝ)) / (2 : ℝ) ^ n := by
              rw [le_div_iff₀ h2p]; linarith
            rw [add_div] at h1; linarith
          exact hno_c (z_plus * ((wordAff s l).2.1 : ℝ) / (2 : ℝ) ^ n)
            (hcenter_mem z_plus (by simp) n hn1 hnK s l hllen) ⟨hc_lt, hy_le_c⟩
        exact ⟨hbar_id, hlo_id, hhi_id⟩
      · rintro ⟨hbar_id, hlo_id, hhi_id⟩
        have hbar_ex : ∀ i ∈ Finset.Icc 1 n, x < invVal s l i (y : ℝ) := by
          intro i hi
          by_contra hle
          push Not at hle
          have hi1 := (Finset.mem_Icc.mp hi).1
          have hin := (Finset.mem_Icc.mp hi).2
          have hbar_lt : ∀ m ∈ Finset.Ico 1 i, x < idealVal s l m (y : ℝ) := fun m hm =>
            hbar_id m (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, by
              have := (Finset.mem_Ico.mp hm).2; omega⟩)
          have hB := wordAff_B_div_two_pow_le_of_ideal_barrier s l x (y : ℝ) hx_pos hy_gt i
            (by omega) hbar_lt
          set s' := (wordAff s (List.drop i l)).1
          set ti := List.take i l
          have hB_leK : ((wordAff s' ti).2.2 : ℝ) / (2 : ℝ) ^ i ≤ (K : ℝ) := by
            have hyx : (y : ℝ) / x ≤ 1 := (div_le_one hx_pos).mpr hy_le
            have hiKR : (i : ℝ) ≤ (K : ℝ) := by exact_mod_cast (hin.trans hnK)
            nlinarith
          have hA_pos : (0 : ℝ) < ((wordAff s' ti).2.1 : ℝ) := by exact_mod_cast wordAff_A_pos s' ti
          have hc_lt : x * ((wordAff s' ti).2.1 : ℝ) / (2 : ℝ) ^ i < (y : ℝ) := by
            have hid := hbar_id i hi
            unfold idealVal at hid
            rw [lt_div_iff₀ hA_pos] at hid
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ i)]; linarith
          have hy_le_c : (y : ℝ) ≤ x * ((wordAff s' ti).2.1 : ℝ) / (2 : ℝ) ^ i + (K : ℝ) := by
            unfold invVal at hle
            rw [div_le_iff₀ hA_pos] at hle
            have h2p : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
            have h1 : (y : ℝ) ≤ (x * ((wordAff s' ti).2.1 : ℝ) + ((wordAff s' ti).2.2 : ℝ)) / (2 : ℝ) ^ i := by
              rw [le_div_iff₀ h2p]; linarith
            rw [add_div] at h1; linarith
          exact hno_c (x * ((wordAff s' ti).2.1 : ℝ) / (2 : ℝ) ^ i)
            (hcenter_mem x (by simp) i hi1 (hin.trans hnK) s' ti (List.length_take_of_le (by omega)))
            ⟨hc_lt, hy_le_c⟩
        have hlo_ex : z_minus < invVal s l n (y : ℝ) := by
          by_contra hle
          push Not at hle
          have hbar_lt : ∀ m ∈ Finset.Ico 1 n, x < idealVal s l m (y : ℝ) := fun m hm =>
            hbar_id m (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩)
          have hB := wordAff_B_div_two_pow_le_of_ideal_barrier s l x (y : ℝ) hx_pos hy_gt n
            hllen.ge hbar_lt
          rw [hfull_eq] at hB
          have hB_leK : ((wordAff s l).2.2 : ℝ) / (2 : ℝ) ^ n ≤ (K : ℝ) := by
            have hyx : (y : ℝ) / x ≤ 1 := (div_le_one hx_pos).mpr hy_le
            have hnKR : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hnK
            nlinarith
          have hA_pos : (0 : ℝ) < ((wordAff s l).2.1 : ℝ) := by exact_mod_cast wordAff_A_pos s l
          have hc_lt : z_minus * ((wordAff s l).2.1 : ℝ) / (2 : ℝ) ^ n < (y : ℝ) := by
            unfold idealVal at hlo_id; rw [hfull_eq] at hlo_id
            rw [lt_div_iff₀ hA_pos] at hlo_id
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]; linarith
          have hy_le_c : (y : ℝ) ≤ z_minus * ((wordAff s l).2.1 : ℝ) / (2 : ℝ) ^ n + (K : ℝ) := by
            unfold invVal at hle; rw [hfull_eq] at hle
            rw [div_le_iff₀ hA_pos] at hle
            have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
            have h1 : (y : ℝ) ≤ (z_minus * ((wordAff s l).2.1 : ℝ) + ((wordAff s l).2.2 : ℝ)) / (2 : ℝ) ^ n := by
              rw [le_div_iff₀ h2p]; linarith
            rw [add_div] at h1; linarith
          exact hno_c (z_minus * ((wordAff s l).2.1 : ℝ) / (2 : ℝ) ^ n)
            (hcenter_mem z_minus (by simp) n hn1 hnK s l hllen) ⟨hc_lt, hy_le_c⟩
        exact ⟨hbar_ex, hlo_ex, (invVal_le_idealVal s l n (y : ℝ)).trans hhi_id⟩
    funext a
    unfold exactMeasure idealMeasure
    congr 1
    apply Finset.sum_congr rfl; intro n hn
    unfold exactAgeMeasure idealAgeMeasure
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro w _
    have hiff := hiff_adm n hn s w
    by_cases h : exactAdmits x z_minus z_plus s (List.ofFn w) ((y : ℝ) / x)
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  -- Pointwise L1 bound on `badY`: `l1Dist ≤ 2 * K / Z`
  have hl1_pt : ∀ u : ℝ,
      l1Dist (exactMeasure x z_minus z_plus Z u) (idealMeasure x z_minus z_plus Z u) ≤
        2 * (K : ℝ) / Z := by
    open Classical in
    intro u
    have hmass : ∀ (P : (n : ℕ) → Fin 5 → (Fin n → Bool) → Prop),
        (∑ a : ZMod (stageQ x),
          |(1 / Z) * ∑ n ∈ Finset.Icc 1 K, ∑ s : Fin 5, ∑ w : Fin n → Bool,
            if P n s w then
              ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) *
                wordResDist (stageQ x) n s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a
            else 0|) ≤ (K : ℝ) / Z := by
      intro P
      have hnn : ∀ a : ZMod (stageQ x),
          0 ≤ (1 / Z) * ∑ n ∈ Finset.Icc 1 K, ∑ s : Fin 5, ∑ w : Fin n → Bool,
            if P n s w then
              ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) *
                wordResDist (stageQ x) n s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a
            else 0 := by
        intro a
        apply mul_nonneg (by positivity)
        apply Finset.sum_nonneg; intro n _
        apply Finset.sum_nonneg; intro s _
        apply Finset.sum_nonneg; intro w _
        split_ifs
        · exact mul_nonneg (by positivity) (wordResDist_nonneg _ _ _ _ _ _)
        · exact le_rfl
      simp_rw [abs_of_nonneg (hnn _)]
      rw [← Finset.mul_sum]
      calc
        (1 / Z) * ∑ a : ZMod (stageQ x), ∑ n ∈ Finset.Icc 1 K, ∑ s : Fin 5, ∑ w : Fin n → Bool,
            (if P n s w then
              ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) *
                wordResDist (stageQ x) n s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a
            else 0)
            = (1 / Z) * ∑ n ∈ Finset.Icc 1 K, ∑ s : Fin 5, ∑ w : Fin n → Bool,
                if P n s w then ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) else 0 := by
              congr 1
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro n _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro s _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro w _
              split_ifs
              · rw [← Finset.mul_sum, wordResDist_sum_eq_one (five_dvd_stageQ x), mul_one]
              · simp
        _ ≤ (1 / Z) * ∑ n ∈ Finset.Icc 1 K, ∑ _s : Fin 5, ∑ _w : Fin n → Bool,
              ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Finset.sum_le_sum; intro n _
              apply Finset.sum_le_sum; intro s _
              apply Finset.sum_le_sum; intro w _
              split_ifs
              · exact le_rfl
              · positivity
        _ = (K : ℝ) / Z := by
              have hinner : ∀ n ∈ Finset.Icc 1 K,
                  (∑ _s : Fin 5, ∑ _w : Fin n → Bool, ((1 : ℝ) / (5 * (2 : ℝ) ^ n))) = 1 := by
                intro n _
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
                  Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
                push_cast; field_simp
              rw [Finset.sum_congr rfl hinner]
              simp [Nat.card_Icc]; ring
    have htri := l1Dist_triangle (exactMeasure x z_minus z_plus Z u) (fun _ => 0)
      (idealMeasure x z_minus z_plus Z u)
    have h1 : l1Dist (exactMeasure x z_minus z_plus Z u) (fun _ => 0) ≤ (K : ℝ) / Z := by
      unfold l1Dist exactMeasure exactAgeMeasure
      simpa only [sub_zero] using hmass (fun n s w => exactAdmits x z_minus z_plus s (List.ofFn w) u)
    have h2 : l1Dist (fun _ => 0) (idealMeasure x z_minus z_plus Z u) ≤ (K : ℝ) / Z := by
      rw [l1Dist_comm]
      unfold l1Dist idealMeasure idealAgeMeasure
      simpa only [sub_zero] using hmass (fun n s w => idealAdmits x z_minus z_plus s (List.ofFn w) u)
    have hsum : (K : ℝ) / Z + (K : ℝ) / Z = 2 * (K : ℝ) / Z := by ring
    linarith
  -- Cardinality of `badY`: each center `c` covers at most `K + 2` integers in `(c, c + K]`
  have hbadY_card : (badY.card : ℝ) ≤ 108 * (K : ℝ) ^ 5 := by
    have hsub : badY ⊆ centerSet.biUnion (fun c =>
        if 0 ≤ c then Finset.Ioc (Nat.floor c) (Nat.floor c + K + 1)
        else Finset.Icc 0 (K + 1)) := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨_, c, hc, hlt, hle⟩
      refine Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩
      split_ifs with hc0
      · rw [Finset.mem_Ioc]
        have h1 : Nat.floor c < y := by
          have : (Nat.floor c : ℝ) < (y : ℝ) := lt_of_le_of_lt (Nat.floor_le hc0) hlt
          exact_mod_cast this
        have h2 : y ≤ Nat.floor c + K + 1 := by
          have : (y : ℝ) < (Nat.floor c : ℝ) + 1 + (K : ℝ) := by linarith [Nat.lt_floor_add_one c]
          have : (y : ℝ) < ((Nat.floor c + K + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact Nat.le_of_lt (by exact_mod_cast this)
        exact ⟨h1, h2⟩
      · rw [Finset.mem_Icc]
        have : (y : ℝ) ≤ (K : ℝ) := by linarith
        have : y ≤ K := by exact_mod_cast this
        omega
    have hcard_each : ∀ c ∈ centerSet,
        (if 0 ≤ c then Finset.Ioc (Nat.floor c) (Nat.floor c + K + 1)
         else Finset.Icc 0 (K + 1)).card ≤ K + 2 := by
      intro c _
      split_ifs
      · rw [Nat.card_Ioc]; omega
      · simp
    have hnat : badY.card ≤ centerSet.card * (K + 2) :=
      (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le.trans
          ((Finset.sum_le_sum hcard_each).trans (by simp)))
    have hcast : (badY.card : ℝ) ≤ (centerSet.card : ℝ) * ((K : ℝ) + 2) := by exact_mod_cast hnat
    have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hmul := mul_le_mul hcenter_card (by linarith : (K : ℝ) + 2 ≤ 3 * (K : ℝ)) (by positivity) (by positivity)
    calc (badY.card : ℝ) ≤ (centerSet.card : ℝ) * ((K : ℝ) + 2) := hcast
      _ ≤ (36 * (K : ℝ) ^ 4) * (3 * (K : ℝ)) := hmul
      _ = 108 * (K : ℝ) ^ 5 := by ring
  have hsum_final :
      (∑ y ∈ Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x),
        ((1 : ℝ) / (y : ℝ)) *
          l1Dist (exactMeasure x z_minus z_plus Z ((y : ℝ) / x))
                 (idealMeasure x z_minus z_plus Z ((y : ℝ) / x))) =
      ∑ y ∈ badY,
        ((1 : ℝ) / (y : ℝ)) *
          l1Dist (exactMeasure x z_minus z_plus Z ((y : ℝ) / x))
                 (idealMeasure x z_minus z_plus Z ((y : ℝ) / x)) := by
    have hbad_sub : badY ⊆ Finset.Ioc (Nat.floor (x / 2)) (Nat.floor x) :=
      Finset.filter_subset _ _
    rw [← Finset.sum_subset hbad_sub]
    intro y hy hnot
    rw [hagree y hy hnot]
    unfold l1Dist
    simp
  rw [hsum_final]
  calc
    (∑ y ∈ badY, ((1 : ℝ) / (y : ℝ)) *
        l1Dist (exactMeasure x z_minus z_plus Z ((y : ℝ) / x))
               (idealMeasure x z_minus z_plus Z ((y : ℝ) / x)))
        ≤ ∑ _y ∈ badY, (2 / x) * (2 * (K : ℝ) / Z) := by
          apply Finset.sum_le_sum; intro y hy
          have hyI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
          have hy_gt : x / 2 < (y : ℝ) := by
            have : (Nat.floor (x / 2) : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hyI.1
            linarith [Nat.lt_floor_add_one (x / 2)]
          have h1y : (1 : ℝ) / (y : ℝ) ≤ 2 / x := by
            rw [div_le_div_iff₀ (by linarith) hx_pos]; linarith
          exact mul_le_mul h1y (hl1_pt ((y : ℝ) / x)) (l1Dist_nonneg _ _) (by positivity)
    _ = (badY.card : ℝ) * ((2 / x) * (2 * (K : ℝ) / Z)) := by simp
    _ ≤ (108 * (K : ℝ) ^ 5) * ((2 / x) * (2 * (K : ℝ) / Z)) :=
          mul_le_mul_of_nonneg_right hbadY_card (by positivity)
    _ = 432 * (K : ℝ) ^ 6 / (x * Z) := by ring
    _ ≤ 1200 * (K : ℝ) ^ 6 / (x * Z) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num : (432 : ℝ) ≤ 1200) (pow_nonneg (Nat.cast_nonneg K) 6))
            (by positivity)

/-! ## 3. Finite Abelian Parseval on `ZMod q` & Direct Bridge to `Stage2Fourier` -/

/-- Additive Fourier transform on `ZMod q`. -/
noncomputable def zmodFourier (q : ℕ) [NeZero q] (f : ZMod q → ℂ) (ξ : ZMod q) : ℂ :=
  ∑ a : ZMod q, f a * eChar (((ξ.val * a.val : ℕ) : ℝ) / (q : ℝ))

lemma eChar_conj (t : ℝ) : starRingEnd ℂ (eChar t) = eChar (-t) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I, map_mul, map_ofNat]

lemma zmod_char_orthog (q : ℕ) [NeZero q] (a b : ZMod q) :
    (∑ ξ : ZMod q,
      eChar (((ξ.val * a.val : ℕ) : ℝ) / (q : ℝ)) *
      starRingEnd ℂ (eChar (((ξ.val * b.val : ℕ) : ℝ) / (q : ℝ)))) =
    if a = b then (q : ℂ) else 0 := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  set step : ℝ := ((a.val : ℤ) - (b.val : ℤ) : ℝ) / (q : ℝ)
  set r : ℂ := eChar step
  have hterm : ∀ ξ : ZMod q,
      eChar (((ξ.val * a.val : ℕ) : ℝ) / (q : ℝ)) *
        starRingEnd ℂ (eChar (((ξ.val * b.val : ℕ) : ℝ) / (q : ℝ))) = r ^ ξ.val := by
    intro ξ
    rw [eChar_conj, ← eChar_mul_eq_add, ← eChar_nat_mul]
    congr 1
    dsimp [step]
    push_cast
    field_simp [hqR]
    ring
  simp_rw [hterm]
  have hsum_range : (∑ ξ : ZMod q, r ^ ξ.val) = ∑ k ∈ Finset.range q, r ^ k := by
    let e : Fin q ≃ ZMod q := {
      toFun := fun k => (k.1 : ZMod q)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun k => by ext; exact ZMod.val_natCast_of_lt k.isLt
      right_inv := fun z => ZMod.natCast_zmod_val z
    }
    rw [← Equiv.sum_comp e]
    trans (∑ k : Fin q, r ^ k.1)
    · apply Finset.sum_congr rfl; intro k _
      have hval : (e k).val = k.1 := ZMod.val_natCast_of_lt k.isLt
      rw [hval]
    · exact Fin.sum_univ_eq_sum_range (fun k => r ^ k) q
  rw [hsum_range]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hr1 : r = 1 := by
      dsimp [r, step, eChar]; simp
    simp [hr1]
  · simp only [hab, ↓reduceIte]
    have hr_ne : r ≠ 1 := by
      intro hr1
      dsimp [r, eChar] at hr1
      rw [Complex.exp_eq_one_iff] at hr1
      rcases hr1 with ⟨k, hk⟩
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne') Complex.I_ne_zero
      have hstep_C : (step : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi_ne
        calc (2 * Real.pi * Complex.I : ℂ) * (step : ℂ)
              = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
      have hstep_R : step = (k : ℝ) := by exact_mod_cast hstep_C
      have hmul_R : ((a.val : ℤ) - (b.val : ℤ) : ℝ) = (k : ℝ) * (q : ℝ) :=
        (div_eq_iff hqR).mp hstep_R
      have hmul_Z : (a.val : ℤ) - (b.val : ℤ) = k * (q : ℤ) := by exact_mod_cast hmul_R
      have hlt_a : (a.val : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr a.val_lt
      have hlt_b : (b.val : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr b.val_lt
      have hk0 : k = 0 := by nlinarith
      subst hk0
      have hv : a.val = b.val := by omega
      exact hab (ZMod.val_injective q hv)
    have hrq : r ^ q = 1 := by
      dsimp [r]
      rw [← eChar_nat_mul]
      have hmul : (q : ℝ) * step = ((a.val : ℤ) - (b.val : ℤ) : ℝ) := by
        dsimp [step]; field_simp [hqR]
      rw [hmul]
      have h0 : ((a.val : ℤ) - (b.val : ℤ) : ℝ) = 0 + (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [h0, eChar_add_int]; unfold eChar; simp
    rw [geom_sum_eq hr_ne q, hrq, sub_self, zero_div]

/-- Finite abelian Parseval identity on `ZMod q`. -/
theorem zmod_parseval (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    (∑ ξ : ZMod q, ‖zmodFourier q f ξ‖ ^ 2) = (q : ℝ) * ∑ a : ZMod q, ‖f a‖ ^ 2 := by
  have hC :
      (((∑ ξ : ZMod q, ‖zmodFourier q f ξ‖ ^ 2 : ℝ)) : ℂ) =
      (((q : ℝ) * ∑ a : ZMod q, ‖f a‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
      intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    push_cast
    simp_rw [hnorm]
    calc
      (∑ ξ : ZMod q, zmodFourier q f ξ * starRingEnd ℂ (zmodFourier q f ξ))
          = ∑ ξ : ZMod q, ∑ a : ZMod q, ∑ b : ZMod q,
              (f a * starRingEnd ℂ (f b)) *
                (eChar (((ξ.val * a.val : ℕ) : ℝ) / (q : ℝ)) *
                  starRingEnd ℂ (eChar (((ξ.val * b.val : ℕ) : ℝ) / (q : ℝ)))) := by
            apply Finset.sum_congr rfl; intro ξ _
            unfold zmodFourier
            rw [map_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            rw [map_mul]; ring
      _ = ∑ a : ZMod q, ∑ b : ZMod q,
            (f a * starRingEnd ℂ (f b)) *
              (∑ ξ : ZMod q,
                eChar (((ξ.val * a.val : ℕ) : ℝ) / (q : ℝ)) *
                  starRingEnd ℂ (eChar (((ξ.val * b.val : ℕ) : ℝ) / (q : ℝ)))) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro b _
            rw [← Finset.mul_sum]
      _ = ∑ a : ZMod q, ∑ b : ZMod q, (f a * starRingEnd ℂ (f b)) * (if a = b then (q : ℂ) else 0) := by
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            rw [zmod_char_orthog]
      _ = (q : ℂ) * ∑ a : ZMod q, f a * starRingEnd ℂ (f a) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_eq_single a]
            · simp [mul_comm]
            · intro b _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ a) h
  exact_mod_cast hC

/-- Fourier transform of `uniformLift (modMarginal μ)` preserves frequencies factoring through
    `ZMod q₀` (`(q / q₀) ∣ ξ.val`) and kills all other frequencies identically. -/
theorem zmodFourier_uniformLift_modMarginal {q₀ q : ℕ} [NeZero q₀] [NeZero q]
    (hdvd : q₀ ∣ q) (μ : ZMod q → ℝ) (ξ : ZMod q) :
    zmodFourier q (fun a => (uniformLift hdvd (modMarginal hdvd μ) a : ℂ)) ξ =
      if (q / q₀) ∣ ξ.val then zmodFourier q (fun a => (μ a : ℂ)) ξ else 0 := by
  have hq₀_pos : 0 < q₀ := Nat.pos_of_ne_zero (NeZero.ne q₀)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set m := q / q₀
  have hm_eq : q₀ * m = q := Nat.mul_div_cancel' hdvd
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, mul_zero] at hm_eq
    omega
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hq₀R : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀_pos.ne'
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hfiber_sum : ∀ a₀ : ZMod q₀,
      (∑ a ∈ Finset.univ.filter (fun a : ZMod q => ZMod.castHom hdvd (ZMod q₀) a = a₀),
          eChar (((ξ.val * a.val : ℕ) : ℝ) / (q : ℝ))) =
      if m ∣ ξ.val then (m : ℂ) * eChar (((ξ.val * a₀.val : ℕ) : ℝ) / (q : ℝ)) else 0 := by
    intro a₀
    let f : Fin m → ZMod q := fun t => ((a₀.val + q₀ * t.1 : ℕ) : ZMod q)
    have hfinj : Function.Injective f := by
      intro t₁ t₂ h
      have hlt1 : a₀.val + q₀ * t₁.1 < q := by have := a₀.val_lt; have := t₁.isLt; nlinarith
      have hlt2 : a₀.val + q₀ * t₂.1 < q := by have := a₀.val_lt; have := t₂.isLt; nlinarith
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      ext; exact Nat.eq_of_mul_eq_mul_left hq₀_pos (by omega)
    have himg : Finset.univ.image f =
        Finset.univ.filter (fun a : ZMod q => ZMod.castHom hdvd (ZMod q₀) a = a₀) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨t, rfl⟩
        dsimp [f]
        rw [ZMod.cast_natCast hdvd, Nat.cast_add, Nat.cast_mul,
          ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
      · intro ha
        have hmod : a.val % q₀ = a₀.val := by
          have h1 : ((a.val : ℕ) : ZMod q₀) = a₀ := by
            have := congrArg (ZMod.castHom hdvd (ZMod q₀)) (ZMod.natCast_zmod_val a).symm
            rw [map_natCast] at this
            exact this.symm.trans ha
          have h2 := congrArg ZMod.val h1; rwa [ZMod.val_natCast] at h2
        have ht_lt : a.val / q₀ < m := Nat.div_lt_of_lt_mul (by rw [hm_eq]; exact a.val_lt)
        refine ⟨⟨a.val / q₀, ht_lt⟩, ?_⟩
        dsimp [f]; rw [← hmod, add_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]
    rw [← himg, Finset.sum_image (fun x _ y _ h => hfinj h)]
    set r : ℂ := eChar ((ξ.val : ℝ) / (m : ℝ))
    have hterm : ∀ t : Fin m,
        eChar (((ξ.val * (f t).val : ℕ) : ℝ) / (q : ℝ)) =
          eChar (((ξ.val * a₀.val : ℕ) : ℝ) / (q : ℝ)) * r ^ t.1 := by
      intro t
      have hlt : a₀.val + q₀ * t.1 < q := by have := a₀.val_lt; have := t.isLt; nlinarith
      have hv : (f t).val = a₀.val + q₀ * t.1 := ZMod.val_natCast_of_lt hlt
      rw [hv, ← eChar_nat_mul, ← eChar_mul_eq_add]
      congr 1
      have hq_cast : (q : ℝ) = (q₀ : ℝ) * (m : ℝ) := by exact_mod_cast hm_eq.symm
      push_cast; rw [hq_cast]; field_simp [hq₀R, hmR]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => r ^ k) m]
    by_cases hm_dvd : m ∣ ξ.val
    · simp only [hm_dvd, ↓reduceIte]
      rcases hm_dvd with ⟨c, hc⟩
      have hr1 : r = 1 := by
        dsimp [r]
        have h1 : (ξ.val : ℝ) / (m : ℝ) = 0 + ((c : ℤ) : ℝ) := by
          rw [hc]; push_cast; field_simp [hmR]; ring
        rw [h1, eChar_add_int]; unfold eChar; simp
      simp [hr1, mul_comm]
    · simp only [hm_dvd, ↓reduceIte]
      have hr_ne : r ≠ 1 := by
        intro hr1
        dsimp [r, eChar] at hr1
        rw [Complex.exp_eq_one_iff] at hr1
        rcases hr1 with ⟨k, hk⟩
        have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
          mul_ne_zero (by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne') Complex.I_ne_zero
        have hC : (((ξ.val : ℝ) / (m : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
          apply mul_left_cancel₀ hpi_ne
          calc (2 * Real.pi * Complex.I : ℂ) * (((ξ.val : ℝ) / (m : ℝ) : ℝ) : ℂ)
                = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
        have hR : (ξ.val : ℝ) / (m : ℝ) = (k : ℝ) := by exact_mod_cast hC
        have hZ : (ξ.val : ℤ) = k * (m : ℤ) := by
          have : (ξ.val : ℝ) = (k : ℝ) * (m : ℝ) := (div_eq_iff hmR).mp hR
          exact_mod_cast this
        exact hm_dvd ⟨k.natAbs, by
          have h := congrArg Int.natAbs hZ
          rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at h
          exact h⟩
      have hrm : r ^ m = 1 := by
        dsimp [r]; rw [← eChar_nat_mul]
        have h1 : (m : ℝ) * ((ξ.val : ℝ) / (m : ℝ)) = 0 + ((ξ.val : ℤ) : ℝ) := by
          push_cast; field_simp [hmR]; ring
        rw [h1, eChar_add_int]; unfold eChar; simp
      rw [geom_sum_eq hr_ne m, hrm, sub_self, zero_div, mul_zero]
  unfold zmodFourier
  rw [← Finset.sum_fiberwise_of_maps_to (g := ZMod.castHom hdvd (ZMod q₀))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hrew_lhs :
      (∑ a₀ : ZMod q₀,
        ∑ a ∈ Finset.univ.filter (fun a : ZMod q => ZMod.castHom hdvd (ZMod q₀) a = a₀),
          (uniformLift hdvd (modMarginal hdvd μ) a : ℂ) *
            eChar (((ξ.val * a.val : ℕ) : ℝ) / (q : ℝ))) =
      ∑ a₀ : ZMod q₀,
        ((((q₀ : ℝ) / (q : ℝ)) * modMarginal hdvd μ a₀ : ℝ) : ℂ) *
          (∑ a ∈ Finset.univ.filter (fun a : ZMod q => ZMod.castHom hdvd (ZMod q₀) a = a₀),
            eChar (((ξ.val * a.val : ℕ) : ℝ) / (q : ℝ))) := by
    apply Finset.sum_congr rfl; intro a₀ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a ha
    unfold uniformLift
    rw [(Finset.mem_filter.mp ha).2]
  rw [hrew_lhs]
  simp_rw [hfiber_sum]
  by_cases hm_dvd : m ∣ ξ.val
  · simp only [hm_dvd, ↓reduceIte]
    rw [← Finset.sum_fiberwise_of_maps_to (g := ZMod.castHom hdvd (ZMod q₀))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro a₀ _
    have hq_cast : (q : ℂ) = (q₀ : ℂ) * (m : ℂ) := by exact_mod_cast hm_eq.symm
    have hcancel : (((q₀ : ℝ) / (q : ℝ) : ℝ) : ℂ) * (m : ℂ) = 1 := by
      push_cast; rw [hq_cast]
      have hq₀C : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀_pos.ne'
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hq₀C, hmC]
    have hconst_char : ∀ a ∈ Finset.univ.filter (fun a : ZMod q => ZMod.castHom hdvd (ZMod q₀) a = a₀),
        eChar (((ξ.val * a.val : ℕ) : ℝ) / (q : ℝ)) =
        eChar (((ξ.val * a₀.val : ℕ) : ℝ) / (q : ℝ)) := by
      intro a ha
      have hcast := (Finset.mem_filter.mp ha).2
      have hmod : a.val % q₀ = a₀.val := by
        have h1 : ((a.val : ℕ) : ZMod q₀) = a₀ := by
          have := congrArg (ZMod.castHom hdvd (ZMod q₀)) (ZMod.natCast_zmod_val a).symm
          rw [map_natCast] at this
          exact this.symm.trans hcast
        have h2 := congrArg ZMod.val h1; rwa [ZMod.val_natCast] at h2
      have hq0_dvd : q₀ ∣ (a.val - a₀.val) := by
        have hle : a₀.val ≤ a.val := by rw [← hmod]; exact Nat.mod_le _ _
        refine ⟨a.val / q₀, ?_⟩
        have := Nat.div_add_mod a.val q₀; omega
      rcases hm_dvd with ⟨c, hc⟩
      rcases hq0_dvd with ⟨d, hd⟩
      have hle : a₀.val ≤ a.val := by rw [← hmod]; exact Nat.mod_le _ _
      have hsub : ((ξ.val * a.val : ℕ) : ℝ) / (q : ℝ) =
          ((ξ.val * a₀.val : ℕ) : ℝ) / (q : ℝ) + ((c * d : ℤ) : ℝ) := by
        have ha_eq : a.val = a₀.val + q₀ * d := by omega
        have hqR_eq : (q : ℝ) = (q₀ : ℝ) * (m : ℝ) := by exact_mod_cast hm_eq.symm
        rw [ha_eq, hc, hqR_eq]
        push_cast; field_simp [hq₀R, hmR]
      rw [hsub, eChar_add_int]
    calc
      ((((q₀ : ℝ) / (q : ℝ)) * modMarginal hdvd μ a₀ : ℝ) : ℂ) *
          ((m : ℂ) * eChar (((ξ.val * a₀.val : ℕ) : ℝ) / (q : ℝ)))
          = ((((q₀ : ℝ) / (q : ℝ) : ℝ) : ℂ) * (m : ℂ)) *
              ((modMarginal hdvd μ a₀ : ℂ) * eChar (((ξ.val * a₀.val : ℕ) : ℝ) / (q : ℝ))) := by
            push_cast; ring
      _ = (modMarginal hdvd μ a₀ : ℂ) * eChar (((ξ.val * a₀.val : ℕ) : ℝ) / (q : ℝ)) := by
            rw [hcancel, one_mul]
      _ = ∑ a ∈ Finset.univ.filter (fun a : ZMod q => ZMod.castHom hdvd (ZMod q₀) a = a₀),
            (μ a : ℂ) * eChar (((ξ.val * a.val : ℕ) : ℝ) / (q : ℝ)) := by
            unfold modMarginal
            rw [← Finset.sum_filter, Complex.ofReal_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro a ha
            rw [hconst_char a ha]
  · simp [hm_dvd]

/-- `L^1 ≤ √q * L^2 = (∑_{ξ discarded} ‖μ̂ ξ‖^2)^{1/2}` bound for replacing `μ` by the uniform lift
    of its `q₀`-marginal. -/
theorem l1Dist_uniformLift_modMarginal_le_fourier {q₀ q : ℕ} [NeZero q₀] [NeZero q]
    (hdvd : q₀ ∣ q) (μ : ZMod q → ℝ) :
    l1Dist μ (uniformLift hdvd (modMarginal hdvd μ)) ≤
      Real.sqrt (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod q => ¬ ((q / q₀) ∣ ξ.val)),
        ‖zmodFourier q (fun a => (μ a : ℂ)) ξ‖ ^ 2) := by
  let f : ZMod q → ℝ := fun a => μ a - uniformLift hdvd (modMarginal hdvd μ) a
  have hcs : (∑ a : ZMod q, |f a|) ^ 2 ≤ (q : ℝ) * ∑ a : ZMod q, (f a) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q))
      (fun _ => (1 : ℝ)) (fun a => |f a|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, sq_abs] at h1
    exact h1
  have hpars := zmod_parseval q (fun a => (f a : ℂ))
  have hnorm_f : ∀ a : ZMod q, ‖(f a : ℂ)‖ ^ 2 = (f a) ^ 2 := by
    intro a; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_f] at hpars
  have hfour_f : ∀ ξ : ZMod q,
      zmodFourier q (fun a => (f a : ℂ)) ξ =
      if (q / q₀) ∣ ξ.val then 0 else zmodFourier q (fun a => (μ a : ℂ)) ξ := by
    intro ξ
    have hlin : zmodFourier q (fun a => (f a : ℂ)) ξ =
        zmodFourier q (fun a => (μ a : ℂ)) ξ -
        zmodFourier q (fun a => (uniformLift hdvd (modMarginal hdvd μ) a : ℂ)) ξ := by
      unfold zmodFourier f
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _; push_cast; ring
    rw [hlin, zmodFourier_uniformLift_modMarginal hdvd μ ξ]
    split_ifs <;> simp
  have hsum_eq :
      (∑ ξ : ZMod q, ‖zmodFourier q (fun a => (f a : ℂ)) ξ‖ ^ 2) =
      ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod q => ¬ ((q / q₀) ∣ ξ.val)),
        ‖zmodFourier q (fun a => (μ a : ℂ)) ξ‖ ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro ξ _
    rw [hfour_f ξ]
    split_ifs <;> simp
  have hsq : (l1Dist μ (uniformLift hdvd (modMarginal hdvd μ))) ^ 2 ≤
      ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod q => ¬ ((q / q₀) ∣ ξ.val)),
        ‖zmodFourier q (fun a => (μ a : ℂ)) ξ‖ ^ 2 := by
    calc
      (l1Dist μ (uniformLift hdvd (modMarginal hdvd μ))) ^ 2
          = (∑ a : ZMod q, |f a|) ^ 2 := rfl
      _ ≤ (q : ℝ) * ∑ a : ZMod q, (f a) ^ 2 := hcs
      _ = ∑ ξ : ZMod q, ‖zmodFourier q (fun a => (f a : ℂ)) ξ‖ ^ 2 := hpars.symm
      _ = ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod q => ¬ ((q / q₀) ∣ ξ.val)),
            ‖zmodFourier q (fun a => (μ a : ℂ)) ξ‖ ^ 2 := hsum_eq
  calc
    l1Dist μ (uniformLift hdvd (modMarginal hdvd μ))
        = Real.sqrt ((l1Dist μ (uniformLift hdvd (modMarginal hdvd μ))) ^ 2) :=
          (Real.sqrt_sq (l1Dist_nonneg _ _)).symm
    _ ≤ Real.sqrt (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod q => ¬ ((q / q₀) ∣ ξ.val)),
          ‖zmodFourier q (fun a => (μ a : ℂ)) ξ‖ ^ 2) := Real.sqrt_le_sqrt hsq

/-- Finite Minkowski triangle inequality in `ℓ^2`. -/
lemma l2_triangle_sum {ι κ : Type*} [DecidableEq ι] (S : Finset ι) (T : Finset κ) (g : ι → κ → ℂ) :
    Real.sqrt (∑ x ∈ T, ‖∑ m ∈ S, g m x‖ ^ 2) ≤
      ∑ m ∈ S, Real.sqrt (∑ x ∈ T, ‖g m x‖ ^ 2) := by
  have htwo : ∀ (u v : κ → ℂ),
      Real.sqrt (∑ x ∈ T, ‖u x + v x‖ ^ 2) ≤
        Real.sqrt (∑ x ∈ T, ‖u x‖ ^ 2) + Real.sqrt (∑ x ∈ T, ‖v x‖ ^ 2) := by
    intro u v
    have hu_nn : 0 ≤ ∑ x ∈ T, ‖u x‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
    have hv_nn : 0 ≤ ∑ x ∈ T, ‖v x‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
    have hcs : (∑ x ∈ T, ‖u x‖ * ‖v x‖) ≤
        Real.sqrt (∑ x ∈ T, ‖u x‖ ^ 2) * Real.sqrt (∑ x ∈ T, ‖v x‖ ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq T (fun x => ‖u x‖) (fun x => ‖v x‖)
      have hnn : 0 ≤ ∑ x ∈ T, ‖u x‖ * ‖v x‖ := Finset.sum_nonneg (fun _ _ => by positivity)
      rw [← Real.sqrt_mul hu_nn, ← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hsq
    have hsq_le : (∑ x ∈ T, ‖u x + v x‖ ^ 2) ≤
        (Real.sqrt (∑ x ∈ T, ‖u x‖ ^ 2) + Real.sqrt (∑ x ∈ T, ‖v x‖ ^ 2)) ^ 2 := by
      calc
        (∑ x ∈ T, ‖u x + v x‖ ^ 2)
            ≤ ∑ x ∈ T, (‖u x‖ + ‖v x‖) ^ 2 :=
              Finset.sum_le_sum (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)
        _ = (∑ x ∈ T, ‖u x‖ ^ 2) + 2 * (∑ x ∈ T, ‖u x‖ * ‖v x‖) + (∑ x ∈ T, ‖v x‖ ^ 2) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro x _; ring
        _ ≤ (∑ x ∈ T, ‖u x‖ ^ 2) +
              2 * (Real.sqrt (∑ x ∈ T, ‖u x‖ ^ 2) * Real.sqrt (∑ x ∈ T, ‖v x‖ ^ 2)) +
              (∑ x ∈ T, ‖v x‖ ^ 2) := by linarith
        _ = (Real.sqrt (∑ x ∈ T, ‖u x‖ ^ 2) + Real.sqrt (∑ x ∈ T, ‖v x‖ ^ 2)) ^ 2 := by
              rw [add_sq, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]; ring
    calc
      Real.sqrt (∑ x ∈ T, ‖u x + v x‖ ^ 2)
          ≤ Real.sqrt ((Real.sqrt (∑ x ∈ T, ‖u x‖ ^ 2) + Real.sqrt (∑ x ∈ T, ‖v x‖ ^ 2)) ^ 2) :=
            Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (∑ x ∈ T, ‖u x‖ ^ 2) + Real.sqrt (∑ x ∈ T, ‖v x‖ ^ 2) :=
            Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (htwo (g a) (fun x => ∑ m ∈ S, g m x)).trans (add_le_add le_rfl ih)

/-- Exact Fourier transform of `wordResDist q n s D B` as a finite Haar average over `Fin (q / 5)`. -/
theorem wordResDist_fourier_eq {q : ℕ} [NeZero q] (n : ℕ)
    (s : Fin 5) (D B : ℕ) (ξ : ZMod q) :
    zmodFourier q (fun a => (wordResDist q n s D B a : ℂ)) ξ =
      ((1 : ℂ) / ((q / 5 : ℕ) : ℂ)) *
        ∑ W : Fin (q / 5),
          eChar ((((ξ.val : ℤ) * inv2PowMod q n *
            ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ℝ) / (q : ℝ)) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let g : Fin (q / 5) → ZMod q := fun W =>
    ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q)
  unfold zmodFourier wordResDist
  have hrew :
      (∑ a : ZMod q,
        ((((1 : ℝ) / ((q / 5 : ℕ) : ℝ)) *
          ((Finset.univ.filter fun W : Fin (q / 5) => g W = a).card : ℝ) : ℝ) : ℂ) *
          eChar (((ξ.val * a.val : ℕ) : ℝ) / (q : ℝ))) =
      ((1 : ℂ) / ((q / 5 : ℕ) : ℂ)) *
        ∑ a : ZMod q, ∑ W ∈ Finset.univ.filter (fun W : Fin (q / 5) => g W = a),
          eChar (((ξ.val * (g W).val : ℕ) : ℝ) / (q : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    have hsum_const :
        (∑ W ∈ Finset.univ.filter (fun W : Fin (q / 5) => g W = a),
          eChar (((ξ.val * (g W).val : ℕ) : ℝ) / (q : ℝ))) =
        ((Finset.univ.filter (fun W : Fin (q / 5) => g W = a)).card : ℂ) *
          eChar (((ξ.val * a.val : ℕ) : ℝ) / (q : ℝ)) := by
      calc
        _ = ∑ _W ∈ Finset.univ.filter (fun W : Fin (q / 5) => g W = a),
              eChar (((ξ.val * a.val : ℕ) : ℝ) / (q : ℝ)) :=
            Finset.sum_congr rfl (fun W hW => by rw [(Finset.mem_filter.mp hW).2])
        _ = _ := by simp
    rw [hsum_const]; push_cast; ring
  rw [hrew, Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  congr 1
  apply Finset.sum_congr rfl; intro W _
  have hmod : ((ξ.val * (g W).val : ℕ) : ℤ) ≡
      (ξ.val : ℤ) * inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) [ZMOD (q : ℤ)] := by
    have hg : (((g W).val : ℤ) : ZMod q) =
        ((inv2PowMod q n * ((D : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ZMod q) := by
      dsimp [g]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hg_mod := (ZMod.intCast_eq_intCast_iff _ _ q).mp hg
    have hmul := hg_mod.mul_left (ξ.val : ℤ)
    simpa [mul_assoc] using hmul
  have hcast : (((ξ.val * (g W).val : ℕ) : ℝ) / (q : ℝ)) =
      ((((ξ.val * (g W).val : ℕ) : ℤ) : ℝ) / (q : ℝ)) := by push_cast; rfl
  rw [hcast]
  exact eChar_div_congr hq_pos hmod

/-- Exact bridge from a single-word Fourier transform on `ZMod q` (`5 ∣ q`, `Odd q`) under word
    splitting `w = w_new ++ w_old` (lengths `k` and `m`) to `Stage2Fourier.haarCharAvg`:
    reduces the older-edges character to primitive conductor `q_eff = C / gcd(C, 5)` and frequency
    `ξ_eff = (5 / gcd(C, 5)) * ξ_red` with `Nat.Coprime ξ_eff.natAbs q_eff`. -/
theorem wordResDist_split_fourier {q : ℕ} [NeZero q] (hq : Odd q) (h5 : 5 ∣ q)
    (k m : ℕ) (s₀ : Fin 5) (w_new : List Bool) (w_old : List Bool)
    (hm : w_old.length = m) (ξ : ZMod q) :
    let s_k := (wordAff s₀ w_old).1
    let A_old := (wordAff s₀ w_old).2.1
    let B_old := (wordAff s₀ w_old).2.2
    let D := (wordAff s_k w_new).2.1
    let B_new := (wordAff s_k w_new).2.2
    let ξ₁ : ℤ := (ξ.val : ℤ) * inv2PowMod q k * (D : ℤ)
    let g := Nat.gcd ξ₁.natAbs q
    let C := q / g
    let g5 := Nat.gcd C 5
    let q_eff := C / g5
    let ξ_eff : ℤ := ((5 / g5 : ℕ) : ℤ) * (ξ₁ / (g : ℤ))
    zmodFourier q
        (fun a => (wordResDist q (k + m) s₀ (wordAff s₀ (w_new ++ w_old)).2.1
          (wordAff s₀ (w_new ++ w_old)).2.2 a : ℂ)) ξ =
      eChar ((((ξ.val : ℤ) * inv2PowMod q k * (B_new : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
        haarCharAvg m q_eff ξ_eff s₀ A_old B_old := by
  intro s_k A_old B_old D B_new ξ₁ g C g5 q_eff ξ_eff
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right _ _
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_q hq_pos
  have hC_pos : 0 < C := Nat.div_pos (Nat.le_of_dvd hq_pos hg_dvd_q) hg_pos
  have hCg_eq : C * g = q := Nat.div_mul_cancel hg_dvd_q
  have hg5_dvd_C : g5 ∣ C := Nat.gcd_dvd_left _ _
  have hg5_dvd_5 : g5 ∣ 5 := Nat.gcd_dvd_right _ _
  have hg5_pos : 0 < g5 := Nat.pos_of_dvd_of_pos hg5_dvd_5 (by omega)
  have hqeff_pos : 0 < q_eff := Nat.div_pos (Nat.le_of_dvd hC_pos hg5_dvd_C) hg5_pos
  have hqeff_mul : q_eff * g5 = C := Nat.div_mul_cancel hg5_dvd_C
  have h5_mul : (5 / g5) * g5 = 5 := Nat.div_mul_cancel hg5_dvd_5
  have h5qeff_dvd_q : 5 * q_eff ∣ q := by
    have h5_or : g5 = 1 ∨ g5 = 5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hg5_dvd_5
    rcases h5_or with h1 | h5e
    · have hcop5C : Nat.Coprime C 5 := h1
      have hC_dvd_q : C ∣ q := ⟨g, hCg_eq.symm⟩
      have h5C_dvd_q : 5 * C ∣ q := hcop5C.symm.mul_dvd_of_dvd_of_dvd h5 hC_dvd_q
      have hqe : q_eff = C := by dsimp [q_eff]; rw [h1, Nat.div_one]
      rw [hqe]; exact h5C_dvd_q
    · have h5qe : 5 * q_eff = C := by rw [← h5e, mul_comm]; exact hqeff_mul
      rw [h5qe]; exact ⟨g, hCg_eq.symm⟩
  have hqeff_dvd_q5 : q_eff ∣ q / 5 := by
    rcases h5qeff_dvd_q with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have : q = 5 * (q_eff * t) := by rw [ht]; ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hinv_add := inv2PowMod_add_modEq hq k m
  have hinv_red : inv2PowMod q m ≡ inv2PowMod (5 * q_eff) m [ZMOD ((5 * q_eff : ℕ) : ℤ)] :=
    inv2PowMod_modEq_of_dvd hq h5qeff_dvd_q m
  have hξ₁_dvd : (g : ℤ) ∣ ξ₁ := by
    have hg_nat : g ∣ ξ₁.natAbs := Nat.gcd_dvd_left _ _
    exact Int.ofNat_dvd_left.mpr hg_nat
  have hξ₁_eq : ξ₁ = (g : ℤ) * (ξ₁ / (g : ℤ)) := (Int.mul_ediv_cancel' hξ₁_dvd).symm
  -- Show each term in `wordResDist_fourier_eq` equals `e(ξ * inv2^k * B_new / q) * e(ξ_eff * inv2_{5*q_eff}^m * (A_old * (s₀ + 5 W) + B_old) / (5 * q_eff))`
  rw [wordResDist_fourier_eq (k + m) s₀ _ _ ξ]
  have happA := (wordAff_append s₀ w_new w_old).2
  have happB := wordAff_append_B s₀ w_new w_old
  rw [hm] at happB
  have hterm : ∀ W : Fin (q / 5),
      eChar ((((ξ.val : ℤ) * inv2PowMod q (k + m) *
        (((wordAff s₀ (w_new ++ w_old)).2.1 : ℤ) * ((s₀.1 : ℤ) + 5 * (W.1 : ℤ)) +
          ((wordAff s₀ (w_new ++ w_old)).2.2 : ℤ)) : ℤ) : ℝ) / (q : ℝ)) =
      eChar ((((ξ.val : ℤ) * inv2PowMod q k * (B_new : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
      eChar (((ξ_eff * inv2PowMod (5 * q_eff) m *
        ((A_old : ℤ) * ((s₀.1 : ℤ) + 5 * ((W.1 % q_eff : ℕ) : ℤ)) + (B_old : ℤ)) : ℤ) : ℝ) /
        (5 * (q_eff : ℝ))) := by
    intro W
    -- Step 1: rewrite `A_total`, `B_total` and `inv2PowMod q (k + m)` mod `q`
    have hmod1 :
        (ξ.val : ℤ) * inv2PowMod q (k + m) *
          (((wordAff s₀ (w_new ++ w_old)).2.1 : ℤ) * ((s₀.1 : ℤ) + 5 * (W.1 : ℤ)) +
            ((wordAff s₀ (w_new ++ w_old)).2.2 : ℤ)) ≡
        (ξ.val : ℤ) * inv2PowMod q k * (B_new : ℤ) +
          ξ₁ * inv2PowMod q m * ((A_old : ℤ) * ((s₀.1 : ℤ) + 5 * (W.1 : ℤ)) + (B_old : ℤ)) [ZMOD (q : ℤ)] := by
      rw [happA, happB]
      have hmul1 :
          (ξ.val : ℤ) * inv2PowMod q (k + m) *
            (((D * A_old : ℕ) : ℤ) * ((s₀.1 : ℤ) + 5 * (W.1 : ℤ)) +
              ((D * B_old + 2 ^ m * B_new : ℕ) : ℤ)) ≡
          (ξ.val : ℤ) * (inv2PowMod q k * inv2PowMod q m) *
            (((D * A_old : ℕ) : ℤ) * ((s₀.1 : ℤ) + 5 * (W.1 : ℤ)) +
              ((D * B_old + 2 ^ m * B_new : ℕ) : ℤ)) [ZMOD (q : ℤ)] :=
        ((Int.ModEq.refl _).mul hinv_add).mul (Int.ModEq.refl _)
      have h2inv := two_pow_mul_inv2PowMod_modEq hq m
      have hmul2 :
          (ξ.val : ℤ) * inv2PowMod q k * (B_new : ℤ) * ((2 ^ m : ℤ) * inv2PowMod q m) ≡
          (ξ.val : ℤ) * inv2PowMod q k * (B_new : ℤ) * 1 [ZMOD (q : ℤ)] :=
        (Int.ModEq.refl _).mul h2inv
      rw [mul_one] at hmul2
      have hrew :
          (ξ.val : ℤ) * (inv2PowMod q k * inv2PowMod q m) *
            (((D * A_old : ℕ) : ℤ) * ((s₀.1 : ℤ) + 5 * (W.1 : ℤ)) +
              ((D * B_old + 2 ^ m * B_new : ℕ) : ℤ)) =
          (ξ.val : ℤ) * inv2PowMod q k * (B_new : ℤ) * ((2 ^ m : ℤ) * inv2PowMod q m) +
            ξ₁ * inv2PowMod q m * ((A_old : ℤ) * ((s₀.1 : ℤ) + 5 * (W.1 : ℤ)) + (B_old : ℤ)) := by
        dsimp [ξ₁, D, A_old, B_old, B_new, s_k]; ring
      rw [hrew] at hmul1
      exact hmul1.trans (hmul2.add (Int.ModEq.refl _))
    rw [eChar_div_congr hq_pos hmod1]
    have hsplit_add :
        (((ξ.val : ℤ) * inv2PowMod q k * (B_new : ℤ) +
          ξ₁ * inv2PowMod q m * ((A_old : ℤ) * ((s₀.1 : ℤ) + 5 * (W.1 : ℤ)) + (B_old : ℤ)) : ℤ) : ℝ) / (q : ℝ) =
        (((ξ.val : ℤ) * inv2PowMod q k * (B_new : ℤ) : ℤ) : ℝ) / (q : ℝ) +
        (((ξ₁ * inv2PowMod q m * ((A_old : ℤ) * ((s₀.1 : ℤ) + 5 * (W.1 : ℤ)) + (B_old : ℤ)) : ℤ) : ℝ) / (q : ℝ)) := by
      push_cast; rw [add_div]
    rw [hsplit_add, eChar_mul_eq_add]
    congr 1
    -- Step 2: simplify `ξ₁ / q = ξ_eff / (5 * q_eff)` and reduce `inv2PowMod q m` and `W` mod `5 * q_eff`
    have hfrac :
        (((ξ₁ * inv2PowMod q m * ((A_old : ℤ) * ((s₀.1 : ℤ) + 5 * (W.1 : ℤ)) + (B_old : ℤ)) : ℤ) : ℝ) / (q : ℝ)) =
        (((ξ_eff * inv2PowMod q m * ((A_old : ℤ) * ((s₀.1 : ℤ) + 5 * (W.1 : ℤ)) + (B_old : ℤ)) : ℤ) : ℝ) /
          ((5 * q_eff : ℕ) : ℝ)) := by
      have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hg5R : (g5 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg5_pos.ne'
      have hqR : (q : ℝ) = (C : ℝ) * (g : ℝ) := by exact_mod_cast hCg_eq.symm
      have hCR : (C : ℝ) = (q_eff : ℝ) * (g5 : ℝ) := by exact_mod_cast hqeff_mul.symm
      have h5R : ((5 / g5 : ℕ) : ℝ) * (g5 : ℝ) = 5 := by exact_mod_cast h5_mul
      have hξR : (ξ₁ : ℝ) = (g : ℝ) * ((ξ₁ / (g : ℤ) : ℤ) : ℝ) := by exact_mod_cast hξ₁_eq
      dsimp only [ξ_eff]
      simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
      rw [hξR, hqR, hCR]
      have hqeR : (q_eff : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqeff_pos.ne'
      have h5div : ((5 / g5 : ℕ) : ℝ) = 5 / (g5 : ℝ) := by
        field_simp [hg5R]; linarith
      rw [h5div]
      field_simp [hgR, hg5R, hqeR]
    rw [hfrac]
    have hmod2 :
        ξ_eff * inv2PowMod q m * ((A_old : ℤ) * ((s₀.1 : ℤ) + 5 * (W.1 : ℤ)) + (B_old : ℤ)) ≡
        ξ_eff * inv2PowMod (5 * q_eff) m *
          ((A_old : ℤ) * ((s₀.1 : ℤ) + 5 * ((W.1 % q_eff : ℕ) : ℤ)) + (B_old : ℤ))
          [ZMOD ((5 * q_eff : ℕ) : ℤ)] := by
      have hWmod : (W.1 : ℤ) ≡ ((W.1 % q_eff : ℕ) : ℤ) [ZMOD (q_eff : ℤ)] :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq W.1 q_eff).symm
      have h5W : 5 * (W.1 : ℤ) ≡ 5 * ((W.1 % q_eff : ℕ) : ℤ) [ZMOD ((5 * q_eff : ℕ) : ℤ)] := by
        rcases Int.modEq_iff_dvd.mp hWmod with ⟨k, hk⟩
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact Int.modEq_iff_dvd.mpr ⟨k, by linarith⟩
      have hlin : (A_old : ℤ) * ((s₀.1 : ℤ) + 5 * (W.1 : ℤ)) + (B_old : ℤ) ≡
          (A_old : ℤ) * ((s₀.1 : ℤ) + 5 * ((W.1 % q_eff : ℕ) : ℤ)) + (B_old : ℤ)
          [ZMOD ((5 * q_eff : ℕ) : ℤ)] :=
        (((Int.ModEq.refl (s₀.1 : ℤ)).add h5W).mul_left (A_old : ℤ)).add (Int.ModEq.refl (B_old : ℤ))
      exact ((Int.ModEq.refl ξ_eff).mul hinv_red).mul hlin
    have h5qe_pos : 0 < 5 * q_eff := by positivity
    have hec := eChar_div_congr h5qe_pos hmod2
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hec
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  -- Average over `W : Fin (q / 5)` collapses via `q_eff ∣ q / 5` to exact average over `Fin q_eff`!
  rcases hqeff_dvd_q5 with ⟨t, ht⟩
  have ht_pos : 0 < t := by
    have hq5_pos : 0 < q / 5 := by
      rcases h5 with ⟨r, hr⟩
      rw [hr, Nat.mul_div_cancel_left _ (by omega)]
      omega
    by_contra h0
    have ht0 : t = 0 := Nat.eq_zero_of_not_pos h0
    rw [ht0, mul_zero] at ht
    omega
  let e : Fin q_eff × Fin t ≃ Fin (q / 5) := {
    toFun := fun p => ⟨p.1.1 + q_eff * p.2.1, by rw [ht]; have := p.1.isLt; have := p.2.isLt; nlinarith⟩
    invFun := fun W => (⟨W.1 % q_eff, Nat.mod_lt _ hqeff_pos⟩,
      ⟨W.1 / q_eff, Nat.div_lt_of_lt_mul (by rw [← ht]; exact W.isLt)⟩)
    left_inv := fun p => by
      rcases p with ⟨w₀, j⟩
      apply Prod.ext <;> ext <;> dsimp
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w₀.isLt]
      · rw [Nat.add_mul_div_left _ _ hqeff_pos, Nat.div_eq_of_lt w₀.isLt, zero_add]
    right_inv := fun W => by
      ext; dsimp; rw [add_comm]; exact Nat.div_add_mod W.1 q_eff
  }
  have havg :
      ((1 : ℂ) / ((q / 5 : ℕ) : ℂ)) *
        (∑ W : Fin (q / 5),
          eChar (((ξ_eff * inv2PowMod (5 * q_eff) m *
            ((A_old : ℤ) * ((s₀.1 : ℤ) + 5 * ((W.1 % q_eff : ℕ) : ℤ)) + (B_old : ℤ)) : ℤ) : ℝ) /
            (5 * (q_eff : ℝ)))) =
      haarCharAvg m q_eff ξ_eff s₀ A_old B_old := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hmod_e : ∀ (w₀ : Fin q_eff) (j : Fin t), (e (w₀, j)).1 % q_eff = w₀.1 := by
      intro w₀ j; dsimp [e]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w₀.isLt]
    simp_rw [hmod_e]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [ht]
    unfold haarCharAvg
    push_cast
    have hqeC : (q_eff : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqeff_pos.ne'
    have htC : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
    field_simp [hqeC, htC]
  rw [← havg]
  ring

/-- Coprimality and lower bound on the reduced conductor `q_eff = C / gcd(C, 5)` for any discarded
    frequency `ξ : ZMod q` (`¬ ((q / cutModStep qStar q) ∣ ξ.val)`) and any restricted newest-`k`
    product `D` (`∀ p ∈ {3, 5, 7}, v_p(D) ≤ (m_p + 1/2000) * k`). -/
theorem discarded_freq_conductor_lb {qStar q : ℕ} [NeZero q]
    (hq : IsSmooth357 q) (D : ℕ) (hD_pos : 0 < D)
    (hD_vp : ∀ p : ℕ, p = 3 ∨ p = 5 ∨ p = 7 →
      (D.factorization p : ℝ) ≤ (primeMean p + 1 / 2000) * (ceilLog2 q : ℝ))
    (ξ : ZMod q) (hdisc : ¬ ((q / cutModStep qStar q) ∣ ξ.val)) :
    let k := ceilLog2 q
    let ξ₁ : ℤ := (ξ.val : ℤ) * inv2PowMod q k * (D : ℤ)
    let g := Nat.gcd ξ₁.natAbs q
    let C := q / g
    let g5 := Nat.gcd C 5
    let q_eff := C / g5
    let ξ_eff : ℤ := ((5 / g5 : ℕ) : ℤ) * (ξ₁ / (g : ℤ))
    Odd q_eff ∧ Nat.Coprime ξ_eff.natAbs q_eff ∧ 3 ^ (k / 2000) ≤ 5 * q_eff := by
  intro k ξ₁ g C g5 q_eff ξ_eff
  have hq_odd : Odd q := by
    by_contra hev
    have h2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.not_odd_iff_even.mp hev))
    have := hq.2 2 Nat.prime_two h2; omega
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right _ _
  have hC_dvd_q : C ∣ q := Nat.div_dvd_of_dvd hg_dvd_q
  have hg5_dvd_C : g5 ∣ C := Nat.gcd_dvd_left _ _
  have hg5_dvd_5 : g5 ∣ 5 := Nat.gcd_dvd_right _ _
  have hqeff_dvd_C : q_eff ∣ C := Nat.div_dvd_of_dvd hg5_dvd_C
  have hqeff_odd : Odd q_eff := hq_odd.of_dvd_nat (dvd_trans hqeff_dvd_C hC_dvd_q)
  have hq_pos : 0 < q := hq.1
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_q hq_pos
  have hC_pos : 0 < C := Nat.div_pos (Nat.le_of_dvd hq_pos hg_dvd_q) hg_pos
  -- Coprimality of `ξ_eff.natAbs` and `q_eff`
  have hcop_red : Nat.Coprime (ξ₁ / (g : ℤ)).natAbs C := by
    have hnat_div : (ξ₁ / (g : ℤ)).natAbs = ξ₁.natAbs / g := by
      have hdvd : (g : ℤ) ∣ ξ₁ := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
      have h1 : ((ξ₁ / (g : ℤ)).natAbs) * g = ξ₁.natAbs := by
        have := congrArg Int.natAbs (Int.ediv_mul_cancel hdvd)
        simpa [Int.natAbs_mul] using this
      exact Nat.eq_of_mul_eq_mul_right hg_pos (h1.trans (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm)
    rw [hnat_div]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_eff : Nat.Coprime ξ_eff.natAbs q_eff := by
    dsimp only [ξ_eff]
    rw [Int.natAbs_mul]
    have h5abs : (((5 / g5 : ℕ) : ℤ)).natAbs = 5 / g5 := Int.natAbs_natCast (5 / g5)
    rw [h5abs]
    have h1 : Nat.Coprime (ξ₁ / (g : ℤ)).natAbs q_eff := hcop_red.coprime_dvd_right hqeff_dvd_C
    have h2 : Nat.Coprime (5 / g5) q_eff := by
      have h5_or : g5 = 1 ∨ g5 = 5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hg5_dvd_5
      rcases h5_or with h1g | h5g
      · rw [h1g, Nat.div_one]
        have hqe : q_eff = C := by dsimp [q_eff]; rw [h1g, Nat.div_one]
        rw [hqe]; exact (show Nat.Coprime C 5 from h1g).symm
      · rw [h5g, Nat.div_self (by omega)]
        exact Nat.coprime_one_left _
    exact h2.mul_left h1
  -- Prime valuation witness: find `p ∈ {3, 5, 7}` with `v_p(ξ.val) < v_p(q) - v_p(q₀)`
  have hξ_ne : ξ.val ≠ 0 := by
    intro h0; rw [h0] at hdisc; exact hdisc (dvd_zero _)
  set q₀ := cutModStep qStar q
  have hq₀_dvd : q₀ ∣ q := cutModStep_dvd hq
  have hq₀_sm : IsSmooth357 q₀ := cutModStep_isSmooth357 qStar q
  have hquot_sm : IsSmooth357 (q / q₀) := by
    have hpos : 0 < q / q₀ := Nat.div_pos (Nat.le_of_dvd hq_pos hq₀_dvd) hq₀_sm.1
    exact ⟨hpos, fun p hp hd => hq.2 p hp (dvd_trans hd (Nat.div_dvd_of_dvd hq₀_dvd))⟩
  have hex_p : ∃ p : ℕ, (p = 3 ∨ p = 5 ∨ p = 7) ∧
      ξ.val.factorization p + q₀.factorization p < q.factorization p := by
    by_contra hall
    push Not at hall
    have hle_all : ∀ p : ℕ, (q / q₀).factorization p ≤ ξ.val.factorization p := by
      intro p
      by_cases hp : p = 3 ∨ p = 5 ∨ p = 7
      · have hfac_div : (q / q₀).factorization p = q.factorization p - q₀.factorization p := by
          have hmul : q₀ * (q / q₀) = q := Nat.mul_div_cancel' hq₀_dvd
          have h1 := congrArg (fun n => n.factorization p) hmul
          rw [Nat.factorization_mul hq₀_sm.1.ne' hquot_sm.1.ne', Finsupp.add_apply] at h1
          omega
        have := hall p hp
        omega
      · have h0 : (q / q₀).factorization p = 0 := by
          by_cases hpr : p.Prime
          · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hp (hquot_sm.2 p hpr hd))
          · exact Nat.factorization_eq_zero_of_not_prime _ hpr
        omega
    exact hdisc ((Nat.factorization_le_iff_dvd hquot_sm.1.ne' hξ_ne).mp hle_all)
  rcases hex_p with ⟨p, hp, hvp_lt⟩
  have hp_prime : p.Prime := by rcases hp with rfl | rfl | rfl <;> decide
  -- At this prime `p`, `v_p(q₀) < v_p(q)` forces `v_p(q₀) ≥ decCutE_p k ≥ (m_p + 1/1000) * k`
  have hvp_q0_ge : (primeMean p + 1 / 1000 : ℝ) * (k : ℝ) ≤ (q₀.factorization p : ℝ) := by
    have hfac_q0 := cutModStep_factorization qStar q p hp
    have hlt_q0 : q₀.factorization p < q.factorization p := by omega
    have hq0_eq : q₀.factorization p = max (qStar.factorization p)
        (if p = 3 then decCutE3 k else if p = 5 then decCutE5 k else decCutE7 k) := by
      rw [hfac_q0] at hlt_q0 ⊢
      exact min_eq_right (by omega)
    have hge_cut : (if p = 3 then decCutE3 k else if p = 5 then decCutE5 k else decCutE7 k) ≤
        q₀.factorization p := by rw [hq0_eq]; exact le_max_right _ _
    have hcut_ge : (primeMean p + 1 / 1000 : ℝ) * (k : ℝ) ≤
        ((if p = 3 then decCutE3 k else if p = 5 then decCutE5 k else decCutE7 k : ℕ) : ℝ) := by
      rcases hp with rfl | rfl | rfl
      · simp [primeMean, decCutE3]
        have h1 : 803 * k ≤ 3000 * ((803 * k + 2999) / 3000) := by omega
        have h1R : (803 : ℝ) * (k : ℝ) ≤ 3000 * (((803 * k + 2999) / 3000 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      · simp [primeMean, decCutE5]
        have h1 : 503 * k ≤ 3000 * ((503 * k + 2999) / 3000) := by omega
        have h1R : (503 : ℝ) * (k : ℝ) ≤ 3000 * (((503 * k + 2999) / 3000 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      · simp [primeMean, decCutE7]
        have h1 : 103 * k ≤ 3000 * ((103 * k + 2999) / 3000) := by omega
        have h1R : (103 : ℝ) * (k : ℝ) ≤ 3000 * (((103 * k + 2999) / 3000 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
    exact hcut_ge.trans (by exact_mod_cast hge_cut)
  -- Check `p ∤ (inv2PowMod q k).natAbs`, so `v_p(ξ₁.natAbs) = v_p(ξ.val) + v_p(D)`
  have hinv_cop : Nat.Coprime (inv2PowMod q k).natAbs q := by
    have h1 := two_pow_mul_inv2PowMod_modEq hq_odd k
    rcases Int.modEq_iff_dvd.mp h1.symm with ⟨t, ht⟩
    have hbez : (2 ^ k : ℤ) * inv2PowMod q k - (q : ℤ) * t = 1 := by linarith
    refine Nat.coprime_of_dvd (fun r hr hr1 hr2 => ?_)
    have hr_dvd1 : (r : ℤ) ∣ inv2PowMod q k := Int.ofNat_dvd_left.mpr hr1
    have hr_dvd2 : (r : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hr2
    have hr_one : (r : ℤ) ∣ 1 := by
      rw [← hbez]
      exact dvd_sub (dvd_mul_of_dvd_right hr_dvd1 _) (dvd_mul_of_dvd_left hr_dvd2 t)
    have : r ∣ 1 := Int.natCast_dvd_natCast.mp hr_one
    exact hr.not_dvd_one this
  have hinv_ne : (inv2PowMod q k).natAbs ≠ 0 := by
    intro h0
    rw [h0, Nat.coprime_zero_left] at hinv_cop
    have : q = 1 := hinv_cop
    have : q.factorization p = 0 := by rw [this]; simp
    omega
  have hinv_vp0 : (inv2PowMod q k).natAbs.factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hpq' : p ∣ q := (hp_prime.dvd_iff_one_le_factorization hq_pos.ne').mpr (by omega)
    exact hp_prime.not_dvd_one (hinv_cop.gcd_eq_one ▸ Nat.dvd_gcd hd hpq')
  have hξ₁_ne : ξ₁.natAbs ≠ 0 := by
    dsimp [ξ₁]
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact mul_ne_zero (mul_ne_zero hξ_ne hinv_ne) hD_pos.ne'
  have hvp_ξ₁ : ξ₁.natAbs.factorization p = ξ.val.factorization p + D.factorization p := by
    dsimp [ξ₁]
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      Nat.factorization_mul (mul_ne_zero hξ_ne hinv_ne) hD_pos.ne',
      Nat.factorization_mul hξ_ne hinv_ne, Finsupp.add_apply, Finsupp.add_apply, hinv_vp0, add_zero]
  -- Now bound `v_p(C) = v_p(q) - v_p(g) ≥ v_p(q) - v_p(ξ₁) ≥ k / 2000`
  have hvp_C : k / 2000 ≤ C.factorization p := by
    have hmul : C * g = q := Nat.div_mul_cancel hg_dvd_q
    have hC_fac : C.factorization p + g.factorization p = q.factorization p := by
      have h1 := congrArg (fun n => n.factorization p) hmul
      rwa [Nat.factorization_mul hC_pos.ne' hg_pos.ne', Finsupp.add_apply] at h1
    have hg_le : g.factorization p ≤ ξ₁.natAbs.factorization p :=
      (Nat.factorization_le_iff_dvd hg_pos.ne' hξ₁_ne).mpr (Nat.gcd_dvd_left _ _) p
    have hD_bound := hD_vp p hp
    have hdiffR : (k : ℝ) / 2000 ≤ ((q.factorization p : ℝ) - (ξ.val.factorization p : ℝ) - (D.factorization p : ℝ)) := by
      have h1 : (ξ.val.factorization p : ℝ) + (q₀.factorization p : ℝ) + 1 ≤ (q.factorization p : ℝ) := by
        exact_mod_cast hvp_lt
      linarith
    have hnat_le : k / 2000 ≤ q.factorization p - (ξ.val.factorization p + D.factorization p) := by
      have hk_div : ((k / 2000 : ℕ) : ℝ) ≤ (k : ℝ) / 2000 := by
        have h1 : 2000 * (k / 2000) ≤ k := Nat.mul_div_le k 2000
        have h1R : 2000 * ((k / 2000 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
        linarith
      have h2 : ((k / 2000 : ℕ) : ℝ) + ((ξ.val.factorization p + D.factorization p : ℕ) : ℝ) ≤
          (q.factorization p : ℝ) := by push_cast; linarith
      have h2N : k / 2000 + (ξ.val.factorization p + D.factorization p) ≤ q.factorization p := by
        exact_mod_cast h2
      omega
    omega
  have h3_le_C : 3 ^ (k / 2000) ≤ C := by
    have hp3 : 3 ≤ p := by rcases hp with rfl | rfl | rfl <;> omega
    have hdvd_p : p ^ (k / 2000) ∣ C :=
      dvd_trans (Nat.pow_dvd_pow p hvp_C) (Nat.ordProj_dvd C p)
    calc 3 ^ (k / 2000) ≤ p ^ (k / 2000) := Nat.pow_le_pow_left hp3 _
      _ ≤ C := Nat.le_of_dvd hC_pos hdvd_p
  have hC_le_5qe : C ≤ 5 * q_eff := by
    have hmul : q_eff * g5 = C := Nat.div_mul_cancel hg5_dvd_C
    have hg5_le5 : g5 ≤ 5 := Nat.le_of_dvd (by omega) hg5_dvd_5
    calc C = q_eff * g5 := hmul.symm
      _ ≤ q_eff * 5 := Nat.mul_le_mul_left q_eff hg5_le5
      _ = 5 * q_eff := mul_comm _ _
  exact ⟨hqeff_odd, hcop_eff, h3_le_C.trans hC_le_5qe⟩

/-- **Parseval & residue-multiplicity bound (eq. 3.3 of `stages-3-4-transport-density.md`):**
    For fixed tag `(s_k, D)`, odd `q` with `q ≤ 2^k < 2 * q`, and any predicate `P` on length-`k`
    words enforcing `B_new ≤ 2^k * k^30`, let `p_M(v)` be the residue law of
    `inv2PowMod q k * B_new` modulo `q` with weight `(piNum s_k / 15) * 2^{-k}`.
    Then `p_M(v) ≤ (2 * k^30 + 1) / q`, so Parseval gives
    `∑_{ξ : ZMod q} ‖p̂_M(ξ)‖^2 ≤ (2 * k^30 + 1) * w_M`. -/
theorem tag_parseval_bound {q : ℕ} [NeZero q] (hq : Odd q) (k : ℕ)
    (hq_lo : q ≤ 2 ^ k) (hq_hi : 2 ^ k < 2 * q) (s_k : Fin 5) (D : ℕ)
    (P : (Fin k → Bool) → Prop) [DecidablePred P]
    (hP_B : ∀ w : Fin k → Bool, P w →
      ((wordAff s_k (List.ofFn w)).2.2 : ℝ) / (2 : ℝ) ^ k ≤ (k : ℝ) ^ 30) :
    let p_M : ZMod q → ℝ := fun v =>
      ∑ w : Fin k → Bool,
        if P w ∧ (wordAff s_k (List.ofFn w)).2.1 = D ∧
           ((inv2PowMod q k * ((wordAff s_k (List.ofFn w)).2.2 : ℤ) : ℤ) : ZMod q) = v then
          ((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k)
        else 0
    let w_M : ℝ :=
      ∑ w : Fin k → Bool,
        if P w ∧ (wordAff s_k (List.ofFn w)).2.1 = D then
          ((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k)
        else 0
    (∑ ξ : ZMod q, ‖zmodFourier q (fun v => (p_M v : ℂ)) ξ‖ ^ 2) ≤
      (2 * (k : ℝ) ^ 30 + 1) * w_M := by
  intro p_M w_M
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hpi_le : (piNum s_k : ℝ) / 15 ≤ 1 := by fin_cases s_k <;> norm_num [piNum]
  have hwt_le : ((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k) ≤ (1 : ℝ) / (q : ℝ) := by
    have hq2 : (q : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hq_lo
    have h1 : (1 : ℝ) / (2 : ℝ) ^ k ≤ (1 : ℝ) / (q : ℝ) := one_div_le_one_div_of_le hqR_pos hq2
    have h2 : ((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k) ≤ 1 * ((1 : ℝ) / (2 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_right hpi_le (by positivity)
    linarith
  have hpM_nn : ∀ v : ZMod q, 0 ≤ p_M v := fun v =>
    Finset.sum_nonneg (fun w _ => by
      split_ifs
      · have := piNum_pos_real s_k; positivity
      · exact le_rfl)
  -- Residue multiplicity: at most `2 * k^30 + 1` words `w` map to each `v : ZMod q`
  have hpM_le : ∀ v : ZMod q, p_M v ≤ (2 * (k : ℝ) ^ 30 + 1) / (q : ℝ) := by
    intro v
    set S_v := Finset.univ.filter (fun w : Fin k → Bool =>
      P w ∧ (wordAff s_k (List.ofFn w)).2.1 = D ∧
        ((inv2PowMod q k * ((wordAff s_k (List.ofFn w)).2.2 : ℤ) : ℤ) : ZMod q) = v)
    -- Map `w ∈ S_v` injectively to `B / q ∈ Finset.range (2 * k^30 + 1)`
    let quotMap : (Fin k → Bool) → ℕ := fun w => (wordAff s_k (List.ofFn w)).2.2 / q
    have hmod_eq : ∀ w ∈ S_v, (wordAff s_k (List.ofFn w)).2.2 % q = ((2 ^ k * v.val) % q) := by
      intro w hw
      have hv := (Finset.mem_filter.mp hw).2.2.2
      have hcast : (((v.val : ℤ) : ZMod q)) = v := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.intCast_eq_intCast_iff] at hv
      have hinv := two_pow_mul_inv2PowMod_modEq hq k
      have hmul := hv.mul_left (2 ^ k : ℤ)
      have h1 : ((2 ^ k : ℤ) * inv2PowMod q k) * ((wordAff s_k (List.ofFn w)).2.2 : ℤ) ≡
          1 * ((wordAff s_k (List.ofFn w)).2.2 : ℤ) [ZMOD (q : ℤ)] :=
        hinv.mul (Int.ModEq.refl _)
      rw [← mul_assoc] at hmul
      rw [one_mul] at h1
      have h2 := h1.symm.trans hmul
      have h2N : (wordAff s_k (List.ofFn w)).2.2 ≡ 2 ^ k * v.val [MOD q] := by
        exact Int.natCast_modEq_iff.mp (by push_cast; exact h2)
      exact h2N
    have hinj : Set.InjOn quotMap (↑S_v : Set (Fin k → Bool)) := by
      intro w₁ hw₁ w₂ hw₂ hq_eq
      have hB_eq : (wordAff s_k (List.ofFn w₁)).2.2 = (wordAff s_k (List.ofFn w₂)).2.2 := by
        have hm1 := hmod_eq w₁ hw₁
        have hm2 := hmod_eq w₂ hw₂
        have hd1 := (Nat.div_add_mod (wordAff s_k (List.ofFn w₁)).2.2 q).symm
        have hd2 := (Nat.div_add_mod (wordAff s_k (List.ofFn w₂)).2.2 q).symm
        dsimp [quotMap] at hq_eq
        rw [hm1, hq_eq] at hd1
        rw [hm2] at hd2
        exact hd1.trans hd2.symm
      have hA_eq : (wordAff s_k (List.ofFn w₁)).2.1 = (wordAff s_k (List.ofFn w₂)).2.1 := by
        rw [(Finset.mem_filter.mp hw₁).2.2.1, (Finset.mem_filter.mp hw₂).2.2.1]
      have hlist := wordAff_unique_of_s_A_B s_k (List.ofFn w₁) (List.ofFn w₂) (by simp) hA_eq hB_eq
      ext i
      have hget := congrArg (fun l => l[i.1]?) hlist
      simpa [List.getElem?_ofFn, i.isLt] using hget
    have hmaps : S_v.image quotMap ⊆ Finset.range (2 * k ^ 30 + 1) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨w, hw, rfl⟩
      rw [Finset.mem_range]
      have hPB := hP_B w (Finset.mem_filter.mp hw).2.1
      have hB_leR : ((wordAff s_k (List.ofFn w)).2.2 : ℝ) ≤ (2 : ℝ) ^ k * (k : ℝ) ^ 30 := by
        rw [div_le_iff₀ (by positivity)] at hPB; linarith
      have hB_le : (wordAff s_k (List.ofFn w)).2.2 ≤ 2 ^ k * k ^ 30 := by exact_mod_cast hB_leR
      have hlt : (wordAff s_k (List.ofFn w)).2.2 < q * (2 * k ^ 30 + 1) := by
        have h1 : 2 ^ k * k ^ 30 ≤ (2 * q - 1) * k ^ 30 :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (2 * q - 1) * k ^ 30 ≤ 2 * q * k ^ 30 :=
          Nat.mul_le_mul_right _ (by omega)
        have h3 : 2 * q * k ^ 30 < q * (2 * k ^ 30 + 1) := by nlinarith
        omega
      exact Nat.div_lt_of_lt_mul hlt
    have hcard_le : S_v.card ≤ 2 * k ^ 30 + 1 := by
      calc S_v.card = (S_v.image quotMap).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (2 * k ^ 30 + 1)).card := Finset.card_le_card hmaps
        _ = 2 * k ^ 30 + 1 := Finset.card_range _
    have hpM_eq : p_M v = (S_v.card : ℝ) * (((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k)) := by
      dsimp [p_M, S_v]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hpM_eq]
    have hcardR : (S_v.card : ℝ) ≤ 2 * (k : ℝ) ^ 30 + 1 := by exact_mod_cast hcard_le
    calc
      (S_v.card : ℝ) * (((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k))
          ≤ (2 * (k : ℝ) ^ 30 + 1) * ((1 : ℝ) / (q : ℝ)) :=
            mul_le_mul hcardR hwt_le (by have := piNum_pos_real s_k; positivity) (by positivity)
      _ = (2 * (k : ℝ) ^ 30 + 1) / (q : ℝ) := by ring
  have hsum_pM : (∑ v : ZMod q, p_M v) = w_M := by
    dsimp [p_M, w_M]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_eq_single ((inv2PowMod q k * ((wordAff s_k (List.ofFn w)).2.2 : ℤ) : ℤ) : ZMod q)]
    · simp
    · intro v _ hne
      have hne' : ¬ (((inv2PowMod q k * ((wordAff s_k (List.ofFn w)).2.2 : ℤ) : ℤ) : ZMod q) = v) :=
        fun h => hne h.symm
      simp only [hne', and_false, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [zmod_parseval]
  have hnorm_pM : ∀ v : ZMod q, ‖(p_M v : ℂ)‖ ^ 2 = (p_M v) ^ 2 := by
    intro v; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_pM]
  calc
    (q : ℝ) * ∑ v : ZMod q, (p_M v) ^ 2
        ≤ (q : ℝ) * ∑ v : ZMod q, ((2 * (k : ℝ) ^ 30 + 1) / (q : ℝ)) * p_M v := by
          apply mul_le_mul_of_nonneg_left _ hqR_pos.le
          apply Finset.sum_le_sum; intro v _
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hpM_le v) (hpM_nn v)
    _ = (q : ℝ) * (((2 * (k : ℝ) ^ 30 + 1) / (q : ℝ)) * ∑ v : ZMod q, p_M v) := by
          rw [← Finset.mul_sum]
    _ = (2 * (k : ℝ) ^ 30 + 1) * w_M := by
          rw [hsum_pM]; field_simp [hqR_pos.ne']

/-! ## 4. Single-Cut Contraction & Proposition 2.1 (`stage3_fine_residue_elimination`) -/

/-- Retained age-`n` measure on `ZMod q` (`5 ∣ q`) keeping only the first `h₀` ideal barrier
    tests, the `v_p(D_n) ≤ decCutE_p n` valuation cutoffs, and the source-band test at `n`. -/
noncomputable def retainedAgeMeasure (q : ℕ) [NeZero q] (x z_minus z_plus : ℝ)
    (n h₀ : ℕ) (u : ℝ) (a : ZMod q) : ℝ :=
  open Classical in
  ∑ s : Fin 5, ∑ w : Fin n → Bool,
    if (wordAff s (List.ofFn w)).2.1.factorization 3 ≤ decCutE3 n ∧
       (wordAff s (List.ofFn w)).2.1.factorization 5 ≤ decCutE5 n ∧
       (wordAff s (List.ofFn w)).2.1.factorization 7 ≤ decCutE7 n ∧
       (∀ i ∈ Finset.Icc 1 h₀, x < idealVal s (List.ofFn w) i (x * u)) ∧
       z_minus < idealVal s (List.ofFn w) n (x * u) ∧
       idealVal s (List.ofFn w) n (x * u) ≤ z_plus then
      ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) *
        wordResDist q n s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a
    else 0

lemma modMarginal_retainedAgeMeasure {q₀ q : ℕ} [NeZero q₀] [NeZero q]
    (hq : Odd q) (h5 : 5 ∣ q₀) (hdvd : q₀ ∣ q) (x z_minus z_plus : ℝ)
    (n h₀ : ℕ) (u : ℝ) (a₀ : ZMod q₀) :
    modMarginal hdvd (retainedAgeMeasure q x z_minus z_plus n h₀ u) a₀ =
      retainedAgeMeasure q₀ x z_minus z_plus n h₀ u a₀ := by
  classical
  unfold modMarginal retainedAgeMeasure
  trans (∑ s : Fin 5, ∑ w : Fin n → Bool,
      if (wordAff s (List.ofFn w)).2.1.factorization 3 ≤ decCutE3 n ∧
         (wordAff s (List.ofFn w)).2.1.factorization 5 ≤ decCutE5 n ∧
         (wordAff s (List.ofFn w)).2.1.factorization 7 ≤ decCutE7 n ∧
         (∀ i ∈ Finset.Icc 1 h₀, x < idealVal s (List.ofFn w) i (x * u)) ∧
         z_minus < idealVal s (List.ofFn w) n (x * u) ∧
         idealVal s (List.ofFn w) n (x * u) ≤ z_plus then
        ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) *
          modMarginal hdvd (wordResDist q n s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2) a₀
      else 0)
  · trans (∑ a : ZMod q, ∑ s : Fin 5,
        if ZMod.castHom hdvd (ZMod q₀) a = a₀ then
          ∑ w : Fin n → Bool,
            if (wordAff s (List.ofFn w)).2.1.factorization 3 ≤ decCutE3 n ∧
               (wordAff s (List.ofFn w)).2.1.factorization 5 ≤ decCutE5 n ∧
               (wordAff s (List.ofFn w)).2.1.factorization 7 ≤ decCutE7 n ∧
               (∀ i ∈ Finset.Icc 1 h₀, x < idealVal s (List.ofFn w) i (x * u)) ∧
               z_minus < idealVal s (List.ofFn w) n (x * u) ∧
               idealVal s (List.ofFn w) n (x * u) ≤ z_plus then
              ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) *
                wordResDist q n s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a
            else 0
        else 0)
    · apply Finset.sum_congr rfl; intro a _
      split_ifs <;> simp
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      trans (∑ w : Fin n → Bool, ∑ a : ZMod q,
          if ZMod.castHom hdvd (ZMod q₀) a = a₀ then
            if (wordAff s (List.ofFn w)).2.1.factorization 3 ≤ decCutE3 n ∧
               (wordAff s (List.ofFn w)).2.1.factorization 5 ≤ decCutE5 n ∧
               (wordAff s (List.ofFn w)).2.1.factorization 7 ≤ decCutE7 n ∧
               (∀ i ∈ Finset.Icc 1 h₀, x < idealVal s (List.ofFn w) i (x * u)) ∧
               z_minus < idealVal s (List.ofFn w) n (x * u) ∧
               idealVal s (List.ofFn w) n (x * u) ≤ z_plus then
              ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) *
                wordResDist q n s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a
            else 0
          else 0)
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        split_ifs <;> simp
      · apply Finset.sum_congr rfl; intro w _
        unfold modMarginal
        split_ifs
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          split_ifs <;> ring
        · simp only [ite_self, Finset.sum_const_zero]
  · apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro w _
    split_ifs
    · rw [modMarginal_wordResDist hq h5 hdvd]
    · rfl

lemma retainedAgeMeasure_eq_uniformLift_stageQn (x z_minus z_plus : ℝ)
    {n : ℕ} (hn : n ≤ stageK x) (h₀ : ℕ) (u : ℝ) :
    retainedAgeMeasure (stageQ x) x z_minus z_plus n h₀ u =
      uniformLift (stageQn_dvd_stageQ hn)
        (retainedAgeMeasure (stageQn n) x z_minus z_plus n h₀ u) := by
  funext a
  unfold retainedAgeMeasure uniformLift
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro w _
  split_ifs with h
  · rcases h with ⟨h3, h5, h7, _⟩
    have h5A_dvd : 5 * (wordAff s (List.ofFn w)).2.1 ∣ stageQn n := by
      have hsm := wordAff_A_isSmooth357 s (List.ofFn w)
      rw [isSmooth357_eq_pow_prod hsm]
      unfold stageQn
      have hl : 5 * (3 ^ (wordAff s (List.ofFn w)).2.1.factorization 3 *
          5 ^ (wordAff s (List.ofFn w)).2.1.factorization 5 *
          7 ^ (wordAff s (List.ofFn w)).2.1.factorization 7) =
          5 * 3 ^ (wordAff s (List.ofFn w)).2.1.factorization 3 *
          5 ^ (wordAff s (List.ofFn w)).2.1.factorization 5 *
          7 ^ (wordAff s (List.ofFn w)).2.1.factorization 7 := by ring
      rw [hl]
      exact mul_dvd_mul
        (mul_dvd_mul
          (mul_dvd_mul dvd_rfl (Nat.pow_dvd_pow 3 h3))
          (Nat.pow_dvd_pow 5 h5))
        (Nat.pow_dvd_pow 7 h7)
    have hwl := wordResDist_eq_uniformLift_of_dvd (stageQ_odd x) (stageQn_dvd_stageQ hn) n s
      (wordAff_A_pos _ _) h5A_dvd (wordAff s (List.ofFn w)).2.2 a
    rw [hwl]
    unfold uniformLift
    ring
  · ring

/-- Good newest-`k` edge predicate for single-cut Fourier truncation. -/
def singleCutGoodNew (x u : ℝ) (h₀ k : ℕ) (s_k : Fin 5) (w_new : Fin k → Bool) : Prop :=
  (∀ i ∈ Finset.Icc 1 h₀, x < idealVal s_k (List.ofFn w_new) i (x * u)) ∧
  (((wordAff s_k (List.ofFn w_new)).2.1.factorization 3 : ℝ) ≤ (primeMean 3 + 1 / 2000) * (k : ℝ)) ∧
  (((wordAff s_k (List.ofFn w_new)).2.1.factorization 5 : ℝ) ≤ (primeMean 5 + 1 / 2000) * (k : ℝ)) ∧
  (((wordAff s_k (List.ofFn w_new)).2.1.factorization 7 : ℝ) ≤ (primeMean 7 + 1 / 2000) * (k : ℝ)) ∧
  (((wordAff s_k (List.ofFn w_new)).2.2 : ℝ) / (2 : ℝ) ^ k ≤ (k : ℝ) ^ 30)

/-- Compatible older-`m` edge predicate for single-cut Fourier truncation. -/
def singleCutGoodOld (x z_minus z_plus u : ℝ) (k m : ℕ)
    (s_k : Fin 5) (D : ℕ) (s_0 : Fin 5) (w_old : Fin m → Bool) : Prop :=
  let A_tot := D * (wordAff s_0 (List.ofFn w_old)).2.1
  (wordAff s_0 (List.ofFn w_old)).1 = s_k ∧
  A_tot.factorization 3 ≤ decCutE3 (k + m) ∧
  A_tot.factorization 5 ≤ decCutE5 (k + m) ∧
  A_tot.factorization 7 ≤ decCutE7 (k + m) ∧
  z_minus < (x * u) * (2 : ℝ) ^ (k + m) / (A_tot : ℝ) ∧
  (x * u) * (2 : ℝ) ^ (k + m) / (A_tot : ℝ) ≤ z_plus

/-- Restricted age-`(k + m)` measure keeping only `singleCutGoodNew` newest-`k` words. -/
noncomputable def singleCutRestrMeasure (q : ℕ) [NeZero q]
    (x z_minus z_plus : ℝ) (k m h₀ : ℕ) (u : ℝ) (a : ZMod q) : ℝ :=
  open Classical in
  ∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
    if singleCutGoodNew x u h₀ k s_k w_new then
      ∑ s_0 : Fin 5, ∑ w_old : Fin m → Bool,
        if singleCutGoodOld x z_minus z_plus u k m s_k (wordAff s_k (List.ofFn w_new)).2.1 s_0 w_old then
          ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m))) *
            wordResDist q (k + m) s_0
              (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1
              (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.2 a
        else 0
    else 0

/-- Step 1 of `single_cut_l1_bound`: `L^1` truncation error from discarding newest-`k` words
    violating the `v_3, v_5, v_7` (`δ = 1/2000`) or offset (`B / 2^k ≤ k^30`) bounds. -/
lemma single_cut_trunc_bound {q : ℕ} [NeZero q] (h5_q : 5 ∣ q)
    (x z_minus z_plus : ℝ) (k m h₀ : ℕ) (u : ℝ)
    (hk_ge : 224000 ≤ k) (hh₀_le : h₀ ≤ k) :
    l1Dist (retainedAgeMeasure q x z_minus z_plus (k + m) h₀ u)
      (singleCutRestrMeasure q x z_minus z_plus k m h₀ u) ≤
    15300 / (k : ℝ) ^ 3 + 9 * Real.exp (-(k : ℝ) / 230400000000) := by
  classical
  let goodNew := singleCutGoodNew x u h₀ k
  let goodOld := singleCutGoodOld x z_minus z_plus u k m
  let Γ_full : ZMod q → ℝ := retainedAgeMeasure q x z_minus z_plus (k + m) h₀ u
  let Γ_restr : ZMod q → ℝ := singleCutRestrMeasure q x z_minus z_plus k m h₀ u
  -- Key equivalence: for `w = finAppendEquiv k m (w_new, w_old)` and `i ≤ h₀ ≤ k`,
  -- `idealVal s_0 (w_new ++ w_old) i y = idealVal s_k w_new i y`!
  have hideal_prefix : ∀ (s_0 : Fin 5) (w_new : Fin k → Bool) (w_old : Fin m → Bool)
      (i : ℕ), i ≤ k → ∀ y : ℝ,
      idealVal s_0 (List.ofFn w_new ++ List.ofFn w_old) i y =
        idealVal (wordAff s_0 (List.ofFn w_old)).1 (List.ofFn w_new) i y := by
    intro s_0 w_new w_old i hi y
    unfold idealVal
    have htake : List.take i (List.ofFn w_new ++ List.ofFn w_old) = List.take i (List.ofFn w_new) := by
      rw [List.take_append_of_le_length (by simp [hi])]
    have hdrop : List.drop i (List.ofFn w_new ++ List.ofFn w_old) =
        List.drop i (List.ofFn w_new) ++ List.ofFn w_old := by
      rw [List.drop_append_of_le_length (by simp [hi])]
    rw [htake, hdrop, (wordAff_append s_0 (List.drop i (List.ofFn w_new)) (List.ofFn w_old)).1]
  have hideal_full : ∀ (s_0 : Fin 5) (w_new : Fin k → Bool) (w_old : Fin m → Bool) (y : ℝ),
      idealVal s_0 (List.ofFn w_new ++ List.ofFn w_old) (k + m) y =
        y * (2 : ℝ) ^ (k + m) /
          (((wordAff (wordAff s_0 (List.ofFn w_old)).1 (List.ofFn w_new)).2.1 *
            (wordAff s_0 (List.ofFn w_old)).2.1 : ℕ) : ℝ) := by
    intro s_0 w_new w_old y
    unfold idealVal
    have hlen : (List.ofFn w_new ++ List.ofFn w_old).length = k + m := by simp
    rw [← hlen, List.drop_length, List.take_length, hlen]
    simp only [wordAff]
    rw [(wordAff_append s_0 (List.ofFn w_new) (List.ofFn w_old)).2]
  change l1Dist Γ_full Γ_restr ≤ 15300 / (k : ℝ) ^ 3 + 9 * Real.exp (-(k : ℝ) / 230400000000)
  -- Step 1: Bound `l1Dist Γ_full Γ_restr` by the newest-`k` prime-valuation and offset tails!
  have hl1_trunc : l1Dist Γ_full Γ_restr ≤
      15300 / (k : ℝ) ^ 3 + 9 * Real.exp (-(k : ℝ) / 230400000000) := by
    -- Rewrite `Γ_full` using `finAppendEquiv k m` and split by `s_k = (wordAff s_0 w_old).1`
    have hfull_eq : ∀ a : ZMod q, Γ_full a =
        ∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
          if ∀ i ∈ Finset.Icc 1 h₀, x < idealVal s_k (List.ofFn w_new) i (x * u) then
            ∑ s_0 : Fin 5, ∑ w_old : Fin m → Bool,
              if goodOld s_k (wordAff s_k (List.ofFn w_new)).2.1 s_0 w_old then
                ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m))) *
                  wordResDist q (k + m) s_0
                    (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1
                    (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.2 a
              else 0
          else 0 := by
      intro a
      dsimp [Γ_full]
      unfold retainedAgeMeasure
      have h1 : ∀ s_0 : Fin 5,
          (∑ w : Fin (k + m) → Bool,
            if (wordAff s_0 (List.ofFn w)).2.1.factorization 3 ≤ decCutE3 (k + m) ∧
               (wordAff s_0 (List.ofFn w)).2.1.factorization 5 ≤ decCutE5 (k + m) ∧
               (wordAff s_0 (List.ofFn w)).2.1.factorization 7 ≤ decCutE7 (k + m) ∧
               (∀ i ∈ Finset.Icc 1 h₀, x < idealVal s_0 (List.ofFn w) i (x * u)) ∧
               z_minus < idealVal s_0 (List.ofFn w) (k + m) (x * u) ∧
               idealVal s_0 (List.ofFn w) (k + m) (x * u) ≤ z_plus then
              ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m))) *
                wordResDist q (k + m) s_0 (wordAff s_0 (List.ofFn w)).2.1 (wordAff s_0 (List.ofFn w)).2.2 a
            else 0) =
          ∑ w_new : Fin k → Bool, ∑ w_old : Fin m → Bool, ∑ s_k : Fin 5,
            if (∀ i ∈ Finset.Icc 1 h₀, x < idealVal s_k (List.ofFn w_new) i (x * u)) ∧
               goodOld s_k (wordAff s_k (List.ofFn w_new)).2.1 s_0 w_old then
              ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m))) *
                wordResDist q (k + m) s_0
                  (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1
                  (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.2 a
            else 0 := by
        intro s_0
        rw [← Equiv.sum_comp (finAppendEquiv k m), Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro w_new _
        apply Finset.sum_congr rfl; intro w_old _
        rw [list_ofFn_finAppendEquiv]
        rw [Finset.sum_eq_single (wordAff s_0 (List.ofFn w_old)).1]
        · have hiff :
              ((wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1.factorization 3 ≤ decCutE3 (k + m) ∧
               (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1.factorization 5 ≤ decCutE5 (k + m) ∧
               (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1.factorization 7 ≤ decCutE7 (k + m) ∧
               (∀ i ∈ Finset.Icc 1 h₀, x < idealVal s_0 (List.ofFn w_new ++ List.ofFn w_old) i (x * u)) ∧
               z_minus < idealVal s_0 (List.ofFn w_new ++ List.ofFn w_old) (k + m) (x * u) ∧
               idealVal s_0 (List.ofFn w_new ++ List.ofFn w_old) (k + m) (x * u) ≤ z_plus) ↔
              ((∀ i ∈ Finset.Icc 1 h₀, x < idealVal (wordAff s_0 (List.ofFn w_old)).1 (List.ofFn w_new) i (x * u)) ∧
               goodOld (wordAff s_0 (List.ofFn w_old)).1
                 (wordAff (wordAff s_0 (List.ofFn w_old)).1 (List.ofFn w_new)).2.1 s_0 w_old) := by
            dsimp only [goodOld, singleCutGoodOld]
            rw [(wordAff_append s_0 (List.ofFn w_new) (List.ofFn w_old)).2, hideal_full]
            have hbar_iff :
                (∀ i ∈ Finset.Icc 1 h₀, x < idealVal s_0 (List.ofFn w_new ++ List.ofFn w_old) i (x * u)) ↔
                (∀ i ∈ Finset.Icc 1 h₀, x < idealVal (wordAff s_0 (List.ofFn w_old)).1 (List.ofFn w_new) i (x * u)) := by
              constructor <;> intro h i hi
              · rw [← hideal_prefix s_0 w_new w_old i ((Finset.mem_Icc.mp hi).2.trans hh₀_le)]; exact h i hi
              · rw [hideal_prefix s_0 w_new w_old i ((Finset.mem_Icc.mp hi).2.trans hh₀_le)]; exact h i hi
            rw [hbar_iff]; tauto
          by_cases h : (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1.factorization 3 ≤ decCutE3 (k + m) ∧
               (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1.factorization 5 ≤ decCutE5 (k + m) ∧
               (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1.factorization 7 ≤ decCutE7 (k + m) ∧
               (∀ i ∈ Finset.Icc 1 h₀, x < idealVal s_0 (List.ofFn w_new ++ List.ofFn w_old) i (x * u)) ∧
               z_minus < idealVal s_0 (List.ofFn w_new ++ List.ofFn w_old) (k + m) (x * u) ∧
               idealVal s_0 (List.ofFn w_new ++ List.ofFn w_old) (k + m) (x * u) ≤ z_plus
          · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
          · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte]
        · intro s_k _ hne
          have : ¬ goodOld s_k (wordAff s_k (List.ofFn w_new)).2.1 s_0 w_old :=
            fun h => hne h.1.symm
          simp only [this, and_false, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      -- Swap sums: `s_0`, `w_new`, `w_old`, `s_k` -> `s_k`, `w_new`, `s_0`, `w_old`
      trans (∑ s_k : Fin 5, ∑ w_new : Fin k → Bool, ∑ s_0 : Fin 5, ∑ w_old : Fin m → Bool,
          if (∀ i ∈ Finset.Icc 1 h₀, x < idealVal s_k (List.ofFn w_new) i (x * u)) ∧
             goodOld s_k (wordAff s_k (List.ofFn w_new)).2.1 s_0 w_old then
            ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m))) *
              wordResDist q (k + m) s_0
                (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1
                (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.2 a
          else 0)
      · trans (∑ s_0 : Fin 5, ∑ s_k : Fin 5, ∑ w_new : Fin k → Bool, ∑ w_old : Fin m → Bool,
            if (∀ i ∈ Finset.Icc 1 h₀, x < idealVal s_k (List.ofFn w_new) i (x * u)) ∧
               goodOld s_k (wordAff s_k (List.ofFn w_new)).2.1 s_0 w_old then
              ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m))) *
                wordResDist q (k + m) s_0
                  (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1
                  (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.2 a
            else 0)
        · apply Finset.sum_congr rfl; intro s_0 _
          trans (∑ w_new : Fin k → Bool, ∑ s_k : Fin 5, ∑ w_old : Fin m → Bool,
              if (∀ i ∈ Finset.Icc 1 h₀, x < idealVal s_k (List.ofFn w_new) i (x * u)) ∧
                 goodOld s_k (wordAff s_k (List.ofFn w_new)).2.1 s_0 w_old then
                ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m))) *
                  wordResDist q (k + m) s_0
                    (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1
                    (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.2 a
              else 0)
          · apply Finset.sum_congr rfl; intro w_new _; rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s_k _
          rw [Finset.sum_comm]
      · apply Finset.sum_congr rfl; intro s_k _
        apply Finset.sum_congr rfl; intro w_new _
        by_cases hb : ∀ i ∈ Finset.Icc 1 h₀, x < idealVal s_k (List.ofFn w_new) i (x * u)
        · simp only [eq_true hb, true_and, ↓reduceIte]
        · simp only [eq_false hb, false_and, ↓reduceIte, Finset.sum_const_zero]
    -- Every discarded term violates one of the 4 conditions in `goodNew`: bound by sum of 4 tails!
    let badNew : Fin 5 → (Fin k → Bool) → Prop := fun s_k w_new =>
      (primeMean 3 + 1 / 2000) * (k : ℝ) < ((wordAff s_k (List.ofFn w_new)).2.1.factorization 3 : ℝ) ∨
      (primeMean 5 + 1 / 2000) * (k : ℝ) < ((wordAff s_k (List.ofFn w_new)).2.1.factorization 5 : ℝ) ∨
      (primeMean 7 + 1 / 2000) * (k : ℝ) < ((wordAff s_k (List.ofFn w_new)).2.1.factorization 7 : ℝ) ∨
      (k : ℝ) ^ 30 < ((wordAff s_k (List.ofFn w_new)).2.2 : ℝ) / (2 : ℝ) ^ k
    have hdiff_le : ∀ a : ZMod q, |Γ_full a - Γ_restr a| ≤
        ∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
          if badNew s_k w_new then
            ∑ s_0 : Fin 5, ∑ w_old : Fin m → Bool,
              if (wordAff s_0 (List.ofFn w_old)).1 = s_k then
                ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m))) *
                  wordResDist q (k + m) s_0
                    (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1
                    (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.2 a
              else 0
          else 0 := by
      intro a
      rw [hfull_eq a]
      dsimp only [Γ_restr, singleCutRestrMeasure]
      have hsub_ge : 0 ≤
          (∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
            if ∀ i ∈ Finset.Icc 1 h₀, x < idealVal s_k (List.ofFn w_new) i (x * u) then
              ∑ s_0 : Fin 5, ∑ w_old : Fin m → Bool,
                if goodOld s_k (wordAff s_k (List.ofFn w_new)).2.1 s_0 w_old then
                  ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m))) *
                    wordResDist q (k + m) s_0
                      (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1
                      (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.2 a
                else 0
            else 0) -
          (∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
            if goodNew s_k w_new then
              ∑ s_0 : Fin 5, ∑ w_old : Fin m → Bool,
                if goodOld s_k (wordAff s_k (List.ofFn w_new)).2.1 s_0 w_old then
                  ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m))) *
                    wordResDist q (k + m) s_0
                      (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1
                      (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.2 a
                else 0
            else 0) := by
        rw [sub_nonneg]
        apply Finset.sum_le_sum; intro s_k _
        apply Finset.sum_le_sum; intro w_new _
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.1 h2
        · apply Finset.sum_nonneg; intro s_0 _
          apply Finset.sum_nonneg; intro w_old _
          split_ifs
          · exact mul_nonneg (by positivity) (wordResDist_nonneg _ _ _ _ _ _)
          · exact le_rfl
        · exact le_rfl
      rw [abs_of_nonneg hsub_ge, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro s_k _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro w_new _
      by_cases hgn : goodNew s_k w_new
      · have hbar : ∀ i ∈ Finset.Icc 1 h₀, x < idealVal s_k (List.ofFn w_new) i (x * u) := hgn.1
        simp only [eq_true hbar, eq_true hgn, ↓reduceIte, sub_self]
        split_ifs
        · apply Finset.sum_nonneg; intro s_0 _
          apply Finset.sum_nonneg; intro w_old _
          split_ifs
          · exact mul_nonneg (by positivity) (wordResDist_nonneg _ _ _ _ _ _)
          · exact le_rfl
        · exact le_rfl
      · by_cases hbar : ∀ i ∈ Finset.Icc 1 h₀, x < idealVal s_k (List.ofFn w_new) i (x * u)
        · have hbn : badNew s_k w_new := by
            dsimp only [goodNew, singleCutGoodNew] at hgn
            dsimp only [badNew]
            by_contra hnb
            push Not at hnb
            exact hgn ⟨hbar, hnb.1, hnb.2.1, hnb.2.2.1, hnb.2.2.2⟩
          simp only [eq_true hbar, eq_false hgn, eq_true hbn, ↓reduceIte, sub_zero]
          apply Finset.sum_le_sum; intro s_0 _
          apply Finset.sum_le_sum; intro w_old _
          split_ifs with ho hs
          · exact le_rfl
          · exact absurd ho.1 hs
          · exact mul_nonneg (by positivity) (wordResDist_nonneg _ _ _ _ _ _)
          · exact le_rfl
        · simp only [eq_false hbar, eq_false hgn, ↓reduceIte, sub_zero]
          split_ifs
          · apply Finset.sum_nonneg; intro s_0 _
            apply Finset.sum_nonneg; intro w_old _
            split_ifs
            · exact mul_nonneg (by positivity) (wordResDist_nonneg _ _ _ _ _ _)
            · exact le_rfl
          · exact le_rfl
    -- Sum `hdiff_le` over `a : ZMod q`, integrate out `wordResDist` (= 1), and integrate out `(s_0, w_old)` via `revPath_prob_sum_eq_one`!
    have hl1_bad : l1Dist Γ_full Γ_restr ≤
        3 * ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
          (∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
            if (wordAff s_k (List.ofFn w_new)).1 = u_end ∧ badNew s_k w_new then
              revPathWt k s_k u_end
            else 0) := by
      have h1 : l1Dist Γ_full Γ_restr ≤
          ∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
            if badNew s_k w_new then
              ∑ s_0 : Fin 5, ∑ w_old : Fin m → Bool,
                if (wordAff s_0 (List.ofFn w_old)).1 = s_k then
                  ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m)))
                else 0
            else 0 := by
        calc
          l1Dist Γ_full Γ_restr
              ≤ ∑ a : ZMod q, ∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
                  if badNew s_k w_new then
                    ∑ s_0 : Fin 5, ∑ w_old : Fin m → Bool,
                      if (wordAff s_0 (List.ofFn w_old)).1 = s_k then
                        ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m))) *
                          wordResDist q (k + m) s_0
                            (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1
                            (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.2 a
                      else 0
                  else 0 := Finset.sum_le_sum (fun a _ => hdiff_le a)
          _ = ∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
                if badNew s_k w_new then
                  ∑ s_0 : Fin 5, ∑ w_old : Fin m → Bool,
                    if (wordAff s_0 (List.ofFn w_old)).1 = s_k then
                      ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m)))
                    else 0
                else 0 := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro s_k _
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro w_new _
                by_cases hbn : badNew s_k w_new
                · simp only [hbn, ↓reduceIte]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro s_0 _
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro w_old _
                  by_cases hs : (wordAff s_0 (List.ofFn w_old)).1 = s_k
                  · simp only [hs, ↓reduceIte, ← Finset.mul_sum, wordResDist_sum_eq_one h5_q, mul_one]
                  · simp [hs]
                · simp [hbn]
      have hinner_m : ∀ s_k : Fin 5,
          (∑ s_0 : Fin 5, ∑ w_old : Fin m → Bool,
            if (wordAff s_0 (List.ofFn w_old)).1 = s_k then ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m))) else 0) ≤
          3 * (((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k)) := by
        intro s_k
        have hsum1 := revPath_prob_sum_eq_one m s_k
        calc
          (∑ s_0 : Fin 5, ∑ w_old : Fin m → Bool,
            if (wordAff s_0 (List.ofFn w_old)).1 = s_k then ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m))) else 0)
              ≤ ∑ s_0 : Fin 5, ∑ w_old : Fin m → Bool,
                  if (wordAff s_0 (List.ofFn w_old)).1 = s_k then
                    3 * (((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k)) *
                      (((1 : ℝ) / 2 ^ m) * ((piNum s_0 : ℝ) / (piNum s_k : ℝ)))
                  else 0 := by
                apply Finset.sum_le_sum; intro s_0 _
                apply Finset.sum_le_sum; intro w_old _
                split_ifs
                · have hps : (piNum s_k : ℝ) ≠ 0 := (piNum_pos_real s_k).ne'
                  have hps0 : (1 : ℝ) ≤ (piNum s_0 : ℝ) := by fin_cases s_0 <;> norm_num [piNum]
                  have hrhs : 3 * (((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k)) *
                      (((1 : ℝ) / 2 ^ m) * ((piNum s_0 : ℝ) / (piNum s_k : ℝ))) =
                      ((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m))) * (piNum s_0 : ℝ) := by
                    rw [pow_add]; field_simp [hps]; ring
                  rw [hrhs]
                  nlinarith [show (0 : ℝ) < 1 / (5 * (2 : ℝ) ^ (k + m)) by positivity]
                · exact le_rfl
          _ = 3 * (((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k)) *
                (∑ s_0 : Fin 5, ∑ w_old : Fin m → Bool,
                  if (wordAff s_0 (List.ofFn w_old)).1 = s_k then
                    ((1 : ℝ) / 2 ^ m) * ((piNum s_0 : ℝ) / (piNum s_k : ℝ))
                  else 0) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro s_0 _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro w_old _
                split_ifs <;> ring
          _ = 3 * (((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k)) := by rw [hsum1, mul_one]
      refine h1.trans ?_
      have h2 :
          (∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
            if badNew s_k w_new then 3 * (((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k)) else 0) =
          3 * ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
            (∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
              if (wordAff s_k (List.ofFn w_new)).1 = u_end ∧ badNew s_k w_new then
                revPathWt k s_k u_end
              else 0) := by
        rw [Finset.mul_sum]
        have hpart : ∀ s_k : Fin 5, ∀ w_new : Fin k → Bool,
            (if badNew s_k w_new then 3 * (((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k)) else 0) =
            ∑ u_end : Fin 5,
              if (wordAff s_k (List.ofFn w_new)).1 = u_end ∧ badNew s_k w_new then
                3 * (((piNum u_end : ℝ) / 15) * revPathWt k s_k u_end)
              else 0 := by
          intro s_k w_new
          rw [Finset.sum_eq_single (wordAff s_k (List.ofFn w_new)).1]
          · simp only [true_and]
            split_ifs
            · unfold revPathWt
              have hpu : (piNum (wordAff s_k (List.ofFn w_new)).1 : ℝ) ≠ 0 := (piNum_pos_real _).ne'
              field_simp [hpu]
            · rfl
          · intro u_end _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hpart]
        rw [Finset.sum_comm]
        trans (∑ u_end : Fin 5, ∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
            if (wordAff s_k (List.ofFn w_new)).1 = u_end ∧ badNew s_k w_new then
              3 * (((piNum u_end : ℝ) / 15) * revPathWt k s_k u_end)
            else 0)
        · rw [Finset.sum_comm]
          trans (∑ s_k : Fin 5, ∑ u_end : Fin 5, ∑ w_new : Fin k → Bool,
              if (wordAff s_k (List.ofFn w_new)).1 = u_end ∧ badNew s_k w_new then
                3 * (((piNum u_end : ℝ) / 15) * revPathWt k s_k u_end)
              else 0)
          · apply Finset.sum_congr rfl; intro s_k _; rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
        · apply Finset.sum_congr rfl; intro u_end _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s_k _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro w_new _
          split_ifs <;> ring
      rw [← h2]
      apply Finset.sum_le_sum; intro s_k _
      apply Finset.sum_le_sum; intro w_new _
      split_ifs
      · exact hinner_m s_k
      · exact le_rfl
    -- Bound each `u_end` by union of 3 prime-valuation tails (`δ = 1/2000`) + offset tail (`P = 30`)
    have hu_bound : ∀ u_end : Fin 5,
        (∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
          if (wordAff s_k (List.ofFn w_new)).1 = u_end ∧ badNew s_k w_new then
            revPathWt k s_k u_end
          else 0) ≤
        5100 / (k : ℝ) ^ 3 + 3 * Real.exp (-(k : ℝ) / 230400000000) := by
      intro u_end
      have h112 : 112 / (1 / 2000 : ℝ) ≤ (k : ℝ) := by
        have hkR : (224000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        linarith
      have h3 := rev_vp_upper_tail 3 (Or.inl rfl) (by norm_num : (0 : ℝ) < 1 / 2000) k h112 u_end
      have h5 := rev_vp_upper_tail 5 (Or.inr (Or.inl rfl)) (by norm_num : (0 : ℝ) < 1 / 2000) k h112 u_end
      have h7 := rev_vp_upper_tail 7 (Or.inr (Or.inr rfl)) (by norm_num : (0 : ℝ) < 1 / 2000) k h112 u_end
      have hB := rev_offset_tail_le k (by omega) u_end
      have hexp_eq : -((1 / 2000 : ℝ) ^ 2) * (k : ℝ) / 57600 = -(k : ℝ) / 230400000000 := by ring
      rw [hexp_eq] at h3 h5 h7
      have hunion :
          (∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
            if (wordAff s_k (List.ofFn w_new)).1 = u_end ∧ badNew s_k w_new then
              revPathWt k s_k u_end
            else 0) ≤
          (∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
            if (wordAff s_k (List.ofFn w_new)).1 = u_end ∧
               (primeMean 3 + 1 / 2000) * (k : ℝ) < ((wordAff s_k (List.ofFn w_new)).2.1.factorization 3 : ℝ) then
              revPathWt k s_k u_end else 0) +
          (∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
            if (wordAff s_k (List.ofFn w_new)).1 = u_end ∧
               (primeMean 5 + 1 / 2000) * (k : ℝ) < ((wordAff s_k (List.ofFn w_new)).2.1.factorization 5 : ℝ) then
              revPathWt k s_k u_end else 0) +
          (∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
            if (wordAff s_k (List.ofFn w_new)).1 = u_end ∧
               (primeMean 7 + 1 / 2000) * (k : ℝ) < ((wordAff s_k (List.ofFn w_new)).2.1.factorization 7 : ℝ) then
              revPathWt k s_k u_end else 0) +
          (∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
            if (wordAff s_k (List.ofFn w_new)).1 = u_end ∧
               (k : ℝ) ^ 30 < ((wordAff s_k (List.ofFn w_new)).2.2 : ℝ) / (2 : ℝ) ^ k then
              revPathWt k s_k u_end else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro s_k _
        apply Finset.sum_le_sum; intro w_new _
        have hwt := revPathWt_nonneg k s_k u_end
        by_cases hu : (wordAff s_k (List.ofFn w_new)).1 = u_end
        · by_cases hbn : badNew s_k w_new
          · simp only [hu, hbn, true_and, ↓reduceIte]
            rcases hbn with hc3 | hc5 | hc7 | hcB
            · simp only [hc3, ↓reduceIte]; split_ifs <;> linarith
            · simp only [hc5, ↓reduceIte]; split_ifs <;> linarith
            · simp only [hc7, ↓reduceIte]; split_ifs <;> linarith
            · simp only [hcB, ↓reduceIte]; split_ifs <;> linarith
          · simp only [hu, hbn, and_false, ↓reduceIte]; split_ifs <;> linarith
        · simp [hu]
      linarith
    have hpi1 : (∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15)) = 1 := by
      simp [Fin.sum_univ_five, piNum]; norm_num
    calc
      l1Dist Γ_full Γ_restr
          ≤ 3 * ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
              (5100 / (k : ℝ) ^ 3 + 3 * Real.exp (-(k : ℝ) / 230400000000)) :=
            hl1_bad.trans (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun u_end _ =>
                mul_le_mul_of_nonneg_left (hu_bound u_end)
                  (by have := piNum_pos_real u_end; positivity))) (by norm_num))
      _ = 3 * ((∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15)) *
              (5100 / (k : ℝ) ^ 3 + 3 * Real.exp (-(k : ℝ) / 230400000000))) := by
            rw [← Finset.sum_mul]
      _ = 15300 / (k : ℝ) ^ 3 + 9 * Real.exp (-(k : ℝ) / 230400000000) := by
            rw [hpi1]; ring
  exact hl1_trunc

/-- Step 2 of `single_cut_l1_bound`: Fourier / Parseval / Cauchy–Schwarz contraction on the
    restricted measure `singleCutRestrMeasure`, invoking `Stage2Fourier.all_orders_tagged_fourier_decay 20`. -/
lemma single_cut_fourier_bound {C20 : ℝ} (hC20_nn : 0 ≤ C20)
    (hFour20 : ∀ (m : ℕ) (u : Fin 5) (q' : ℕ), Odd q' → 2 ≤ q' →
      ∀ (ξ : ℤ), Nat.Coprime ξ.natAbs q' →
        ∀ (F : ℕ → Fin 5 → ℂ), (∀ A s, ‖F A s‖ ≤ 1) →
          ‖revTaggedFourierSum m u q' ξ F‖ ≤ C20 / (1 + Real.log (q' : ℝ)) ^ 20)
    {qStar q : ℕ} [NeZero q] (hq_sm : IsSmooth357 q)
    (h5_q0 : 5 ∣ cutModStep qStar q)
    (x z_minus z_plus : ℝ) (m h₀ : ℕ) (u : ℝ)
    (hk_ge : 224000 ≤ ceilLog2 q) :
    l1Dist (singleCutRestrMeasure q x z_minus z_plus (ceilLog2 q) m h₀ u)
      (uniformLift (cutModStep_dvd (qStar := qStar) hq_sm)
        (modMarginal (cutModStep_dvd (qStar := qStar) hq_sm)
          (singleCutRestrMeasure q x z_minus z_plus (ceilLog2 q) m h₀ u))) ≤
    45 * (5000 : ℝ) ^ 20 * C20 / (ceilLog2 q : ℝ) ^ 3 := by
  classical
  let q₀ := cutModStep qStar q
  have hdvd_cut : q₀ ∣ q := cutModStep_dvd hq_sm
  set k := ceilLog2 q
  have hq_odd : Odd q := by
    by_contra hev
    have h2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.not_odd_iff_even.mp hev))
    have := hq_sm.2 2 Nat.prime_two h2; omega
  have h5_q : 5 ∣ q := dvd_trans h5_q0 (cutModStep_dvd hq_sm)
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt
    have : ceilLog2 q = 0 := by unfold ceilLog2; simp [(by omega : q ≤ 1)]
    omega
  have hceil := ceilLog2_bounds hq_ge2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let goodNew := singleCutGoodNew x u h₀ k
  let goodOld := singleCutGoodOld x z_minus z_plus u k m
  let Γ_restr : ZMod q → ℝ := singleCutRestrMeasure q x z_minus z_plus k m h₀ u
  change l1Dist Γ_restr (uniformLift hdvd_cut (modMarginal hdvd_cut Γ_restr)) ≤
      45 * (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 3
  have hl1_restr :
      l1Dist Γ_restr (uniformLift hdvd_cut (modMarginal hdvd_cut Γ_restr)) ≤
      45 * (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 3 := by
    let DSet : Finset ℕ :=
      (Finset.range (2 * k + 1) ×ˢ (Finset.range (k + 1) ×ˢ Finset.range (k + 1))).image
        (fun p => 3 ^ p.1 * 5 ^ p.2.1 * 7 ^ p.2.2)
    let GoodTags : Finset (Fin 5 × ℕ) :=
      ((Finset.univ : Finset (Fin 5)) ×ˢ DSet).filter (fun M =>
        0 < M.2 ∧
        ((M.2.factorization 3 : ℝ) ≤ (primeMean 3 + 1 / 2000) * (k : ℝ)) ∧
        ((M.2.factorization 5 : ℝ) ≤ (primeMean 5 + 1 / 2000) * (k : ℝ)) ∧
        ((M.2.factorization 7 : ℝ) ≤ (primeMean 7 + 1 / 2000) * (k : ℝ)))
    have hTags_card : (GoodTags.card : ℝ) ≤ 60 * (k : ℝ) ^ 3 := by
      have h1 : GoodTags.card ≤ 5 * ((2 * k + 1) * ((k + 1) * (k + 1))) := by
        calc GoodTags.card ≤ ((Finset.univ : Finset (Fin 5)) ×ˢ DSet).card := Finset.card_filter_le _ _
          _ = 5 * DSet.card := by simp
          _ ≤ 5 * ((2 * k + 1) * ((k + 1) * (k + 1))) :=
                Nat.mul_le_mul_left 5 (Finset.card_image_le.trans (by simp))
      have h1R : (GoodTags.card : ℝ) ≤ 5 * ((2 * (k : ℝ) + 1) * (((k : ℝ) + 1) * ((k : ℝ) + 1))) := by
        exact_mod_cast h1
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have h12 : (2 * (k : ℝ) + 1) * (((k : ℝ) + 1) * ((k : ℝ) + 1)) ≤ 12 * (k : ℝ) ^ 3 := by
        have ha : 2 * (k : ℝ) + 1 ≤ 3 * (k : ℝ) := by linarith
        have hb : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
        have hsq : ((k : ℝ) + 1) * ((k : ℝ) + 1) ≤ (2 * (k : ℝ)) * (2 * (k : ℝ)) :=
          mul_le_mul hb hb (by positivity) (by positivity)
        have hcube := mul_le_mul ha hsq (by positivity) (by positivity)
        linarith
      linarith
    -- For each tag `M = (s_k, D)`, define `p_M`, `w_M`, and older-edges factor `c_M(ξ)`
    let p_M : Fin 5 × ℕ → ZMod q → ℝ := fun M v =>
      ∑ w_new : Fin k → Bool,
        if goodNew M.1 w_new ∧ (wordAff M.1 (List.ofFn w_new)).2.1 = M.2 ∧
           ((inv2PowMod q k * ((wordAff M.1 (List.ofFn w_new)).2.2 : ℤ) : ℤ) : ZMod q) = v then
          ((piNum M.1 : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k)
        else 0
    let w_M : Fin 5 × ℕ → ℝ := fun M =>
      ∑ w_new : Fin k → Bool,
        if goodNew M.1 w_new ∧ (wordAff M.1 (List.ofFn w_new)).2.1 = M.2 then
          ((piNum M.1 : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k)
        else 0
    let F_tag : ℕ → ℕ → Fin 5 → ℂ := fun D A_old s_0 =>
      if (D * A_old).factorization 3 ≤ decCutE3 (k + m) ∧
         (D * A_old).factorization 5 ≤ decCutE5 (k + m) ∧
         (D * A_old).factorization 7 ≤ decCutE7 (k + m) ∧
         z_minus < (x * u) * (2 : ℝ) ^ (k + m) / ((D * A_old : ℕ) : ℝ) ∧
         (x * u) * (2 : ℝ) ^ (k + m) / ((D * A_old : ℕ) : ℝ) ≤ z_plus then
        (((1 : ℝ) / (piNum s_0 : ℝ)) : ℂ)
      else 0
    let c_M : Fin 5 × ℕ → ZMod q → ℂ := fun M ξ =>
      let ξ₁ : ℤ := (ξ.val : ℤ) * inv2PowMod q k * (M.2 : ℤ)
      let g := Nat.gcd ξ₁.natAbs q
      let C := q / g
      let g5 := Nat.gcd C 5
      let q_eff := C / g5
      let ξ_eff : ℤ := ((5 / g5 : ℕ) : ℤ) * (ξ₁ / (g : ℤ))
      (3 : ℂ) * revTaggedFourierSum m M.1 q_eff ξ_eff (F_tag M.2)
    -- Every `(s_k, w_new)` with `goodNew s_k w_new` maps to `(s_k, D) ∈ GoodTags`
    have hmem_tags : ∀ (s_k : Fin 5) (w_new : Fin k → Bool), goodNew s_k w_new →
        (s_k, (wordAff s_k (List.ofFn w_new)).2.1) ∈ GoodTags := by
      intro s_k w_new hgn
      dsimp only [GoodTags]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, wordAff_A_pos _ _, hgn.2.1, hgn.2.2.1, hgn.2.2.2.1⟩
      have hsm := wordAff_A_isSmooth357 s_k (List.ofFn w_new)
      have hfac := wordAff_A_factorization_le s_k (List.ofFn w_new)
      rw [List.length_ofFn] at hfac
      dsimp only [DSet]
      rw [Finset.mem_image]
      refine ⟨((wordAff s_k (List.ofFn w_new)).2.1.factorization 3,
          ((wordAff s_k (List.ofFn w_new)).2.1.factorization 5,
           (wordAff s_k (List.ofFn w_new)).2.1.factorization 7)), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]; omega
      · dsimp; exact (isSmooth357_eq_pow_prod hsm).symm
    -- Exact Fourier factorization: `zmodFourier q Γ_restr ξ = ∑ M ∈ GoodTags, p̂_M ξ * c_M M ξ`
    have hfour_factor : ∀ ξ : ZMod q,
        zmodFourier q (fun a => (Γ_restr a : ℂ)) ξ =
        ∑ M ∈ GoodTags, zmodFourier q (fun v => (p_M M v : ℂ)) ξ * c_M M ξ := by
      intro ξ
      -- Compute `zmodFourier q Γ_restr ξ` directly by linearity and `wordResDist_split_fourier`
      have hlin : zmodFourier q (fun a => (Γ_restr a : ℂ)) ξ =
          ∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
            if goodNew s_k w_new then
              ((((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) *
                eChar ((((ξ.val : ℤ) * inv2PowMod q k * ((wordAff s_k (List.ofFn w_new)).2.2 : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
                c_M (s_k, (wordAff s_k (List.ofFn w_new)).2.1) ξ
            else 0 := by
        unfold zmodFourier
        dsimp only [Γ_restr, singleCutRestrMeasure]
        simp_rw [Complex.ofReal_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s_k _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w_new _
        by_cases hgn : goodNew s_k w_new
        · have hgn' : singleCutGoodNew x u h₀ k s_k w_new := hgn
          simp only [eq_true hgn, eq_true hgn', ↓reduceIte, Complex.ofReal_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          trans (∑ s_0 : Fin 5, ∑ w_old : Fin m → Bool,
              if goodOld s_k (wordAff s_k (List.ofFn w_new)).2.1 s_0 w_old then
                (((1 : ℝ) / (5 * (2 : ℝ) ^ (k + m)) : ℝ) : ℂ) *
                  zmodFourier q (fun a => (wordResDist q (k + m) s_0
                    (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.1
                    (wordAff s_0 (List.ofFn w_new ++ List.ofFn w_old)).2.2 a : ℂ)) ξ
              else 0)
          · apply Finset.sum_congr rfl; intro s_0 _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro w_old _
            by_cases ho : goodOld s_k (wordAff s_k (List.ofFn w_new)).2.1 s_0 w_old
            · have ho' : singleCutGoodOld x z_minus z_plus u k m s_k (wordAff s_k (List.ofFn w_new)).2.1 s_0 w_old := ho
              simp only [eq_true ho, eq_true ho', ↓reduceIte, Complex.ofReal_mul]
              unfold zmodFourier
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro a _; ring
            · have ho' : ¬ singleCutGoodOld x z_minus z_plus u k m s_k (wordAff s_k (List.ofFn w_new)).2.1 s_0 w_old := ho
              simp only [eq_false ho, eq_false ho', ↓reduceIte, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
          · dsimp only [c_M, revTaggedFourierSum]
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro s_0 _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro w_old _
            by_cases ho : goodOld s_k (wordAff s_k (List.ofFn w_new)).2.1 s_0 w_old
            · have hs_eq : (wordAff s_0 (List.ofFn w_old)).1 = s_k := ho.1
              have hsp := wordResDist_split_fourier hq_odd h5_q k m s_0 (List.ofFn w_new) (List.ofFn w_old)
                List.length_ofFn ξ
              rw [hs_eq] at hsp
              simp only [ho, hs_eq, ↓reduceIte]
              rw [hsp]
              have hF_eq : F_tag (wordAff s_k (List.ofFn w_new)).2.1 (wordAff s_0 (List.ofFn w_old)).2.1 s_0 =
                  (((1 : ℝ) / (piNum s_0 : ℝ)) : ℂ) := by
                dsimp only [F_tag]
                simp only [ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2, and_self, ↓reduceIte]
              rw [hF_eq]
              have hps_ne : (piNum s_k : ℂ) ≠ 0 := by exact_mod_cast (piNum_pos_real s_k).ne'
              have hps0_ne : (piNum s_0 : ℂ) ≠ 0 := by exact_mod_cast (piNum_pos_real s_0).ne'
              push_cast
              rw [pow_add]
              field_simp [hps_ne, hps0_ne]
              ring
            · by_cases hs : (wordAff s_0 (List.ofFn w_old)).1 = s_k
              · have hF0 : F_tag (wordAff s_k (List.ofFn w_new)).2.1 (wordAff s_0 (List.ofFn w_old)).2.1 s_0 = 0 := by
                  dsimp only [F_tag]
                  have hnot : ¬ ((wordAff s_k (List.ofFn w_new)).2.1 * (wordAff s_0 (List.ofFn w_old)).2.1).factorization 3 ≤ decCutE3 (k + m) ∨
                      ¬ ((wordAff s_k (List.ofFn w_new)).2.1 * (wordAff s_0 (List.ofFn w_old)).2.1).factorization 5 ≤ decCutE5 (k + m) ∨
                      ¬ ((wordAff s_k (List.ofFn w_new)).2.1 * (wordAff s_0 (List.ofFn w_old)).2.1).factorization 7 ≤ decCutE7 (k + m) ∨
                      ¬ z_minus < (x * u) * (2 : ℝ) ^ (k + m) / (((wordAff s_k (List.ofFn w_new)).2.1 * (wordAff s_0 (List.ofFn w_old)).2.1 : ℕ) : ℝ) ∨
                      ¬ (x * u) * (2 : ℝ) ^ (k + m) / (((wordAff s_k (List.ofFn w_new)).2.1 * (wordAff s_0 (List.ofFn w_old)).2.1 : ℕ) : ℝ) ≤ z_plus := by
                    by_contra hall
                    push Not at hall
                    exact ho ⟨hs, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2⟩
                  split_ifs with hcond
                  · rcases hnot with h | h | h | h | h
                    · exact absurd hcond.1 h
                    · exact absurd hcond.2.1 h
                    · exact absurd hcond.2.2.1 h
                    · exact absurd hcond.2.2.2.1 h
                    · exact absurd hcond.2.2.2.2 h
                  · rfl
                simp [ho, hs, hF0]
              · simp [ho, hs]
        · have hgn' : ¬ singleCutGoodNew x u h₀ k s_k w_new := hgn
          simp only [eq_false hgn, eq_false hgn', ↓reduceIte, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
      rw [hlin]
      -- Compute `zmodFourier q p_M ξ` for each `M`
      have hpM_four : ∀ M : Fin 5 × ℕ,
          zmodFourier q (fun v => (p_M M v : ℂ)) ξ =
          ∑ w_new : Fin k → Bool,
            if goodNew M.1 w_new ∧ (wordAff M.1 (List.ofFn w_new)).2.1 = M.2 then
              ((((piNum M.1 : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) *
                eChar ((((ξ.val : ℤ) * inv2PowMod q k * ((wordAff M.1 (List.ofFn w_new)).2.2 : ℤ) : ℤ) : ℝ) / (q : ℝ))
            else 0 := by
        intro M
        unfold zmodFourier
        dsimp only [p_M]
        simp_rw [Complex.ofReal_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w_new _
        set v₀ : ZMod q := ((inv2PowMod q k * ((wordAff M.1 (List.ofFn w_new)).2.2 : ℤ) : ℤ) : ZMod q)
        rw [Finset.sum_eq_single v₀]
        · by_cases h : goodNew M.1 w_new ∧ (wordAff M.1 (List.ofFn w_new)).2.1 = M.2
          · simp only [h, and_self, ↓reduceIte]
            congr 1
            have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
            have hv₀_mod : (v₀.val : ℤ) ≡ inv2PowMod q k * ((wordAff M.1 (List.ofFn w_new)).2.2 : ℤ) [ZMOD (q : ℤ)] := by
              have hc : ((v₀.val : ℤ) : ZMod q) = v₀ := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
              exact (ZMod.intCast_eq_intCast_iff _ _ q).mp hc
            have hmul : ((ξ.val * v₀.val : ℕ) : ℤ) ≡
                (ξ.val : ℤ) * inv2PowMod q k * ((wordAff M.1 (List.ofFn w_new)).2.2 : ℤ) [ZMOD (q : ℤ)] := by
              have := hv₀_mod.mul_left (ξ.val : ℤ)
              simpa [mul_assoc] using this
            have hcast : (((ξ.val * v₀.val : ℕ) : ℝ) / (q : ℝ)) =
                ((((ξ.val * v₀.val : ℕ) : ℤ) : ℝ) / (q : ℝ)) := by push_cast; rfl
            rw [hcast]
            exact eChar_div_congr hq_pos hmul
          · simp [h]
        · intro v _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ v₀) h
      simp_rw [hpM_four, Finset.sum_mul]
      -- Group `(s_k, w_new)` by `M = (s_k, (wordAff s_k (List.ofFn w_new)).2.1) ∈ GoodTags`
      trans (∑ M ∈ GoodTags, ∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
          if (s_k, (wordAff s_k (List.ofFn w_new)).2.1) = M ∧ goodNew s_k w_new then
            ((((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) *
              eChar ((((ξ.val : ℤ) * inv2PowMod q k * ((wordAff s_k (List.ofFn w_new)).2.2 : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
              c_M M ξ
          else 0)
      · conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s_k _
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w_new _
        by_cases hgn : goodNew s_k w_new
        · simp only [eq_true hgn, ↓reduceIte, and_true]
          rw [Finset.sum_eq_single (s_k, (wordAff s_k (List.ofFn w_new)).2.1)]
          · simp only [↓reduceIte]
          · intro M _ hne
            have hne' : ¬ ((s_k, (wordAff s_k (List.ofFn w_new)).2.1) = M) := fun h => hne h.symm
            simp only [eq_false hne', ↓reduceIte]
          · intro hnot; exact absurd (hmem_tags s_k w_new hgn) hnot
        · simp only [eq_false hgn, and_false, ↓reduceIte, Finset.sum_const_zero]
      · apply Finset.sum_congr rfl; intro M _
        rw [Finset.sum_eq_single M.1]
        · apply Finset.sum_congr rfl; intro w_new _
          have hiff : ((M.1, (wordAff M.1 (List.ofFn w_new)).2.1) = M ∧ goodNew M.1 w_new) ↔
              (goodNew M.1 w_new ∧ (wordAff M.1 (List.ofFn w_new)).2.1 = M.2) := by
            rcases M with ⟨ms, mD⟩
            constructor
            · rintro ⟨heq, hgn⟩; exact ⟨hgn, congrArg Prod.snd heq⟩
            · rintro ⟨hgn, hD⟩; exact ⟨Prod.ext rfl hD, hgn⟩
          by_cases h : goodNew M.1 w_new ∧ (wordAff M.1 (List.ofFn w_new)).2.1 = M.2
          · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte]
          · simp only [eq_false h, eq_false (mt hiff.mp h), ↓reduceIte, zero_mul]
        · intro s_k _ hne
          apply Finset.sum_eq_zero; intro w_new _
          have hnot : ¬ (s_k, (wordAff s_k (List.ofFn w_new)).2.1) = M := fun h => hne (congrArg Prod.fst h)
          simp only [eq_false hnot, false_and, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ M.1) h
    -- Uniform decay of `‖c_M M ξ‖` for every `M ∈ GoodTags` and discarded `ξ`
    let DiscFreqs : Finset (ZMod q) := Finset.univ.filter (fun ξ : ZMod q => ¬ ((q / q₀) ∣ ξ.val))
    have hcM_bound : ∀ M ∈ GoodTags, ∀ ξ ∈ DiscFreqs,
        ‖c_M M ξ‖ ≤ 3 * (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 20 := by
      intro M hM ξ hξ
      have hM_prop := (Finset.mem_filter.mp hM).2
      have hdisc : ¬ ((q / cutModStep qStar q) ∣ ξ.val) := (Finset.mem_filter.mp hξ).2
      have hvp : ∀ p : ℕ, p = 3 ∨ p = 5 ∨ p = 7 →
          (M.2.factorization p : ℝ) ≤ (primeMean p + 1 / 2000) * (ceilLog2 q : ℝ) := by
        intro p hp
        rcases hp with rfl | rfl | rfl
        · exact hM_prop.2.1
        · exact hM_prop.2.2.1
        · exact hM_prop.2.2.2
      have hcond := discarded_freq_conductor_lb hq_sm M.2 hM_prop.1 hvp ξ hdisc
      rcases hcond with ⟨hqeff_odd, hcop_eff, h3_le⟩
      set ξ₁ : ℤ := (ξ.val : ℤ) * inv2PowMod q k * (M.2 : ℤ)
      set g := Nat.gcd ξ₁.natAbs q
      set C := q / g
      set g5 := Nat.gcd C 5
      set q_eff := C / g5
      set ξ_eff : ℤ := ((5 / g5 : ℕ) : ℤ) * (ξ₁ / (g : ℤ))
      have h3_ge : 10 ≤ 3 ^ (k / 2000) := by
        have h1 : 3 ≤ k / 2000 := by omega
        calc 10 ≤ 3 ^ 3 := by decide
          _ ≤ 3 ^ (k / 2000) := Nat.pow_le_pow_right (by omega) h1
      change 3 ^ (k / 2000) ≤ 5 * q_eff at h3_le
      have hqeff_ge2 : 2 ≤ q_eff := by omega
      have hlog_ge : (k : ℝ) / 5000 ≤ 1 + Real.log (q_eff : ℝ) := by
        have h3R : (3 : ℝ) ^ (k / 2000) ≤ 5 * (q_eff : ℝ) := by exact_mod_cast h3_le
        have hqeff_pos : (0 : ℝ) < (q_eff : ℝ) := by exact_mod_cast (by omega : 0 < q_eff)
        have hlog3 : (2 / 3 : ℝ) ≤ Real.log 3 := by
          have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
          rw [one_div, Real.log_inv] at h; linarith
        have hlog5 : Real.log 5 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
        have h1 := Real.log_le_log (by positivity) h3R
        rw [Real.log_pow, Real.log_mul (by norm_num) hqeff_pos.ne'] at h1
        have hkdiv : (k : ℝ) / 2000 - 1 ≤ ((k / 2000 : ℕ) : ℝ) := by
          have : k < 2000 * (k / 2000) + 2000 := by omega
          have : (k : ℝ) < 2000 * ((k / 2000 : ℕ) : ℝ) + 2000 := by exact_mod_cast this
          linarith
        have hkR : (224000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        have hmul : ((k / 2000 : ℕ) : ℝ) * (2 / 3 : ℝ) ≤ ((k / 2000 : ℕ) : ℝ) * Real.log 3 :=
          mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg _)
        linarith
      have hF_bnd : ∀ A_old s_0, ‖F_tag M.2 A_old s_0‖ ≤ 1 := by
        intro A_old s_0
        dsimp only [F_tag]
        split_ifs
        · rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by have := piNum_pos_real s_0; positivity),
            div_le_one (piNum_pos_real s_0)]
          fin_cases s_0 <;> norm_num [piNum]
        · norm_num
      have hf20 := hFour20 m M.1 q_eff hqeff_odd hqeff_ge2 ξ_eff hcop_eff (F_tag M.2) hF_bnd
      have hpow_le : ((k : ℝ) / 5000) ^ 20 ≤ (1 + Real.log (q_eff : ℝ)) ^ 20 :=
        pow_le_pow_left₀ (by positivity) hlog_ge 20
      have hdiv_le : C20 / (1 + Real.log (q_eff : ℝ)) ^ 20 ≤
          (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 20 := by
        calc C20 / (1 + Real.log (q_eff : ℝ)) ^ 20
            ≤ C20 / ((k : ℝ) / 5000) ^ 20 := div_le_div_of_nonneg_left hC20_nn (by positivity) hpow_le
          _ = (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 20 := by
                rw [div_pow]; field_simp [hk_pos.ne']
      dsimp only [c_M]
      rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
      calc 3 * ‖revTaggedFourierSum m M.1 q_eff ξ_eff (F_tag M.2)‖
          ≤ 3 * (C20 / (1 + Real.log (q_eff : ℝ)) ^ 20) := mul_le_mul_of_nonneg_left hf20 (by norm_num)
        _ ≤ 3 * ((5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 20) := mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
        _ = 3 * (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 20 := by ring
    -- Total tag weight `∑ M ∈ GoodTags, w_M ≤ 1`
    have hsum_wM : (∑ M ∈ GoodTags, w_M M) ≤ 1 := by
      calc
        (∑ M ∈ GoodTags, w_M M)
            = ∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
                if goodNew s_k w_new then ((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k) else 0 := by
              dsimp only [w_M]
              trans (∑ M ∈ GoodTags, ∑ s_k : Fin 5, ∑ w_new : Fin k → Bool,
                  if (s_k, (wordAff s_k (List.ofFn w_new)).2.1) = M ∧ goodNew s_k w_new then
                    ((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k)
                  else 0)
              · apply Finset.sum_congr rfl; intro M _
                rw [Finset.sum_eq_single M.1]
                · apply Finset.sum_congr rfl; intro w_new _
                  rcases M with ⟨ms, mD⟩
                  by_cases h : goodNew ms w_new ∧ (wordAff ms (List.ofFn w_new)).2.1 = mD
                  · simp [h]
                  · simp [h, and_comm]
                · intro s_k _ hne
                  apply Finset.sum_eq_zero; intro w_new _
                  have : ¬ (s_k, (wordAff s_k (List.ofFn w_new)).2.1) = M := fun h => hne (congrArg Prod.fst h)
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ M.1) h
              · rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro s_k _
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro w_new _
                by_cases hgn : goodNew s_k w_new
                · simp only [hgn, ↓reduceIte, and_true]
                  rw [Finset.sum_eq_single (s_k, (wordAff s_k (List.ofFn w_new)).2.1)]
                  · simp
                  · intro M _ hne; simp [hne.symm]
                  · intro hnot; exact absurd (hmem_tags s_k w_new hgn) hnot
                · simp [hgn]
        _ ≤ ∑ s_k : Fin 5, ∑ _w_new : Fin k → Bool, ((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k) := by
              apply Finset.sum_le_sum; intro s_k _
              apply Finset.sum_le_sum; intro w_new _
              split_ifs
              · exact le_rfl
              · have := piNum_pos_real s_k; positivity
        _ = 1 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
                Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
              have hsimp : ∀ s_k : Fin 5,
                  ((2 ^ k : ℕ) : ℝ) * (((piNum s_k : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ k)) =
                  (piNum s_k : ℝ) / 15 := by
                intro s_k; push_cast; field_simp
              simp_rw [hsimp]
              simp [Fin.sum_univ_five, piNum]; norm_num
    -- Assemble `l1Dist_uniformLift_modMarginal_le_fourier` + `l2_triangle_sum` + `tag_parseval_bound` + Cauchy–Schwarz!
    have hparseval_M : ∀ M ∈ GoodTags,
        Real.sqrt (∑ ξ ∈ DiscFreqs, ‖zmodFourier q (fun v => (p_M M v : ℂ)) ξ * c_M M ξ‖ ^ 2) ≤
        (3 * (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 20) * Real.sqrt ((2 * (k : ℝ) ^ 30 + 1) * w_M M) := by
      intro M hM
      set B_c : ℝ := 3 * (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 20
      have hBc_nn : 0 ≤ B_c := by positivity
      have h1 : (∑ ξ ∈ DiscFreqs, ‖zmodFourier q (fun v => (p_M M v : ℂ)) ξ * c_M M ξ‖ ^ 2) ≤
          B_c ^ 2 * ∑ ξ : ZMod q, ‖zmodFourier q (fun v => (p_M M v : ℂ)) ξ‖ ^ 2 := by
        calc
          (∑ ξ ∈ DiscFreqs, ‖zmodFourier q (fun v => (p_M M v : ℂ)) ξ * c_M M ξ‖ ^ 2)
              ≤ ∑ ξ ∈ DiscFreqs, B_c ^ 2 * ‖zmodFourier q (fun v => (p_M M v : ℂ)) ξ‖ ^ 2 := by
                apply Finset.sum_le_sum; intro ξ hξ
                rw [norm_mul, mul_pow, mul_comm]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (norm_nonneg _) (hcM_bound M hM ξ hξ) 2) (by positivity)
          _ = B_c ^ 2 * ∑ ξ ∈ DiscFreqs, ‖zmodFourier q (fun v => (p_M M v : ℂ)) ξ‖ ^ 2 := by
                rw [← Finset.mul_sum]
          _ ≤ B_c ^ 2 * ∑ ξ : ZMod q, ‖zmodFourier q (fun v => (p_M M v : ℂ)) ξ‖ ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
                  (sq_nonneg B_c)
      have htp := tag_parseval_bound hq_odd k hceil.1 hceil.2 M.1 M.2 (goodNew M.1)
        (fun w hw => hw.2.2.2.2)
      have h2 : B_c ^ 2 * ∑ ξ : ZMod q, ‖zmodFourier q (fun v => (p_M M v : ℂ)) ξ‖ ^ 2 ≤
          B_c ^ 2 * ((2 * (k : ℝ) ^ 30 + 1) * w_M M) :=
        mul_le_mul_of_nonneg_left htp (sq_nonneg B_c)
      calc
        Real.sqrt (∑ ξ ∈ DiscFreqs, ‖zmodFourier q (fun v => (p_M M v : ℂ)) ξ * c_M M ξ‖ ^ 2)
            ≤ Real.sqrt (B_c ^ 2 * ((2 * (k : ℝ) ^ 30 + 1) * w_M M)) :=
              Real.sqrt_le_sqrt (h1.trans h2)
        _ = B_c * Real.sqrt ((2 * (k : ℝ) ^ 30 + 1) * w_M M) := by
              rw [Real.sqrt_mul (sq_nonneg B_c), Real.sqrt_sq hBc_nn]
    have hcs_tags :
        (∑ M ∈ GoodTags, Real.sqrt (w_M M)) ≤ Real.sqrt ((GoodTags.card : ℝ) * 1) := by
      have hw_nn : ∀ M, 0 ≤ w_M M := fun M => Finset.sum_nonneg (fun _ _ => by
        split_ifs
        · have := piNum_pos_real M.1; positivity
        · exact le_rfl)
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq GoodTags (fun _ => (1 : ℝ)) (fun M => Real.sqrt (w_M M))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq
      have hsq_rw : (∑ M ∈ GoodTags, (Real.sqrt (w_M M)) ^ 2) = ∑ M ∈ GoodTags, w_M M :=
        Finset.sum_congr rfl (fun M _ => Real.sq_sqrt (hw_nn M))
      rw [hsq_rw] at hsq
      have hnn : 0 ≤ ∑ M ∈ GoodTags, Real.sqrt (w_M M) := Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt (hsq.trans (mul_le_mul_of_nonneg_left hsum_wM (Nat.cast_nonneg _)))
    have hsqrt_prod :
        Real.sqrt (2 * (k : ℝ) ^ 30 + 1) * Real.sqrt ((GoodTags.card : ℝ) * 1) ≤ 15 * (k : ℝ) ^ 17 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have h1 : 2 * (k : ℝ) ^ 30 + 1 ≤ 3 * (k : ℝ) ^ 30 := by
        have : (1 : ℝ) ≤ (k : ℝ) ^ 30 := one_le_pow₀ hk1
        linarith
      have h2 : (3 * (k : ℝ) ^ 30) * (60 * (k : ℝ) ^ 3) ≤ (15 * (k : ℝ) ^ 17) ^ 2 := by
        have hk33 : (k : ℝ) ^ 33 ≤ (k : ℝ) ^ 34 :=
          pow_le_pow_right₀ hk1 (by omega)
        have : (3 * (k : ℝ) ^ 30) * (60 * (k : ℝ) ^ 3) = 180 * (k : ℝ) ^ 33 := by ring
        have : (15 * (k : ℝ) ^ 17) ^ 2 = 225 * (k : ℝ) ^ 34 := by ring
        nlinarith [pow_nonneg hk_pos.le 33]
      calc
        Real.sqrt (2 * (k : ℝ) ^ 30 + 1) * Real.sqrt ((GoodTags.card : ℝ) * 1)
            = Real.sqrt ((2 * (k : ℝ) ^ 30 + 1) * ((GoodTags.card : ℝ) * 1)) :=
              (Real.sqrt_mul (by positivity) _).symm
        _ ≤ Real.sqrt ((3 * (k : ℝ) ^ 30) * (60 * (k : ℝ) ^ 3)) := by
              apply Real.sqrt_le_sqrt
              rw [mul_one]
              exact mul_le_mul h1 hTags_card (Nat.cast_nonneg _) (by positivity)
        _ ≤ Real.sqrt ((15 * (k : ℝ) ^ 17) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 15 * (k : ℝ) ^ 17 := Real.sqrt_sq (by positivity)
    calc
      l1Dist Γ_restr (uniformLift hdvd_cut (modMarginal hdvd_cut Γ_restr))
          ≤ Real.sqrt (∑ ξ ∈ DiscFreqs, ‖zmodFourier q (fun a => (Γ_restr a : ℂ)) ξ‖ ^ 2) :=
            l1Dist_uniformLift_modMarginal_le_fourier hdvd_cut Γ_restr
      _ = Real.sqrt (∑ ξ ∈ DiscFreqs, ‖∑ M ∈ GoodTags, zmodFourier q (fun v => (p_M M v : ℂ)) ξ * c_M M ξ‖ ^ 2) := by
            congr 1; apply Finset.sum_congr rfl; intro ξ _; rw [hfour_factor ξ]
      _ ≤ ∑ M ∈ GoodTags, Real.sqrt (∑ ξ ∈ DiscFreqs, ‖zmodFourier q (fun v => (p_M M v : ℂ)) ξ * c_M M ξ‖ ^ 2) :=
            l2_triangle_sum GoodTags DiscFreqs (fun M ξ => zmodFourier q (fun v => (p_M M v : ℂ)) ξ * c_M M ξ)
      _ ≤ ∑ M ∈ GoodTags, (3 * (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 20) *
            Real.sqrt ((2 * (k : ℝ) ^ 30 + 1) * w_M M) :=
            Finset.sum_le_sum hparseval_M
      _ = (3 * (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 20) * Real.sqrt (2 * (k : ℝ) ^ 30 + 1) *
            ∑ M ∈ GoodTags, Real.sqrt (w_M M) := by
            rw [← Finset.mul_sum, mul_assoc (3 * (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 20)]
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro M _
            rw [Real.sqrt_mul (by positivity)]
      _ ≤ (3 * (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 20) *
            (Real.sqrt (2 * (k : ℝ) ^ 30 + 1) * Real.sqrt ((GoodTags.card : ℝ) * 1)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcs_tags (Real.sqrt_nonneg _)) (by positivity)
      _ ≤ (3 * (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 20) * (15 * (k : ℝ) ^ 17) :=
            mul_le_mul_of_nonneg_left hsqrt_prod (by positivity)
      _ = 45 * (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 3 := by
            field_simp [hk_pos.ne']; ring
  exact hl1_restr

/-- **Single-cut `L^1` contraction (`stages-3-4-transport-density.md`, Proposition 2.1 core):**
    Given any `C_20 ≥ 0` from `Stage2Fourier.all_orders_tagged_fourier_decay 20`, at a single cut
    `q → q₀ := cutModStep qStar q` with `k := ceilLog2 q` satisfying `224000 ≤ k`, `h₀ ≤ k`, `k ≤ n`,
    and `5 ∣ q₀`, replacing `retainedAgeMeasure q` by the uniform lift of its `q₀`-marginal incurs
    `L^1` error bounded by
    `(45000 + 45 * 5000 ^ 20 * C_20) / k^3 + 18 * exp(-k / 230400000000)`. -/
theorem single_cut_l1_bound {C20 : ℝ} (hC20_nn : 0 ≤ C20)
    (hFour20 : ∀ (m : ℕ) (u : Fin 5) (q' : ℕ), Odd q' → 2 ≤ q' →
      ∀ (ξ : ℤ), Nat.Coprime ξ.natAbs q' →
        ∀ (F : ℕ → Fin 5 → ℂ), (∀ A s, ‖F A s‖ ≤ 1) →
          ‖revTaggedFourierSum m u q' ξ F‖ ≤ C20 / (1 + Real.log (q' : ℝ)) ^ 20)
    {qStar q : ℕ} [NeZero q] (hq_sm : IsSmooth357 q)
    (h5_q0 : 5 ∣ cutModStep qStar q)
    (x z_minus z_plus : ℝ) (n h₀ : ℕ) (u : ℝ)
    (hk_ge : 224000 ≤ ceilLog2 q) (hh₀_le : h₀ ≤ ceilLog2 q) (hk_le_n : ceilLog2 q ≤ n) :
    l1Dist (retainedAgeMeasure q x z_minus z_plus n h₀ u)
      (uniformLift (cutModStep_dvd (qStar := qStar) hq_sm)
        (modMarginal (cutModStep_dvd (qStar := qStar) hq_sm)
          (retainedAgeMeasure q x z_minus z_plus n h₀ u))) ≤
    (45000 + 45 * (5000 : ℝ) ^ 20 * C20) / (ceilLog2 q : ℝ) ^ 3 +
      18 * Real.exp (-(ceilLog2 q : ℝ) / 230400000000) := by
  let q₀ := cutModStep qStar q
  have hdvd_cut : q₀ ∣ q := cutModStep_dvd hq_sm
  set k := ceilLog2 q
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk_le_n
  have h5_q : 5 ∣ q := dvd_trans h5_q0 (cutModStep_dvd hq_sm)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let Γ_full : ZMod q → ℝ := retainedAgeMeasure q x z_minus z_plus (k + m) h₀ u
  let Γ_restr : ZMod q → ℝ := singleCutRestrMeasure q x z_minus z_plus k m h₀ u
  have hl1_trunc : l1Dist Γ_full Γ_restr ≤
      15300 / (k : ℝ) ^ 3 + 9 * Real.exp (-(k : ℝ) / 230400000000) :=
    single_cut_trunc_bound h5_q x z_minus z_plus k m h₀ u hk_ge hh₀_le
  have hl1_restr : l1Dist Γ_restr (uniformLift hdvd_cut (modMarginal hdvd_cut Γ_restr)) ≤
      45 * (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 3 :=
    single_cut_fourier_bound hC20_nn hFour20 hq_sm h5_q0 x z_minus z_plus m h₀ u hk_ge
  -- Step 3: Combine truncation + restricted Fourier bound via triangle inequality & lift isometry
  have htri1 := l1Dist_triangle Γ_full Γ_restr
    (uniformLift hdvd_cut (modMarginal hdvd_cut Γ_restr))
  have htri2 := l1Dist_triangle Γ_full
    (uniformLift hdvd_cut (modMarginal hdvd_cut Γ_restr))
    (uniformLift hdvd_cut (modMarginal hdvd_cut Γ_full))
  have hlift_diff :
      l1Dist (uniformLift hdvd_cut (modMarginal hdvd_cut Γ_restr))
             (uniformLift hdvd_cut (modMarginal hdvd_cut Γ_full)) ≤
      l1Dist Γ_full Γ_restr := by
    rw [l1Dist_uniformLift, l1Dist_comm]
    exact l1Dist_modMarginal_le hdvd_cut Γ_full Γ_restr
  have hadd : (45000 + 45 * (5000 : ℝ) ^ 20 * C20) / (k : ℝ) ^ 3 =
      45000 / (k : ℝ) ^ 3 + 45 * (5000 : ℝ) ^ 20 * C20 / (k : ℝ) ^ 3 := by ring
  rw [hadd]
  have h30600 : 2 * (15300 / (k : ℝ) ^ 3) ≤ 45000 / (k : ℝ) ^ 3 := by
    have h2eq : 2 * (15300 / (k : ℝ) ^ 3) = 30600 / (k : ℝ) ^ 3 := by ring
    have hle : (30600 : ℝ) / (k : ℝ) ^ 3 ≤ 45000 / (k : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hk_pos.le 3)
    linarith
  linarith

/-- Helper: contributing ages in `idealAgeMeasure` satisfy `Real.log x / 10000 < n`. -/
lemma idealAgeMeasure_eq_zero_of_small_n {q : ℕ} [NeZero q] (x z_minus z_plus : ℝ)
    (hx : 1 < x) (hz : x ^ stageAlpha ≤ z_minus) {u : ℝ} (hu : u ≤ 1)
    {n : ℕ} (hn : (n : ℝ) ≤ Real.log x / 10000) (a : ZMod q) :
    idealAgeMeasure q x z_minus z_plus n u a = 0 := by
  unfold idealAgeMeasure
  apply Finset.sum_eq_zero; intro s _
  apply Finset.sum_eq_zero; intro w _
  have hnot : ¬ idealAdmits x z_minus z_plus s (List.ofFn w) u := by
    intro hadm
    have hlo := hadm.2.1
    rw [List.length_ofFn] at hlo
    unfold idealVal at hlo
    have hdrop : List.drop n (List.ofFn w) = [] := by
      rw [List.drop_eq_nil_iff]; simp
    have htake : List.take n (List.ofFn w) = List.ofFn w := by
      rw [List.take_of_length_le]; simp
    rw [hdrop, htake] at hlo
    simp only [wordAff] at hlo
    have hA_ge1 : (1 : ℝ) ≤ ((wordAff s (List.ofFn w)).2.1 : ℝ) := by
      exact_mod_cast wordAff_A_pos s (List.ofFn w)
    have hdiv_le : x * u * (2 : ℝ) ^ n / ((wordAff s (List.ofFn w)).2.1 : ℝ) ≤ x * (2 : ℝ) ^ n := by
      have hx_pos : 0 < x := by linarith
      have h1 : x * u * (2 : ℝ) ^ n / ((wordAff s (List.ofFn w)).2.1 : ℝ) ≤ x * (2 : ℝ) ^ n := by
        by_cases hu0 : 0 ≤ u
        · have ha : x * u * (2 : ℝ) ^ n / ((wordAff s (List.ofFn w)).2.1 : ℝ) ≤ x * u * (2 : ℝ) ^ n :=
            div_le_self (by positivity) hA_ge1
          have hb : x * u * (2 : ℝ) ^ n ≤ x * (2 : ℝ) ^ n := by
            nlinarith [show (0 : ℝ) < x * (2 : ℝ) ^ n by positivity]
          exact ha.trans hb
        · have hneg : x * u * (2 : ℝ) ^ n ≤ 0 := by nlinarith [show (0 : ℝ) < x * (2 : ℝ) ^ n by positivity]
          have hpos : 0 < x * (2 : ℝ) ^ n := by positivity
          have : x * u * (2 : ℝ) ^ n / ((wordAff s (List.ofFn w)).2.1 : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hneg (by linarith)
          linarith
      exact h1
    have hlt : x ^ stageAlpha < x * (2 : ℝ) ^ n := lt_of_le_of_lt hz (lt_of_lt_of_le hlo hdiv_le)
    have hx_pos : 0 < x := by linarith
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hx_pos _) hlt
    rw [Real.log_rpow hx_pos, Real.log_mul hx_pos.ne' (by positivity), Real.log_pow] at hlog
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnlog : (n : ℝ) * Real.log 2 ≤ (n : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) hlog2
    unfold stageAlpha at hlog
    linarith
  simp only [hnot, ↓reduceIte]

/-- Helper: `L^1` error between `idealAgeMeasure` and `retainedAgeMeasure` at a single age `n`
    with `h₀ ≥ 10200` and `n ≥ 112000`. -/
lemma idealAgeMeasure_l1Dist_retained {q : ℕ} [NeZero q] (h5 : 5 ∣ q)
    (x z_minus z_plus : ℝ) (hx : 0 < x) {u : ℝ} (hu : 1 / 2 < u)
    {n h₀ : ℕ} (hn : 112000 ≤ n) (hh₀ : 10200 ≤ h₀) :
    l1Dist (idealAgeMeasure q x z_minus z_plus n u) (retainedAgeMeasure q x z_minus z_plus n h₀ u) ≤
      9 * Real.exp (-(n : ℝ) / 57600000000) +
      (1399680003 : ℝ) * Real.exp (-(h₀ : ℝ) / 466560000) := by
  let badPath : Fin 5 → (Fin n → Bool) → Prop := fun s w =>
    ((primeMean 3 + 1 / 1000) * (n : ℝ) < ((wordAff s (List.ofFn w)).2.1.factorization 3 : ℝ)) ∨
    ((primeMean 5 + 1 / 1000) * (n : ℝ) < ((wordAff s (List.ofFn w)).2.1.factorization 5 : ℝ)) ∨
    ((primeMean 7 + 1 / 1000) * (n : ℝ) < ((wordAff s (List.ofFn w)).2.1.factorization 7 : ℝ)) ∨
    (∃ j ∈ Finset.Ioc h₀ n,
      (j : ℝ) * Real.log 2 -
        Real.log ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
          (List.take j (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2)
  classical
  have hdec_ge : ∀ (p : ℕ), (p = 3 ∨ p = 5 ∨ p = 7) →
      (primeMean p + 1 / 1000 : ℝ) * (n : ℝ) ≤
        ((if p = 3 then decCutE3 n else if p = 5 then decCutE5 n else decCutE7 n : ℕ) : ℝ) := by
    intro p hp
    rcases hp with rfl | rfl | rfl
    · simp [primeMean, decCutE3]
      have h1 : 803 * n ≤ 3000 * ((803 * n + 2999) / 3000) := by omega
      have h1R : (803 : ℝ) * (n : ℝ) ≤ 3000 * (((803 * n + 2999) / 3000 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    · simp [primeMean, decCutE5]
      have h1 : 503 * n ≤ 3000 * ((503 * n + 2999) / 3000) := by omega
      have h1R : (503 : ℝ) * (n : ℝ) ≤ 3000 * (((503 * n + 2999) / 3000 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    · simp [primeMean, decCutE7]
      have h1 : 103 * n ≤ 3000 * ((103 * n + 2999) / 3000) := by omega
      have h1R : (103 : ℝ) * (n : ℝ) ≤ 3000 * (((103 * n + 2999) / 3000 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
  -- Pointwise: any disagreement between `idealAgeMeasure` and `retainedAgeMeasure` implies `badPath s w`
  have hpt_le : ∀ a : ZMod q,
      |idealAgeMeasure q x z_minus z_plus n u a - retainedAgeMeasure q x z_minus z_plus n h₀ u a| ≤
      ∑ s : Fin 5, ∑ w : Fin n → Bool,
        if badPath s w then
          ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) *
            wordResDist q n s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a
        else 0 := by
    intro a
    unfold idealAgeMeasure retainedAgeMeasure
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro s _
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro w _
    have hwt_nn : 0 ≤ ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) *
        wordResDist q n s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a :=
      mul_nonneg (by positivity) (wordResDist_nonneg _ _ _ _ _ _)
    by_cases hbp : badPath s w
    · simp only [hbp, ↓reduceIte]
      split_ifs
      · rw [sub_self, abs_zero]; exact hwt_nn
      · rw [sub_zero, abs_of_nonneg hwt_nn]
      · rw [zero_sub, abs_neg, abs_of_nonneg hwt_nn]
      · rw [sub_self, abs_zero]; exact hwt_nn
    · simp only [hbp, ↓reduceIte]
      -- When `¬ badPath s w`, the two predicates are equivalent!
      have hiff :
          idealAdmits x z_minus z_plus s (List.ofFn w) u ↔
          ((wordAff s (List.ofFn w)).2.1.factorization 3 ≤ decCutE3 n ∧
           (wordAff s (List.ofFn w)).2.1.factorization 5 ≤ decCutE5 n ∧
           (wordAff s (List.ofFn w)).2.1.factorization 7 ≤ decCutE7 n ∧
           (∀ i ∈ Finset.Icc 1 h₀, x < idealVal s (List.ofFn w) i (x * u)) ∧
           z_minus < idealVal s (List.ofFn w) n (x * u) ∧
           idealVal s (List.ofFn w) n (x * u) ≤ z_plus) := by
        dsimp only [badPath] at hbp
        push Not at hbp
        rcases hbp with ⟨h3le, h5le, h7le, hbar_gt⟩
        have h3N : (wordAff s (List.ofFn w)).2.1.factorization 3 ≤ decCutE3 n := by
          have h := hdec_ge 3 (Or.inl rfl)
          simp only [↓reduceIte] at h
          exact_mod_cast h3le.trans h
        have h5N : (wordAff s (List.ofFn w)).2.1.factorization 5 ≤ decCutE5 n := by
          have h := hdec_ge 5 (Or.inr (Or.inl rfl))
          simp only [show (5 : ℕ) ≠ 3 by decide, ↓reduceIte] at h
          exact_mod_cast h5le.trans h
        have h7N : (wordAff s (List.ofFn w)).2.1.factorization 7 ≤ decCutE7 n := by
          have h := hdec_ge 7 (Or.inr (Or.inr rfl))
          simp only [show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 5 by decide, ↓reduceIte] at h
          exact_mod_cast h7le.trans h
        unfold idealAdmits
        rw [List.length_ofFn]
        constructor
        · rintro ⟨hbar, hlo, hhi⟩
          refine ⟨h3N, h5N, h7N, ?_, hlo, hhi⟩
          intro i hi
          by_cases hin : i ≤ n
          · exact hbar i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hin⟩)
          · -- If `i > n`, note `idealVal s (List.ofFn w) i (x * u) = x * u * 2^i / A_n > x * u * 2^n / A_n > x`!
            have hi_gt : n < i := by omega
            have hbar_n : x < idealVal s (List.ofFn w) n (x * u) :=
              hbar n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
            unfold idealVal at hbar_n ⊢
            have hdi : List.drop i (List.ofFn w) = [] := by rw [List.drop_eq_nil_iff]; simp; omega
            have hti : List.take i (List.ofFn w) = List.ofFn w := by rw [List.take_of_length_le]; simp; omega
            have hdn : List.drop n (List.ofFn w) = [] := by rw [List.drop_eq_nil_iff]; simp
            have htn : List.take n (List.ofFn w) = List.ofFn w := by rw [List.take_of_length_le]; simp
            rw [hdi, hti]
            rw [hdn, htn] at hbar_n
            have h2le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hi_gt.le
            have hA_pos : (0 : ℝ) < ((wordAff (wordAff s []).1 (List.ofFn w)).2.1 : ℝ) := by
              exact_mod_cast wordAff_A_pos _ _
            have hxu_pos : 0 < x * u := mul_pos hx (by linarith)
            exact lt_of_lt_of_le hbar_n
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2le hxu_pos.le) hA_pos.le)
        · rintro ⟨_, _, _, hbar, hlo, hhi⟩
          refine ⟨?_, hlo, hhi⟩
          intro j hj
          have hjI := Finset.mem_Icc.mp hj
          by_cases hjh : j ≤ h₀
          · exact hbar j (Finset.mem_Icc.mpr ⟨hjI.1, hjh⟩)
          · have hj_mem : j ∈ Finset.Ioc h₀ n := Finset.mem_Ioc.mpr ⟨by omega, hjI.2⟩
            have hS := hbar_gt j hj_mem
            unfold idealVal
            set D_j := (wordAff (wordAff s (List.drop j (List.ofFn w))).1 (List.take j (List.ofFn w))).2.1
            have hDj_pos : (0 : ℝ) < (D_j : ℝ) := by exact_mod_cast wordAff_A_pos _ _
            have hlog_gt : Real.log (2 * (D_j : ℝ)) < Real.log ((2 : ℝ) ^ j) := by
              rw [Real.log_mul (by norm_num) hDj_pos.ne', Real.log_pow]
              linarith
            have h2D_lt : 2 * (D_j : ℝ) < (2 : ℝ) ^ j :=
              (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_gt
            rw [lt_div_iff₀ hDj_pos]
            have h1 : x * (D_j : ℝ) < x * (u * (2 : ℝ) ^ j) := by
              have hu2 : (D_j : ℝ) < u * (2 : ℝ) ^ j := by nlinarith
              exact mul_lt_mul_of_pos_left hu2 hx
            linarith
      by_cases h : idealAdmits x z_minus z_plus s (List.ofFn w) u
      · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte, sub_self, abs_zero, le_rfl]
      · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte, sub_self, abs_zero, le_rfl]
  -- Sum over `a : ZMod q` to integrate out `wordResDist`, then apply stationary reversed bounds!
  have hl1_sum :
      l1Dist (idealAgeMeasure q x z_minus z_plus n u) (retainedAgeMeasure q x z_minus z_plus n h₀ u) ≤
      3 * ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
        (∑ s : Fin 5, ∑ w : Fin n → Bool,
          if (wordAff s (List.ofFn w)).1 = u_end ∧ badPath s w then revPathWt n s u_end else 0) := by
    have h1 :
        l1Dist (idealAgeMeasure q x z_minus z_plus n u) (retainedAgeMeasure q x z_minus z_plus n h₀ u) ≤
        ∑ s : Fin 5, ∑ w : Fin n → Bool,
          if badPath s w then ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) else 0 := by
      calc
        l1Dist _ _ ≤ ∑ a : ZMod q, ∑ s : Fin 5, ∑ w : Fin n → Bool,
            if badPath s w then
              ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) *
                wordResDist q n s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2 a
            else 0 := Finset.sum_le_sum (fun a _ => hpt_le a)
        _ = ∑ s : Fin 5, ∑ w : Fin n → Bool,
            if badPath s w then ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro s _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro w _
            by_cases hbp : badPath s w
            · simp only [hbp, ↓reduceIte, ← Finset.mul_sum, wordResDist_sum_eq_one h5, mul_one]
            · simp [hbp]
    refine h1.trans ?_
    have hrew :
        (∑ s : Fin 5, ∑ w : Fin n → Bool,
          if badPath s w then 3 * (((piNum s : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ n)) else 0) =
        3 * ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
          (∑ s : Fin 5, ∑ w : Fin n → Bool,
            if (wordAff s (List.ofFn w)).1 = u_end ∧ badPath s w then revPathWt n s u_end else 0) := by
      rw [Finset.mul_sum]
      have hpart : ∀ s : Fin 5, ∀ w : Fin n → Bool,
          (if badPath s w then 3 * (((piNum s : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ n)) else 0) =
          ∑ u_end : Fin 5,
            if (wordAff s (List.ofFn w)).1 = u_end ∧ badPath s w then
              3 * (((piNum u_end : ℝ) / 15) * revPathWt n s u_end)
            else 0 := by
        intro s w
        rw [Finset.sum_eq_single (wordAff s (List.ofFn w)).1]
        · simp only [true_and]
          split_ifs
          · unfold revPathWt
            have hpu : (piNum (wordAff s (List.ofFn w)).1 : ℝ) ≠ 0 := (piNum_pos_real _).ne'
            field_simp [hpu]
          · rfl
        · intro u_end _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hpart]
      trans (∑ u_end : Fin 5, ∑ s : Fin 5, ∑ w : Fin n → Bool,
          if (wordAff s (List.ofFn w)).1 = u_end ∧ badPath s w then
            3 * (((piNum u_end : ℝ) / 15) * revPathWt n s u_end)
          else 0)
      · trans (∑ s : Fin 5, ∑ u_end : Fin 5, ∑ w : Fin n → Bool,
            if (wordAff s (List.ofFn w)).1 = u_end ∧ badPath s w then
              3 * (((piNum u_end : ℝ) / 15) * revPathWt n s u_end)
            else 0)
        · apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
      · apply Finset.sum_congr rfl; intro u_end _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _
        split_ifs <;> ring
    rw [← hrew]
    apply Finset.sum_le_sum; intro s _
    apply Finset.sum_le_sum; intro w _
    split_ifs
    · have hps : (1 : ℝ) ≤ (piNum s : ℝ) := by fin_cases s <;> norm_num [piNum]
      have : 3 * (((piNum s : ℝ) / 15) * ((1 : ℝ) / (2 : ℝ) ^ n)) =
          ((1 : ℝ) / (5 * (2 : ℝ) ^ n)) * (piNum s : ℝ) := by ring
      rw [this]
      nlinarith [show (0 : ℝ) < 1 / (5 * (2 : ℝ) ^ n) by positivity]
    · exact le_rfl
  have hu_bnd : ∀ u_end : Fin 5,
      (∑ s : Fin 5, ∑ w : Fin n → Bool,
        if (wordAff s (List.ofFn w)).1 = u_end ∧ badPath s w then revPathWt n s u_end else 0) ≤
      3 * Real.exp (-(n : ℝ) / 57600000000) +
      (466560001 : ℝ) * Real.exp (-(h₀ : ℝ) / 466560000) := by
    intro u_end
    have h112 : 112 / (1 / 1000 : ℝ) ≤ (n : ℝ) := by
      have hnR : (112000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h3 := rev_vp_upper_tail 3 (Or.inl rfl) (by norm_num : (0 : ℝ) < 1 / 1000) n h112 u_end
    have h5 := rev_vp_upper_tail 5 (Or.inr (Or.inl rfl)) (by norm_num : (0 : ℝ) < 1 / 1000) n h112 u_end
    have h7 := rev_vp_upper_tail 7 (Or.inr (Or.inr rfl)) (by norm_num : (0 : ℝ) < 1 / 1000) n h112 u_end
    have hbar := rev_late_barrier_tail n h₀ hh₀ u_end
    have hexp_eq : -((1 / 1000 : ℝ) ^ 2) * (n : ℝ) / 57600 = -(n : ℝ) / 57600000000 := by ring
    rw [hexp_eq] at h3 h5 h7
    have hunion :
        (∑ s : Fin 5, ∑ w : Fin n → Bool,
          if (wordAff s (List.ofFn w)).1 = u_end ∧ badPath s w then revPathWt n s u_end else 0) ≤
        (∑ s : Fin 5, ∑ w : Fin n → Bool,
          if (wordAff s (List.ofFn w)).1 = u_end ∧
             (primeMean 3 + 1 / 1000) * (n : ℝ) < ((wordAff s (List.ofFn w)).2.1.factorization 3 : ℝ) then
            revPathWt n s u_end else 0) +
        (∑ s : Fin 5, ∑ w : Fin n → Bool,
          if (wordAff s (List.ofFn w)).1 = u_end ∧
             (primeMean 5 + 1 / 1000) * (n : ℝ) < ((wordAff s (List.ofFn w)).2.1.factorization 5 : ℝ) then
            revPathWt n s u_end else 0) +
        (∑ s : Fin 5, ∑ w : Fin n → Bool,
          if (wordAff s (List.ofFn w)).1 = u_end ∧
             (primeMean 7 + 1 / 1000) * (n : ℝ) < ((wordAff s (List.ofFn w)).2.1.factorization 7 : ℝ) then
            revPathWt n s u_end else 0) +
        (∑ s : Fin 5, ∑ w : Fin n → Bool,
          if (wordAff s (List.ofFn w)).1 = u_end ∧
             ∃ j ∈ Finset.Ioc h₀ n,
               (j : ℝ) * Real.log 2 -
                 Real.log ((wordAff (wordAff s (List.drop j (List.ofFn w))).1
                   (List.take j (List.ofFn w))).2.1 : ℝ) ≤ Real.log 2 then
            revPathWt n s u_end else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro s _
      apply Finset.sum_le_sum; intro w _
      have hwt := revPathWt_nonneg n s u_end
      by_cases hu : (wordAff s (List.ofFn w)).1 = u_end
      · by_cases hbp : badPath s w
        · simp only [hu, hbp, true_and, ↓reduceIte]
          rcases hbp with hc3 | hc5 | hc7 | hcb
          · simp only [hc3, ↓reduceIte]; split_ifs <;> linarith
          · simp only [hc5, ↓reduceIte]; split_ifs <;> linarith
          · simp only [hc7, ↓reduceIte]; split_ifs <;> linarith
          · simp only [hcb, ↓reduceIte]; split_ifs <;> linarith
        · simp only [hu, hbp, and_false, ↓reduceIte]; split_ifs <;> linarith
      · simp [hu]
    linarith
  have hpi1 : (∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15)) = 1 := by
    simp [Fin.sum_univ_five, piNum]; norm_num
  calc
    l1Dist _ _
        ≤ 3 * ∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15) *
            (3 * Real.exp (-(n : ℝ) / 57600000000) +
              (466560001 : ℝ) * Real.exp (-(h₀ : ℝ) / 466560000)) :=
          hl1_sum.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun u_end _ =>
              mul_le_mul_of_nonneg_left (hu_bnd u_end)
                (by have := piNum_pos_real u_end; positivity))) (by norm_num))
    _ = 3 * ((∑ u_end : Fin 5, ((piNum u_end : ℝ) / 15)) *
            (3 * Real.exp (-(n : ℝ) / 57600000000) +
              (466560001 : ℝ) * Real.exp (-(h₀ : ℝ) / 466560000))) := by
          rw [← Finset.sum_mul]
    _ = 9 * Real.exp (-(n : ℝ) / 57600000000) +
        (1399680003 : ℝ) * Real.exp (-(h₀ : ℝ) / 466560000) := by
          rw [hpi1]; ring

/-- **Proposition 2.1 (`stages-3-4-transport-density.md`, Section 2):**
    Uniform fine-residue elimination for both wide windows `I_0 = (⌊z⌋, ⌊z^α⌋]` and narrow dyadic
    shells `I = (X, 2X]` inside `[x^α, x^{α^3}]`: replacing `idealMeasure` on `ZMod (stageQ x)`
    by the uniform lift of its `stageQStar x`-marginal incurs `O((Real.log x)^{-2})` error in
    `L^1(ZMod (stageQ x))`, uniformly in `u ∈ (1/2, 1]`. -/
theorem stage3_fine_residue_elimination :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧
      ∀ (x z_minus z_plus : ℝ), x₀ ≤ x →
        x ^ stageAlpha ≤ z_minus → 2 * z_minus ≤ z_plus → z_plus ≤ x ^ (stageAlpha ^ 3) →
        ∀ (u : ℝ), 1 / 2 < u → u ≤ 1 →
          let Z := harmonicSum (Finset.Ioc (Nat.floor z_minus) (Nat.floor z_plus))
          l1Dist (idealMeasure x z_minus z_plus Z u)
            (uniformLift (stageQStar_dvd_stageQ x)
              (modMarginal (stageQStar_dvd_stageQ x) (idealMeasure x z_minus z_plus Z u))) ≤
            C / (Real.log x) ^ 2 := by
  rcases all_orders_tagged_fourier_decay 20 with ⟨C20, hC20_nn, hFour20⟩
  set C_step : ℝ :=
    ((45000 + 45 * (5000 : ℝ) ^ 20 * C20) * (10 ^ 10 : ℝ) ^ 3 + 18)
  set C_age : ℝ := 2 * (9 + 1399680003 : ℝ) + (N_cuts : ℝ) * C_step
  set C_tot : ℝ := C_age / 10
  refine ⟨C_tot, by positivity, Real.exp ((10 : ℝ) ^ 50), by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50)
    have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
    linarith, ?_⟩
  intro x z_minus z_plus hx hzm hz2 hzp u hu1 hu2
  set L := Real.log x
  set K := stageK x
  set JStar := stageJStar x
  let qStar := stageQStar x
  let Q := stageQ x
  set Z := harmonicSum (Finset.Ioc (Nat.floor z_minus) (Nat.floor z_plus))
  have hL_ge : (10 : ℝ) ^ 50 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 50 by norm_num]
  have hx_gt1 : 1 < x := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ 50)
    have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
    linarith
  have hx_pos : 0 < x := by linarith
  -- Lower bound `Z ≥ 1 / 2`
  have hZ_ge : (1 / 2 : ℝ) ≤ Z := by
    have hzm_ge1 : (1 : ℝ) ≤ z_minus := by
      have h1 : (1 : ℝ) ≤ x ^ stageAlpha := Real.one_le_rpow hx_gt1.le (by unfold stageAlpha; norm_num)
      linarith
    have ha1 : 1 ≤ Nat.floor z_minus := Nat.le_floor (by exact_mod_cast hzm_ge1)
    have h2a : 2 * Nat.floor z_minus ≤ Nat.floor z_plus := by
      apply Nat.le_floor
      have : (Nat.floor z_minus : ℝ) ≤ z_minus := Nat.floor_le (by linarith)
      push_cast; linarith
    exact harmonicSum_Ioc_ge_half ha1 h2a
  have hZ_pos : 0 < Z := by linarith
  -- Basic parameter ranges for `L ≥ 10^50`
  have hJStar_ge : 600 ≤ JStar := by
    have h1 : (10 : ℝ) ^ 30 ≤ L / 1000000000 := by linarith
    have h2 : 10 ^ 30 ≤ JStar := Nat.le_floor (by norm_num at h1 ⊢; linarith)
    omega
  have hJStar_ge_L : L / (2 * 10 ^ 9) ≤ (JStar : ℝ) := by
    have h1 : L / 1000000000 - 1 < (JStar : ℝ) := Nat.sub_one_lt_floor _
    linarith [show (10 : ℝ) ^ 50 ≤ L from hL_ge]
  have h5_qStar : 5 ∣ qStar := five_dvd_stageQStar (by omega)
  have hqStar_sm : IsSmooth357 qStar := stageQStar_isSmooth357 x
  have hqStar_ceil_ge : L / (10 ^ 10) ≤ (ceilLog2 qStar : ℝ) := by
    have he3 : JStar / 4 ≤ decCutE3 JStar := by unfold decCutE3; omega
    have h3ge : 2 ^ (JStar / 4) ≤ qStar := by
      have h3p : 2 ^ (JStar / 4) ≤ 3 ^ decCutE3 JStar :=
        (Nat.pow_le_pow_left (by omega : 2 ≤ 3) _).trans (Nat.pow_le_pow_right (by omega) he3)
      have h5p : 1 ≤ 5 ^ decCutE5 JStar := Nat.one_le_pow _ _ (by omega)
      have h7p : 1 ≤ 7 ^ decCutE7 JStar := Nat.one_le_pow _ _ (by omega)
      dsimp only [qStar]; unfold stageQStar
      change 2 ^ (JStar / 4) ≤ 3 ^ decCutE3 JStar * 5 ^ decCutE5 JStar * 7 ^ decCutE7 JStar
      have h35 : 2 ^ (JStar / 4) ≤ 3 ^ decCutE3 JStar * 5 ^ decCutE5 JStar :=
        h3p.trans (Nat.le_mul_of_pos_right _ (by omega))
      exact h35.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hqs_ge2 : 2 ≤ qStar := by
      have : 2 ≤ 2 ^ (JStar / 4) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (JStar / 4) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hcb := (ceilLog2_bounds hqs_ge2).1
    have hpow_le : JStar / 4 ≤ ceilLog2 qStar :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (h3ge.trans hcb)
    have h1 : (JStar : ℝ) / 4 - 1 ≤ ((JStar / 4 : ℕ) : ℝ) := by
      have : JStar < 4 * (JStar / 4) + 4 := by omega
      have : (JStar : ℝ) < 4 * ((JStar / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast this
      linarith
    have h2 : ((JStar / 4 : ℕ) : ℝ) ≤ (ceilLog2 qStar : ℝ) := by exact_mod_cast hpow_le
    linarith [show (10 : ℝ) ^ 50 ≤ L from hL_ge]
  -- Choose `h₀ = ⌈466560000 * 3 * Real.log L⌉ + 10200`
  set h₀ := Nat.ceil (466560000 * 3 * Real.log L) + 10200
  have hh₀_ge : 10200 ≤ h₀ := by omega
  have hlogL_le_sqrt : Real.log L ≤ 2 * Real.sqrt L := by
    have hsq_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have h1 := Real.log_le_sub_one_of_pos hsq_pos
    have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
      have : Real.sqrt L ^ (2 : ℕ) = L := Real.sq_sqrt hL_pos.le
      conv_lhs => rw [← this]
      rw [Real.log_pow]; norm_num
    linarith
  have hsqrtL_le : Real.sqrt L ≤ L / (10 : ℝ) ^ 25 := by
    have h1 : (10 : ℝ) ^ 25 ≤ Real.sqrt L := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 25)]
      exact Real.sqrt_le_sqrt (by norm_num at hL_ge ⊢; linarith)
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    calc Real.sqrt L * (10 : ℝ) ^ 25 ≤ Real.sqrt L * Real.sqrt L :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg L)
      _ = L := hsq
  have hh₀_le_ceil : h₀ ≤ ceilLog2 qStar := by
    have hceil_le : (Nat.ceil (466560000 * 3 * Real.log L) : ℝ) <
        466560000 * 3 * Real.log L + 1 :=
      Nat.ceil_lt_add_one (by
        have : 0 ≤ Real.log L := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 50 by norm_num])
        positivity)
    have hh₀R : (h₀ : ℝ) ≤ L / (10 ^ 10) := by
      have hcast : (h₀ : ℝ) = (Nat.ceil (466560000 * 3 * Real.log L) : ℝ) + 10200 := by
        dsimp [h₀]; push_cast; rfl
      linarith [show (10 : ℝ) ^ 50 ≤ L from hL_ge]
    have : (h₀ : ℝ) ≤ (ceilLog2 qStar : ℝ) := hh₀R.trans hqStar_ceil_ge
    exact_mod_cast this
  have hexp_h0 : Real.exp (-(h₀ : ℝ) / 466560000) ≤ 1 / L ^ 3 := by
    have h1 : 466560000 * 3 * Real.log L ≤ (h₀ : ℝ) := by
      have hc := Nat.le_ceil (466560000 * 3 * Real.log L)
      have hcast : (Nat.ceil (466560000 * 3 * Real.log L) : ℝ) ≤ (h₀ : ℝ) := by
        dsimp [h₀]; push_cast; linarith
      linarith
    have h2 : -(h₀ : ℝ) / 466560000 ≤ -3 * Real.log L := by linarith
    calc
      Real.exp (-(h₀ : ℝ) / 466560000) ≤ Real.exp (-3 * Real.log L) := Real.exp_le_exp.mpr h2
      _ = Real.exp (-(Real.log (L ^ 3))) := by rw [Real.log_pow]; congr 1; push_cast; ring
      _ = 1 / L ^ 3 := by rw [Real.exp_neg, Real.exp_log (pow_pos hL_pos 3), one_div]
  -- Core single-age bound for every `n ∈ Finset.Icc 1 K`
  have hage_bound : ∀ n ∈ Finset.Icc 1 K,
      l1Dist (idealAgeMeasure Q x z_minus z_plus n u)
        (uniformLift (stageQStar_dvd_stageQ x)
          (modMarginal (stageQStar_dvd_stageQ x) (idealAgeMeasure Q x z_minus z_plus n u))) ≤
      C_age / L ^ 3 := by
    intro n hn
    have hnK : n ≤ K := (Finset.mem_Icc.mp hn).2
    by_cases hsmall : (n : ℝ) ≤ L / 10000
    · have hzero : idealAgeMeasure Q x z_minus z_plus n u = 0 := by
        funext a; exact idealAgeMeasure_eq_zero_of_small_n x z_minus z_plus hx_gt1 hzm hu2 hsmall a
      have hlift0 : uniformLift (stageQStar_dvd_stageQ x)
          (modMarginal (stageQStar_dvd_stageQ x) (idealAgeMeasure Q x z_minus z_plus n u)) = 0 := by
        funext a; rw [hzero]; unfold uniformLift modMarginal
        simp only [Pi.zero_apply, ite_self, Finset.sum_const_zero, mul_zero]
      rw [hlift0, hzero]
      unfold l1Dist; simp only [Pi.zero_apply, sub_self, abs_zero, Finset.sum_const_zero]
      positivity
    · push Not at hsmall
      have hn_ge112 : 112000 ≤ n := by
        have : (112000 : ℝ) ≤ (n : ℝ) := by linarith [show (10 : ℝ) ^ 50 ≤ L from hL_ge]
        exact_mod_cast this
      -- Step A: `idealAgeMeasure Q` vs `retainedAgeMeasure Q`
      have hinit := idealAgeMeasure_l1Dist_retained (five_dvd_stageQ x) x z_minus z_plus hx_pos hu1
        hn_ge112 hh₀_ge
      have hexp_n : Real.exp (-(n : ℝ) / 57600000000) ≤ 1 / L ^ 3 := by
        have h1 : 3 * Real.log L ≤ (n : ℝ) / 57600000000 := by
          linarith [hlogL_le_sqrt, hsqrtL_le, show (10 : ℝ) ^ 50 ≤ L from hL_ge]
        calc
          Real.exp (-(n : ℝ) / 57600000000) ≤ Real.exp (-3 * Real.log L) :=
            Real.exp_le_exp.mpr (by linarith)
          _ = 1 / L ^ 3 := by
            rw [show -3 * Real.log L = -(Real.log (L ^ 3)) by rw [Real.log_pow]; push_cast; ring,
              Real.exp_neg, Real.exp_log (pow_pos hL_pos 3), one_div]
      have hinit_L3 :
          l1Dist (idealAgeMeasure Q x z_minus z_plus n u)
                 (retainedAgeMeasure Q x z_minus z_plus n h₀ u) ≤
          (9 + 1399680003 : ℝ) / L ^ 3 := by
        have h1 : 9 * Real.exp (-(n : ℝ) / 57600000000) ≤ 9 / L ^ 3 := by
          calc (9 : ℝ) * Real.exp (-(n : ℝ) / 57600000000)
              ≤ 9 * (1 / L ^ 3) := mul_le_mul_of_nonneg_left hexp_n (by norm_num)
            _ = 9 / L ^ 3 := by ring
        have h2 : (1399680003 : ℝ) * Real.exp (-(h₀ : ℝ) / 466560000) ≤ 1399680003 / L ^ 3 := by
          calc (1399680003 : ℝ) * Real.exp (-(h₀ : ℝ) / 466560000)
              ≤ 1399680003 * (1 / L ^ 3) := mul_le_mul_of_nonneg_left hexp_h0 (by norm_num)
            _ = 1399680003 / L ^ 3 := by ring
        have hsum : (9 : ℝ) / L ^ 3 + 1399680003 / L ^ 3 = (9 + 1399680003 : ℝ) / L ^ 3 := by ring
        exact hinit.trans (by linarith)
      -- Step B: Iterate `N_cuts = 256` cuts from `stageQn n` to `qStar`
      have hqStar_dvd_Qn : qStar ∣ stageQn n := by
        have hJn : JStar ≤ n := by
          have : (JStar : ℝ) ≤ L / 1000000000 := Nat.floor_le (by positivity)
          have : (JStar : ℝ) ≤ (n : ℝ) := by linarith
          exact_mod_cast this
        dsimp only [qStar]; unfold stageQStar stageQn
        have he3 : decCutE3 JStar ≤ decCutE3 n := by unfold decCutE3; omega
        have he5 : decCutE5 JStar ≤ decCutE5 n := by unfold decCutE5; omega
        have he7 : decCutE7 JStar ≤ decCutE7 n := by unfold decCutE7; omega
        have h1 : 3 ^ decCutE3 JStar * 5 ^ decCutE5 JStar * 7 ^ decCutE7 JStar ∣
            3 ^ decCutE3 n * 5 ^ decCutE5 n * 7 ^ decCutE7 n :=
          mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow 3 he3) (Nat.pow_dvd_pow 5 he5))
            (Nat.pow_dvd_pow 7 he7)
        have h2 : 5 * 3 ^ decCutE3 n * 5 ^ decCutE5 n * 7 ^ decCutE7 n =
            5 * (3 ^ decCutE3 n * 5 ^ decCutE5 n * 7 ^ decCutE7 n) := by ring
        rw [h2]; exact dvd_mul_of_dvd_right h1 5
      have hceil_Qn_le_n : ceilLog2 (stageQn n) ≤ n := by
        set base := 3 ^ decCutE3 n * 5 ^ decCutE5 n * 7 ^ decCutE7 n
        have he3 : 1 ≤ decCutE3 n := by unfold decCutE3; omega
        have hbase_ge2 : 2 ≤ base := by
          have h3g : 3 ≤ 3 ^ decCutE3 n := by
            calc 3 = 3 ^ 1 := (pow_one 3).symm
              _ ≤ 3 ^ decCutE3 n := Nat.pow_le_pow_right (by omega) he3
          have h5g : 1 ≤ 5 ^ decCutE5 n := Nat.one_le_pow _ _ (by omega)
          have h7g : 1 ≤ 7 ^ decCutE7 n := Nat.one_le_pow _ _ (by omega)
          have h35 : 3 ≤ 3 ^ decCutE3 n * 5 ^ decCutE5 n :=
            h3g.trans (Nat.le_mul_of_pos_right _ (by omega))
          have h357 : 3 ≤ base := h35.trans (Nat.le_mul_of_pos_right _ (by omega))
          omega
        have hqn_le : stageQn n ≤ 2 ^ (decCutNext n + 3) := by
          have hceq : ceilLog2 base = decCutNext n := by
            unfold ceilLog2 decCutNext
            have hnot : ¬ (base ≤ 1) := by omega
            simp [hnot, base]
          have hb := (ceilLog2_bounds hbase_ge2).1
          rw [hceq] at hb
          have hqn_eq : stageQn n = 5 * base := by unfold stageQn; dsimp [base]; ring
          rw [hqn_eq, pow_add]
          have h58 : 5 * base ≤ 8 * 2 ^ decCutNext n := by
            calc 5 * base ≤ 8 * base := Nat.mul_le_mul_right base (by omega)
              _ ≤ 8 * 2 ^ decCutNext n := Nat.mul_le_mul_left 8 hb
          simpa [mul_comm] using h58
        have hqn_ge2 : 2 ≤ stageQn n := by
          have hqn_eq : stageQn n = 5 * base := by unfold stageQn; dsimp [base]; ring
          omega
        have hcb := (ceilLog2_bounds hqn_ge2).2
        have hlt_pow : ceilLog2 (stageQn n) ≤ decCutNext n + 3 := by
          by_contra hgt
          have hge : decCutNext n + 4 ≤ ceilLog2 (stageQn n) := by omega
          have hpow : 2 ^ (decCutNext n + 4) ≤ 2 ^ ceilLog2 (stageQn n) :=
            Nat.pow_le_pow_right (by omega) hge
          have : 2 * stageQn n ≤ 2 * 2 ^ (decCutNext n + 3) := Nat.mul_le_mul_left 2 hqn_le
          rw [show 2 * 2 ^ (decCutNext n + 3) = 2 ^ (decCutNext n + 4) by rw [pow_succ]; ring] at this
          omega
        have hcontr := decCutNext_le_93_100 n (by omega)
        omega
      have hceil_Qn_le_J : ceilLog2 (stageQn n) ≤ 10 ^ 8 * JStar := by
        have hn_leK : (n : ℝ) ≤ L / 20 :=
          (by exact_mod_cast hnK : (n : ℝ) ≤ (K : ℝ)).trans (Nat.floor_le (by positivity))
        have h1 : (n : ℝ) ≤ 10 ^ 8 * (JStar : ℝ) := by linarith [hJStar_ge_L]
        have h1N : n ≤ 10 ^ 8 * JStar := by exact_mod_cast h1
        exact hceil_Qn_le_n.trans h1N
      -- Inductive invariant over `t ≤ N_cuts`
      have hiter_inv : ∀ t : ℕ,
          let qt := (cutModStep qStar)^[t] (stageQn n)
          IsSmooth357 qt ∧ qStar ∣ qt ∧ qt ∣ stageQn n ∧
          (∀ (hq_ne : NeZero qt) (hdvd_Q : qt ∣ Q),
            l1Dist (retainedAgeMeasure Q x z_minus z_plus n h₀ u)
              (uniformLift hdvd_Q (retainedAgeMeasure qt x z_minus z_plus n h₀ u)) ≤
            (t : ℝ) * (C_step / L ^ 3)) := by
        intro t
        induction t with
        | zero =>
          refine ⟨stageQn_isSmooth357 n, hqStar_dvd_Qn, dvd_rfl, ?_⟩
          intro hq_ne hdvd_Q
          have heq := retainedAgeMeasure_eq_uniformLift_stageQn x z_minus z_plus hnK h₀ u
          have heq' : retainedAgeMeasure Q x z_minus z_plus n h₀ u =
              uniformLift hdvd_Q (retainedAgeMeasure (stageQn n) x z_minus z_plus n h₀ u) := heq
          rw [heq']
          unfold l1Dist; simp
        | succ t ih =>
          rcases ih with ⟨hsm_t, hqs_t, hqn_t, hl1_t⟩
          set qt := (cutModStep qStar)^[t] (stageQn n)
          set qt1 := cutModStep qStar qt
          have hnext : (cutModStep qStar)^[t + 1] (stageQn n) = qt1 :=
            Function.iterate_succ_apply' (cutModStep qStar) t (stageQn n)
          rw [hnext]
          have hsm_t1 : IsSmooth357 qt1 := cutModStep_isSmooth357 qStar qt
          have hqs_t1 : qStar ∣ qt1 := qStar_dvd_cutModStep hqStar_sm hqs_t hsm_t.1.ne'
          have hstep_dvd : qt1 ∣ qt := cutModStep_dvd hsm_t
          have hqn_t1 : qt1 ∣ stageQn n := dvd_trans hstep_dvd hqn_t
          refine ⟨hsm_t1, hqs_t1, hqn_t1, ?_⟩
          intro hq1_ne hdvd1_Q
          have : NeZero qt := ⟨hsm_t.1.ne'⟩
          have hdvd_t_Q : qt ∣ Q := dvd_trans hqn_t (stageQn_dvd_stageQ hnK)
          have hstep_bound :
              l1Dist (retainedAgeMeasure qt x z_minus z_plus n h₀ u)
                (uniformLift hstep_dvd
                  (modMarginal hstep_dvd (retainedAgeMeasure qt x z_minus z_plus n h₀ u))) ≤
              C_step / L ^ 3 := by
            have hk_ge_L : L / (10 ^ 10) ≤ (ceilLog2 qt : ℝ) :=
              hqStar_ceil_ge.trans (by exact_mod_cast ceilLog2_mono (Nat.le_of_dvd hsm_t.1 hqs_t))
            have hk_ge224 : 224000 ≤ ceilLog2 qt := by
              have : (224000 : ℝ) ≤ (ceilLog2 qt : ℝ) := by
                linarith [show (10 : ℝ) ^ 50 ≤ L from hL_ge]
              exact_mod_cast this
            have hh0_le_kt : h₀ ≤ ceilLog2 qt :=
              hh₀_le_ceil.trans (ceilLog2_mono (Nat.le_of_dvd hsm_t.1 hqs_t))
            have hkt_le_n : ceilLog2 qt ≤ n :=
              (ceilLog2_mono (Nat.le_of_dvd (stageQn_isSmooth357 n).1 hqn_t)).trans hceil_Qn_le_n
            have h5_t1 : 5 ∣ qt1 := dvd_trans h5_qStar hqs_t1
            have hsc := single_cut_l1_bound hC20_nn hFour20 hsm_t h5_t1
              x z_minus z_plus n h₀ u hk_ge224 hh0_le_kt hkt_le_n
            have hkt_pos : (0 : ℝ) < (ceilLog2 qt : ℝ) := by exact_mod_cast (by omega : 0 < ceilLog2 qt)
            have hpoly :
                (45000 + 45 * (5000 : ℝ) ^ 20 * C20) / (ceilLog2 qt : ℝ) ^ 3 ≤
                ((45000 + 45 * (5000 : ℝ) ^ 20 * C20) * (10 ^ 10 : ℝ) ^ 3) / L ^ 3 := by
              have hpow : (L / (10 ^ 10 : ℝ)) ^ 3 ≤ (ceilLog2 qt : ℝ) ^ 3 :=
                pow_le_pow_left₀ (by positivity) hk_ge_L 3
              calc
                (45000 + 45 * (5000 : ℝ) ^ 20 * C20) / (ceilLog2 qt : ℝ) ^ 3
                    ≤ (45000 + 45 * (5000 : ℝ) ^ 20 * C20) / (L / (10 ^ 10 : ℝ)) ^ 3 :=
                      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
                _ = ((45000 + 45 * (5000 : ℝ) ^ 20 * C20) * (10 ^ 10 : ℝ) ^ 3) / L ^ 3 := by
                      rw [div_pow]; field_simp [hL_pos.ne']
            have hexp_kt : Real.exp (-(ceilLog2 qt : ℝ) / 230400000000) ≤ 1 / L ^ 3 := by
              have h1 : 3 * Real.log L ≤ (ceilLog2 qt : ℝ) / 230400000000 := by
                linarith [hlogL_le_sqrt, hsqrtL_le, show (10 : ℝ) ^ 50 ≤ L from hL_ge]
              calc
                Real.exp (-(ceilLog2 qt : ℝ) / 230400000000) ≤ Real.exp (-3 * Real.log L) :=
                  Real.exp_le_exp.mpr (by linarith)
                _ = 1 / L ^ 3 := by
                  rw [show -3 * Real.log L = -(Real.log (L ^ 3)) by rw [Real.log_pow]; push_cast; ring,
                    Real.exp_neg, Real.exp_log (pow_pos hL_pos 3), one_div]
            have hexp18 : 18 * Real.exp (-(ceilLog2 qt : ℝ) / 230400000000) ≤ 18 / L ^ 3 := by
              calc (18 : ℝ) * Real.exp (-(ceilLog2 qt : ℝ) / 230400000000)
                  ≤ 18 * (1 / L ^ 3) := mul_le_mul_of_nonneg_left hexp_kt (by norm_num)
                _ = 18 / L ^ 3 := by ring
            have hadd : C_step / L ^ 3 =
                ((45000 + 45 * (5000 : ℝ) ^ 20 * C20) * (10 ^ 10 : ℝ) ^ 3) / L ^ 3 + 18 / L ^ 3 := by
              dsimp [C_step]; rw [add_div]
            rw [hadd]
            exact hsc.trans (add_le_add hpoly hexp18)
          have hqt_odd : Odd qt := by
            by_contra hev
            have h2 : 2 ∣ qt := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.not_odd_iff_even.mp hev))
            have := hsm_t.2 2 Nat.prime_two h2; omega
          have hmarg : modMarginal hstep_dvd (retainedAgeMeasure qt x z_minus z_plus n h₀ u) =
              retainedAgeMeasure qt1 x z_minus z_plus n h₀ u := by
            funext a₀
            exact modMarginal_retainedAgeMeasure hqt_odd (dvd_trans h5_qStar hqs_t1) hstep_dvd
              x z_minus z_plus n h₀ u a₀
          have hlift_eq :
              uniformLift hdvd1_Q (retainedAgeMeasure qt1 x z_minus z_plus n h₀ u) =
              uniformLift hdvd_t_Q (uniformLift hstep_dvd
                (modMarginal hstep_dvd (retainedAgeMeasure qt x z_minus z_plus n h₀ u))) := by
            funext a
            rw [hmarg]
            exact uniformLift_trans hstep_dvd hdvd_t_Q _ a
          have htri := l1Dist_triangle
            (retainedAgeMeasure Q x z_minus z_plus n h₀ u)
            (uniformLift hdvd_t_Q (retainedAgeMeasure qt x z_minus z_plus n h₀ u))
            (uniformLift hdvd1_Q (retainedAgeMeasure qt1 x z_minus z_plus n h₀ u))
          rw [hlift_eq, l1Dist_uniformLift] at htri
          have hprev := hl1_t inferInstance hdvd_t_Q
          rw [← hlift_eq] at htri
          have hcast : ((t + 1 : ℕ) : ℝ) * (C_step / L ^ 3) =
              (t : ℝ) * (C_step / L ^ 3) + C_step / L ^ 3 := by push_cast; ring
          linarith
      -- Instantiate at `t = N_cuts = 256` where `(cutModStep qStar)^[N_cuts] (stageQn n) = qStar`!
      have hreach : (cutModStep qStar)^[N_cuts] (stageQn n) = qStar :=
        cutModStep_iter_reaches_qStar JStar hJStar_ge (stageQn n) (stageQn_isSmooth357 n)
          hqStar_dvd_Qn hceil_Qn_le_J
      have hfin := (hiter_inv N_cuts).2.2.2
      have hret_qstar :
          l1Dist (retainedAgeMeasure Q x z_minus z_plus n h₀ u)
            (uniformLift (stageQStar_dvd_stageQ x)
              (modMarginal (stageQStar_dvd_stageQ x) (retainedAgeMeasure Q x z_minus z_plus n h₀ u))) ≤
          (N_cuts : ℝ) * (C_step / L ^ 3) := by
        have hmargQ : modMarginal (stageQStar_dvd_stageQ x) (retainedAgeMeasure Q x z_minus z_plus n h₀ u) =
            retainedAgeMeasure qStar x z_minus z_plus n h₀ u := by
          funext a₀
          exact modMarginal_retainedAgeMeasure (stageQ_odd x) h5_qStar (stageQStar_dvd_stageQ x)
            x z_minus z_plus n h₀ u a₀
        rw [hmargQ]
        have hfin' : ∀ (q' : ℕ) (hq' : q' = qStar) (hne : NeZero q') (hd : q' ∣ Q),
            l1Dist (retainedAgeMeasure Q x z_minus z_plus n h₀ u)
              (uniformLift hd (retainedAgeMeasure q' x z_minus z_plus n h₀ u)) ≤
            (N_cuts : ℝ) * (C_step / L ^ 3) →
            l1Dist (retainedAgeMeasure Q x z_minus z_plus n h₀ u)
              (uniformLift (stageQStar_dvd_stageQ x) (retainedAgeMeasure qStar x z_minus z_plus n h₀ u)) ≤
            (N_cuts : ℝ) * (C_step / L ^ 3) := by
          intro q' hq' _ _ h
          subst hq'; exact h
        have : NeZero ((cutModStep qStar)^[N_cuts] (stageQn n)) := by rw [hreach]; infer_instance
        exact hfin' _ hreach inferInstance (by rw [hreach]; exact stageQStar_dvd_stageQ x)
          (hfin inferInstance (by rw [hreach]; exact stageQStar_dvd_stageQ x))
      -- Combine Step A (`ideal ↔ retained`) and Step B (`retained ↔ lift(qStar)`)
      have htri1 := l1Dist_triangle
        (idealAgeMeasure Q x z_minus z_plus n u)
        (retainedAgeMeasure Q x z_minus z_plus n h₀ u)
        (uniformLift (stageQStar_dvd_stageQ x)
          (modMarginal (stageQStar_dvd_stageQ x) (retainedAgeMeasure Q x z_minus z_plus n h₀ u)))
      have htri2 := l1Dist_triangle
        (idealAgeMeasure Q x z_minus z_plus n u)
        (uniformLift (stageQStar_dvd_stageQ x)
          (modMarginal (stageQStar_dvd_stageQ x) (retainedAgeMeasure Q x z_minus z_plus n h₀ u)))
        (uniformLift (stageQStar_dvd_stageQ x)
          (modMarginal (stageQStar_dvd_stageQ x) (idealAgeMeasure Q x z_minus z_plus n u)))
      have hlift_init :
          l1Dist (uniformLift (stageQStar_dvd_stageQ x)
                    (modMarginal (stageQStar_dvd_stageQ x) (retainedAgeMeasure Q x z_minus z_plus n h₀ u)))
                 (uniformLift (stageQStar_dvd_stageQ x)
                    (modMarginal (stageQStar_dvd_stageQ x) (idealAgeMeasure Q x z_minus z_plus n u))) ≤
          l1Dist (idealAgeMeasure Q x z_minus z_plus n u)
                 (retainedAgeMeasure Q x z_minus z_plus n h₀ u) := by
        rw [l1Dist_uniformLift, l1Dist_comm]
        exact l1Dist_modMarginal_le (stageQStar_dvd_stageQ x) _ _
      have hCage_eq : C_age / L ^ 3 =
          2 * ((9 + 1399680003 : ℝ) / L ^ 3) + (N_cuts : ℝ) * (C_step / L ^ 3) := by
        dsimp [C_age]; ring
      linarith
  -- Sum over `n ∈ Finset.Icc 1 K` and divide by `Z ≥ 1 / 2`!
  have hlin_lift :
      uniformLift (stageQStar_dvd_stageQ x)
        (modMarginal (stageQStar_dvd_stageQ x) (idealMeasure x z_minus z_plus Z u)) =
      fun a => (1 / Z) * ∑ n ∈ Finset.Icc 1 K,
        uniformLift (stageQStar_dvd_stageQ x)
          (modMarginal (stageQStar_dvd_stageQ x) (idealAgeMeasure Q x z_minus z_plus n u)) a := by
    funext a
    unfold uniformLift modMarginal idealMeasure
    dsimp only [Q, qStar, K]
    conv_rhs => rw [Finset.mul_sum]
    calc
      ((stageQStar x : ℝ) / (stageQ x : ℝ)) *
          ∑ b : ZMod (stageQ x),
            (if ZMod.castHom (stageQStar_dvd_stageQ x) (ZMod (stageQStar x)) b =
                ZMod.castHom (stageQStar_dvd_stageQ x) (ZMod (stageQStar x)) a then
              (1 / Z) * ∑ n ∈ Finset.Icc 1 (stageK x), idealAgeMeasure (stageQ x) x z_minus z_plus n u b
            else 0)
          = ∑ b : ZMod (stageQ x), ∑ n ∈ Finset.Icc 1 (stageK x),
              (if ZMod.castHom (stageQStar_dvd_stageQ x) (ZMod (stageQStar x)) b =
                  ZMod.castHom (stageQStar_dvd_stageQ x) (ZMod (stageQStar x)) a then
                ((stageQStar x : ℝ) / (stageQ x : ℝ)) * ((1 / Z) * idealAgeMeasure (stageQ x) x z_minus z_plus n u b)
              else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            split_ifs
            · rw [Finset.mul_sum, Finset.mul_sum]
            · simp
      _ = ∑ n ∈ Finset.Icc 1 (stageK x), ∑ b : ZMod (stageQ x),
              (if ZMod.castHom (stageQStar_dvd_stageQ x) (ZMod (stageQStar x)) b =
                  ZMod.castHom (stageQStar_dvd_stageQ x) (ZMod (stageQStar x)) a then
                ((stageQStar x : ℝ) / (stageQ x : ℝ)) * ((1 / Z) * idealAgeMeasure (stageQ x) x z_minus z_plus n u b)
              else 0) := Finset.sum_comm
      _ = ∑ n ∈ Finset.Icc 1 (stageK x),
            (1 / Z) * (((stageQStar x : ℝ) / (stageQ x : ℝ)) *
              ∑ b : ZMod (stageQ x),
                if ZMod.castHom (stageQStar_dvd_stageQ x) (ZMod (stageQStar x)) b =
                   ZMod.castHom (stageQStar_dvd_stageQ x) (ZMod (stageQStar x)) a then
                  idealAgeMeasure (stageQ x) x z_minus z_plus n u b
                else 0) := by
            apply Finset.sum_congr rfl; intro n _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            split_ifs <;> ring
  dsimp only
  rw [hlin_lift]
  change l1Dist (fun a => (1 / Z) * ∑ n ∈ Finset.Icc 1 K, idealAgeMeasure Q x z_minus z_plus n u a)
    (fun a => (1 / Z) * ∑ n ∈ Finset.Icc 1 K,
      uniformLift (stageQStar_dvd_stageQ x)
        (modMarginal (stageQStar_dvd_stageQ x) (idealAgeMeasure Q x z_minus z_plus n u)) a) ≤
    C_tot / L ^ 2
  rw [l1Dist_smul (by positivity)]
  have hsum_K := (l1Dist_sum_le (Finset.Icc 1 K)
    (fun n => idealAgeMeasure Q x z_minus z_plus n u)
    (fun n => uniformLift (stageQStar_dvd_stageQ x)
      (modMarginal (stageQStar_dvd_stageQ x) (idealAgeMeasure Q x z_minus z_plus n u)))).trans
    (Finset.sum_le_sum hage_bound)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_K
  have hK_le : ((K + 1 - 1 : ℕ) : ℝ) ≤ L / 20 := by
    have : K + 1 - 1 = K := by omega
    rw [this]
    exact Nat.floor_le (by positivity)
  have h1Z : 1 / Z ≤ 2 := by
    rw [div_le_iff₀ hZ_pos]; linarith
  calc
    (1 / Z) * l1Dist _ _
        ≤ 2 * ((L / 20) * (C_age / L ^ 3)) :=
          mul_le_mul h1Z
            (hsum_K.trans (mul_le_mul_of_nonneg_right hK_le (by positivity)))
            (l1Dist_nonneg _ _) (by norm_num)
    _ = C_tot / L ^ 2 := by
          dsimp [C_tot]; field_simp [hL_pos.ne']; ring

end OuroborosNaturalDensity
