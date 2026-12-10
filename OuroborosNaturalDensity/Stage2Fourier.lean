/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosNaturalDensity.Stage2Window

@[expose] public section

namespace OuroborosNaturalDensity

/-!
# Stage 2 All-Orders Tagged Fourier Decay (Proposition 1)

Pure-kernel Lean 4 formalization (complete proof, standard Lean axioms only) of **Proposition 1
(All-orders finite tagged Fourier decay)** from
`papers/ouroboros/research/natural-density-almost-bounded/stages-1-2-fourier.md`, assembling
Stage 1 (`Stage1Expectation`), Stage 2 anti-concentration (`Stage2AntiConc`), Section 3
single-block contraction and window-product exceedance (`Stage2PhaseDynamics`), and Lemma 3.1
(`Stage2Window`) into the unconditional all-orders bound

`‖revTaggedFourierSum m u q ξ F‖ ≤ C_A / (1 + Real.log q)^A`

uniformly over all step lengths `m : ℕ`, newest charts `u : Fin 5`, odd moduli `q ≥ 2`,
primitive frequencies `Nat.Coprime ξ.natAbs q`, and 1-bounded tags `‖F A s‖ ≤ 1`.
-/

/-! ## 1. Exact Modular Inverses, Finite Haar Character Orthogonality & Tagged Fourier Sum -/

/-- Exact Bézout modular inverse of `2^m` modulo odd `N`, satisfying `2^m * inv2PowMod N m ≡ 1 [ZMOD N]`. -/
def inv2PowMod (N m : ℕ) : ℤ :=
  Nat.gcdA (2 ^ m) N

lemma two_pow_mul_inv2PowMod_modEq {N : ℕ} (hN : Odd N) (m : ℕ) :
    (2 ^ m : ℤ) * inv2PowMod N m ≡ 1 [ZMOD (N : ℤ)] := by
  have hcop : Nat.Coprime (2 ^ m) N := (Nat.odd_iff.mp hN |> fun h =>
    Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h)).pow_left m
  have hbez := Nat.gcd_eq_gcd_ab (2 ^ m) N
  rw [hcop.gcd_eq_one] at hbez
  rw [Int.modEq_iff_dvd]
  refine ⟨Nat.gcdB (2 ^ m) N, ?_⟩
  unfold inv2PowMod
  push_cast at hbez
  linarith

lemma inv2PowMod_add_modEq {N : ℕ} (hN : Odd N) (m₁ m₂ : ℕ) :
    inv2PowMod N (m₁ + m₂) ≡ inv2PowMod N m₁ * inv2PowMod N m₂ [ZMOD (N : ℤ)] := by
  have h1 := two_pow_mul_inv2PowMod_modEq hN m₁
  have h2 := two_pow_mul_inv2PowMod_modEq hN m₂
  have h12 := two_pow_mul_inv2PowMod_modEq hN (m₁ + m₂)
  have hmul :
      inv2PowMod N (m₁ + m₂) * ((2 ^ m₁ : ℤ) * inv2PowMod N m₁) * ((2 ^ m₂ : ℤ) * inv2PowMod N m₂) ≡
        inv2PowMod N (m₁ + m₂) * 1 * 1 [ZMOD (N : ℤ)] :=
    ((Int.ModEq.refl _).mul h1).mul h2
  have hrew :
      inv2PowMod N (m₁ + m₂) * ((2 ^ m₁ : ℤ) * inv2PowMod N m₁) * ((2 ^ m₂ : ℤ) * inv2PowMod N m₂) =
        ((2 ^ (m₁ + m₂) : ℤ) * inv2PowMod N (m₁ + m₂)) * (inv2PowMod N m₁ * inv2PowMod N m₂) := by
    rw [pow_add]; ring
  rw [hrew, mul_one, mul_one] at hmul
  have hright :
      ((2 ^ (m₁ + m₂) : ℤ) * inv2PowMod N (m₁ + m₂)) * (inv2PowMod N m₁ * inv2PowMod N m₂) ≡
        1 * (inv2PowMod N m₁ * inv2PowMod N m₂) [ZMOD (N : ℤ)] :=
    h12.mul (Int.ModEq.refl _)
  rw [one_mul] at hright
  exact hmul.symm.trans hright

lemma eChar_div_congr {N : ℕ} (hN : 0 < N) {x y : ℤ} (h : x ≡ y [ZMOD (N : ℤ)]) :
    eChar ((x : ℝ) / (N : ℝ)) = eChar ((y : ℝ) / (N : ℝ)) := by
  rcases Int.modEq_iff_dvd.mp h.symm with ⟨k, hk⟩
  have hxy : x = y + (N : ℤ) * k := by linarith
  have hNR : (N : ℝ) ≠ 0 := by positivity
  have hdiv : (x : ℝ) / (N : ℝ) = (y : ℝ) / (N : ℝ) + (k : ℝ) := by
    have hxyR : (x : ℝ) = (y : ℝ) + (N : ℝ) * (k : ℝ) := by exact_mod_cast hxy
    rw [hxyR]
    field_simp [hNR]
  rw [hdiv, eChar_add_int]

lemma eChar_mul_eq_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eChar_nat_mul (k : ℕ) (t : ℝ) : eChar ((k : ℝ) * t) = (eChar t) ^ k := by
  induction k with
  | zero =>
    unfold eChar
    simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eChar_mul_eq_add, ih, pow_succ]

/-- Exact finite Haar character average over lifts `U_s = s + 5 * W` (`W : Fin q`) modulo `5 * q`. -/
noncomputable def haarCharAvg (m q : ℕ) (ξ : ℤ) (s : Fin 5) (A B : ℕ) : ℂ :=
  ((1 : ℂ) / (q : ℂ)) *
    ∑ W : Fin q,
      eChar (((ξ * inv2PowMod (5 * q) m *
        ((A : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ℝ) / (5 * (q : ℝ)))

/-- **Finite Haar character orthogonality:** for odd `q` and `Nat.Coprime ξ.natAbs q`,
    averaging over `W : Fin q` vanishes identically unless `q ∣ A`. -/
theorem haarCharAvg_eq (m q : ℕ) (hq : Odd q) (ξ : ℤ) (hcop : Nat.Coprime ξ.natAbs q)
    (s : Fin 5) (A B : ℕ) :
    haarCharAvg m q ξ s A B =
      if q ∣ A then
        eChar (((ξ * inv2PowMod (5 * q) m *
          ((A : ℤ) * (s.1 : ℤ) + (B : ℤ)) : ℤ) : ℝ) / (5 * (q : ℝ)))
      else 0 := by
  have hq_pos : 0 < q := Odd.pos hq
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  set inv2 := inv2PowMod (5 * q) m
  set base : ℝ := ((ξ * inv2 * ((A : ℤ) * (s.1 : ℤ) + (B : ℤ)) : ℤ) : ℝ) / (5 * (q : ℝ))
  set step : ℝ := ((ξ * inv2 * (A : ℤ) : ℤ) : ℝ) / (q : ℝ)
  set r : ℂ := eChar step
  have hterm : ∀ W : Fin q,
      eChar (((ξ * inv2 * ((A : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ℝ) /
          (5 * (q : ℝ))) =
        eChar base * r ^ W.1 := by
    intro W
    have hsplit :
        ((ξ * inv2 * ((A : ℤ) * ((s.1 : ℤ) + 5 * (W.1 : ℤ)) + (B : ℤ)) : ℤ) : ℝ) / (5 * (q : ℝ)) =
          base + (W.1 : ℝ) * step := by
      dsimp [base, step]
      push_cast
      field_simp [hqR]
      ring
    rw [hsplit, eChar_mul_eq_add, eChar_nat_mul]
  have hsum_eq :
      haarCharAvg m q ξ s A B = eChar base * (((1 : ℂ) / (q : ℂ)) * ∑ k ∈ Finset.range q, r ^ k) := by
    unfold haarCharAvg
    dsimp only [inv2] at hterm
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => r ^ k) q]
    ring
  rw [hsum_eq]
  by_cases hdvd : q ∣ A
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨c, rfl⟩
    have hr1 : r = 1 := by
      have hstep_int : step = ((ξ * inv2 * (c : ℤ) : ℤ) : ℝ) := by
        dsimp [step]
        push_cast
        field_simp [hqR]
      dsimp [r]
      rw [hstep_int]
      have h0 : ((ξ * inv2 * (c : ℤ) : ℤ) : ℝ) = 0 + ((ξ * inv2 * (c : ℤ) : ℤ) : ℝ) := by ring
      rw [h0, eChar_add_int]
      unfold eChar
      simp
    simp only [hr1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hq_cancel : ((1 : ℂ) / (q : ℂ)) * (q : ℂ) = 1 := by field_simp [hqC]
    rw [hq_cancel, mul_one]
  · simp only [hdvd, ↓reduceIte]
    have hr_ne : r ≠ 1 := by
      intro hr1
      dsimp [r, eChar] at hr1
      rw [Complex.exp_eq_one_iff] at hr1
      rcases hr1 with ⟨k, hk⟩
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
          exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
        exact mul_ne_zero h2pi Complex.I_ne_zero
      have hstep_eq_C : (step : ℂ) = (k : ℂ) := by
        have hmul : (2 * Real.pi * Complex.I : ℂ) * (step : ℂ) =
            (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
          rw [hk]; ring
        exact mul_left_cancel₀ hpi_ne hmul
      have hstep_eq : step = (k : ℝ) := by exact_mod_cast hstep_eq_C
      have hmul_R : ((ξ * inv2 * (A : ℤ) : ℤ) : ℝ) = (k : ℝ) * (q : ℝ) := by
        dsimp [step] at hstep_eq
        exact (div_eq_iff hqR).mp hstep_eq
      have hmul_Z : ξ * inv2 * (A : ℤ) = k * (q : ℤ) := by exact_mod_cast hmul_R
      have h5q_odd : Odd (5 * q) := (by decide : Odd 5).mul hq
      have hinv := two_pow_mul_inv2PowMod_modEq h5q_odd m
      rcases Int.modEq_iff_dvd.mp hinv.symm with ⟨t, ht⟩
      have h2inv : (2 ^ m : ℤ) * inv2 = 1 + (5 * (q : ℤ)) * t := by
        push_cast at ht; dsimp [inv2]; linarith
      have hq_dvd_xiA : (q : ℤ) ∣ ξ * (A : ℤ) := by
        refine ⟨(2 ^ m : ℤ) * k - 5 * t * ξ * (A : ℤ), ?_⟩
        have hcalc : (2 ^ m : ℤ) * (ξ * inv2 * (A : ℤ)) = (2 ^ m : ℤ) * (k * (q : ℤ)) :=
          congrArg (fun z => (2 ^ m : ℤ) * z) hmul_Z
        have hrew : (2 ^ m : ℤ) * (ξ * inv2 * (A : ℤ)) = ((2 ^ m : ℤ) * inv2) * (ξ * (A : ℤ)) := by
          ring
        rw [hrew, h2inv] at hcalc
        linarith
      rcases hq_dvd_xiA with ⟨u, hu⟩
      have hq_dvd_N : q ∣ ξ.natAbs * A := by
        refine ⟨u.natAbs, ?_⟩
        have h := congrArg Int.natAbs hu
        simpa [Int.natAbs_mul] using h
      exact hdvd (hcop.symm.dvd_of_dvd_mul_left hq_dvd_N)
    have hrq : r ^ q = 1 := by
      dsimp [r]
      rw [← eChar_nat_mul]
      have hmul_step : (q : ℝ) * step = ((ξ * inv2 * (A : ℤ) : ℤ) : ℝ) := by
        dsimp [step]; field_simp [hqR]
      rw [hmul_step]
      have h0 : ((ξ * inv2 * (A : ℤ) : ℤ) : ℝ) = 0 + ((ξ * inv2 * (A : ℤ) : ℤ) : ℝ) := by ring
      rw [h0, eChar_add_int]
      unfold eChar
      simp
    rw [geom_sum_eq hr_ne q, hrq, sub_self, zero_div, mul_zero, mul_zero]

/-- Exact finite reversed Haar-averaged tagged Fourier sum of `stages-1-2-fourier.md`, Section 3. -/
noncomputable def revTaggedFourierSum (m : ℕ) (u : Fin 5) (q : ℕ) (ξ : ℤ)
    (F : ℕ → Fin 5 → ℂ) : ℂ :=
  ∑ s : Fin 5, ∑ w : Fin m → Bool,
    if (wordAff s (List.ofFn w)).1 = u then
      (((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) : ℂ) *
        F (wordAff s (List.ofFn w)).2.1 s *
        haarCharAvg m q ξ s (wordAff s (List.ofFn w)).2.1 (wordAff s (List.ofFn w)).2.2
    else 0

/-- Generalized reversed twisted sum with explicit divisibility restriction `d ∣ A` and phase
    modulus `5 * q`. -/
noncomputable def revTwistedSum (m : ℕ) (u : Fin 5) (q d : ℕ) (ξ : ℤ)
    (G : ℕ → Fin 5 → ℂ) : ℂ :=
  ∑ s : Fin 5, ∑ w : Fin m → Bool,
    if (wordAff s (List.ofFn w)).1 = u ∧ d ∣ (wordAff s (List.ofFn w)).2.1 then
      (((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) : ℂ) *
        G (wordAff s (List.ofFn w)).2.1 s *
        eChar (((ξ * inv2PowMod (5 * q) m *
          (((wordAff s (List.ofFn w)).2.1 : ℤ) * (s.1 : ℤ) +
            ((wordAff s (List.ofFn w)).2.2 : ℤ)) : ℤ) : ℝ) / (5 * (q : ℝ)))
    else 0

/-- Exact reduction of `revTaggedFourierSum` to `revTwistedSum` via finite Haar orthogonality. -/
theorem revTaggedFourierSum_eq_revTwistedSum (m : ℕ) (u : Fin 5) (q : ℕ) (hq : Odd q)
    (ξ : ℤ) (hcop : Nat.Coprime ξ.natAbs q) (F : ℕ → Fin 5 → ℂ) :
    revTaggedFourierSum m u q ξ F = revTwistedSum m u q q ξ F := by
  unfold revTaggedFourierSum revTwistedSum
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro w _
  rw [haarCharAvg_eq m q hq ξ hcop s _ _]
  by_cases h1 : (wordAff s (List.ofFn w)).1 = u <;> by_cases h2 : q ∣ (wordAff s (List.ofFn w)).2.1 <;>
    simp [h1, h2]

lemma centerMod_congr {Q : ℕ} (hQ : Odd Q) {x y : ℤ} (hmod : x ≡ y [ZMOD (Q : ℤ)]) :
    centerMod Q x = centerMod Q y :=
  centerMod_eq_of_modEq hQ ((centerMod_modEq Q x).trans hmod) (two_mul_abs_centerMod_lt hQ x)

lemma norm_revWt_complex (m : ℕ) (s u : Fin 5) :
    ‖(((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) : ℂ)‖ =
      ((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) := by
  have hcast :
      (((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) : ℂ) =
        ((((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma norm_revWt512_complex (s u : Fin 5) :
    ‖(((1 : ℝ) / 512) * ((piNum s : ℝ) / (piNum u : ℝ)) : ℂ)‖ =
      ((1 : ℝ) / 512) * ((piNum s : ℝ) / (piNum u : ℝ)) := by
  have hcast :
      (((1 : ℝ) / 512) * ((piNum s : ℝ) / (piNum u : ℝ)) : ℂ) =
        ((((1 : ℝ) / 512) * ((piNum s : ℝ) / (piNum u : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Trivial triangle-inequality bound: `‖revTwistedSum m u q d ξ G‖ ≤ 1` for 1-bounded `G`. -/
theorem norm_revTwistedSum_le_one (m : ℕ) (u : Fin 5) (q d : ℕ) (ξ : ℤ)
    (G : ℕ → Fin 5 → ℂ) (hG : ∀ A s, ‖G A s‖ ≤ 1) :
    ‖revTwistedSum m u q d ξ G‖ ≤ 1 := by
  unfold revTwistedSum
  calc
    ‖∑ s : Fin 5, ∑ w : Fin m → Bool,
        if (wordAff s (List.ofFn w)).1 = u ∧ d ∣ (wordAff s (List.ofFn w)).2.1 then
          (((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) : ℂ) *
            G (wordAff s (List.ofFn w)).2.1 s *
            eChar (((ξ * inv2PowMod (5 * q) m *
              (((wordAff s (List.ofFn w)).2.1 : ℤ) * (s.1 : ℤ) +
                ((wordAff s (List.ofFn w)).2.2 : ℤ)) : ℤ) : ℝ) / (5 * (q : ℝ)))
        else 0‖
        ≤ ∑ s : Fin 5, ∑ w : Fin m → Bool,
            if (wordAff s (List.ofFn w)).1 = u then
              ((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ))
            else 0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
          have hwt_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) := by positivity
          by_cases h1 : (wordAff s (List.ofFn w)).1 = u
          · by_cases h2 : d ∣ (wordAff s (List.ofFn w)).2.1
            · simp only [h1, h2, and_self, ↓reduceIte]
              rw [norm_mul, norm_mul, norm_eChar, mul_one, norm_revWt_complex]
              calc
                ((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) * ‖G _ s‖
                    ≤ ((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) * 1 :=
                      mul_le_mul_of_nonneg_left (hG _ _) hwt_nn
                _ = ((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) := mul_one _
            · simp only [h1, h2, and_false, ↓reduceIte, norm_zero]
              exact hwt_nn
          · simp only [h1, false_and, ↓reduceIte, norm_zero]
            exact le_rfl
    _ = 1 := revPath_prob_sum_eq_one m u

/-! ## 2. Effective Conductor `effQ`, Primitive Prephase `effA`, and 1-Block Peeling -/

/-- Common factor `gcd(5 * q, 1600 * |ξ|)` removed to form the effective conductor `effQ`. -/
def effG (q : ℕ) (ξ : ℤ) : ℕ :=
  Nat.gcd (5 * q) (1600 * ξ.natAbs)

/-- Effective conductor `Q(ξ) = (5 * q) / gcd(5 * q, 1600 * |ξ|)`. -/
def effQ (q : ℕ) (ξ : ℤ) : ℕ :=
  (5 * q) / effG q ξ

/-- Primitive initial prephase `a₀(ξ) = (1600 * ξ) / gcd(5 * q, 1600 * |ξ|)`. -/
def effA (q : ℕ) (ξ : ℤ) : ℤ :=
  (1600 * ξ) / (effG q ξ : ℤ)

lemma effG_pos {q : ℕ} (hq : Odd q) (ξ : ℤ) : 0 < effG q ξ :=
  Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by omega) (Odd.pos hq))

lemma effQ_mul_effG (q : ℕ) (ξ : ℤ) : effQ q ξ * effG q ξ = 5 * q :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

lemma effQ_odd {q : ℕ} (hq : Odd q) (ξ : ℤ) : Odd (effQ q ξ) := by
  have h5q : Odd (5 * q) := (by decide : Odd 5).mul hq
  rw [← effQ_mul_effG q ξ] at h5q
  exact (Nat.odd_mul.mp h5q).1

lemma effQ_pos {q : ℕ} (hq : Odd q) (ξ : ℤ) : 0 < effQ q ξ :=
  Odd.pos (effQ_odd hq ξ)

lemma effA_mul_effG (q : ℕ) (ξ : ℤ) : effA q ξ * (effG q ξ : ℤ) = 1600 * ξ := by
  have hdvdN : effG q ξ ∣ (1600 * ξ).natAbs := by
    unfold effG
    simpa [Int.natAbs_mul] using Nat.gcd_dvd_right (5 * q) (1600 * ξ.natAbs)
  have hdvdZ : (effG q ξ : ℤ) ∣ 1600 * ξ := Int.ofNat_dvd_left.mpr hdvdN
  exact Int.ediv_mul_cancel hdvdZ

lemma effA_coprime_effQ {q : ℕ} (hq : Odd q) (ξ : ℤ) :
    Nat.Coprime (effA q ξ).natAbs (effQ q ξ) := by
  have hg := effG_pos hq ξ
  have hcop := Nat.coprime_div_gcd_div_gcd hg (m := 5 * q) (n := 1600 * ξ.natAbs)
  have hnat : (effA q ξ).natAbs = (1600 * ξ.natAbs) / effG q ξ := by
    have hmul : (effA q ξ).natAbs * effG q ξ = 1600 * ξ.natAbs := by
      have h := congrArg Int.natAbs (effA_mul_effG q ξ)
      simpa [Int.natAbs_mul] using h
    have hdiv : ((1600 * ξ.natAbs) / effG q ξ) * effG q ξ = 1600 * ξ.natAbs :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    exact Nat.eq_of_mul_eq_mul_right hg (hmul.trans hdiv.symm)
  rw [hnat]
  exact hcop.symm

/-- For odd `q` and primitive `Nat.Coprime ξ.natAbs q`, `effG q ξ ∣ 25`, hence `q ≤ 5 * effQ q ξ`. -/
theorem effQ_initial_ge {q : ℕ} (hq : Odd q) {ξ : ℤ} (hcop : Nat.Coprime ξ.natAbs q) :
    effG q ξ ∣ 25 ∧ q ≤ 5 * effQ q ξ := by
  have h5q_odd : Odd (5 * q) := (by decide : Odd 5).mul hq
  have hcop64 : Nat.Coprime (5 * q) 64 := by
    have h2 : Nat.Coprime (5 * q) 2 := Nat.coprime_two_right.mpr h5q_odd
    simpa [show (64 : ℕ) = 2 ^ 6 by norm_num] using h2.pow_right 6
  have h1600 : effG q ξ = Nat.gcd (5 * q) (25 * ξ.natAbs) := by
    unfold effG
    have hrew : 1600 * ξ.natAbs = 64 * (25 * ξ.natAbs) := by ring
    rw [hrew, Nat.gcd_comm, hcop64.symm.gcd_mul_left_cancel (25 * ξ.natAbs), Nat.gcd_comm]
  have hdvd25 : effG q ξ ∣ 25 := by
    rw [h1600]
    by_cases h5 : 5 ∣ q
    · have h5_ndvd : ¬ (5 ∣ ξ.natAbs) := by
        intro h5x
        have h1 : 5 ∣ Nat.gcd ξ.natAbs q := Nat.dvd_gcd h5x h5
        rw [hcop.gcd_eq_one] at h1
        omega
      have hcop5 : Nat.Coprime 5 ξ.natAbs := (Nat.prime_five.coprime_iff_not_dvd).mpr h5_ndvd
      have hcop5q : Nat.Coprime (5 * q) ξ.natAbs := hcop5.mul_left hcop.symm
      rw [Nat.gcd_comm, hcop5q.symm.gcd_mul_right_cancel 25]
      exact Nat.gcd_dvd_left _ _
    · have hcop_q5 : Nat.Coprime q 5 := (Nat.prime_five.coprime_iff_not_dvd).mpr h5 |> Nat.Coprime.symm
      have hcop_q25 : Nat.Coprime q 25 := by
        simpa [show (25 : ℕ) = 5 ^ 2 by norm_num] using hcop_q5.pow_right 2
      have hcop_q_rhs : Nat.Coprime q (25 * ξ.natAbs) := hcop_q25.mul_right hcop.symm
      rw [hcop_q_rhs.gcd_mul_right_cancel 5]
      exact dvd_trans (Nat.gcd_dvd_left _ _) (by decide : 5 ∣ 25)
  have hle : q ≤ 5 * effQ q ξ := by
    have hmul : 5 * q = effQ q ξ * effG q ξ := (effQ_mul_effG q ξ).symm
    have hg_le : effG q ξ ≤ 25 := Nat.le_of_dvd (by omega) hdvd25
    have h5q_le : 5 * q ≤ 5 * (5 * effQ q ξ) := by
      calc 5 * q = effQ q ξ * effG q ξ := hmul
      _ ≤ effQ q ξ * 25 := Nat.mul_le_mul_left _ hg_le
      _ = 5 * (5 * effQ q ξ) := by ring
    omega
  exact ⟨hdvd25, hle⟩

/-- Exact conductor update under peeling `W` length-9 blocks with product `P`:
    `effQ q (ξ * inv2^W * P) = effQ q ξ / Nat.gcd (effQ q ξ) P`. -/
theorem effQ_update {q : ℕ} (hq : Odd q) (ξ : ℤ) (W P : ℕ) :
    effQ q (ξ * inv2PowMod (5 * q) 9 ^ W * (P : ℤ)) = effQ q ξ / Nat.gcd (effQ q ξ) P := by
  have h5q_odd : Odd (5 * q) := (by decide : Odd 5).mul hq
  have hinv := two_pow_mul_inv2PowMod_modEq h5q_odd 9
  have hcop_inv : Nat.Coprime (inv2PowMod (5 * q) 9).natAbs (5 * q) := by
    apply Nat.coprime_of_dvd
    intro p hp hpi hp5q
    rcases Int.modEq_iff_dvd.mp hinv.symm with ⟨k, hk⟩
    have hpZ_inv : (p : ℤ) ∣ inv2PowMod (5 * q) 9 := Int.ofNat_dvd_left.mpr hpi
    have hpZ_5q : (p : ℤ) ∣ (5 * q : ℕ) := Int.ofNat_dvd.mpr hp5q
    have hpZ_1 : (p : ℤ) ∣ 1 := by
      have h1 : (p : ℤ) ∣ (2 ^ 9 : ℤ) * inv2PowMod (5 * q) 9 - ((5 * q : ℕ) : ℤ) * k :=
        dvd_sub (dvd_mul_of_dvd_right hpZ_inv _) (dvd_mul_of_dvd_left hpZ_5q _)
      have heq : (2 ^ 9 : ℤ) * inv2PowMod (5 * q) 9 - ((5 * q : ℕ) : ℤ) * k = 1 := by
        push_cast at hk ⊢; linarith
      rwa [heq] at h1
    have hp1 : p ∣ 1 := Int.ofNat_dvd.mp hpZ_1
    exact hp.not_dvd_one hp1
  have hcop_invW : Nat.Coprime (5 * q) (inv2PowMod (5 * q) 9 ^ W).natAbs := by
    rw [Int.natAbs_pow]
    exact (hcop_inv.symm).pow_right W
  have hg_eq :
      effG q (ξ * inv2PowMod (5 * q) 9 ^ W * (P : ℤ)) =
        effG q ξ * Nat.gcd (effQ q ξ) P := by
    unfold effG
    have hnat :
        1600 * (ξ * inv2PowMod (5 * q) 9 ^ W * (P : ℤ)).natAbs =
          (inv2PowMod (5 * q) 9 ^ W).natAbs * (1600 * ξ.natAbs * P) := by
      simp only [Int.natAbs_mul, Int.natAbs_natCast]; ring
    rw [hnat, Nat.gcd_comm, hcop_invW.symm.gcd_mul_left_cancel, Nat.gcd_comm]
    set g := effG q ξ
    have h5q_eq : 5 * q = g * effQ q ξ := by rw [← effQ_mul_effG q ξ, mul_comm]
    have h1600_eq : 1600 * ξ.natAbs = g * (effA q ξ).natAbs := by
      have h := congrArg Int.natAbs (effA_mul_effG q ξ)
      simpa [Int.natAbs_mul, mul_comm] using h.symm
    have hcop_Qa : Nat.Coprime (effQ q ξ) (effA q ξ).natAbs := (effA_coprime_effQ hq ξ).symm
    calc
      Nat.gcd (5 * q) (1600 * ξ.natAbs * P)
          = Nat.gcd (g * effQ q ξ) (g * ((effA q ξ).natAbs * P)) := by
            rw [h5q_eq, h1600_eq, mul_assoc]
      _ = g * Nat.gcd (effQ q ξ) ((effA q ξ).natAbs * P) := Nat.gcd_mul_left _ _ _
      _ = g * Nat.gcd (effQ q ξ) P := by
            rw [Nat.gcd_comm (effQ q ξ), hcop_Qa.symm.gcd_mul_left_cancel, Nat.gcd_comm]
  change (5 * q) / effG q (ξ * inv2PowMod (5 * q) 9 ^ W * (P : ℤ)) =
    effQ q ξ / Nat.gcd (effQ q ξ) P
  rw [hg_eq, ← Nat.div_div_eq_div_mul]
  rfl

/-- Exact universal divisibility update: `Q ∣ 5 * d → (Q / gcd Q P) ∣ 5 * (d / gcd d P)`. -/
lemma effQ_dvd_five_mul_update {Q d P : ℕ} (hQ_pos : 0 < Q) (hdvd : Q ∣ 5 * d) :
    Q / Nat.gcd Q P ∣ 5 * (d / Nat.gcd d P) := by
  have hd_dvd : d ∣ (d / Nat.gcd d P) * P := by
    have h1 : d = (d / Nat.gcd d P) * Nat.gcd d P := (Nat.div_mul_cancel (Nat.gcd_dvd_left d P)).symm
    conv_lhs => rw [h1]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right d P)
  have hQ_dvd : Q ∣ 5 * (d / Nat.gcd d P) * P := by
    have h1 := dvd_trans hdvd (Nat.mul_dvd_mul_left 5 hd_dvd)
    simpa [mul_assoc] using h1
  set g := Nat.gcd Q P
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left P hQ_pos
  have hQ_eq : Q = (Q / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left Q P)).symm
  have hP_eq : P = (P / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right Q P)).symm
  have hmul_dvd : (Q / g) * g ∣ (5 * (d / Nat.gcd d P) * (P / g)) * g := by
    have hrew : (5 * (d / Nat.gcd d P) * (P / g)) * g = 5 * (d / Nat.gcd d P) * P := by
      rw [mul_assoc, ← hP_eq]
    rw [← hQ_eq, hrew]
    exact hQ_dvd
  have hcancel : Q / g ∣ (5 * (d / Nat.gcd d P)) * (P / g) :=
    (Nat.mul_dvd_mul_iff_right hg_pos).mp hmul_dvd
  have hcop : Nat.Coprime (Q / g) (P / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  exact hcop.dvd_of_dvd_mul_right hcancel

/-- Exact nested gcd-quotient identity: `(d / gcd d a) / gcd (d / gcd d a) b = d / gcd d (a * b)`. -/
lemma nat_div_gcd_mul (d a b : ℕ) :
    (d / Nat.gcd d a) / Nat.gcd (d / Nat.gcd d a) b = d / Nat.gcd d (a * b) := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    set g1 := Nat.gcd d a
    have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left a hd_pos
    have hd_eq : d = g1 * (d / g1) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)).symm
    have ha_eq : a = g1 * (a / g1) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)).symm
    have hcop : Nat.Coprime (d / g1) (a / g1) := Nat.coprime_div_gcd_div_gcd hg1_pos
    have hgcd_eq : Nat.gcd d (a * b) = g1 * Nat.gcd (d / g1) b := by
      calc
        Nat.gcd d (a * b) = Nat.gcd (g1 * (d / g1)) (g1 * ((a / g1) * b)) := by
          rw [← hd_eq, ← mul_assoc, ← ha_eq]
        _ = g1 * Nat.gcd (d / g1) ((a / g1) * b) := Nat.gcd_mul_left _ _ _
        _ = g1 * Nat.gcd (d / g1) b := by
              rw [Nat.gcd_comm (d / g1), hcop.symm.gcd_mul_left_cancel, Nat.gcd_comm]
    rw [hgcd_eq, ← Nat.div_div_eq_div_mul]

/-- Exact bridge between the `blockPhase` prephase distance to `ℤ` and `centerMod (effQ q ξ)`. -/
theorem distToInt_prephase_eq_centerMod {q : ℕ} (hq : Odd q) (ξ : ℤ) (P_rem k : ℕ) :
    distToInt ((1600 * ((ξ * inv2PowMod (5 * q) 9 ^ k : ℤ) : ℝ) * (P_rem : ℝ)) / (5 * (q : ℝ))) =
      (|centerMod (effQ q ξ) (effA q ξ * inv2Pow9 (effQ q ξ) ^ k * (P_rem : ℤ))| : ℝ) /
        (effQ q ξ : ℝ) := by
  set Q := effQ q ξ
  set g := effG q ξ
  have hQ_odd : Odd Q := effQ_odd hq ξ
  have hQ_pos : 0 < Q := effQ_pos hq ξ
  have hg_pos : 0 < g := effG_pos hq ξ
  have hgR : (g : ℝ) ≠ 0 := by positivity
  have hQR : (Q : ℝ) ≠ 0 := by positivity
  have h5q_odd : Odd (5 * q) := (by decide : Odd 5).mul hq
  -- Cancel `g` between numerator `1600 * ξ = effA * g` and denominator `5 * q = Q * g`
  have hratio :
      (1600 * ((ξ * inv2PowMod (5 * q) 9 ^ k : ℤ) : ℝ) * (P_rem : ℝ)) / (5 * (q : ℝ)) =
        (((effA q ξ * inv2PowMod (5 * q) 9 ^ k * (P_rem : ℤ) : ℤ) : ℝ)) / (Q : ℝ) := by
    have h1600 : (1600 : ℝ) * (ξ : ℝ) = (effA q ξ : ℝ) * (g : ℝ) := by
      exact_mod_cast (effA_mul_effG q ξ).symm
    have h5q : (5 : ℝ) * (q : ℝ) = (Q : ℝ) * (g : ℝ) := by
      exact_mod_cast (effQ_mul_effG q ξ).symm
    push_cast
    rw [h5q]
    have hnum : 1600 * ((ξ : ℝ) * (inv2PowMod (5 * q) 9 : ℝ) ^ k) * (P_rem : ℝ) =
        ((effA q ξ : ℝ) * (inv2PowMod (5 * q) 9 : ℝ) ^ k * (P_rem : ℝ)) * (g : ℝ) := by
      calc
        1600 * ((ξ : ℝ) * (inv2PowMod (5 * q) 9 : ℝ) ^ k) * (P_rem : ℝ)
            = (1600 * (ξ : ℝ)) * ((inv2PowMod (5 * q) 9 : ℝ) ^ k * (P_rem : ℝ)) := by ring
        _ = ((effA q ξ : ℝ) * (g : ℝ)) * ((inv2PowMod (5 * q) 9 : ℝ) ^ k * (P_rem : ℝ)) := by
              rw [h1600]
        _ = ((effA q ξ : ℝ) * (inv2PowMod (5 * q) 9 : ℝ) ^ k * (P_rem : ℝ)) * (g : ℝ) := by ring
    rw [hnum, mul_div_mul_right _ _ hgR]
  rw [hratio, distToInt_div_eq_centerMod hQ_odd]
  -- Show `inv2PowMod (5 * q) 9 ≡ inv2Pow9 Q [ZMOD Q]`
  have hinv_5q : (2 ^ 9 : ℤ) * inv2PowMod (5 * q) 9 ≡ 1 [ZMOD (Q : ℤ)] := by
    have h := two_pow_mul_inv2PowMod_modEq h5q_odd 9
    have hdvd : (Q : ℤ) ∣ ((5 * q : ℕ) : ℤ) := by
      refine ⟨(g : ℤ), ?_⟩
      exact_mod_cast (effQ_mul_effG q ξ).symm
    exact Int.ModEq.of_dvd hdvd h
  have hinv_Q : (2 ^ 9 : ℤ) * inv2Pow9 Q ≡ 1 [ZMOD (Q : ℤ)] := two_pow_nine_mul_inv2Pow9_modEq hQ_odd
  have hinv_eq : inv2PowMod (5 * q) 9 ≡ inv2Pow9 Q [ZMOD (Q : ℤ)] := by
    have h1 : inv2PowMod (5 * q) 9 * ((2 ^ 9 : ℤ) * inv2Pow9 Q) ≡ inv2PowMod (5 * q) 9 * 1 [ZMOD (Q : ℤ)] :=
      (Int.ModEq.refl _).mul hinv_Q
    have h2 : ((2 ^ 9 : ℤ) * inv2PowMod (5 * q) 9) * inv2Pow9 Q ≡ 1 * inv2Pow9 Q [ZMOD (Q : ℤ)] :=
      hinv_5q.mul (Int.ModEq.refl _)
    have hrew : inv2PowMod (5 * q) 9 * ((2 ^ 9 : ℤ) * inv2Pow9 Q) =
        ((2 ^ 9 : ℤ) * inv2PowMod (5 * q) 9) * inv2Pow9 Q := by ring
    rw [hrew, mul_one] at h1
    rw [one_mul] at h2
    exact h1.symm.trans h2
  have hmod :
      effA q ξ * inv2PowMod (5 * q) 9 ^ k * (P_rem : ℤ) ≡
        effA q ξ * inv2Pow9 Q ^ k * (P_rem : ℤ) [ZMOD (Q : ℤ)] :=
    ((Int.ModEq.refl _).mul (hinv_eq.pow k)).mul (Int.ModEq.refl _)
  rw [centerMod_congr hQ_odd hmod]

/-- Exact offset composition law for `wordAff`:
    `(wordAff s (w₂ ++ w₁)).2.2 = A(s_mid, w₂) * B(s, w₁) + 2^|w₁| * B(s_mid, w₂)`. -/
lemma wordAff_append_B (s : Fin 5) (w₂ w₁ : List Bool) :
    (wordAff s (w₂ ++ w₁)).2.2 =
      (wordAff (wordAff s w₁).1 w₂).2.1 * (wordAff s w₁).2.2 +
        2 ^ w₁.length * (wordAff (wordAff s w₁).1 w₂).2.2 := by
  induction w₂ with
  | nil => simp [wordAff]
  | cons b w₂ ih =>
    have h12 := wordAff_append s w₂ w₁
    cases b
    · simp only [List.cons_append, wordAff, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [List.cons_append, wordAff, ↓reduceIte, List.length_append]
      rw [h12.1, ih, pow_add]
      ring

/-- Explicit bijection `(Fin k → Bool) × (Fin r → Bool) ≃ (Fin (k + r) → Bool)` concatenating
    the newest `k` bits with the older `r` bits. -/
def finAppendEquiv (k r : ℕ) : (Fin k → Bool) × (Fin r → Bool) ≃ (Fin (k + r) → Bool) where
  toFun p i := if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩
  invFun w := (fun i => w ⟨i.1, by omega⟩, fun j => w ⟨k + j.1, by omega⟩)
  left_inv p := by
    rcases p with ⟨w₁, w₂⟩
    apply Prod.ext
    · ext i; simp [i.isLt]
    · ext j
      have hnot : ¬ (k + j.1 < k) := by omega
      simp [hnot]
  right_inv w := by
    ext i
    by_cases h : i.1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega

lemma list_ofFn_finAppendEquiv {k r : ℕ} (w₁ : Fin k → Bool) (w₂ : Fin r → Bool) :
    List.ofFn (finAppendEquiv k r (w₁, w₂)) = List.ofFn w₁ ++ List.ofFn w₂ := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, finAppendEquiv, Equiv.coe_fn_mk]
    by_cases hlt : i < k
    · simp only [hlt, ↓reduceDIte]
      rw [List.getElem_append_left (by simpa using hlt)]
      simp
    · simp only [hlt, ↓reduceDIte]
      rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt)]
      simp

/-- Set of achievable length-9 block multipliers from oldest chart `s_old : Fin 5`. -/
def blockAImg (s_old : Fin 5) : Finset ℕ :=
  Finset.univ.image (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1)

/-- Fiber of length-9 binary words transitioning from `s_old` to `u` with odd product `a`. -/
def blockFiber (u s_old : Fin 5) (a : ℕ) : Finset (Fin 9 → Bool) :=
  Finset.univ.filter (fun b : Fin 9 → Bool =>
    (wordAff s_old (List.ofFn b)).1 = u ∧ (wordAff s_old (List.ofFn b)).2.1 = a)

/-- Reversed transition probability of the `(s_old, a)` block fiber from newest chart `u`. -/
noncomputable def revBlockFiberProb (u s_old : Fin 5) (a : ℕ) : ℝ :=
  ((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) * ((blockFiber u s_old a).card : ℝ)

/-- Weighted modulus of the conditioned block character sum over `blockFiber u s_old a`. -/
noncomputable def revBlockFiberMod (u : Fin 5) (q : ℕ) (ξ : ℤ) (s_old : Fin 5) (a : ℕ) : ℝ :=
  ((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) *
    ‖∑ b ∈ blockFiber u s_old a, eChar (blockPhase q ξ 1 (inv2PowMod (5 * q) 9) s_old b)‖

lemma revBlockFiberProb_nonneg (u s_old : Fin 5) (a : ℕ) : 0 ≤ revBlockFiberProb u s_old a := by
  unfold revBlockFiberProb; positivity

lemma revBlockFiberMod_nonneg (u : Fin 5) (q : ℕ) (ξ : ℤ) (s_old : Fin 5) (a : ℕ) :
    0 ≤ revBlockFiberMod u q ξ s_old a := by
  unfold revBlockFiberMod; positivity

lemma revBlockFiberMod_le_prob (u : Fin 5) (q : ℕ) (ξ : ℤ) (s_old : Fin 5) (a : ℕ) :
    revBlockFiberMod u q ξ s_old a ≤ revBlockFiberProb u s_old a := by
  unfold revBlockFiberMod revBlockFiberProb
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    ‖∑ b ∈ blockFiber u s_old a, eChar (blockPhase q ξ 1 (inv2PowMod (5 * q) 9) s_old b)‖
        ≤ ∑ b ∈ blockFiber u s_old a, ‖eChar (blockPhase q ξ 1 (inv2PowMod (5 * q) 9) s_old b)‖ :=
          norm_sum_le _ _
    _ = ((blockFiber u s_old a).card : ℝ) := by simp [norm_eChar]

lemma revBlockFiberProb_sum_eq_one (u : Fin 5) :
    ∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old, revBlockFiberProb u s_old a = 1 := by
  have hinner : ∀ s_old : Fin 5,
      ∑ a ∈ blockAImg s_old, revBlockFiberProb u s_old a =
        ∑ b : Fin 9 → Bool,
          if (wordAff s_old (List.ofFn b)).1 = u then
            ((1 : ℝ) / 2 ^ 9) * ((piNum s_old : ℝ) / (piNum u : ℝ))
          else 0 := by
    intro s_old
    unfold revBlockFiberProb
    rw [← Finset.mul_sum]
    have hcard :
        ∑ a ∈ blockAImg s_old, ((blockFiber u s_old a).card : ℝ) =
          ((Finset.univ.filter (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).1 = u)).card : ℝ) := by
      have hnat :
          ∑ a ∈ blockAImg s_old, (blockFiber u s_old a).card =
            (Finset.univ.filter (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).1 = u)).card := by
        have h := Finset.card_eq_sum_card_fiberwise
          (f := fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1)
          (s := Finset.univ.filter (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).1 = u))
          (t := blockAImg s_old)
          (fun b _ => Finset.mem_image_of_mem _ (Finset.mem_univ b))
        rw [h]
        apply Finset.sum_congr rfl; intro a _
        congr 1; ext b; simp [blockFiber]
      exact_mod_cast hnat
    rw [hcard, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    norm_num; ring
  simp_rw [hinner]
  exact revPath_prob_sum_eq_one 9 u

lemma revBlockFiberMod_sum_le_contraction (u : Fin 5) (q : ℕ) (hq : Odd q) (ξ : ℤ)
    (hlarge : 1 / (E_INV : ℝ) ≤ distToInt ((1600 * (ξ : ℝ) * (1 : ℕ)) / (5 * (q : ℝ)))) :
    ∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old, revBlockFiberMod u q ξ s_old a ≤ 1 - kappaBlock := by
  have h5q_odd : Odd (5 * q) := (by decide : Odd 5).mul hq
  have hinv := two_pow_mul_inv2PowMod_modEq h5q_odd 9
  have hinv' : (2 ^ 9 : ℤ) * inv2PowMod (5 * q) 9 ≡ 1 [ZMOD (5 * q : ℤ)] := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hinv
  exact rev_block_offset_pair_contraction u q (Odd.pos hq) ξ 1 (inv2PowMod (5 * q) 9) hinv' hlarge

/-- **Exact 1-block peeling identity for `revTwistedSum`:** peeling the newest length-9 block
    factors the conditioned block exponential sum out of the remaining `r`-step twisted sum. -/
theorem revTwistedSum_peel_one (r : ℕ) (u : Fin 5) (q d : ℕ) (hq : Odd q) (ξ : ℤ)
    (G : ℕ → Fin 5 → ℂ) :
    revTwistedSum (9 + r) u q d ξ G =
      ∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
        ((((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) : ℂ) *
          (∑ b ∈ blockFiber u s_old a,
            eChar (blockPhase q ξ 1 (inv2PowMod (5 * q) 9) s_old b))) *
        revTwistedSum r s_old q (d / Nat.gcd d a) (ξ * inv2PowMod (5 * q) 9 * (a : ℤ))
          (fun A_old s => G (a * A_old) s) := by
  have h5q_odd : Odd (5 * q) := (by decide : Odd 5).mul hq
  have h5q_pos : 0 < 5 * q := Nat.mul_pos (by omega) (Odd.pos hq)
  have hpi_pos : ∀ s : Fin 5, (piNum s : ℂ) ≠ 0 := by
    intro s; fin_cases s <;> norm_num [piNum]
  set inv9 := inv2PowMod (5 * q) 9
  set invr := inv2PowMod (5 * q) r
  set inv9r := inv2PowMod (5 * q) (9 + r)
  have hinv_split : inv9r ≡ inv9 * invr [ZMOD ((5 * q : ℕ) : ℤ)] := inv2PowMod_add_modEq h5q_odd 9 r
  have h2r_invr : (2 ^ r : ℤ) * invr ≡ 1 [ZMOD ((5 * q : ℕ) : ℤ)] := two_pow_mul_inv2PowMod_modEq h5q_odd r
  -- Phase factorization for any `s`, `b : Fin 9 → Bool`, `w : Fin r → Bool`
  have hphase_fac : ∀ (s : Fin 5) (b : Fin 9 → Bool) (w : Fin r → Bool),
      let s_old := (wordAff s (List.ofFn w)).1
      let A_old := (wordAff s (List.ofFn w)).2.1
      let B_old := (wordAff s (List.ofFn w)).2.2
      let a := (wordAff s_old (List.ofFn b)).2.1
      eChar (((ξ * inv9r *
          (((wordAff s (List.ofFn (finAppendEquiv 9 r (b, w)))).2.1 : ℤ) * (s.1 : ℤ) +
            ((wordAff s (List.ofFn (finAppendEquiv 9 r (b, w)))).2.2 : ℤ)) : ℤ) : ℝ) /
          (5 * (q : ℝ))) =
      eChar (blockPhase q ξ 1 inv9 s_old b) *
      eChar ((((ξ * inv9 * (a : ℤ)) * invr *
          ((A_old : ℤ) * (s.1 : ℤ) + (B_old : ℤ)) : ℤ) : ℝ) / (5 * (q : ℝ))) := by
    intro s b w
    dsimp only
    set s_old := (wordAff s (List.ofFn w)).1
    set A_old := (wordAff s (List.ofFn w)).2.1
    set B_old := (wordAff s (List.ofFn w)).2.2
    set a := (wordAff s_old (List.ofFn b)).2.1
    set B_blk := (wordAff s_old (List.ofFn b)).2.2
    rw [list_ofFn_finAppendEquiv, (wordAff_append s _ _).2, wordAff_append_B s _ _, List.length_ofFn]
    rw [← eChar_mul_eq_add]
    have hrhs_add :
        blockPhase q ξ 1 inv9 s_old b +
          ((((ξ * inv9 * (a : ℤ)) * invr * ((A_old : ℤ) * (s.1 : ℤ) + (B_old : ℤ)) : ℤ) : ℝ) /
            (5 * (q : ℝ))) =
        (((ξ * inv9 * (B_blk : ℤ) +
            (ξ * inv9 * (a : ℤ)) * invr * ((A_old : ℤ) * (s.1 : ℤ) + (B_old : ℤ)) : ℤ) : ℝ)) /
          ((5 * q : ℕ) : ℝ) := by
      unfold blockPhase
      push_cast
      ring
    have hlhs_den :
        ((ξ * inv9r * (((a * A_old : ℕ) : ℤ) * (s.1 : ℤ) +
            ((a * B_old + 2 ^ r * B_blk : ℕ) : ℤ)) : ℤ) : ℝ) / (5 * (q : ℝ)) =
        ((ξ * inv9r * (((a * A_old : ℕ) : ℤ) * (s.1 : ℤ) +
            ((a * B_old + 2 ^ r * B_blk : ℕ) : ℤ)) : ℤ) : ℝ) / ((5 * q : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hrhs_add, hlhs_den]
    apply eChar_div_congr h5q_pos
    have h1 :
        ξ * inv9r * (((a * A_old : ℕ) : ℤ) * (s.1 : ℤ) + ((a * B_old + 2 ^ r * B_blk : ℕ) : ℤ)) ≡
          ξ * (inv9 * invr) *
            (((a * A_old : ℕ) : ℤ) * (s.1 : ℤ) + ((a * B_old + 2 ^ r * B_blk : ℕ) : ℤ))
          [ZMOD ((5 * q : ℕ) : ℤ)] :=
      ((Int.ModEq.refl ξ).mul hinv_split).mul (Int.ModEq.refl _)
    have h2 :
        ξ * (inv9 * invr) *
            (((a * A_old : ℕ) : ℤ) * (s.1 : ℤ) + ((a * B_old + 2 ^ r * B_blk : ℕ) : ℤ)) =
          ξ * inv9 * ((2 ^ r : ℤ) * invr) * (B_blk : ℤ) +
            (ξ * inv9 * (a : ℤ)) * invr * ((A_old : ℤ) * (s.1 : ℤ) + (B_old : ℤ)) := by
      push_cast; ring
    have h3 :
        ξ * inv9 * ((2 ^ r : ℤ) * invr) * (B_blk : ℤ) +
            (ξ * inv9 * (a : ℤ)) * invr * ((A_old : ℤ) * (s.1 : ℤ) + (B_old : ℤ)) ≡
          ξ * inv9 * 1 * (B_blk : ℤ) +
            (ξ * inv9 * (a : ℤ)) * invr * ((A_old : ℤ) * (s.1 : ℤ) + (B_old : ℤ))
          [ZMOD ((5 * q : ℕ) : ℤ)] :=
      ((((Int.ModEq.refl _).mul h2r_invr).mul (Int.ModEq.refl _)).add (Int.ModEq.refl _))
    rw [mul_one] at h3
    exact h1.trans (by rw [h2]; exact h3)
  -- Divisibility equivalence `d ∣ a * A_old ↔ (d / gcd d a) ∣ A_old` for `0 < a`
  have hdvd_iff : ∀ {a A_old : ℕ}, 0 < a → (d ∣ a * A_old ↔ d / Nat.gcd d a ∣ A_old) := by
    intro a A_old ha_pos
    set g := Nat.gcd d a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d ha_pos
    have hd_eq : d = (d / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left d a)).symm
    have ha_eq : a = (a / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right d a)).symm
    have hcop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    constructor
    · intro h
      have hmul : (d / g) * g ∣ ((a / g) * A_old) * g := by
        have hrew : ((a / g) * A_old) * g = a * A_old := by rw [mul_right_comm, ← ha_eq]
        rw [← hd_eq, hrew]; exact h
      have hcan : d / g ∣ (a / g) * A_old := (Nat.mul_dvd_mul_iff_right hg_pos).mp hmul
      exact hcop.dvd_of_dvd_mul_left hcan
    · intro h
      have h1 : (d / g) * g ∣ A_old * g := Nat.mul_dvd_mul_right h g
      have h2 : A_old * g ∣ a * A_old := by
        refine ⟨a / g, ?_⟩
        calc a * A_old = (a / g) * g * A_old := by rw [← ha_eq]
        _ = A_old * g * (a / g) := by ring
      rw [hd_eq]; exact dvd_trans h1 h2
  -- Expand RHS and match term-by-term with LHS!
  have hrhs_expand :
      (∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
        ((((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) : ℂ) *
          (∑ b ∈ blockFiber u s_old a, eChar (blockPhase q ξ 1 inv9 s_old b))) *
        revTwistedSum r s_old q (d / Nat.gcd d a) (ξ * inv9 * (a : ℤ))
          (fun A_old s => G (a * A_old) s)) =
      ∑ s : Fin 5, ∑ b : Fin 9 → Bool, ∑ w : Fin r → Bool,
        if (wordAff (wordAff s (List.ofFn w)).1 (List.ofFn b)).1 = u ∧
            d ∣ (wordAff (wordAff s (List.ofFn w)).1 (List.ofFn b)).2.1 *
                (wordAff s (List.ofFn w)).2.1 then
          (((1 : ℝ) / 2 ^ (9 + r)) * ((piNum s : ℝ) / (piNum u : ℝ)) : ℂ) *
            G ((wordAff (wordAff s (List.ofFn w)).1 (List.ofFn b)).2.1 *
                (wordAff s (List.ofFn w)).2.1) s *
            (eChar (blockPhase q ξ 1 inv9 (wordAff s (List.ofFn w)).1 b) *
              eChar ((((ξ * inv9 * ((wordAff (wordAff s (List.ofFn w)).1 (List.ofFn b)).2.1 : ℤ)) *
                invr * (((wordAff s (List.ofFn w)).2.1 : ℤ) * (s.1 : ℤ) +
                  ((wordAff s (List.ofFn w)).2.2 : ℤ)) : ℤ) : ℝ) / (5 * (q : ℝ))))
        else 0 := by
    have hstep1 : ∀ s_old : Fin 5,
        (∑ a ∈ blockAImg s_old,
          ((((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) : ℂ) *
            (∑ b ∈ blockFiber u s_old a, eChar (blockPhase q ξ 1 inv9 s_old b))) *
          revTwistedSum r s_old q (d / Nat.gcd d a) (ξ * inv9 * (a : ℤ))
            (fun A_old s => G (a * A_old) s)) =
        ∑ b : Fin 9 → Bool,
          if (wordAff s_old (List.ofFn b)).1 = u then
            ((((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) : ℂ) *
              eChar (blockPhase q ξ 1 inv9 s_old b)) *
            revTwistedSum r s_old q (d / Nat.gcd d (wordAff s_old (List.ofFn b)).2.1)
              (ξ * inv9 * ((wordAff s_old (List.ofFn b)).2.1 : ℤ))
              (fun A_old s => G ((wordAff s_old (List.ofFn b)).2.1 * A_old) s)
          else 0 := by
      intro s_old
      have hfib :
          (∑ b : Fin 9 → Bool,
            if (wordAff s_old (List.ofFn b)).1 = u then
              ((((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) : ℂ) *
                eChar (blockPhase q ξ 1 inv9 s_old b)) *
              revTwistedSum r s_old q (d / Nat.gcd d (wordAff s_old (List.ofFn b)).2.1)
                (ξ * inv9 * ((wordAff s_old (List.ofFn b)).2.1 : ℤ))
                (fun A_old s => G ((wordAff s_old (List.ofFn b)).2.1 * A_old) s)
            else 0) =
          ∑ a ∈ blockAImg s_old,
            ∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1 = a),
              if (wordAff s_old (List.ofFn b)).1 = u then
                ((((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) : ℂ) *
                  eChar (blockPhase q ξ 1 inv9 s_old b)) *
                revTwistedSum r s_old q (d / Nat.gcd d (wordAff s_old (List.ofFn b)).2.1)
                  (ξ * inv9 * ((wordAff s_old (List.ofFn b)).2.1 : ℤ))
                  (fun A_old s => G ((wordAff s_old (List.ofFn b)).2.1 * A_old) s)
              else 0 :=
        (Finset.sum_fiberwise_of_maps_to (fun b _ => Finset.mem_image_of_mem _ (Finset.mem_univ b)) _).symm
      rw [hfib]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum, Finset.sum_mul]
      have hfil :
          (∑ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1 = a),
            if (wordAff s_old (List.ofFn b)).1 = u then
              ((((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) : ℂ) *
                eChar (blockPhase q ξ 1 inv9 s_old b)) *
              revTwistedSum r s_old q (d / Nat.gcd d (wordAff s_old (List.ofFn b)).2.1)
                (ξ * inv9 * ((wordAff s_old (List.ofFn b)).2.1 : ℤ))
                (fun A_old s => G ((wordAff s_old (List.ofFn b)).2.1 * A_old) s)
            else 0) =
          ∑ b ∈ blockFiber u s_old a,
            ((((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) : ℂ) *
              eChar (blockPhase q ξ 1 inv9 s_old b)) *
            revTwistedSum r s_old q (d / Nat.gcd d a) (ξ * inv9 * (a : ℤ))
              (fun A_old s => G (a * A_old) s) := by
        rw [← Finset.sum_filter]
        have hfeq :
            Finset.filter (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).1 = u)
              (Finset.filter (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1 = a)
                Finset.univ) = blockFiber u s_old a := by
          ext b; simp [blockFiber, and_comm]
        rw [hfeq]
        apply Finset.sum_congr rfl; intro b hb
        have ha_eq : (wordAff s_old (List.ofFn b)).2.1 = a := (Finset.mem_filter.mp hb).2.2
        rw [ha_eq]
      exact hfil.symm
    simp_rw [hstep1]
    unfold revTwistedSum
    have hstep2 :
        (∑ s_old : Fin 5, ∑ b : Fin 9 → Bool,
          if (wordAff s_old (List.ofFn b)).1 = u then
            ((((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) : ℂ) *
              eChar (blockPhase q ξ 1 inv9 s_old b)) *
            ∑ s : Fin 5, ∑ w : Fin r → Bool,
              if (wordAff s (List.ofFn w)).1 = s_old ∧
                  d / Nat.gcd d (wordAff s_old (List.ofFn b)).2.1 ∣ (wordAff s (List.ofFn w)).2.1 then
                (((1 : ℝ) / 2 ^ r) * ((piNum s : ℝ) / (piNum s_old : ℝ)) : ℂ) *
                  G ((wordAff s_old (List.ofFn b)).2.1 * (wordAff s (List.ofFn w)).2.1) s *
                  eChar ((((ξ * inv9 * ((wordAff s_old (List.ofFn b)).2.1 : ℤ)) * invr *
                    (((wordAff s (List.ofFn w)).2.1 : ℤ) * (s.1 : ℤ) +
                      ((wordAff s (List.ofFn w)).2.2 : ℤ)) : ℤ) : ℝ) / (5 * (q : ℝ)))
              else 0
          else 0) =
        ∑ s_old : Fin 5, ∑ b : Fin 9 → Bool, ∑ s : Fin 5, ∑ w : Fin r → Bool,
          if (wordAff s (List.ofFn w)).1 = s_old ∧
              (wordAff s_old (List.ofFn b)).1 = u ∧
              d ∣ (wordAff s_old (List.ofFn b)).2.1 * (wordAff s (List.ofFn w)).2.1 then
            (((1 : ℝ) / 2 ^ (9 + r)) * ((piNum s : ℝ) / (piNum u : ℝ)) : ℂ) *
              G ((wordAff s_old (List.ofFn b)).2.1 * (wordAff s (List.ofFn w)).2.1) s *
              (eChar (blockPhase q ξ 1 inv9 s_old b) *
                eChar ((((ξ * inv9 * ((wordAff s_old (List.ofFn b)).2.1 : ℤ)) * invr *
                  (((wordAff s (List.ofFn w)).2.1 : ℤ) * (s.1 : ℤ) +
                    ((wordAff s (List.ofFn w)).2.2 : ℤ)) : ℤ) : ℝ) / (5 * (q : ℝ))))
          else 0 := by
      apply Finset.sum_congr rfl; intro s_old _
      apply Finset.sum_congr rfl; intro b _
      by_cases hu : (wordAff s_old (List.ofFn b)).1 = u
      · simp only [hu, ↓reduceIte, true_and]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _
        have ha_pos : 0 < (wordAff s_old (List.ofFn b)).2.1 := wordAff_A_pos _ _
        by_cases hs : (wordAff s (List.ofFn w)).1 = s_old
        · by_cases hd : d ∣ (wordAff s_old (List.ofFn b)).2.1 * (wordAff s (List.ofFn w)).2.1
          · have hd' : d / Nat.gcd d (wordAff s_old (List.ofFn b)).2.1 ∣ (wordAff s (List.ofFn w)).2.1 :=
              (hdvd_iff ha_pos).mp hd
            simp only [hs, hd, hd', and_self, ↓reduceIte]
            have hwt :
                ((((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) : ℂ)) *
                  (((1 : ℝ) / 2 ^ r) * ((piNum s : ℝ) / (piNum s_old : ℝ)) : ℂ) =
                (((1 : ℝ) / 2 ^ (9 + r)) * ((piNum s : ℝ) / (piNum u : ℝ)) : ℂ) := by
              push_cast
              rw [pow_add]
              have h512 : (2 : ℂ) ^ 9 = 512 := by norm_num
              rw [h512]
              have hpis := hpi_pos s_old
              have hpiu := hpi_pos u
              have h2r : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
              field_simp [hpis, hpiu, h2r]
            calc
              ((((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) : ℂ) *
                  eChar (blockPhase q ξ 1 inv9 s_old b)) *
                ((((1 : ℝ) / 2 ^ r) * ((piNum s : ℝ) / (piNum s_old : ℝ)) : ℂ) *
                  G ((wordAff s_old (List.ofFn b)).2.1 * (wordAff s (List.ofFn w)).2.1) s *
                  eChar ((((ξ * inv9 * ((wordAff s_old (List.ofFn b)).2.1 : ℤ)) * invr *
                    (((wordAff s (List.ofFn w)).2.1 : ℤ) * (s.1 : ℤ) +
                      ((wordAff s (List.ofFn w)).2.2 : ℤ)) : ℤ) : ℝ) / (5 * (q : ℝ))))
                  = ((((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) : ℂ) *
                      (((1 : ℝ) / 2 ^ r) * ((piNum s : ℝ) / (piNum s_old : ℝ)) : ℂ)) *
                    G ((wordAff s_old (List.ofFn b)).2.1 * (wordAff s (List.ofFn w)).2.1) s *
                    (eChar (blockPhase q ξ 1 inv9 s_old b) *
                      eChar ((((ξ * inv9 * ((wordAff s_old (List.ofFn b)).2.1 : ℤ)) * invr *
                        (((wordAff s (List.ofFn w)).2.1 : ℤ) * (s.1 : ℤ) +
                          ((wordAff s (List.ofFn w)).2.2 : ℤ)) : ℤ) : ℝ) / (5 * (q : ℝ)))) := by ring
              _ = _ := by rw [hwt]
          · have hd' : ¬ (d / Nat.gcd d (wordAff s_old (List.ofFn b)).2.1 ∣ (wordAff s (List.ofFn w)).2.1) :=
              fun h => hd ((hdvd_iff ha_pos).mpr h)
            simp only [hs, hd, hd', and_false, ↓reduceIte, mul_zero]
        · simp only [hs, false_and, ↓reduceIte, mul_zero]
      · simp only [hu, false_and, and_false, ↓reduceIte, Finset.sum_const_zero]
    rw [hstep2]
    set body : Fin 5 → (Fin 9 → Bool) → Fin 5 → (Fin r → Bool) → ℂ := fun s_old b s w =>
      if (wordAff s (List.ofFn w)).1 = s_old ∧
          (wordAff s_old (List.ofFn b)).1 = u ∧
          d ∣ (wordAff s_old (List.ofFn b)).2.1 * (wordAff s (List.ofFn w)).2.1 then
        (((1 : ℝ) / 2 ^ (9 + r)) * ((piNum s : ℝ) / (piNum u : ℝ)) : ℂ) *
          G ((wordAff s_old (List.ofFn b)).2.1 * (wordAff s (List.ofFn w)).2.1) s *
          (eChar (blockPhase q ξ 1 inv9 s_old b) *
            eChar ((((ξ * inv9 * ((wordAff s_old (List.ofFn b)).2.1 : ℤ)) * invr *
              (((wordAff s (List.ofFn w)).2.1 : ℤ) * (s.1 : ℤ) +
                ((wordAff s (List.ofFn w)).2.2 : ℤ)) : ℤ) : ℝ) / (5 * (q : ℝ))))
      else 0
    have hswap4 :
        (∑ s_old : Fin 5, ∑ b : Fin 9 → Bool, ∑ s : Fin 5, ∑ w : Fin r → Bool, body s_old b s w) =
        ∑ s : Fin 5, ∑ b : Fin 9 → Bool, ∑ w : Fin r → Bool, ∑ s_old : Fin 5, body s_old b s w := by
      calc
        (∑ s_old : Fin 5, ∑ b : Fin 9 → Bool, ∑ s : Fin 5, ∑ w : Fin r → Bool, body s_old b s w)
            = ∑ b : Fin 9 → Bool, ∑ s_old : Fin 5, ∑ s : Fin 5, ∑ w : Fin r → Bool, body s_old b s w :=
              Finset.sum_comm
        _ = ∑ b : Fin 9 → Bool, ∑ s : Fin 5, ∑ s_old : Fin 5, ∑ w : Fin r → Bool, body s_old b s w :=
              Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ s : Fin 5, ∑ b : Fin 9 → Bool, ∑ s_old : Fin 5, ∑ w : Fin r → Bool, body s_old b s w :=
              Finset.sum_comm
        _ = ∑ s : Fin 5, ∑ b : Fin 9 → Bool, ∑ w : Fin r → Bool, ∑ s_old : Fin 5, body s_old b s w :=
              Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    change (∑ s_old : Fin 5, ∑ b : Fin 9 → Bool, ∑ s : Fin 5, ∑ w : Fin r → Bool, body s_old b s w) = _
    rw [hswap4]
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_eq_single (wordAff s (List.ofFn w)).1]
    · simp [body]
    · intro s_old _ hne
      simp [body, Ne.symm hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hrhs_expand]
  unfold revTwistedSum
  apply Finset.sum_congr rfl; intro s _
  rw [← Equiv.sum_comp (finAppendEquiv 9 r), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro w _
  have h1 := list_ofFn_finAppendEquiv b w
  have h2 := wordAff_append s (List.ofFn b) (List.ofFn w)
  have h3 := hphase_fac s b w
  dsimp only at h3
  rw [h3, h1, h2.1, h2.2]

/-! ## 3. Single-Window Stopping-at-`B` Contraction & Adaptive `r`-Window Bound -/

/-- Prepending one newest block `(s_old, b)` onto a `W`-block reversed trajectory `ω' : RevPath W`. -/
def revPathConsEquiv (W : ℕ) : (Fin 5 × (Fin 9 → Bool)) × RevPath W ≃ RevPath (W + 1) where
  toFun p :=
    (fun i => if h : i.1 = 0 then p.1.1 else p.2.1 ⟨i.1 - 1, by omega⟩,
     fun i => if h : i.1 = 0 then p.1.2 else p.2.2 ⟨i.1 - 1, by omega⟩)
  invFun ω :=
    ((ω.1 ⟨0, by omega⟩, ω.2 ⟨0, by omega⟩),
     (fun i => ω.1 ⟨i.1 + 1, by omega⟩, fun i => ω.2 ⟨i.1 + 1, by omega⟩))
  left_inv p := by
    rcases p with ⟨⟨s, b⟩, ⟨st, bl⟩⟩
    apply Prod.ext
    · apply Prod.ext <;> simp
    · apply Prod.ext <;> (ext i; simp)
  right_inv ω := by
    rcases ω with ⟨st, bl⟩
    apply Prod.ext <;> (funext i; by_cases h : i.1 = 0)
    · simp only [h, ↓reduceDIte]; congr 1; ext; exact h.symm
    · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
    · simp only [h, ↓reduceDIte]; congr 1; ext; exact h.symm
    · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega

lemma revBlockPathProb_cons (W : ℕ) (u s_old : Fin 5) (b : Fin 9 → Bool) (ω' : RevPath W) :
    revBlockPathProb (W + 1) u (revPathConsEquiv W ((s_old, b), ω')) =
      (if (wordAff s_old (List.ofFn b)).1 = u then
        ((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ))
      else 0) * revBlockPathProb W s_old ω' := by
  unfold revBlockPathProb
  rw [Fin.prod_univ_succ]
  apply congrArg₂ (· * ·)
  · unfold revBlockStepProb revState revPathConsEquiv
    simp
  · apply Finset.prod_congr rfl; intro i _
    rcases i with ⟨iv, hiv⟩
    unfold revBlockStepProb revState revPathConsEquiv
    by_cases hi : iv = 0
    · subst hi; simp
    · simp [hi]

lemma revBlockProd_cons (W : ℕ) (s_old : Fin 5) (b : Fin 9 → Bool) (ω' : RevPath W) :
    revBlockProd (revPathConsEquiv W ((s_old, b), ω')) =
      (wordAff s_old (List.ofFn b)).2.1 * revBlockProd ω' := by
  unfold revBlockProd
  rw [Fin.prod_univ_succ]
  apply congrArg₂ (· * ·)
  · unfold revBlockA revPathConsEquiv; simp
  · apply Finset.prod_congr rfl; intro i _
    unfold revBlockA revPathConsEquiv; simp

lemma revBlockAFn_cons_zero (W : ℕ) (s_old : Fin 5) (b : Fin 9 → Bool) (ω' : RevPath W) :
    revBlockAFn (revPathConsEquiv W ((s_old, b), ω')) 0 = (wordAff s_old (List.ofFn b)).2.1 := by
  unfold revBlockAFn revBlockA revPathConsEquiv
  simp

lemma revBlockAFn_cons_succ (W : ℕ) (s_old : Fin 5) (b : Fin 9 → Bool) (ω' : RevPath W) (k : ℕ) :
    revBlockAFn (revPathConsEquiv W ((s_old, b), ω')) (k + 1) = revBlockAFn ω' k := by
  unfold revBlockAFn
  by_cases hk : k < W
  · have hk1 : k + 1 < W + 1 := by omega
    simp only [hk, hk1, ↓reduceDIte]
    unfold revBlockA revPathConsEquiv
    simp
  · have hk1 : ¬ (k + 1 < W + 1) := by omega
    simp [hk, hk1]

lemma phaseSeq_cons_succ {Q : ℕ} (hQ : Odd Q) (inv2Q a_cur : ℤ)
    (W : ℕ) (s_old : Fin 5) (b : Fin 9 → Bool) (ω' : RevPath W) (k : ℕ) :
    phaseSeq Q inv2Q a_cur (revBlockAFn (revPathConsEquiv W ((s_old, b), ω'))) (k + 1) =
      phaseSeq Q inv2Q
        (centerMod Q (a_cur * inv2Q * ((wordAff s_old (List.ofFn b)).2.1 : ℤ)))
        (revBlockAFn ω') k := by
  have hsh := phaseSeq_shift hQ inv2Q a_cur
    (revBlockAFn (revPathConsEquiv W ((s_old, b), ω'))) 1 k
  have h1 : 1 + k = k + 1 := by omega
  rw [h1] at hsh
  rw [hsh]
  have hp1 :
      phaseSeq Q inv2Q a_cur (revBlockAFn (revPathConsEquiv W ((s_old, b), ω'))) 1 =
        centerMod Q (a_cur * inv2Q * ((wordAff s_old (List.ofFn b)).2.1 : ℤ)) := by
    simp only [phaseSeq, revBlockAFn_cons_zero]
    apply centerMod_congr hQ
    have hcm := centerMod_modEq Q a_cur
    have hmul := (hcm.mul (Int.ModEq.refl inv2Q)).mul (Int.ModEq.refl ((wordAff s_old (List.ofFn b)).2.1 : ℤ))
    have hrew1 : inv2Q * ((wordAff s_old (List.ofFn b)).2.1 : ℤ) * centerMod Q a_cur =
        centerMod Q a_cur * inv2Q * ((wordAff s_old (List.ofFn b)).2.1 : ℤ) := by ring
    rw [hrew1]; exact hmul
  rw [hp1]
  apply phaseSeq_congr
  intro i _
  have hrew : 1 + i = i + 1 := by omega
  rw [hrew, revBlockAFn_cons_succ]

lemma largePhaseCount_cons {Q : ℕ} (hQ : Odd Q) (inv2Q a_cur : ℤ)
    (W : ℕ) (s_old : Fin 5) (b : Fin 9 → Bool) (ω' : RevPath W) :
    largePhaseCount (W + 1) Q inv2Q a_cur (revBlockAFn (revPathConsEquiv W ((s_old, b), ω'))) =
      (if isLargePhase Q (centerMod Q a_cur) = true then 1 else 0) +
        largePhaseCount W Q inv2Q
          (centerMod Q (a_cur * inv2Q * ((wordAff s_old (List.ofFn b)).2.1 : ℤ)))
          (revBlockAFn ω') := by
  unfold largePhaseCount
  set f : ℕ → Bool := fun i =>
    isLargePhase Q (phaseSeq Q inv2Q a_cur (revBlockAFn (revPathConsEquiv W ((s_old, b), ω'))) i)
  have hcard :
      ((Finset.range (W + 1)).filter (fun i => f i = true)).card =
        (if f 0 = true then 1 else 0) +
          ((Finset.range W).filter (fun i => f (i + 1) = true)).card := by
    have hsplit : Finset.range (W + 1) = insert 0 ((Finset.range W).image Nat.succ) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      cases n with
      | zero => simp
      | succ k => simp
    rw [hsplit, Finset.filter_insert]
    have h0_not : (0 : ℕ) ∉ ((Finset.range W).image Nat.succ).filter (fun i => f i = true) := by
      simp
    have himg :
        (((Finset.range W).image Nat.succ).filter (fun i => f i = true)).card =
          ((Finset.range W).filter (fun i => f (i + 1) = true)).card := by
      rw [Finset.filter_image]
      exact Finset.card_image_of_injective _ Nat.succ_injective
    by_cases hf0 : f 0 = true
    · simp only [hf0, ↓reduceIte, Finset.card_insert_of_notMem h0_not, himg]
      omega
    · have hf0' : f 0 = false := Bool.eq_false_iff.mpr hf0
      simp only [hf0', Bool.false_eq_true, ↓reduceIte, zero_add, himg]
  rw [hcard]
  apply congrArg₂ (· + ·)
  · rfl
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, f, phaseSeq_cons_succ hQ]

/-- Exact one-step Markov recursion for tail-product exceedance probability on `RevPath (W + 1)`. -/
lemma revPath_badProd_cons (W : ℕ) (u : Fin 5) (P_cap : ℝ) (P_pre : ℕ) :
    (∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
      revBlockFiberProb u s_old a *
        (∑ ω' : RevPath W,
          if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
            revBlockPathProb W s_old ω'
          else 0)) =
    ∑ ω : RevPath (W + 1),
      if P_cap ≤ ((P_pre * revBlockProd ω : ℕ) : ℝ) then revBlockPathProb (W + 1) u ω else 0 := by
  rw [← Equiv.sum_comp (revPathConsEquiv W), Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro s_old _
  have hfib := Finset.sum_fiberwise_of_maps_to
    (f := fun b : Fin 9 → Bool =>
      ∑ ω' : RevPath W,
        if P_cap ≤ ((P_pre * revBlockProd (revPathConsEquiv W ((s_old, b), ω')) : ℕ) : ℝ) then
          revBlockPathProb (W + 1) u (revPathConsEquiv W ((s_old, b), ω'))
        else (0 : ℝ))
    (g := fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1)
    (s := Finset.univ) (t := blockAImg s_old)
    (fun b _ => Finset.mem_image_of_mem _ (Finset.mem_univ b))
  rw [← hfib]
  apply Finset.sum_congr rfl; intro a _
  have hrew_b : ∀ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1 = a),
      (∑ ω' : RevPath W,
        if P_cap ≤ ((P_pre * revBlockProd (revPathConsEquiv W ((s_old, b), ω')) : ℕ) : ℝ) then
          revBlockPathProb (W + 1) u (revPathConsEquiv W ((s_old, b), ω'))
        else 0) =
      if (wordAff s_old (List.ofFn b)).1 = u then
        ((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) *
          (∑ ω' : RevPath W,
            if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
              revBlockPathProb W s_old ω'
            else 0)
      else 0 := by
    intro b hb
    have ha_eq : (wordAff s_old (List.ofFn b)).2.1 = a := (Finset.mem_filter.mp hb).2
    by_cases hu : (wordAff s_old (List.ofFn b)).1 = u
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hu), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ω' _
      rw [revBlockProd_cons, revBlockPathProb_cons, ha_eq, ite_eq_left_of_eq_true _ _ (eq_true hu),
        ← Nat.mul_assoc P_pre a (revBlockProd ω')]
      split_ifs <;> ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
      apply Finset.sum_eq_zero; intro ω' _
      rw [revBlockPathProb_cons, ite_eq_right_of_eq_false _ _ (eq_false hu), zero_mul, ite_self]
  rw [Finset.sum_congr rfl hrew_b,
    ← Finset.sum_filter (p := fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).1 = u)]
  have hfeq :
      Finset.filter (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).1 = u)
        (Finset.filter (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1 = a)
          Finset.univ) = blockFiber u s_old a := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockFiber]; exact and_comm
  rw [hfeq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  apply congrArg₂ (· * ·)
  · unfold revBlockFiberProb; ring
  · rfl

/-- Exact one-step Markov recursion for `revWindowFewLargeProb` on `RevPath (W + 1)`. -/
lemma revWindowFewLargeProb_cons {Q : ℕ} (hQ : Odd Q) (W : ℕ) (u : Fin 5) (a_cur : ℤ) (B : ℕ) :
    revWindowFewLargeProb (W + 1) Q u a_cur B =
      ∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
        revBlockFiberProb u s_old a *
          (if isLargePhase Q (centerMod Q a_cur) = true then
            (match B with
            | 0 => 0
            | B' + 1 => revWindowFewLargeProb W Q s_old
                (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) B')
          else
            revWindowFewLargeProb W Q s_old
              (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) B) := by
  unfold revWindowFewLargeProb
  rw [← Equiv.sum_comp (revPathConsEquiv W), Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro s_old _
  have hfib := Finset.sum_fiberwise_of_maps_to
    (f := fun b : Fin 9 → Bool =>
      ∑ ω' : RevPath W,
        if largePhaseCount (W + 1) Q (inv2Pow9 Q) a_cur
            (revBlockAFn (revPathConsEquiv W ((s_old, b), ω'))) ≤ B then
          revBlockPathProb (W + 1) u (revPathConsEquiv W ((s_old, b), ω'))
        else (0 : ℝ))
    (g := fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1)
    (s := Finset.univ) (t := blockAImg s_old)
    (fun b _ => Finset.mem_image_of_mem _ (Finset.mem_univ b))
  rw [← hfib]
  apply Finset.sum_congr rfl; intro a _
  have hrew_b : ∀ b ∈ Finset.univ.filter (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1 = a),
      (∑ ω' : RevPath W,
        if largePhaseCount (W + 1) Q (inv2Pow9 Q) a_cur
            (revBlockAFn (revPathConsEquiv W ((s_old, b), ω'))) ≤ B then
          revBlockPathProb (W + 1) u (revPathConsEquiv W ((s_old, b), ω'))
        else 0) =
      if (wordAff s_old (List.ofFn b)).1 = u then
        ((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) *
          (if isLargePhase Q (centerMod Q a_cur) = true then
            (match B with
            | 0 => 0
            | B' + 1 => ∑ ω' : RevPath W,
                if largePhaseCount W Q (inv2Pow9 Q)
                    (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) (revBlockAFn ω') ≤ B' then
                  revBlockPathProb W s_old ω'
                else 0)
          else
            ∑ ω' : RevPath W,
              if largePhaseCount W Q (inv2Pow9 Q)
                  (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) (revBlockAFn ω') ≤ B then
                revBlockPathProb W s_old ω'
              else 0)
      else 0 := by
    intro b hb
    have ha_eq : (wordAff s_old (List.ofFn b)).2.1 = a := (Finset.mem_filter.mp hb).2
    by_cases hu : (wordAff s_old (List.ofFn b)).1 = u
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
      by_cases hlg : isLargePhase Q (centerMod Q a_cur) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlg)]
        cases B with
        | zero =>
          rw [mul_zero]
          apply Finset.sum_eq_zero; intro ω' _
          rw [largePhaseCount_cons hQ, ite_eq_left_of_eq_true _ _ (eq_true hlg),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        | succ B' =>
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ω' _
          rw [largePhaseCount_cons hQ, revBlockPathProb_cons, ha_eq,
            ite_eq_left_of_eq_true _ _ (eq_true hlg), ite_eq_left_of_eq_true _ _ (eq_true hu)]
          have hiff :
              1 + largePhaseCount W Q (inv2Pow9 Q)
                (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) (revBlockAFn ω') ≤ B' + 1 ↔
              largePhaseCount W Q (inv2Pow9 Q)
                (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) (revBlockAFn ω') ≤ B' := by omega
          by_cases hle :
              largePhaseCount W Q (inv2Pow9 Q)
                (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) (revBlockAFn ω') ≤ B'
          · have hle' := hiff.mpr hle
            rw [ite_eq_left_of_eq_true _ _ (eq_true hle), ite_eq_left_of_eq_true _ _ (eq_true hle')]
          · have hle' : ¬ (1 + largePhaseCount W Q (inv2Pow9 Q)
                (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) (revBlockAFn ω') ≤ B' + 1) :=
              fun h => hle (hiff.mp h)
            rw [ite_eq_right_of_eq_false _ _ (eq_false hle), ite_eq_right_of_eq_false _ _ (eq_false hle'), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlg), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ω' _
        rw [largePhaseCount_cons hQ, revBlockPathProb_cons, ha_eq,
          ite_eq_right_of_eq_false _ _ (eq_false hlg), ite_eq_left_of_eq_true _ _ (eq_true hu), zero_add]
        split_ifs <;> ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
      apply Finset.sum_eq_zero; intro ω' _
      rw [revBlockPathProb_cons, ite_eq_right_of_eq_false _ _ (eq_false hu), zero_mul, ite_self]
  rw [Finset.sum_congr rfl hrew_b,
    ← Finset.sum_filter (p := fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).1 = u)]
  have hfeq :
      Finset.filter (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).1 = u)
        (Finset.filter (fun b : Fin 9 → Bool => (wordAff s_old (List.ofFn b)).2.1 = a)
          Finset.univ) = blockFiber u s_old a := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockFiber]; exact and_comm
  rw [hfeq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  apply congrArg₂ (· * ·)
  · unfold revBlockFiberProb; ring
  · cases B <;> rfl

/-- Trivial (no-contraction) `W`-block window tail splitting bound:
    `‖revTwistedSum (9 * W + r)‖ ≤ Pr(P_pre * P_W ≥ P_cap) + H`. -/
lemma revTwistedSum_window_trivial (W : ℕ) :
    ∀ (r : ℕ) (u : Fin 5) (q d : ℕ), Odd q → ∀ (ξ : ℤ)
      (G : ℕ → Fin 5 → ℂ), (∀ A s, ‖G A s‖ ≤ 1) →
      ∀ (P_cap H : ℝ), 0 ≤ H → ∀ (P_pre : ℕ),
      (∀ (u' : Fin 5) (P_rem : ℕ), Odd P_rem → ((P_pre * P_rem : ℕ) : ℝ) < P_cap →
        ‖revTwistedSum r u' q (d / Nat.gcd d P_rem)
          (ξ * inv2PowMod (5 * q) 9 ^ W * (P_rem : ℤ)) (fun A s => G (P_rem * A) s)‖ ≤ H) →
      ‖revTwistedSum (9 * W + r) u q d ξ G‖ ≤
        (∑ ω : RevPath W,
          if P_cap ≤ ((P_pre * revBlockProd ω : ℕ) : ℝ) then revBlockPathProb W u ω else 0) + H := by
  induction W with
  | zero =>
    intro r u q d _hq ξ G hG P_cap H hH0 P_pre htail
    simp only [Nat.mul_zero, zero_add]
    have hsum0 :
        (∑ ω : RevPath 0,
          if P_cap ≤ ((P_pre * revBlockProd ω : ℕ) : ℝ) then revBlockPathProb 0 u ω else 0) =
        if P_cap ≤ (P_pre : ℝ) then 1 else 0 := by
      let ω0 : RevPath 0 := (fun i => Fin.elim0 i, fun i => Fin.elim0 i)
      rw [Finset.sum_eq_single ω0]
      · have hprod0 : revBlockProd ω0 = 1 := by simp [revBlockProd]
        have hprob0 : revBlockPathProb 0 u ω0 = 1 := by simp [revBlockPathProb]
        rw [hprod0, hprob0, mul_one]
      · intro ω _ hne
        exfalso; apply hne
        apply Prod.ext <;> (ext i; exact Fin.elim0 i)
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum0]
    by_cases hcap : P_cap ≤ (P_pre : ℝ)
    · simp only [hcap, ↓reduceIte]
      have h1 := norm_revTwistedSum_le_one r u q d ξ G hG
      linarith
    · simp only [hcap, ↓reduceIte, zero_add]
      push Not at hcap
      have h1 := htail u 1 odd_one (by simpa using hcap)
      simpa [Nat.gcd_one_right, pow_zero, mul_one, one_mul] using h1
  | succ W ih =>
    intro r u q d hq ξ G hG P_cap H hH0 P_pre htail
    have hlen : 9 * (W + 1) + r = 9 + (9 * W + r) := by omega
    rw [hlen, revTwistedSum_peel_one (9 * W + r) u q d hq ξ G]
    have htri :
        ‖∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
          ((((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) : ℂ) *
            (∑ b ∈ blockFiber u s_old a, eChar (blockPhase q ξ 1 (inv2PowMod (5 * q) 9) s_old b))) *
          revTwistedSum (9 * W + r) s_old q (d / Nat.gcd d a)
            (ξ * inv2PowMod (5 * q) 9 * (a : ℤ)) (fun A_old s => G (a * A_old) s)‖ ≤
        ∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
          revBlockFiberProb u s_old a *
            ‖revTwistedSum (9 * W + r) s_old q (d / Nat.gcd d a)
              (ξ * inv2PowMod (5 * q) 9 * (a : ℤ)) (fun A_old s => G (a * A_old) s)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s_old _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, norm_mul, norm_revWt512_complex]
      exact mul_le_mul_of_nonneg_right (revBlockFiberMod_le_prob u q ξ s_old a) (norm_nonneg _)
    have hstep : ∀ (s_old : Fin 5), ∀ a ∈ blockAImg s_old,
        ‖revTwistedSum (9 * W + r) s_old q (d / Nat.gcd d a)
            (ξ * inv2PowMod (5 * q) 9 * (a : ℤ)) (fun A_old s => G (a * A_old) s)‖ ≤
        (∑ ω' : RevPath W,
          if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
            revBlockPathProb W s_old ω'
          else 0) + H := by
      intro s_old a ha
      rcases Finset.mem_image.mp ha with ⟨b0, _, rfl⟩
      have ha_odd : Odd (wordAff s_old (List.ofFn b0)).2.1 := wordAff_A_odd _ _
      apply ih r s_old q (d / Nat.gcd d (wordAff s_old (List.ofFn b0)).2.1) hq
        (ξ * inv2PowMod (5 * q) 9 * ((wordAff s_old (List.ofFn b0)).2.1 : ℤ))
        (fun A_old s => G ((wordAff s_old (List.ofFn b0)).2.1 * A_old) s)
        (fun A s => hG _ s) P_cap H hH0 (P_pre * (wordAff s_old (List.ofFn b0)).2.1)
      intro u' P_rem hPrem hlt
      have h1 := htail u' ((wordAff s_old (List.ofFn b0)).2.1 * P_rem) (ha_odd.mul hPrem)
        (by simpa [mul_assoc] using hlt)
      have hξ_eq :
          ξ * inv2PowMod (5 * q) 9 * ((wordAff s_old (List.ofFn b0)).2.1 : ℤ) *
              inv2PowMod (5 * q) 9 ^ W * (P_rem : ℤ) =
            ξ * inv2PowMod (5 * q) 9 ^ (W + 1) *
              (((wordAff s_old (List.ofFn b0)).2.1 * P_rem : ℕ) : ℤ) := by
        push_cast; rw [pow_succ]; ring
      have hd_eq :
          (d / Nat.gcd d (wordAff s_old (List.ofFn b0)).2.1) /
              Nat.gcd (d / Nat.gcd d (wordAff s_old (List.ofFn b0)).2.1) P_rem =
            d / Nat.gcd d ((wordAff s_old (List.ofFn b0)).2.1 * P_rem) :=
        nat_div_gcd_mul d _ P_rem
      have hG_eq :
          (fun A s => G ((wordAff s_old (List.ofFn b0)).2.1 * (P_rem * A)) s) =
            (fun A s => G (((wordAff s_old (List.ofFn b0)).2.1 * P_rem) * A) s) := by
        funext A s; rw [mul_assoc]
      rw [hξ_eq, hd_eq, hG_eq]
      exact h1
    calc
      ‖_‖ ≤ ∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
              revBlockFiberProb u s_old a *
                ((∑ ω' : RevPath W,
                  if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
                    revBlockPathProb W s_old ω'
                  else 0) + H) :=
            htri.trans (Finset.sum_le_sum fun s_old _ => Finset.sum_le_sum fun a ha =>
              mul_le_mul_of_nonneg_left (hstep s_old a ha) (revBlockFiberProb_nonneg u s_old a))
      _ = (∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
            revBlockFiberProb u s_old a *
              (∑ ω' : RevPath W,
                if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
                  revBlockPathProb W s_old ω'
                else 0)) +
          (∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old, revBlockFiberProb u s_old a) * H := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro s_old _
            rw [Finset.sum_mul]
      _ = (∑ ω : RevPath (W + 1),
            if P_cap ≤ ((P_pre * revBlockProd ω : ℕ) : ℝ) then
              revBlockPathProb (W + 1) u ω
            else 0) + H := by
            rw [revPath_badProd_cons, revBlockFiberProb_sum_eq_one, one_mul]

lemma revWindowFewLargeProb_nonneg (W Q : ℕ) (u : Fin 5) (a_cur : ℤ) (B : ℕ) :
    0 ≤ revWindowFewLargeProb W Q u a_cur B := by
  unfold revWindowFewLargeProb
  exact Finset.sum_nonneg (fun ω _ => by
    split_ifs <;> [exact revBlockPathProb_nonneg _ _ _; exact le_rfl])

/-- **Single-window stopping-at-`B` large-phase contraction (`stages-1-2-fourier.md`, Section 3):**
    Across `W` newest length-9 blocks, every large-phase step contracts by `1 - kappaBlock` via
    `rev_block_offset_pair_contraction`, yielding
    `‖revTwistedSum (9 * W + r)‖ ≤ Pr(P_pre * P_W ≥ P_cap) + H * ((1 - κ)^B + Pr(largePhaseCount ≤ B))`. -/
theorem revTwistedSum_window_contraction (W : ℕ) :
    ∀ (B : ℕ) (r : ℕ) (u : Fin 5) (q d : ℕ), Odd q → ∀ (ξ : ℤ)
      (Q : ℕ), Odd Q → ∀ (a_cur : ℤ),
      (∀ (P_rem k : ℕ),
        distToInt ((1600 * ((ξ * inv2PowMod (5 * q) 9 ^ k : ℤ) : ℝ) * (P_rem : ℝ)) / (5 * (q : ℝ))) =
          (|centerMod Q (a_cur * inv2Pow9 Q ^ k * (P_rem : ℤ))| : ℝ) / (Q : ℝ)) →
      ∀ (G : ℕ → Fin 5 → ℂ), (∀ A s, ‖G A s‖ ≤ 1) →
      ∀ (P_cap H : ℝ), 0 ≤ H → ∀ (P_pre : ℕ),
      (∀ (u' : Fin 5) (P_rem : ℕ), Odd P_rem → ((P_pre * P_rem : ℕ) : ℝ) < P_cap →
        ‖revTwistedSum r u' q (d / Nat.gcd d P_rem)
          (ξ * inv2PowMod (5 * q) 9 ^ W * (P_rem : ℤ)) (fun A s => G (P_rem * A) s)‖ ≤ H) →
      ‖revTwistedSum (9 * W + r) u q d ξ G‖ ≤
        (∑ ω : RevPath W,
          if P_cap ≤ ((P_pre * revBlockProd ω : ℕ) : ℝ) then revBlockPathProb W u ω else 0) +
        H * ((1 - kappaBlock) ^ B + revWindowFewLargeProb W Q u a_cur B) := by
  have hkap := kappaBlock_pos_and_lt_one
  have h1m_nn : 0 ≤ 1 - kappaBlock := by linarith
  induction W with
  | zero =>
    intro B r u q d hq ξ Q _hQ a_cur _hphase G hG P_cap H hH0 P_pre htail
    have htriv := revTwistedSum_window_trivial 0 r u q d hq ξ G hG P_cap H hH0 P_pre htail
    have hfew0 : revWindowFewLargeProb 0 Q u a_cur B = 1 := by
      unfold revWindowFewLargeProb
      let ω0 : RevPath 0 := (fun i => Fin.elim0 i, fun i => Fin.elim0 i)
      rw [Finset.sum_eq_single ω0]
      · have h0 : largePhaseCount 0 Q (inv2Pow9 Q) a_cur (revBlockAFn ω0) = 0 := by
          simp [largePhaseCount]
        have hp0 : revBlockPathProb 0 u ω0 = 1 := by simp [revBlockPathProb]
        simp [h0, hp0]
      · intro ω _ hne
        exfalso; apply hne
        apply Prod.ext <;> (ext i; exact Fin.elim0 i)
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hfew0]
    have hpow_nn : 0 ≤ (1 - kappaBlock) ^ B := pow_nonneg h1m_nn B
    have hH_le : H ≤ H * ((1 - kappaBlock) ^ B + 1) := by nlinarith
    linarith
  | succ W ih =>
    intro B r u q d hq ξ Q hQ a_cur hphase G hG P_cap H hH0 P_pre htail
    -- Handle `B = 0` immediately via `revTwistedSum_window_trivial`!
    cases B with
    | zero =>
      have htriv := revTwistedSum_window_trivial (W + 1) r u q d hq ξ G hG P_cap H hH0 P_pre htail
      have hfew_nn : 0 ≤ revWindowFewLargeProb (W + 1) Q u a_cur 0 := by
        unfold revWindowFewLargeProb
        exact Finset.sum_nonneg (fun ω _ => by
          split_ifs <;> [exact revBlockPathProb_nonneg _ _ _; exact le_rfl])
      rw [pow_zero]
      have hH_le : H ≤ H * (1 + revWindowFewLargeProb (W + 1) Q u a_cur 0) := by nlinarith
      linarith
    | succ B' =>
      have hlen : 9 * (W + 1) + r = 9 + (9 * W + r) := by omega
      rw [hlen, revTwistedSum_peel_one (9 * W + r) u q d hq ξ G]
      have htri :
          ‖∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
            ((((1 : ℝ) / 512) * ((piNum s_old : ℝ) / (piNum u : ℝ)) : ℂ) *
              (∑ b ∈ blockFiber u s_old a,
                eChar (blockPhase q ξ 1 (inv2PowMod (5 * q) 9) s_old b))) *
            revTwistedSum (9 * W + r) s_old q (d / Nat.gcd d a)
              (ξ * inv2PowMod (5 * q) 9 * (a : ℤ)) (fun A_old s => G (a * A_old) s)‖ ≤
          ∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
            revBlockFiberMod u q ξ s_old a *
              ‖revTwistedSum (9 * W + r) s_old q (d / Nat.gcd d a)
                (ξ * inv2PowMod (5 * q) 9 * (a : ℤ)) (fun A_old s => G (a * A_old) s)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s_old _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [norm_mul, norm_mul, norm_revWt512_complex]
        rfl
      -- Phase invariant preserved for every single-block transition `a`
      have hphase_next : ∀ (a : ℕ) (P_rem k : ℕ),
          distToInt ((1600 * (((ξ * inv2PowMod (5 * q) 9 * (a : ℤ)) * inv2PowMod (5 * q) 9 ^ k : ℤ) : ℝ) *
              (P_rem : ℝ)) / (5 * (q : ℝ))) =
          (|centerMod Q (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ)) * inv2Pow9 Q ^ k * (P_rem : ℤ))| : ℝ) /
            (Q : ℝ) := by
        intro a P_rem k
        have hlhs :
            (1600 * (((ξ * inv2PowMod (5 * q) 9 * (a : ℤ)) * inv2PowMod (5 * q) 9 ^ k : ℤ) : ℝ) *
                (P_rem : ℝ)) / (5 * (q : ℝ)) =
            (1600 * ((ξ * inv2PowMod (5 * q) 9 ^ (k + 1) : ℤ) : ℝ) * ((a * P_rem : ℕ) : ℝ)) /
              (5 * (q : ℝ)) := by
          push_cast; rw [pow_succ]; ring
        rw [hlhs, hphase (a * P_rem) (k + 1)]
        congr 2
        have hmod :
            a_cur * inv2Pow9 Q ^ (k + 1) * ((a * P_rem : ℕ) : ℤ) ≡
              centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ)) * inv2Pow9 Q ^ k * (P_rem : ℤ)
              [ZMOD (Q : ℤ)] := by
          have hcm := (centerMod_modEq Q (a_cur * inv2Pow9 Q * (a : ℤ))).symm
          have hmul := (hcm.mul (Int.ModEq.refl (inv2Pow9 Q ^ k))).mul (Int.ModEq.refl (P_rem : ℤ))
          have hrew : a_cur * inv2Pow9 Q ^ (k + 1) * ((a * P_rem : ℕ) : ℤ) =
              a_cur * inv2Pow9 Q * (a : ℤ) * inv2Pow9 Q ^ k * (P_rem : ℤ) := by
            push_cast; rw [pow_succ]; ring
          rw [hrew]; exact hmul
        rw [centerMod_congr hQ hmod]
      -- Helper to invoke IH at any budget `B_next` for `(s_old, a)`
      have hih_call : ∀ (B_next : ℕ) (s_old : Fin 5), ∀ a ∈ blockAImg s_old,
          ‖revTwistedSum (9 * W + r) s_old q (d / Nat.gcd d a)
              (ξ * inv2PowMod (5 * q) 9 * (a : ℤ)) (fun A_old s => G (a * A_old) s)‖ ≤
          (∑ ω' : RevPath W,
            if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
              revBlockPathProb W s_old ω'
            else 0) +
          H * ((1 - kappaBlock) ^ B_next +
            revWindowFewLargeProb W Q s_old (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) B_next) := by
        intro B_next s_old a ha
        rcases Finset.mem_image.mp ha with ⟨b0, _, rfl⟩
        have ha_odd : Odd (wordAff s_old (List.ofFn b0)).2.1 := wordAff_A_odd _ _
        apply ih B_next r s_old q (d / Nat.gcd d (wordAff s_old (List.ofFn b0)).2.1) hq
          (ξ * inv2PowMod (5 * q) 9 * ((wordAff s_old (List.ofFn b0)).2.1 : ℤ))
          Q hQ (centerMod Q (a_cur * inv2Pow9 Q * ((wordAff s_old (List.ofFn b0)).2.1 : ℤ)))
          (hphase_next _)
          (fun A_old s => G ((wordAff s_old (List.ofFn b0)).2.1 * A_old) s)
          (fun A s => hG _ s) P_cap H hH0 (P_pre * (wordAff s_old (List.ofFn b0)).2.1)
        intro u' P_rem hPrem hlt
        have h1 := htail u' ((wordAff s_old (List.ofFn b0)).2.1 * P_rem) (ha_odd.mul hPrem)
          (by simpa [mul_assoc] using hlt)
        have hξ_eq :
            ξ * inv2PowMod (5 * q) 9 * ((wordAff s_old (List.ofFn b0)).2.1 : ℤ) *
                inv2PowMod (5 * q) 9 ^ W * (P_rem : ℤ) =
              ξ * inv2PowMod (5 * q) 9 ^ (W + 1) *
                (((wordAff s_old (List.ofFn b0)).2.1 * P_rem : ℕ) : ℤ) := by
          push_cast; rw [pow_succ]; ring
        have hd_eq :
            (d / Nat.gcd d (wordAff s_old (List.ofFn b0)).2.1) /
                Nat.gcd (d / Nat.gcd d (wordAff s_old (List.ofFn b0)).2.1) P_rem =
              d / Nat.gcd d ((wordAff s_old (List.ofFn b0)).2.1 * P_rem) :=
          nat_div_gcd_mul d _ P_rem
        have hG_eq :
            (fun A s => G ((wordAff s_old (List.ofFn b0)).2.1 * (P_rem * A)) s) =
              (fun A s => G (((wordAff s_old (List.ofFn b0)).2.1 * P_rem) * A) s) := by
          funext A s; rw [mul_assoc]
        rw [hξ_eq, hd_eq, hG_eq]
        exact h1
      -- Split on whether the current block step `0` has a large phase!
      by_cases hlg : isLargePhase Q (centerMod Q a_cur) = true
      · -- LARGE PHASE: contract `(1 - kappaBlock)^B'` by `1 - kappaBlock`!
        have hlarge_dist :
            1 / (E_INV : ℝ) ≤ distToInt ((1600 * (ξ : ℝ) * (1 : ℕ)) / (5 * (q : ℝ))) := by
          have hph0 := hphase 1 0
          simp only [pow_zero, mul_one, Nat.cast_one] at hph0
          rw [Nat.cast_one, mul_one, hph0]
          have hgeZ : (Q : ℤ) ≤ |centerMod Q a_cur| * (E_INV : ℤ) := by
            simpa [isLargePhase] using hlg
          have hgeR : (Q : ℝ) ≤ (|centerMod Q a_cur| : ℝ) * (E_INV : ℝ) := by exact_mod_cast hgeZ
          have hQ_posR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Odd.pos hQ)
          have hE_posR : (0 : ℝ) < (E_INV : ℝ) := by norm_num [E_INV]
          rw [div_le_div_iff₀ hE_posR hQ_posR]
          linarith
        have hcon := revBlockFiberMod_sum_le_contraction u q hq ξ hlarge_dist
        have hfew_rec := revWindowFewLargeProb_cons hQ W u a_cur (B' + 1)
        simp only [hlg, ↓reduceIte] at hfew_rec
        calc
          ‖_‖ ≤ ∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
                  revBlockFiberMod u q ξ s_old a *
                    ((∑ ω' : RevPath W,
                      if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
                        revBlockPathProb W s_old ω'
                      else 0) +
                     H * ((1 - kappaBlock) ^ B' +
                       revWindowFewLargeProb W Q s_old
                         (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) B')) :=
                htri.trans (Finset.sum_le_sum fun s_old _ => Finset.sum_le_sum fun a ha =>
                  mul_le_mul_of_nonneg_left (hih_call B' s_old a ha) (revBlockFiberMod_nonneg u q ξ s_old a))
          _ = (∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
                revBlockFiberMod u q ξ s_old a *
                  (∑ ω' : RevPath W,
                    if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
                      revBlockPathProb W s_old ω'
                    else 0)) +
              H * (1 - kappaBlock) ^ B' *
                (∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old, revBlockFiberMod u q ξ s_old a) +
              H * (∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
                revBlockFiberMod u q ξ s_old a *
                  revWindowFewLargeProb W Q s_old
                    (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) B') := by
                have hexp : ∀ s_old : Fin 5,
                    (∑ a ∈ blockAImg s_old,
                      revBlockFiberMod u q ξ s_old a *
                        ((∑ ω' : RevPath W,
                          if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
                            revBlockPathProb W s_old ω'
                          else 0) +
                         H * ((1 - kappaBlock) ^ B' +
                           revWindowFewLargeProb W Q s_old
                             (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) B'))) =
                    (∑ a ∈ blockAImg s_old, revBlockFiberMod u q ξ s_old a *
                      (∑ ω' : RevPath W,
                        if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
                          revBlockPathProb W s_old ω'
                        else 0)) +
                    H * (1 - kappaBlock) ^ B' * (∑ a ∈ blockAImg s_old, revBlockFiberMod u q ξ s_old a) +
                    H * (∑ a ∈ blockAImg s_old, revBlockFiberMod u q ξ s_old a *
                      revWindowFewLargeProb W Q s_old
                        (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) B') := by
                  intro s_old
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro a _; ring
                simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ (∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
                revBlockFiberProb u s_old a *
                  (∑ ω' : RevPath W,
                    if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
                      revBlockPathProb W s_old ω'
                    else 0)) +
              H * (1 - kappaBlock) ^ B' * (1 - kappaBlock) +
              H * (∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
                revBlockFiberProb u s_old a *
                  revWindowFewLargeProb W Q s_old
                    (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) B') := by
                refine add_le_add (add_le_add ?_ ?_) ?_
                · exact Finset.sum_le_sum fun s_old _ => Finset.sum_le_sum fun a _ =>
                    mul_le_mul_of_nonneg_right (revBlockFiberMod_le_prob u q ξ s_old a)
                      (Finset.sum_nonneg fun ω' _ => by
                        split_ifs <;> [exact revBlockPathProb_nonneg _ _ _; exact le_rfl])
                · exact mul_le_mul_of_nonneg_left hcon (mul_nonneg hH0 (pow_nonneg h1m_nn B'))
                · apply mul_le_mul_of_nonneg_left _ hH0
                  exact Finset.sum_le_sum fun s_old _ => Finset.sum_le_sum fun a _ =>
                    mul_le_mul_of_nonneg_right (revBlockFiberMod_le_prob u q ξ s_old a)
                      (revWindowFewLargeProb_nonneg W Q s_old _ B')
          _ = (∑ ω : RevPath (W + 1),
                if P_cap ≤ ((P_pre * revBlockProd ω : ℕ) : ℝ) then
                  revBlockPathProb (W + 1) u ω
                else 0) +
              H * ((1 - kappaBlock) ^ (B' + 1) + revWindowFewLargeProb (W + 1) Q u a_cur (B' + 1)) := by
                rw [revPath_badProd_cons, ← hfew_rec, pow_succ]; ring
      · -- SMALL PHASE: preserve budget `B' + 1` using `revBlockFiberMod ≤ revBlockFiberProb`!
        have hfew_rec := revWindowFewLargeProb_cons hQ W u a_cur (B' + 1)
        have hlg' : isLargePhase Q (centerMod Q a_cur) = false := Bool.eq_false_iff.mpr hlg
        simp only [hlg', Bool.false_eq_true, ↓reduceIte] at hfew_rec
        calc
          ‖_‖ ≤ ∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
                  revBlockFiberProb u s_old a *
                    ((∑ ω' : RevPath W,
                      if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
                        revBlockPathProb W s_old ω'
                      else 0) +
                     H * ((1 - kappaBlock) ^ (B' + 1) +
                       revWindowFewLargeProb W Q s_old
                         (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) (B' + 1))) :=
                htri.trans (Finset.sum_le_sum fun s_old _ => Finset.sum_le_sum fun a ha =>
                  (mul_le_mul_of_nonneg_right (revBlockFiberMod_le_prob u q ξ s_old a) (norm_nonneg _)).trans
                    (mul_le_mul_of_nonneg_left (hih_call (B' + 1) s_old a ha) (revBlockFiberProb_nonneg u s_old a)))
          _ = (∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
                revBlockFiberProb u s_old a *
                  (∑ ω' : RevPath W,
                    if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
                      revBlockPathProb W s_old ω'
                    else 0)) +
              H * (1 - kappaBlock) ^ (B' + 1) *
                (∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old, revBlockFiberProb u s_old a) +
              H * (∑ s_old : Fin 5, ∑ a ∈ blockAImg s_old,
                revBlockFiberProb u s_old a *
                  revWindowFewLargeProb W Q s_old
                    (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) (B' + 1)) := by
                have hexp : ∀ s_old : Fin 5,
                    (∑ a ∈ blockAImg s_old,
                      revBlockFiberProb u s_old a *
                        ((∑ ω' : RevPath W,
                          if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
                            revBlockPathProb W s_old ω'
                          else 0) +
                         H * ((1 - kappaBlock) ^ (B' + 1) +
                           revWindowFewLargeProb W Q s_old
                             (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) (B' + 1)))) =
                    (∑ a ∈ blockAImg s_old, revBlockFiberProb u s_old a *
                      (∑ ω' : RevPath W,
                        if P_cap ≤ ((P_pre * a * revBlockProd ω' : ℕ) : ℝ) then
                          revBlockPathProb W s_old ω'
                        else 0)) +
                    H * (1 - kappaBlock) ^ (B' + 1) * (∑ a ∈ blockAImg s_old, revBlockFiberProb u s_old a) +
                    H * (∑ a ∈ blockAImg s_old, revBlockFiberProb u s_old a *
                      revWindowFewLargeProb W Q s_old
                        (centerMod Q (a_cur * inv2Pow9 Q * (a : ℤ))) (B' + 1)) := by
                  intro s_old
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro a _; ring
                simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = (∑ ω : RevPath (W + 1),
                if P_cap ≤ ((P_pre * revBlockProd ω : ℕ) : ℝ) then
                  revBlockPathProb (W + 1) u ω
                else 0) +
              H * ((1 - kappaBlock) ^ (B' + 1) + revWindowFewLargeProb (W + 1) Q u a_cur (B' + 1)) := by
                rw [revPath_badProd_cons, revBlockFiberProb_sum_eq_one, mul_one, ← hfew_rec]; ring

/-- **Single-window contraction step (`stages-1-2-fourier.md`, Section 3):**
    For every target contraction factor `η > 0`, there exists `M_thr ≥ 6000` such that
    for any odd `q`, `ξ`, `d` with `effQ q ξ ∣ 5 * d` and `M = log₂ (effQ q ξ) ≥ M_thr`,
    either `m < 9 * windowLen M` (bounded directly by `18 * 2^(-(39/10000) * M)`) or
    peeling `W = windowLen M` blocks yields `≤ 18 * 2^(-(39/10000) * M) + η * H`. -/
theorem single_window_contraction_step (η : ℝ) (hη : 0 < η) :
    ∃ M_thr : ℝ, 6000 ≤ M_thr ∧
      ∀ (m : ℕ) (u : Fin 5) (q d : ℕ), Odd q →
        ∀ (ξ : ℤ), effQ q ξ ∣ 5 * d → M_thr ≤ log2R (effQ q ξ : ℝ) →
        ∀ (G : ℕ → Fin 5 → ℂ), (∀ A s, ‖G A s‖ ≤ 1) →
        ∀ (H : ℝ), 0 ≤ H →
          (∀ (u' : Fin 5) (P_rem : ℕ), Odd P_rem →
            (P_rem : ℝ) < (2 : ℝ) ^ ((995 / 1000 : ℝ) * log2R (effQ q ξ : ℝ)) →
            9 * windowLen (log2R (effQ q ξ : ℝ)) ≤ m →
            ‖revTwistedSum (m - 9 * windowLen (log2R (effQ q ξ : ℝ))) u' q (d / Nat.gcd d P_rem)
              (ξ * inv2PowMod (5 * q) 9 ^ windowLen (log2R (effQ q ξ : ℝ)) * (P_rem : ℤ))
              (fun A s => G (P_rem * A) s)‖ ≤ H) →
          ‖revTwistedSum m u q d ξ G‖ ≤
            18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * log2R (effQ q ξ : ℝ)) + η * H := by
  have hkap := kappaBlock_pos_and_lt_one
  set δ : ℝ := kappaBlock / (1 - kappaBlock)
  have hδ_pos : 0 < δ := div_pos hkap.1 (by linarith)
  set B : ℕ := Nat.ceil (2 / (η * δ))
  have hpowB : (1 - kappaBlock) ^ B ≤ η / 2 := by
    have h1m_pos : 0 < 1 - kappaBlock := by linarith
    have h1d : 1 + δ = 1 / (1 - kappaBlock) := by
      dsimp [δ]; field_simp [h1m_pos.ne']; ring
    have hbern := one_add_mul_le_pow hδ_pos.le B
    rw [h1d, one_div, inv_pow] at hbern
    have hB_ge : 2 / (η * δ) ≤ (B : ℝ) := Nat.le_ceil _
    have hBd : 2 / η ≤ (B : ℝ) * δ := by
      have h1 := (div_le_iff₀ (mul_pos hη hδ_pos)).mp hB_ge
      rw [div_le_iff₀ hη]
      linarith
    have hinv_ge : 2 / η ≤ ((1 - kappaBlock) ^ B)⁻¹ := by linarith
    have hpow_pos : 0 < (1 - kappaBlock) ^ B := pow_pos h1m_pos B
    rw [le_div_iff₀ two_pos]
    have h1 := (div_le_iff₀ hη).mp hinv_ge
    have h2 := mul_le_mul_of_nonneg_right h1 hpow_pos.le
    rw [mul_right_comm, inv_mul_cancel₀ hpow_pos.ne', one_mul] at h2
    linarith
  rcases rev_window_few_large_phases_tendsto_zero B (η / 2) (by linarith) with ⟨M_lem, _hM_lem_pos, hlem⟩
  refine ⟨max 6000 M_lem, le_max_left _ _, ?_⟩
  intro m u q d hq ξ hQd hM_ge G hG H hH0 htail
  set Q := effQ q ξ
  set M := log2R (Q : ℝ)
  set W := windowLen M
  have hQ_odd : Odd Q := effQ_odd hq ξ
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (effQ_pos hq ξ)
  have hM_6000 : 6000 ≤ M := (le_max_left 6000 M_lem).trans hM_ge
  have hM_lem : M_lem ≤ M := (le_max_right 6000 M_lem).trans hM_ge
  have h9W_le : ((9 * W : ℕ) : ℝ) ≤ (1005 / 1000 : ℝ) * M := by
    have hW_lt : (W : ℝ) < (1002 / 1000 : ℝ) * M / 9 + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast; linarith
  by_cases hm : 9 * W ≤ m
  · -- Case B: peel `W` blocks via `revTwistedSum_window_contraction`!
    set r := m - 9 * W
    have hm_eq : 9 * W + r = m := by omega
    rw [← hm_eq]
    have hcon := revTwistedSum_window_contraction W B r u q d hq ξ Q hQ_odd (effA q ξ)
      (fun P_rem k => distToInt_prephase_eq_centerMod hq ξ P_rem k) G hG
      ((2 : ℝ) ^ ((995 / 1000 : ℝ) * M)) H hH0 1
      (fun u' P_rem hPrem hlt => by
        have hlt' : (P_rem : ℝ) < (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) := by simpa using hlt
        exact htail u' P_rem hPrem hlt' hm)
    have hbad_le :
        (∑ ω : RevPath W,
          if (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ ((1 * revBlockProd ω : ℕ) : ℝ) then
            revBlockPathProb W u ω
          else 0) ≤
        18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * M) := by
      simpa only [one_mul] using revBlock_prod_exceed_le W u M h9W_le
    have hfew_le : revWindowFewLargeProb W Q u (effA q ξ) B ≤ η / 2 :=
      hlem Q hQ_odd hM_lem u (effA q ξ) (effA_coprime_effQ hq ξ)
    have hsum_eta : (1 - kappaBlock) ^ B + revWindowFewLargeProb W Q u (effA q ξ) B ≤ η := by
      linarith
    have hHmul :
        H * ((1 - kappaBlock) ^ B + revWindowFewLargeProb W Q u (effA q ξ) B) ≤ η * H := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hsum_eta hH0
    linarith
  · -- Case A (`m < 9 * W ≤ 1.005 * M`): `Q ∣ 5 * A_m` forces `A_m ≥ Q / 5 ≥ 2^(0.995 * M)`!
    have hm_le : (m : ℝ) ≤ (1005 / 1000 : ℝ) * M := by
      have hm_lt : (m : ℝ) < ((9 * W : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hm)
      linarith
    have h5_le : (5 : ℝ) ≤ (2 : ℝ) ^ ((5 / 1000 : ℝ) * M) := by
      have h30 : (30 : ℝ) ≤ (5 / 1000 : ℝ) * M := by linarith
      calc
        (5 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
        _ = (2 : ℝ) ^ (30 : ℝ) := (Real.rpow_natCast 2 30).symm
        _ ≤ (2 : ℝ) ^ ((5 / 1000 : ℝ) * M) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h30
    have hQ5_ge : (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ (Q : ℝ) / 5 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
      calc
        (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) * 5
            ≤ (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) * (2 : ℝ) ^ ((5 / 1000 : ℝ) * M) :=
              mul_le_mul_of_nonneg_left h5_le (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ ((995 / 1000 : ℝ) * M + (5 / 1000 : ℝ) * M) :=
              (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ M := by congr 1; ring
        _ = (Q : ℝ) := two_rpow_log2R hQ_posR
    have htri :
        ‖revTwistedSum m u q d ξ G‖ ≤
          ∑ s : Fin 5, ∑ w : Fin m → Bool,
            if (wordAff s (List.ofFn w)).1 = u ∧
                (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ ((wordAff s (List.ofFn w)).2.1 : ℝ) then
              ((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ))
            else 0 := by
      unfold revTwistedSum
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      have hwt_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) := by positivity
      by_cases hcond : (wordAff s (List.ofFn w)).1 = u ∧ d ∣ (wordAff s (List.ofFn w)).2.1
      · have hA_pos : 0 < (wordAff s (List.ofFn w)).2.1 := wordAff_A_pos _ _
        have hQ_dvd_5A : Q ∣ 5 * (wordAff s (List.ofFn w)).2.1 :=
          dvd_trans hQd (Nat.mul_dvd_mul_left 5 hcond.2)
        have hQ_le_5A : Q ≤ 5 * (wordAff s (List.ofFn w)).2.1 :=
          Nat.le_of_dvd (Nat.mul_pos (by omega) hA_pos) hQ_dvd_5A
        have hQ_le_5AR : (Q : ℝ) ≤ 5 * ((wordAff s (List.ofFn w)).2.1 : ℝ) := by
          exact_mod_cast hQ_le_5A
        have hA_ge : (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) ≤ ((wordAff s (List.ofFn w)).2.1 : ℝ) := by
          linarith
        simp only [hcond, hA_ge, and_self, ↓reduceIte]
        rw [norm_mul, norm_mul, norm_eChar, mul_one, norm_revWt_complex]
        calc
          ((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) * ‖G _ s‖
              ≤ ((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left (hG _ _) hwt_nn
          _ = ((1 : ℝ) / 2 ^ m) * ((piNum s : ℝ) / (piNum u : ℝ)) := mul_one _
      · simp only [hcond, ↓reduceIte, norm_zero]
        split_ifs <;> linarith
    have hexceed := rev_window_prod_exceed_le m u M hm_le
    have hηH : 0 ≤ η * H := mul_nonneg hη.le hH0
    linarith

/-- **Adaptive `r`-window iteration (`stages-1-2-fourier.md`, Section 3):**
    For any `0 < η ≤ 1`, there exists `M_thr ≥ 6000` such that iterating `r` adaptive
    contraction windows whenever `(1/200)^r * M_cur ≥ M_thr` yields
    `‖revTwistedSum m u q d ξ G‖ ≤ η^r + 18 * r * 2^(-(39/10000) * ((1/200)^r * M_cur))`. -/
theorem revTwistedSum_adaptive_windows (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ M_thr : ℝ, 6000 ≤ M_thr ∧
      ∀ (r : ℕ) (M_cur : ℝ),
        M_thr ≤ (1 / 200 : ℝ) ^ r * M_cur →
        ∀ (m : ℕ) (u : Fin 5) (q d : ℕ), Odd q →
          ∀ (ξ : ℤ), effQ q ξ ∣ 5 * d → M_cur ≤ log2R (effQ q ξ : ℝ) →
          ∀ (G : ℕ → Fin 5 → ℂ), (∀ A s, ‖G A s‖ ≤ 1) →
            ‖revTwistedSum m u q d ξ G‖ ≤
              η ^ r + (r : ℝ) * 18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * ((1 / 200 : ℝ) ^ r * M_cur)) := by
  rcases single_window_contraction_step η hη with ⟨M_thr, hM6000, hstep⟩
  refine ⟨M_thr, hM6000, ?_⟩
  intro r
  induction r with
  | zero =>
    intro M_cur _hM m u q d _hq ξ _hQd _hMc G hG
    simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero]
    exact norm_revTwistedSum_le_one m u q d ξ G hG
  | succ r ih =>
    intro M_cur hM m u q d hq ξ hQd hMc G hG
    set M := log2R (effQ q ξ : ℝ)
    have h200_le1 : (1 / 200 : ℝ) ^ (r + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hMcur_pos : 0 < M_cur := by
      have hpos : (0 : ℝ) < (1 / 200 : ℝ) ^ (r + 1) * M_cur := by linarith
      exact (mul_pos_iff_of_pos_left (by positivity)).mp hpos
    have hscaled_le_M : (1 / 200 : ℝ) ^ (r + 1) * M_cur ≤ M := by
      have h1 : (1 / 200 : ℝ) ^ (r + 1) * M_cur ≤ 1 * M_cur :=
        mul_le_mul_of_nonneg_right h200_le1 hMcur_pos.le
      linarith
    have hM_ge_thr : M_thr ≤ M := hM.trans hscaled_le_M
    set H : ℝ := η ^ r + (r : ℝ) * 18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * ((1 / 200 : ℝ) ^ (r + 1) * M_cur))
    have hH0 : 0 ≤ H := by dsimp [H]; positivity
    have htail :
        ∀ (u' : Fin 5) (P_rem : ℕ), Odd P_rem →
          (P_rem : ℝ) < (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) →
          9 * windowLen M ≤ m →
          ‖revTwistedSum (m - 9 * windowLen M) u' q (d / Nat.gcd d P_rem)
            (ξ * inv2PowMod (5 * q) 9 ^ windowLen M * (P_rem : ℤ))
            (fun A s => G (P_rem * A) s)‖ ≤ H := by
      intro u' P_rem hPrem hP_lt _hm
      set ξ' := ξ * inv2PowMod (5 * q) 9 ^ windowLen M * (P_rem : ℤ)
      have hQ'_eq : effQ q ξ' = effQ q ξ / Nat.gcd (effQ q ξ) P_rem := effQ_update hq ξ (windowLen M) P_rem
      have hQ'_dvd : effQ q ξ' ∣ 5 * (d / Nat.gcd d P_rem) := by
        rw [hQ'_eq]
        exact effQ_dvd_five_mul_update (effQ_pos hq ξ) hQd
      have hQ'_ge : (2 : ℝ) ^ ((1 / 200 : ℝ) * M) ≤ (effQ q ξ' : ℝ) := by
        have hg_pos : 0 < Nat.gcd (effQ q ξ) P_rem := Nat.gcd_pos_of_pos_left P_rem (effQ_pos hq ξ)
        have hg_le : Nat.gcd (effQ q ξ) P_rem ≤ P_rem := Nat.gcd_le_right _ (Odd.pos hPrem)
        have hQ_eq : effQ q ξ = effQ q ξ' * Nat.gcd (effQ q ξ) P_rem := by
          rw [hQ'_eq]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        have hQ_le : effQ q ξ ≤ effQ q ξ' * P_rem := by
          rw [hQ_eq]; exact Nat.mul_le_mul_left _ hg_le
        have hQ_leR : (effQ q ξ : ℝ) ≤ (effQ q ξ' : ℝ) * (P_rem : ℝ) := by exact_mod_cast hQ_le
        have hP_posR : (0 : ℝ) < (P_rem : ℝ) := Nat.cast_pos.mpr (Odd.pos hPrem)
        have hQ_posR : (0 : ℝ) < (effQ q ξ : ℝ) := Nat.cast_pos.mpr (effQ_pos hq ξ)
        have h2pow : (2 : ℝ) ^ ((1 / 200 : ℝ) * M) * (2 : ℝ) ^ ((995 / 1000 : ℝ) * M) = (effQ q ξ : ℝ) := by
          rw [← Real.rpow_add (by norm_num)]
          have hexp : (1 / 200 : ℝ) * M + (995 / 1000 : ℝ) * M = M := by ring
          rw [hexp, two_rpow_log2R hQ_posR]
        have hmul : (2 : ℝ) ^ ((1 / 200 : ℝ) * M) * (P_rem : ℝ) ≤ (effQ q ξ' : ℝ) * (P_rem : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hP_lt.le
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 / 200 : ℝ) * M))
          linarith
        exact le_of_mul_le_mul_right hmul hP_posR
      have hlog_Q' : (1 / 200 : ℝ) * M_cur ≤ log2R (effQ q ξ' : ℝ) := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hmono : log2R ((2 : ℝ) ^ ((1 / 200 : ℝ) * M)) ≤ log2R (effQ q ξ' : ℝ) := by
          unfold log2R
          exact div_le_div_of_nonneg_right
            (Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hQ'_ge) hlog2_pos.le
        have hl2 : log2R ((2 : ℝ) ^ ((1 / 200 : ℝ) * M)) = (1 / 200 : ℝ) * M := by
          unfold log2R
          rw [Real.log_rpow (by norm_num)]
          field_simp [hlog2_pos.ne']
        rw [hl2] at hmono
        linarith
      have hM_next : M_thr ≤ (1 / 200 : ℝ) ^ r * ((1 / 200 : ℝ) * M_cur) := by
        have hrew : (1 / 200 : ℝ) ^ r * ((1 / 200 : ℝ) * M_cur) = (1 / 200 : ℝ) ^ (r + 1) * M_cur := by
          rw [pow_succ]; ring
        rwa [hrew]
      have hih := ih ((1 / 200 : ℝ) * M_cur) hM_next (m - 9 * windowLen M) u' q (d / Nat.gcd d P_rem)
        hq ξ' hQ'_dvd hlog_Q' (fun A s => G (P_rem * A) s) (fun A s => hG _ s)
      have hrew : (1 / 200 : ℝ) ^ r * ((1 / 200 : ℝ) * M_cur) = (1 / 200 : ℝ) ^ (r + 1) * M_cur := by
        rw [pow_succ]; ring
      rwa [hrew] at hih
    have h1 := hstep m u q d hq ξ hQd hM_ge_thr G hG H hH0 htail
    have hpow_mono :
        (2 : ℝ) ^ (-(39 / 10000 : ℝ) * M) ≤
          (2 : ℝ) ^ (-(39 / 10000 : ℝ) * ((1 / 200 : ℝ) ^ (r + 1) * M_cur)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hηH :
        η * H ≤
          η ^ (r + 1) + (r : ℝ) * 18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * ((1 / 200 : ℝ) ^ (r + 1) * M_cur)) := by
      dsimp [H]
      rw [mul_add, ← pow_succ']
      have hterm_nn :
          0 ≤ (r : ℝ) * 18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * ((1 / 200 : ℝ) ^ (r + 1) * M_cur)) := by
        positivity
      have hle : η * ((r : ℝ) * 18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * ((1 / 200 : ℝ) ^ (r + 1) * M_cur))) ≤
          1 * ((r : ℝ) * 18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * ((1 / 200 : ℝ) ^ (r + 1) * M_cur))) :=
        mul_le_mul_of_nonneg_right hη1 hterm_nn
      linarith
    push_cast
    linarith

/-! ## 4. Proposition 1: All-Orders Finite Tagged Fourier Decay -/

/-- **Proposition 1 (All-orders finite tagged Fourier decay, `stages-1-2-fourier.md`):**
    For every integer decay order `A_ord : ℕ`, there exists `C ≥ 0` such that uniformly over
    all step lengths `m : ℕ`, newest charts `u : Fin 5`, odd moduli `q ≥ 2`, primitive
    frequencies `Nat.Coprime ξ.natAbs q`, and 1-bounded tags `‖F A s‖ ≤ 1`,
    `‖revTaggedFourierSum m u q ξ F‖ ≤ C / (1 + Real.log q)^A_ord`. -/
theorem all_orders_tagged_fourier_decay (A_ord : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℕ) (u : Fin 5) (q : ℕ), Odd q → 2 ≤ q →
        ∀ (ξ : ℤ), Nat.Coprime ξ.natAbs q →
          ∀ (F : ℕ → Fin 5 → ℂ), (∀ A s, ‖F A s‖ ≤ 1) →
            ‖revTaggedFourierSum m u q ξ F‖ ≤ C / (1 + Real.log (q : ℝ)) ^ A_ord := by
  -- Handle `A_ord = 0` trivially with `C = 1`
  by_cases hA0 : A_ord = 0
  · subst hA0
    refine ⟨1, by norm_num, ?_⟩
    intro m u q hq _hq2 ξ hcop F hF
    rw [revTaggedFourierSum_eq_revTwistedSum m u q hq ξ hcop F, pow_zero, div_one]
    exact norm_revTwistedSum_le_one m u q q ξ F hF
  have hA1 : 1 ≤ A_ord := Nat.pos_of_ne_zero hA0
  set η : ℝ := (1 / 2 : ℝ) ^ (16 * A_ord)
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rcases revTwistedSum_adaptive_windows η hη_pos hη_le1 with ⟨M_thr, hM6000, hadapt⟩
  set k_exp : ℕ := 2 * (A_ord + 1)
  have hk_pos : 0 < k_exp := by omega
  set T_big : ℝ := max M_thr (6000 * (k_exp : ℝ))
  have hT_ge6000 : 6000 ≤ T_big := hM6000.trans (le_max_left _ _)
  set M_big : ℝ := T_big ^ 2
  have hMbig_pos : 0 < M_big := by positivity
  set C_small : ℝ := (6 + M_big) ^ A_ord
  set C_large : ℝ :=
    (2 : ℝ) ^ (17 * A_ord) + 18 * (2 : ℝ) ^ A_ord * (1000 * (k_exp : ℝ)) ^ k_exp
  set C : ℝ := max C_small C_large
  have hC_nn : 0 ≤ C := le_trans (by positivity : (0 : ℝ) ≤ C_small) (le_max_left _ _)
  refine ⟨C, hC_nn, ?_⟩
  intro m u q hq hq2 ξ hcop F hF
  rw [revTaggedFourierSum_eq_revTwistedSum m u q hq ξ hcop F]
  set Q₀ := effQ q ξ
  set M₀ := log2R (Q₀ : ℝ)
  have hQ0_posR : (0 : ℝ) < (Q₀ : ℝ) := Nat.cast_pos.mpr (effQ_pos hq ξ)
  have hqR_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  have hden_pos : 0 < (1 + Real.log (q : ℝ)) ^ A_ord := pow_pos (by linarith) A_ord
  -- Relate `1 + Real.log q` to `M₀ = log2R Q₀` using `q ≤ 5 * Q₀` and `Real.log 2 < 1`
  have h1logq_le : 1 + Real.log (q : ℝ) ≤ 6 + M₀ := by
    have hq_le : (q : ℝ) ≤ 5 * (Q₀ : ℝ) := by exact_mod_cast (effQ_initial_ge hq hcop).2
    have hlog_le : Real.log (q : ℝ) ≤ Real.log 5 + Real.log (Q₀ : ℝ) := by
      rw [← Real.log_mul (by norm_num) hQ0_posR.ne']
      exact Real.log_le_log (by linarith) hq_le
    have hlog5 : Real.log 5 ≤ 4 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
      linarith
    have hlogQ_le : Real.log (Q₀ : ℝ) ≤ M₀ := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hM0_nn : 0 ≤ M₀ := by
        unfold M₀ log2R
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast (effQ_pos hq ξ))) hlog2_pos.le
      have hmul : Real.log (Q₀ : ℝ) = M₀ * Real.log 2 := by
        unfold M₀ log2R; field_simp [hlog2_pos.ne']
      rw [hmul]
      calc M₀ * Real.log 2 ≤ M₀ * 1 := mul_le_mul_of_nonneg_left hlog2_le1 hM0_nn
      _ = M₀ := mul_one _
    linarith
  by_cases hMbig : M_big ≤ M₀
  · -- Large-conductor regime (`M₀ ≥ M_big`): run `r = ⌊log₂ M₀ / 16⌋` adaptive windows!
    have hM0_pos : 0 < M₀ := lt_of_lt_of_le hMbig_pos hMbig
    have hsqrt_ge_T : T_big ≤ Real.sqrt M₀ := by
      have hsq : Real.sqrt (T_big ^ 2) = T_big := Real.sqrt_sq (by linarith)
      rw [← hsq]
      exact Real.sqrt_le_sqrt hMbig
    have hsqrt_ge_Mthr : M_thr ≤ Real.sqrt M₀ := (le_max_left _ _).trans hsqrt_ge_T
    have hsqrt_ge_6000k : 6000 * (k_exp : ℝ) ≤ Real.sqrt M₀ := (le_max_right _ _).trans hsqrt_ge_T
    have hM0_ge6 : 6 ≤ M₀ := by
      have h1 : (6000 : ℝ) ^ 2 ≤ T_big ^ 2 := pow_le_pow_left₀ (by norm_num) hT_ge6000 2
      linarith
    have h1logq_le2M0 : 1 + Real.log (q : ℝ) ≤ 2 * M₀ := by linarith
    set t : ℝ := Real.sqrt M₀
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hM0_pos
    have ht_sq : t ^ 2 = M₀ := Real.sq_sqrt hM0_pos.le
    set r : ℕ := Nat.floor (log2R M₀ / 16)
    have hlogM0_nn : 0 ≤ log2R M₀ := by
      unfold log2R
      exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le
    have hr_le : (r : ℝ) ≤ log2R M₀ / 16 := Nat.floor_le (by positivity)
    have hr_gt : log2R M₀ / 16 - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
    -- Key lower bound: `(1 / 200)^r * M₀ ≥ √M₀ = t ≥ M_thr`
    have hscale_ge_t : t ≤ (1 / 200 : ℝ) ^ r * M₀ := by
      have h200 : (2 : ℝ) ^ (-(8 : ℝ) * (r : ℝ)) ≤ (1 / 200 : ℝ) ^ r := by
        have hbase : (2 : ℝ) ^ (-(8 : ℝ)) ≤ (1 / 200 : ℝ) := by
          rw [show (-(8 : ℝ)) = -(8 : ℕ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]
          norm_num
        calc
          (2 : ℝ) ^ (-(8 : ℝ) * (r : ℝ))
              = ((2 : ℝ) ^ (-(8 : ℝ))) ^ (r : ℝ) := Real.rpow_mul (by norm_num) _ _
          _ = ((2 : ℝ) ^ (-(8 : ℝ))) ^ r := Real.rpow_natCast _ r
          _ ≤ (1 / 200 : ℝ) ^ r := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hbase r
      have hexp_ge : -(log2R M₀ / 2) ≤ -(8 : ℝ) * (r : ℝ) := by linarith
      have hpow_ge : (2 : ℝ) ^ (-(log2R M₀ / 2)) ≤ (2 : ℝ) ^ (-(8 : ℝ) * (r : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
      have hhalf_eq : (2 : ℝ) ^ (-(log2R M₀ / 2)) * M₀ = t := by
        have hM0_eq : M₀ = (2 : ℝ) ^ (log2R M₀) := (two_rpow_log2R hM0_pos).symm
        have hprod : (2 : ℝ) ^ (-(log2R M₀ / 2)) * M₀ = (2 : ℝ) ^ (log2R M₀ / 2) := by
          conv_lhs => arg 2; rw [hM0_eq]
          rw [← Real.rpow_add (by norm_num)]
          congr 1; ring
        rw [hprod]
        have hsq2 : ((2 : ℝ) ^ (log2R M₀ / 2)) ^ 2 = M₀ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have h2 : log2R M₀ / 2 * (2 : ℕ) = log2R M₀ := by push_cast; ring
          rw [h2, two_rpow_log2R hM0_pos]
        have ht_eq : t = (2 : ℝ) ^ (log2R M₀ / 2) := by
          dsimp [t]
          conv_lhs => rw [← hsq2]
          exact Real.sqrt_sq (Real.rpow_nonneg (by norm_num) _)
        exact ht_eq.symm
      calc
        t = (2 : ℝ) ^ (-(log2R M₀ / 2)) * M₀ := hhalf_eq.symm
        _ ≤ (1 / 200 : ℝ) ^ r * M₀ :=
          mul_le_mul_of_nonneg_right (hpow_ge.trans h200) hM0_pos.le
    have hQ0_dvd_5q : effQ q ξ ∣ 5 * q := ⟨effG q ξ, (effQ_mul_effG q ξ).symm⟩
    have had := hadapt r M₀ (hsqrt_ge_Mthr.trans hscale_ge_t) m u q q hq ξ hQ0_dvd_5q le_rfl F hF
    -- Bound term 1: `η^r ≤ 2^(17 * A_ord) / (1 + log q)^A_ord`
    have hterm1 : η ^ r ≤ (2 : ℝ) ^ (17 * A_ord) / (1 + Real.log (q : ℝ)) ^ A_ord := by
      have hηr : η ^ r = (2 : ℝ) ^ (-((16 * A_ord : ℕ) * (r : ℝ))) := by
        dsimp [η]
        rw [← pow_mul, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
        congr 1; push_cast; ring
      have hexp_le : -((16 * A_ord : ℕ) * (r : ℝ)) ≤ (16 * A_ord : ℝ) - (A_ord : ℝ) * log2R M₀ := by
        have h1 : (A_ord : ℝ) * (log2R M₀ / 16 - 1) ≤ (A_ord : ℝ) * (r : ℝ) :=
          mul_le_mul_of_nonneg_left hr_gt.le (Nat.cast_nonneg A_ord)
        push_cast; linarith
      have hpow1 : η ^ r ≤ (2 : ℝ) ^ (16 * A_ord) / M₀ ^ A_ord := by
        rw [hηr]
        calc
          (2 : ℝ) ^ (-((16 * A_ord : ℕ) * (r : ℝ)))
              ≤ (2 : ℝ) ^ ((16 * A_ord : ℝ) - (A_ord : ℝ) * log2R M₀) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          _ = (2 : ℝ) ^ (16 * A_ord : ℝ) / (2 : ℝ) ^ ((A_ord : ℝ) * log2R M₀) :=
                Real.rpow_sub (by norm_num) _ _
          _ = (2 : ℝ) ^ (16 * A_ord) / M₀ ^ A_ord := by
                congr 1
                · exact_mod_cast Real.rpow_natCast (2 : ℝ) (16 * A_ord)
                · rw [mul_comm, Real.rpow_mul (by norm_num), two_rpow_log2R hM0_pos, Real.rpow_natCast]
      have hdiv_mono : (2 : ℝ) ^ (16 * A_ord) / M₀ ^ A_ord ≤
          (2 : ℝ) ^ (17 * A_ord) / (1 + Real.log (q : ℝ)) ^ A_ord := by
        have hrew : (2 : ℝ) ^ (16 * A_ord) / M₀ ^ A_ord = (2 : ℝ) ^ (17 * A_ord) / (2 * M₀) ^ A_ord := by
          rw [mul_pow]
          have h17 : (2 : ℝ) ^ (17 * A_ord) = (2 : ℝ) ^ A_ord * (2 : ℝ) ^ (16 * A_ord) := by
            rw [← pow_add]; congr 1; omega
          rw [h17]
          have h2A : (2 : ℝ) ^ A_ord ≠ 0 := by positivity
          field_simp [h2A]
        rw [hrew]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos
          (pow_le_pow_left₀ (by linarith) h1logq_le2M0 A_ord)
      exact hpow1.trans hdiv_mono
    -- Bound term 2: `r * 18 * 2^(-(39/10000) * t) ≤ 18 * 2^A_ord * (1000 * k_exp)^k_exp / (1 + log q)^A_ord`
    have hterm2 :
        (r : ℝ) * 18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * ((1 / 200 : ℝ) ^ r * M₀)) ≤
          18 * (2 : ℝ) ^ A_ord * (1000 * (k_exp : ℝ)) ^ k_exp / (1 + Real.log (q : ℝ)) ^ A_ord := by
      have hr_le_M0 : (r : ℝ) ≤ M₀ := by
        have hlogM0_le : log2R M₀ / 16 ≤ M₀ := by
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
            rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h
            linarith
          have hlog_M0 : Real.log M₀ ≤ M₀ - 1 := Real.log_le_sub_one_of_pos hM0_pos
          unfold log2R
          rw [div_div, div_le_iff₀ (by positivity : (0 : ℝ) < Real.log 2 * 16)]
          have h8 : 8 * M₀ ≤ M₀ * (Real.log 2 * 16) := by
            have h1 : (8 : ℝ) ≤ Real.log 2 * 16 := by linarith
            have h2 := mul_le_mul_of_nonneg_left h1 hM0_pos.le
            linarith
          linarith
        exact hr_le.trans hlogM0_le
      -- Lower-bound `2^((39/10000) * t) ≥ (t / (1000 * k_exp))^k_exp = M₀^(A_ord + 1) / (1000 * k_exp)^k_exp`
      set n_fl : ℕ := Nat.floor ((39 / 10000 : ℝ) * t)
      set m_fl : ℕ := n_fl / k_exp
      have hn_ge : (3 / 1000 : ℝ) * t ≤ (n_fl : ℝ) := by
        have h1 : (39 / 10000 : ℝ) * t - 1 < (n_fl : ℝ) := Nat.sub_one_lt_floor _
        have ht_ge6000 : 6000 ≤ t := hT_ge6000.trans hsqrt_ge_T
        linarith
      have hm_ge : t / (1000 * (k_exp : ℝ)) ≤ 1 + (m_fl : ℝ) := by
        have hq_nat : n_fl < k_exp * m_fl + k_exp := by
          change n_fl < k_exp * (n_fl / k_exp) + k_exp
          rw [mul_comm]
          exact Nat.lt_div_mul_add hk_pos
        have hqR : (n_fl : ℝ) < (k_exp : ℝ) * ((m_fl : ℝ) + 1) := by
          have h : (n_fl : ℝ) < (k_exp : ℝ) * (m_fl : ℝ) + (k_exp : ℝ) := by exact_mod_cast hq_nat
          linarith
        have htk : t / (1000 * (k_exp : ℝ)) * (k_exp : ℝ) ≤ (n_fl : ℝ) := by
          have hk_ne : (k_exp : ℝ) ≠ 0 := by positivity
          have hrew : t / (1000 * (k_exp : ℝ)) * (k_exp : ℝ) = (1 / 1000 : ℝ) * t := by
            field_simp [hk_ne]
          rw [hrew]; linarith
        have hmul : t / (1000 * (k_exp : ℝ)) * (k_exp : ℝ) ≤ (1 + (m_fl : ℝ)) * (k_exp : ℝ) := by
          linarith
        exact le_of_mul_le_mul_right hmul (Nat.cast_pos.mpr hk_pos)
      have h2m_ge : t / (1000 * (k_exp : ℝ)) ≤ (2 : ℝ) ^ m_fl := by
        have hb := one_add_mul_le_pow (by norm_num : (0 : ℝ) ≤ 1) m_fl
        have h11 : (1 : ℝ) + 1 = 2 := by norm_num
        rw [h11, mul_one] at hb
        exact hm_ge.trans hb
      have h2n_ge : (t / (1000 * (k_exp : ℝ))) ^ k_exp ≤ (2 : ℝ) ^ ((39 / 10000 : ℝ) * t) := by
        have hkm_le : k_exp * m_fl ≤ n_fl := Nat.mul_div_le n_fl k_exp
        calc
          (t / (1000 * (k_exp : ℝ))) ^ k_exp
              ≤ ((2 : ℝ) ^ m_fl) ^ k_exp := pow_le_pow_left₀ (by positivity) h2m_ge k_exp
          _ = (2 : ℝ) ^ (k_exp * m_fl) := by rw [← pow_mul, mul_comm]
          _ ≤ (2 : ℝ) ^ n_fl := pow_le_pow_right₀ (by norm_num) hkm_le
          _ = (2 : ℝ) ^ (n_fl : ℝ) := (Real.rpow_natCast 2 n_fl).symm
          _ ≤ (2 : ℝ) ^ ((39 / 10000 : ℝ) * t) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
      have htk_eq : (t / (1000 * (k_exp : ℝ))) ^ k_exp = M₀ ^ (A_ord + 1) / (1000 * (k_exp : ℝ)) ^ k_exp := by
        rw [div_pow]
        congr 1
        dsimp [k_exp]
        rw [pow_mul, ht_sq]
      rw [htk_eq] at h2n_ge
      have hexp_decay :
          (2 : ℝ) ^ (-(39 / 10000 : ℝ) * ((1 / 200 : ℝ) ^ r * M₀)) ≤
            (1000 * (k_exp : ℝ)) ^ k_exp / M₀ ^ (A_ord + 1) := by
        have hmono :
            (2 : ℝ) ^ (-(39 / 10000 : ℝ) * ((1 / 200 : ℝ) ^ r * M₀)) ≤
              (2 : ℝ) ^ (-(39 / 10000 : ℝ) * t) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hinv :
            (2 : ℝ) ^ (-(39 / 10000 : ℝ) * t) ≤
              (1000 * (k_exp : ℝ)) ^ k_exp / M₀ ^ (A_ord + 1) := by
          have hneg : -(39 / 10000 : ℝ) * t = -((39 / 10000 : ℝ) * t) := by ring
          rw [hneg, Real.rpow_neg (by norm_num), inv_eq_one_div,
            div_le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _) (pow_pos hM0_pos _)]
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (1000 * (k_exp : ℝ)) ^ k_exp)).mp h2n_ge
          linarith
        exact hmono.trans hinv
      calc
        (r : ℝ) * 18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * ((1 / 200 : ℝ) ^ r * M₀))
            ≤ M₀ * 18 * ((1000 * (k_exp : ℝ)) ^ k_exp / M₀ ^ (A_ord + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hr_le_M0 (by norm_num)) hexp_decay
                (Real.rpow_nonneg (by norm_num) _) (by positivity)
        _ = 18 * (1000 * (k_exp : ℝ)) ^ k_exp / M₀ ^ A_ord := by
              rw [pow_succ]
              have hM0_ne : M₀ ≠ 0 := hM0_pos.ne'
              have hMA_ne : M₀ ^ A_ord ≠ 0 := (pow_pos hM0_pos A_ord).ne'
              field_simp [hM0_ne, hMA_ne]
        _ = 18 * (2 : ℝ) ^ A_ord * (1000 * (k_exp : ℝ)) ^ k_exp / (2 * M₀) ^ A_ord := by
              rw [mul_pow]
              have h2A : (2 : ℝ) ^ A_ord ≠ 0 := by positivity
              field_simp [h2A]
              ring
        _ ≤ 18 * (2 : ℝ) ^ A_ord * (1000 * (k_exp : ℝ)) ^ k_exp / (1 + Real.log (q : ℝ)) ^ A_ord :=
              div_le_div_of_nonneg_left (by positivity) hden_pos
                (pow_le_pow_left₀ (by linarith) h1logq_le2M0 A_ord)
    calc
      ‖revTwistedSum m u q q ξ F‖
          ≤ η ^ r + (r : ℝ) * 18 * (2 : ℝ) ^ (-(39 / 10000 : ℝ) * ((1 / 200 : ℝ) ^ r * M₀)) := had
      _ ≤ (2 : ℝ) ^ (17 * A_ord) / (1 + Real.log (q : ℝ)) ^ A_ord +
            18 * (2 : ℝ) ^ A_ord * (1000 * (k_exp : ℝ)) ^ k_exp / (1 + Real.log (q : ℝ)) ^ A_ord :=
          add_le_add hterm1 hterm2
      _ = C_large / (1 + Real.log (q : ℝ)) ^ A_ord := by dsimp [C_large]; rw [add_div]
      _ ≤ C / (1 + Real.log (q : ℝ)) ^ A_ord :=
          div_le_div_of_nonneg_right (le_max_right _ _) hden_pos.le
  · -- Small-conductor regime (`M₀ < M_big`): bounded trivially by `1 ≤ C_small / (1 + log q)^A_ord`!
    push Not at hMbig
    have h1log_le : 1 + Real.log (q : ℝ) ≤ 6 + M_big := by linarith
    have hpow_le : (1 + Real.log (q : ℝ)) ^ A_ord ≤ C_small :=
      pow_le_pow_left₀ (by linarith) h1log_le A_ord
    have h1_le : (1 : ℝ) ≤ C / (1 + Real.log (q : ℝ)) ^ A_ord := by
      rw [le_div_iff₀ hden_pos, one_mul]
      exact hpow_le.trans (le_max_left _ _)
    exact (norm_revTwistedSum_le_one m u q q ξ F hF).trans h1_le

/-- Specialization of Proposition 1 (`all_orders_tagged_fourier_decay`) to `{3, 5, 7}`-smooth
    moduli `q ≥ 2` (`IsSmooth357 q`). -/
theorem all_orders_tagged_fourier_decay_smooth (A_ord : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℕ) (u : Fin 5) (q : ℕ), IsSmooth357 q → 2 ≤ q →
        ∀ (ξ : ℤ), Nat.Coprime ξ.natAbs q →
          ∀ (F : ℕ → Fin 5 → ℂ), (∀ A s, ‖F A s‖ ≤ 1) →
            ‖revTaggedFourierSum m u q ξ F‖ ≤ C / (1 + Real.log (q : ℝ)) ^ A_ord := by
  rcases all_orders_tagged_fourier_decay A_ord with ⟨C, hC, hmain⟩
  refine ⟨C, hC, ?_⟩
  intro m u q hSm hq2 ξ hcop F hF
  have hq_odd : Odd q := by
    by_contra hnot
    have hev : 2 ∣ q := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hnot) |> fun h => Nat.dvd_of_mod_eq_zero h
    have h2 := hSm.2 2 Nat.prime_two hev
    omega
  exact hmain m u q hq_odd hq2 ξ hcop F hF

end OuroborosNaturalDensity
