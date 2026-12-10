/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalExpectation
public import OuroborosNaturalDensity.Stage2Fourier

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Tagged `3`-Adic Fourier Sum & Statement of Proposition 1

Definitions and exact finite Haar character orthogonality for the finite tagged `3`-adic
Fourier sum of `classical-stages-1-2-fourier.md`, together with the `Prop`
`ClAllOrdersTaggedFourierDecay` (Proposition 1) used as an explicit hypothesis in Stages 3–4
before being discharged unconditionally by `ClassicalWindow` + `ClassicalFourier`.
-/

/-- Exact finite Haar character average over lifts `U : Fin q` modulo odd `q`:
    `(1 / q) * ∑_{U < q} e(ξ * 2^{-m} * (A * U + B) / q)`. -/
noncomputable def clHaarCharAvg (m q : ℕ) (ξ : ℤ) (A B : ℕ) : ℂ :=
  ((1 : ℂ) / (q : ℂ)) *
    ∑ U : Fin q,
      eChar (((ξ * inv2PowMod q m * ((A : ℤ) * (U.1 : ℤ) + (B : ℤ)) : ℤ) : ℝ) / (q : ℝ))

/-- **Exact finite Haar character orthogonality:** for odd `q` and `Nat.Coprime ξ.natAbs q`,
    `clHaarCharAvg m q ξ A B` vanishes identically unless `q ∣ A`, in which case it equals
    `e(ξ * 2^{-m} * B / q)`. -/
theorem clHaarCharAvg_eq (m q : ℕ) (hq : Odd q) (ξ : ℤ) (hcop : Nat.Coprime ξ.natAbs q)
    (A B : ℕ) :
    clHaarCharAvg m q ξ A B =
      if q ∣ A then
        eChar (((ξ * inv2PowMod q m * (B : ℤ) : ℤ) : ℝ) / (q : ℝ))
      else 0 := by
  have hq_pos : 0 < q := Odd.pos hq
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  set inv2 := inv2PowMod q m
  set base : ℝ := ((ξ * inv2 * (B : ℤ) : ℤ) : ℝ) / (q : ℝ)
  set step : ℝ := ((ξ * inv2 * (A : ℤ) : ℤ) : ℝ) / (q : ℝ)
  set r : ℂ := eChar step
  have hterm : ∀ U : Fin q,
      eChar (((ξ * inv2 * ((A : ℤ) * (U.1 : ℤ) + (B : ℤ)) : ℤ) : ℝ) / (q : ℝ)) =
        eChar base * r ^ U.1 := by
    intro U
    have hsplit :
        ((ξ * inv2 * ((A : ℤ) * (U.1 : ℤ) + (B : ℤ)) : ℤ) : ℝ) / (q : ℝ) =
          base + (U.1 : ℝ) * step := by
      dsimp [base, step]
      push_cast
      field_simp [hqR]
      ring
    rw [hsplit, eChar_mul_eq_add, eChar_nat_mul]
  have hsum_eq :
      clHaarCharAvg m q ξ A B =
        eChar base * (((1 : ℂ) / (q : ℂ)) * ∑ k ∈ Finset.range q, r ^ k) := by
    unfold clHaarCharAvg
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
        dsimp [step]; push_cast; field_simp [hqR]
      dsimp [r]
      rw [hstep_int]
      have h0 : ((ξ * inv2 * (c : ℤ) : ℤ) : ℝ) = 0 + ((ξ * inv2 * (c : ℤ) : ℤ) : ℝ) := by ring
      rw [h0, eChar_add_int]
      unfold eChar; simp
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
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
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
      have hinv := two_pow_mul_inv2PowMod_modEq hq m
      rcases Int.modEq_iff_dvd.mp hinv.symm with ⟨t, ht⟩
      have h2inv : (2 ^ m : ℤ) * inv2 = 1 + (q : ℤ) * t := by
        dsimp [inv2]; linarith
      have hq_dvd_xiA : (q : ℤ) ∣ ξ * (A : ℤ) := by
        refine ⟨(2 ^ m : ℤ) * k - t * ξ * (A : ℤ), ?_⟩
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
      unfold eChar; simp
    rw [geom_sum_eq hr_ne q, hrq, sub_self, zero_div, mul_zero, mul_zero]

/-- Exact finite Haar-averaged tagged `3`-adic Fourier sum for Classical `3x + 1`:
    `E_{w ∈ {0,1}^m, U ∈ Z/qZ}[ F(A_tot(w)) * e(ξ * 2^{-m} * (A_tot(w) * U + B_tot(w)) / q) ]`. -/
noncomputable def clTaggedFourierSum (m q : ℕ) (ξ : ℤ) (F : ℕ → ℂ) : ℂ :=
  ((1 : ℂ) / (2 : ℂ) ^ m) *
    ∑ w : Fin m → Bool,
      let res := clWordAff (List.ofFn w)
      F res.1 * clHaarCharAvg m q ξ res.1 res.2

/-- **Proposition 1 (Statement of All-Orders Finite Tagged `3`-adic Fourier Decay):**
    For every order `A_ord : ℕ`, there exists `C ≥ 0` such that uniformly over all step lengths
    `m : ℕ`, all exponents `a ≥ 1` (`q = 3^a`), all primitive frequencies `ξ : ℤ` (`3 ∤ ξ`),
    and all 1-bounded tags `F : ℕ → ℂ` (`∀ D, ‖F D‖ ≤ 1`),
    `‖clTaggedFourierSum m (3 ^ a) ξ F‖ ≤ C / (1 + a) ^ A_ord`. -/
def ClAllOrdersTaggedFourierDecay : Prop :=
  ∀ A_ord : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m a : ℕ) (ξ : ℤ) (F : ℕ → ℂ),
      1 ≤ a → Nat.Coprime ξ.natAbs 3 → (∀ D, ‖F D‖ ≤ 1) →
      ‖clTaggedFourierSum m (3 ^ a) ξ F‖ ≤ C / (1 + (a : ℝ)) ^ A_ord

end ClassicalNaturalDensity
