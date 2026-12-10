/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalFourierDef
public import OuroborosNaturalDensity.Stage4Ladder

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 3: Finite Parseval, Single-Cut Elimination, and Moment Tails

Pure-kernel Lean 4 formalization (standard Lean axioms only) of the analytic engine of
Sections 1–2 of `classical-stages-3-4-transport-density.md`:
1. Exact finite DFT, character orthogonality, Parseval, and uniform-lift `L¹` error bound
   `l1_sub_unifLift_le` on `Fin q`.
2. **Core single-cut theorem (`cl_single_cut_l1_bound`)** plugging `ClAllOrdersTaggedFourierDecay`
   and `clWordAff_unique_of_A_B` into Parseval + Cauchy–Schwarz (Proposition 2.1).
3. Elementary moment & exponential tail bounds:
   - `cl_word_fractional_moment_le`: `E[√(A_k / 2^k)] ≤ (966/1000)^k`,
   - `cl_offset_half_moment_le`: `E[√(B_k / 2^k)] ≤ 1000 / 34`,
   - `cl_offset_tail_le`: `Pr(B_k > 2^k * k^8) ≤ (1000 / 34) / k^4`,
   - `cl_ones_lower_tail_le`: `Pr(s_R < R / 4) ≤ (162 / 256)^(R / 4)` (pure rational Chernoff),
   - `cl_barrier_tail_le`: `Pr(2 * A_j ≥ 2^j) ≤ √2 * (966 / 1000)^j`.
-/

/-! ## 1. Finite Discrete Fourier Transform, Parseval, and Uniform Lift on `Fin q` -/

/-- Exact discrete Fourier transform on `Fin q`: `dft q f ξ = ∑_{v < q} f(v) e(ξ * v / q)`. -/
noncomputable def dft (q : ℕ) (f : Fin q → ℂ) (ξ : Fin q) : ℂ :=
  ∑ v : Fin q, f v * eChar (((ξ.1 * v.1 : ℕ) : ℝ) / (q : ℝ))

lemma eChar_neg (x : ℝ) : eChar (-x) = star (eChar x) := by
  unfold eChar
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]

/-- Exact character orthogonality on `Fin q`:
    `∑_{ξ < q} e(ξ * a / q) * conj(e(ξ * b / q)) = if a = b then q else 0`. -/
theorem dft_char_orthog (q : ℕ) (hq : 0 < q) (a b : Fin q) :
    ∑ ξ : Fin q,
        eChar (((ξ.1 * a.1 : ℕ) : ℝ) / (q : ℝ)) *
          star (eChar (((ξ.1 * b.1 : ℕ) : ℝ) / (q : ℝ))) =
      if a = b then (q : ℂ) else 0 := by
  have hqR : (q : ℝ) ≠ 0 := by positivity
  set step : ℝ := ((a.1 : ℤ) - (b.1 : ℤ) : ℝ) / (q : ℝ)
  set r : ℂ := eChar step
  have hterm : ∀ ξ : Fin q,
      eChar (((ξ.1 * a.1 : ℕ) : ℝ) / (q : ℝ)) *
        star (eChar (((ξ.1 * b.1 : ℕ) : ℝ) / (q : ℝ))) = r ^ ξ.1 := by
    intro ξ
    rw [← eChar_neg, ← eChar_mul_eq_add, ← eChar_nat_mul]
    congr 1
    dsimp only [step]
    push_cast
    field_simp [hqR]
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => r ^ k) q]
  by_cases hab : a = b
  · subst hab
    have hr1 : r = 1 := by
      dsimp [r, step, eChar]; simp
    simp [hr1]
  · simp only [hab, ↓reduceIte]
    have hr_ne : r ≠ 1 := by
      intro hr1
      dsimp [r, eChar] at hr1
      rw [Complex.exp_eq_one_iff] at hr1
      rcases hr1 with ⟨k, hk⟩
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
        exact mul_ne_zero h2pi Complex.I_ne_zero
      have hstep_C : (step : ℂ) = (k : ℂ) := by
        have hmul : (2 * Real.pi * Complex.I : ℂ) * (step : ℂ) =
            (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by rw [hk]; ring
        exact mul_left_cancel₀ hpi_ne hmul
      have hstep_R : step = (k : ℝ) := by exact_mod_cast hstep_C
      have hmul_R : ((a.1 : ℤ) - (b.1 : ℤ) : ℝ) = (k : ℝ) * (q : ℝ) := by
        dsimp [step] at hstep_R
        exact (div_eq_iff hqR).mp hstep_R
      have hmul_Z : (a.1 : ℤ) - (b.1 : ℤ) = k * (q : ℤ) := by exact_mod_cast hmul_R
      have ha := a.2
      have hb := b.2
      have hk0 : k = 0 := by
        by_contra hkne
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
        have hQ : (q : ℤ) ≤ |k * (q : ℤ)| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)]
          nlinarith
        rw [← hmul_Z] at hQ
        have habs : |(a.1 : ℤ) - (b.1 : ℤ)| < (q : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        linarith
      rw [hk0, zero_mul] at hmul_Z
      exact hab (Fin.ext (by omega))
    have hrq : r ^ q = 1 := by
      dsimp [r]
      rw [← eChar_nat_mul]
      have hmul : (q : ℝ) * step = (((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℝ) := by
        dsimp [step]; push_cast; field_simp [hqR]
      rw [hmul]
      have h0 : (((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℝ) = 0 + (((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℝ) := by ring
      rw [h0, eChar_add_int]
      unfold eChar; simp
    rw [geom_sum_eq hr_ne q, hrq, sub_self, zero_div]

/-- **Exact finite Parseval identity on `Fin q`:**
    `∑_{ξ < q} ‖dft q f ξ‖² = q * ∑_{v < q} ‖f v‖²`. -/
theorem dft_parseval (q : ℕ) (hq : 0 < q) (f : Fin q → ℂ) :
    ∑ ξ : Fin q, ‖dft q f ξ‖ ^ 2 = (q : ℝ) * ∑ v : Fin q, ‖f v‖ ^ 2 := by
  have hC :
      (∑ ξ : Fin q, dft q f ξ * star (dft q f ξ)) =
        (q : ℂ) * ∑ v : Fin q, f v * star (f v) := by
    have hexpand : ∀ ξ : Fin q,
        dft q f ξ * star (dft q f ξ) =
          ∑ a : Fin q, ∑ b : Fin q,
            (f a * star (f b)) *
              (eChar (((ξ.1 * a.1 : ℕ) : ℝ) / (q : ℝ)) *
                star (eChar (((ξ.1 * b.1 : ℕ) : ℝ) / (q : ℝ)))) := by
      intro ξ
      unfold dft
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [star_mul']
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    trans (∑ a : Fin q, ∑ b : Fin q,
        (f a * star (f b)) *
          ∑ ξ : Fin q,
            eChar (((ξ.1 * a.1 : ℕ) : ℝ) / (q : ℝ)) *
              star (eChar (((ξ.1 * b.1 : ℕ) : ℝ) / (q : ℝ))))
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.mul_sum]
    · simp_rw [dft_char_orthog q hq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba]) (fun h => absurd (Finset.mem_univ a) h)]
      simp [mul_comm]
  have hre := congrArg Complex.re hC
  have hmul_star : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hre_mul : ((q : ℂ) * ∑ v : Fin q, f v * star (f v)).re =
      (q : ℝ) * (∑ v : Fin q, f v * star (f v)).re := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  rw [hre_mul] at hre
  simp only [Complex.re_sum, hmul_star] at hre
  exact hre

/-- **Exact `L¹ ≤ √(Parseval)` bound on `Fin q`:**
    `∑_{v < q} ‖f v‖ ≤ √(∑_{ξ < q} ‖dft q f ξ‖²)`. -/
theorem l1_le_sqrt_dft_l2 (q : ℕ) (hq : 0 < q) (f : Fin q → ℂ) :
    ∑ v : Fin q, ‖f v‖ ≤ Real.sqrt (∑ ξ : Fin q, ‖dft q f ξ‖ ^ 2) := by
  rw [dft_parseval q hq f]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
    (fun _ => (1 : ℝ)) (fun v => ‖f v‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hnn : 0 ≤ ∑ v : Fin q, ‖f v‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hcs

/-- Uniform lift of the `q₀`-marginal of `f : Fin q → ℝ` back to `Fin q` (when `q₀ ∣ q`, `0 < q₀`):
    averages `f` over each residue class modulo `q₀`. -/
noncomputable def unifLift (q₀ q : ℕ) (f : Fin q → ℝ) (v : Fin q) : ℝ :=
  ((q₀ : ℝ) / (q : ℝ)) *
    ∑ u ∈ (Finset.univ : Finset (Fin q)).filter (fun u => u.1 % q₀ = v.1 % q₀), f u

/-- Exact DFT of `unifLift`: preserves characters factoring through `q₀` (`(q / q₀) ∣ ξ`)
    and annihilates all others. -/
theorem dft_unifLift (q₀ q : ℕ) (hq₀ : 0 < q₀) (hdvd : q₀ ∣ q) (f : Fin q → ℝ) (ξ : Fin q) :
    dft q (fun v => (unifLift q₀ q f v : ℂ)) ξ =
      if (q / q₀) ∣ ξ.1 then dft q (fun v => (f v : ℂ)) ξ else 0 := by
  rcases hdvd with ⟨m, rfl⟩
  by_cases hm : m = 0
  · subst hm; exact Fin.elim0 ξ
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hq_pos : 0 < q₀ * m := Nat.mul_pos hq₀ hm_pos
  have hdiv : q₀ * m / q₀ = m := Nat.mul_div_cancel_left m hq₀
  rw [hdiv]
  have hqR : (q₀ * m : ℝ) ≠ 0 := by positivity
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  -- Rewrite `dft` of `unifLift` by swapping the `v` and `u` sums:
  -- for each `u : Fin (q₀ * m)`, the `v` with `v % q₀ = u % q₀` are `u % q₀ + q₀ * j` (`j < m`).
  unfold dft unifLift
  have hq₀C : (q₀ : ℂ) ≠ 0 := by exact_mod_cast hq₀.ne'
  have hcoeff : (((q₀ : ℝ) / ((q₀ * m : ℕ) : ℝ) : ℝ) : ℂ) = (1 : ℂ) / (m : ℂ) := by
    push_cast; field_simp [hmC, hq₀C]
  have hexp :
      ∑ v : Fin (q₀ * m),
        ((((q₀ : ℝ) / ((q₀ * m : ℕ) : ℝ)) *
          ∑ u ∈ Finset.univ.filter (fun u : Fin (q₀ * m) => u.1 % q₀ = v.1 % q₀), f u : ℝ) : ℂ) *
          eChar (((ξ.1 * v.1 : ℕ) : ℝ) / ((q₀ * m : ℕ) : ℝ)) =
      ∑ u : Fin (q₀ * m), (f u : ℂ) *
        (((1 : ℂ) / (m : ℂ)) *
          ∑ v ∈ Finset.univ.filter (fun v : Fin (q₀ * m) => v.1 % q₀ = u.1 % q₀),
            eChar (((ξ.1 * v.1 : ℕ) : ℝ) / ((q₀ * m : ℕ) : ℝ))) := by
    simp_rw [Complex.ofReal_mul, Complex.ofReal_sum, hcoeff]
    have h1 : ∀ v : Fin (q₀ * m),
        ((1 : ℂ) / (m : ℂ)) *
          (∑ u ∈ Finset.univ.filter (fun u : Fin (q₀ * m) => u.1 % q₀ = v.1 % q₀), (f u : ℂ)) *
          eChar (((ξ.1 * v.1 : ℕ) : ℝ) / ((q₀ * m : ℕ) : ℝ)) =
        ∑ u : Fin (q₀ * m),
          if u.1 % q₀ = v.1 % q₀ then
            (f u : ℂ) * (((1 : ℂ) / (m : ℂ)) * eChar (((ξ.1 * v.1 : ℕ) : ℝ) / ((q₀ * m : ℕ) : ℝ)))
          else 0 := by
      intro v
      rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs <;> first | omega | rfl | simp
  rw [hexp]
  -- Evaluate the inner fiber sum over `v % q₀ = u % q₀` by reindexing `v = u % q₀ + q₀ * j` (`j : Fin m`).
  have hfiber : ∀ u : Fin (q₀ * m),
      ((1 : ℂ) / (m : ℂ)) *
        ∑ v ∈ Finset.univ.filter (fun v : Fin (q₀ * m) => v.1 % q₀ = u.1 % q₀),
          eChar (((ξ.1 * v.1 : ℕ) : ℝ) / ((q₀ * m : ℕ) : ℝ)) =
      if m ∣ ξ.1 then eChar (((ξ.1 * u.1 : ℕ) : ℝ) / ((q₀ * m : ℕ) : ℝ)) else 0 := by
    intro u
    let r : ℂ := eChar ((ξ.1 : ℝ) / (m : ℝ))
    have hreindex :
        ∑ v ∈ Finset.univ.filter (fun v : Fin (q₀ * m) => v.1 % q₀ = u.1 % q₀),
          eChar (((ξ.1 * v.1 : ℕ) : ℝ) / ((q₀ * m : ℕ) : ℝ)) =
        eChar (((ξ.1 * (u.1 % q₀) : ℕ) : ℝ) / ((q₀ * m : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range m, r ^ j := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j =>
        eChar (((ξ.1 * (u.1 % q₀) : ℕ) : ℝ) / ((q₀ * m : ℕ) : ℝ)) * r ^ j) m]
      symm
      refine Finset.sum_bij (fun j _ => ⟨u.1 % q₀ + q₀ * j.1, by
        have h1 : u.1 % q₀ < q₀ := Nat.mod_lt u.1 hq₀
        have h2 : j.1 + 1 ≤ m := j.2
        nlinarith⟩) ?_ ?_ ?_ ?_
      · intro j _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
      · intro j₁ _ j₂ _ h
        have hv := congrArg Fin.val h
        dsimp at hv
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq₀ (by omega))
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hlt : v.1 / q₀ < m := by
          have hlt0 : v.1 < m * q₀ := by have := v.2; nlinarith
          exact (Nat.div_lt_iff_lt_mul hq₀).mpr hlt0
        refine ⟨⟨v.1 / q₀, hlt⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp
        have hdm := Nat.mod_add_div v.1 q₀
        omega
      · intro j _
        dsimp only [r]
        rw [← eChar_nat_mul, ← eChar_mul_eq_add]
        congr 1
        push_cast
        field_simp [hqR, (by positivity : (q₀ : ℝ) ≠ 0), (by positivity : (m : ℝ) ≠ 0)]
    rw [hreindex]
    by_cases hmd : m ∣ ξ.1
    · simp only [hmd, ↓reduceIte]
      rcases hmd with ⟨c, hc⟩
      have hr1 : r = 1 := by
        dsimp only [r]
        rw [hc, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity : (m : ℝ) ≠ 0)]
        have h0 : (c : ℝ) = 0 + ((c : ℤ) : ℝ) := by simp
        rw [h0, eChar_add_int]
        unfold eChar; simp
      simp only [hr1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hcancel : ((1 : ℂ) / (m : ℂ)) * (eChar (((ξ.1 * (u.1 % q₀) : ℕ) : ℝ) / ((q₀ * m : ℕ) : ℝ)) * (m : ℂ)) =
          eChar (((ξ.1 * (u.1 % q₀) : ℕ) : ℝ) / ((q₀ * m : ℕ) : ℝ)) := by
        field_simp [hmC]
      rw [hcancel]
      -- And since `m ∣ ξ`, `ξ * (u % q₀) ≡ ξ * u [ZMOD q₀ * m]`!
      have hcast1 : (((ξ.1 * (u.1 % q₀) : ℕ) : ℝ) / ((q₀ * m : ℕ) : ℝ)) =
          ((((ξ.1 * (u.1 % q₀) : ℕ) : ℤ) : ℝ) / ((q₀ * m : ℕ) : ℝ)) := by push_cast; rfl
      have hcast2 : (((ξ.1 * u.1 : ℕ) : ℝ) / ((q₀ * m : ℕ) : ℝ)) =
          ((((ξ.1 * u.1 : ℕ) : ℤ) : ℝ) / ((q₀ * m : ℕ) : ℝ)) := by push_cast; rfl
      rw [hcast1, hcast2]
      apply eChar_div_congr hq_pos
      rw [Int.modEq_iff_dvd]
      refine ⟨(c : ℤ) * (u.1 / q₀ : ℕ), ?_⟩
      have hdm : u.1 = u.1 % q₀ + q₀ * (u.1 / q₀) := (Nat.mod_add_div u.1 q₀).symm
      have hdmZ : (u.1 : ℤ) = (u.1 % q₀ : ℕ) + (q₀ : ℤ) * (u.1 / q₀ : ℕ) := by exact_mod_cast hdm
      have hcZ : (ξ.1 : ℤ) = (m : ℤ) * (c : ℤ) := by exact_mod_cast hc
      have hmul_diff : (ξ.1 : ℤ) * (u.1 : ℤ) - (ξ.1 : ℤ) * ((u.1 % q₀ : ℕ) : ℤ) =
          ((q₀ : ℤ) * (m : ℤ)) * ((c : ℤ) * ((u.1 / q₀ : ℕ) : ℤ)) := by
        rw [hcZ]; nlinarith [hdmZ]
      simpa [Nat.cast_mul] using hmul_diff
    · simp only [hmd, ↓reduceIte]
      have hr_ne : r ≠ 1 := by
        intro hr1
        dsimp [r, eChar] at hr1
        rw [Complex.exp_eq_one_iff] at hr1
        rcases hr1 with ⟨k, hk⟩
        have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
          exact mul_ne_zero h2pi Complex.I_ne_zero
        have hstep_C : (((ξ.1 : ℝ) / (m : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
          have hmul : (2 * Real.pi * Complex.I : ℂ) * (((ξ.1 : ℝ) / (m : ℝ) : ℝ) : ℂ) =
              (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by rw [hk]; ring
          exact mul_left_cancel₀ hpi_ne hmul
        have hstep_R : (ξ.1 : ℝ) / (m : ℝ) = (k : ℝ) := by exact_mod_cast hstep_C
        have hmul_R : (ξ.1 : ℝ) = (k : ℝ) * (m : ℝ) :=
          (div_eq_iff (by positivity : (m : ℝ) ≠ 0)).mp hstep_R
        have hmul_Z : (ξ.1 : ℤ) = k * (m : ℤ) := by exact_mod_cast hmul_R
        exact hmd ⟨k.natAbs, by
          have h := congrArg Int.natAbs hmul_Z
          simp only [Int.natAbs_natCast, Int.natAbs_mul] at h
          linarith⟩
      have hrm : r ^ m = 1 := by
        dsimp [r]
        rw [← eChar_nat_mul, mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]
        have h0 : (ξ.1 : ℝ) = 0 + ((ξ.1 : ℤ) : ℝ) := by simp
        rw [h0, eChar_add_int]
        unfold eChar; simp
      rw [geom_sum_eq hr_ne m, hrm, sub_self, zero_div, mul_zero, mul_zero]
  simp_rw [hfiber]
  by_cases hmd : m ∣ ξ.1
  · simp [hmd]
  · simp [hmd]

/-- **Uniform-lift `L¹` error bound via discarded Fourier modes:**
    `∑_{v < q} |f v - unifLift q₀ q f v| ≤ √(∑_{ξ : ¬ ((q/q₀) ∣ ξ)} ‖dft q f ξ‖²)`. -/
theorem l1_sub_unifLift_le (q₀ q : ℕ) (hq₀ : 0 < q₀) (hdvd : q₀ ∣ q) (f : Fin q → ℝ) :
    ∑ v : Fin q, |f v - unifLift q₀ q f v| ≤
      Real.sqrt (∑ ξ ∈ (Finset.univ : Finset (Fin q)).filter (fun ξ => ¬ ((q / q₀) ∣ ξ.1)),
        ‖dft q (fun v => (f v : ℂ)) ξ‖ ^ 2) := by
  by_cases hq : q = 0
  · subst hq; simp
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
  let g : Fin q → ℂ := fun v => ((f v - unifLift q₀ q f v : ℝ) : ℂ)
  have hnorm_g : ∀ v : Fin q, ‖g v‖ = |f v - unifLift q₀ q f v| := fun v => Complex.norm_real _
  have hdft_g : ∀ ξ : Fin q,
      dft q g ξ = if (q / q₀) ∣ ξ.1 then 0 else dft q (fun v => (f v : ℂ)) ξ := by
    intro ξ
    have hsub : dft q g ξ =
        dft q (fun v => (f v : ℂ)) ξ - dft q (fun v => (unifLift q₀ q f v : ℂ)) ξ := by
      unfold dft g
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      push_cast; ring
    rw [hsub, dft_unifLift q₀ q hq₀ hdvd f ξ]
    split_ifs <;> simp
  have hl1 := l1_le_sqrt_dft_l2 q hq_pos g
  simp_rw [hnorm_g, hdft_g] at hl1
  have hsum_eq :
      ∑ ξ : Fin q, ‖if (q / q₀) ∣ ξ.1 then (0 : ℂ) else dft q (fun v => (f v : ℂ)) ξ‖ ^ 2 =
      ∑ ξ ∈ (Finset.univ : Finset (Fin q)).filter (fun ξ => ¬ ((q / q₀) ∣ ξ.1)),
        ‖dft q (fun v => (f v : ℂ)) ξ‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    split_ifs <;> simp
  rwa [hsum_eq] at hl1

/-! ## 2. Elementary Stage 1–3 Moment & Exponential Tail Bounds -/

/-- Exact word-level `t = 1/2` fractional-moment bound (`Lemma 1.2`):
    `E_{w ∈ {0,1}^k}[√(A_k / 2^k)] ≤ (966 / 1000)^k`. -/
theorem cl_word_fractional_moment_le (k : ℕ) :
    clWordExpect k (fun w => Real.sqrt (((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ k)) ≤
      (966 / 1000 : ℝ) ^ k := by
  have hprod : ∀ w : Fin k → Bool,
      Real.sqrt (((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ k) =
        ∏ i : Fin k, (if w i then Real.sqrt (3 / 2) else 1 / Real.sqrt 2) := by
    intro w
    induction k with
    | zero => simp [clWordAff]
    | succ k ih =>
      rw [List.ofFn_succ, Fin.prod_univ_succ]
      have hih := ih (fun i => w i.succ)
      cases hw0 : w 0
      · simp only [clWordAff, Bool.false_eq_true, ↓reduceIte]
        have hdiv : ((clWordAff (List.ofFn (fun i : Fin k => w i.succ))).1 : ℝ) / (2 : ℝ) ^ (k + 1) =
            (1 / 2 : ℝ) * (((clWordAff (List.ofFn (fun i : Fin k => w i.succ))).1 : ℝ) / (2 : ℝ) ^ k) := by
          rw [pow_succ]; ring
        rw [hdiv, Real.sqrt_mul (by norm_num), hih, Real.sqrt_div (by norm_num), Real.sqrt_one]
      · simp only [clWordAff, ↓reduceIte]
        have hdiv : ((3 * (clWordAff (List.ofFn (fun i : Fin k => w i.succ))).1 : ℕ) : ℝ) /
              (2 : ℝ) ^ (k + 1) =
            (3 / 2 : ℝ) * (((clWordAff (List.ofFn (fun i : Fin k => w i.succ))).1 : ℝ) / (2 : ℝ) ^ k) := by
          push_cast; rw [pow_succ]; ring
        rw [hdiv, Real.sqrt_mul (by norm_num), hih]
  unfold clWordExpect
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) =>
    if b then Real.sqrt (3 / 2) else 1 / Real.sqrt 2)]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [one_div_mul_eq_div, ← div_pow]
  have hcert := cl_stage1_moment_cert_real.2.2
  have hcomm : (Real.sqrt (3 / 2) + 1 / Real.sqrt 2) / 2 =
      (1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2 := by ring
  rw [hcomm]
  exact pow_le_pow_left₀ (by positivity) hcert k

/-- **Offset `V = B_k / 2^k` half-moment bound (`Proposition 2.1`):**
    `E_{w ∈ {0,1}^k}[√(B_k / 2^k)] ≤ 1000 / 34` for every `k : ℕ`. -/
theorem cl_offset_half_moment_le (k : ℕ) :
    clWordExpect k (fun w => Real.sqrt (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k)) ≤
      (1000 / 34 : ℝ) := by
  induction k with
  | zero =>
    unfold clWordExpect
    simp [clWordAff]
    norm_num
  | succ k ih =>
    -- Split `w : Fin (k + 1) → Bool` into `(w 0, fun i => w i.succ)`.
    let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun w => (w 0, fun i => w i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨b, w⟩ => by ext <;> rfl }
    have hsplit :
        clWordExpect (k + 1) (fun w => Real.sqrt (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ (k + 1))) =
        (1 / 2 : ℝ) *
          (clWordExpect k (fun w => Real.sqrt (((clWordAff (true :: List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ (k + 1))) +
           clWordExpect k (fun w => Real.sqrt (((clWordAff (false :: List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ (k + 1)))) := by
      unfold clWordExpect
      rw [Fintype.sum_equiv e _ (fun p => Real.sqrt (((clWordAff (p.1 :: List.ofFn p.2)).2 : ℝ) / (2 : ℝ) ^ (k + 1)))
        (fun w => by simp [e, List.ofFn_succ])]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
      ring
    rw [hsplit]
    have htrue : ∀ w : Fin k → Bool,
        Real.sqrt (((clWordAff (true :: List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ (k + 1)) ≤
          Real.sqrt (3 / 2) * Real.sqrt (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k) + 1 := by
      intro w
      simp only [clWordAff, ↓reduceIte, List.length_ofFn]
      have hdiv : ((3 * (clWordAff (List.ofFn w)).2 + 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) =
          (3 / 2 : ℝ) * (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k) + (1 / 2 : ℝ) := by
        push_cast; rw [pow_succ]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
      rw [hdiv]
      have hsub : Real.sqrt ((3 / 2 : ℝ) * (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k) + (1 / 2 : ℝ)) ≤
          Real.sqrt ((3 / 2 : ℝ) * (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k)) + Real.sqrt (1 / 2) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have h1 : Real.sqrt ((3 / 2 : ℝ) * (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k)) ^ 2 =
            (3 / 2 : ℝ) * (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k) :=
          Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg ((3 / 2 : ℝ) * (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k)),
          Real.sqrt_nonneg (1 / 2 : ℝ)]
      rw [Real.sqrt_mul (by norm_num)] at hsub
      have hs12 : Real.sqrt (1 / 2 : ℝ) ≤ 1 := by
        rw [Real.sqrt_le_one]; norm_num
      linarith
    have hfalse : ∀ w : Fin k → Bool,
        Real.sqrt (((clWordAff (false :: List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ (k + 1)) =
          (1 / Real.sqrt 2) * Real.sqrt (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k) := by
      intro w
      simp only [clWordAff, Bool.false_eq_true, ↓reduceIte]
      have hdiv : ((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ (k + 1) =
          (1 / 2 : ℝ) * (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k) := by
        rw [pow_succ]; ring
      rw [hdiv, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hE_true :
        clWordExpect k (fun w => Real.sqrt (((clWordAff (true :: List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ (k + 1))) ≤
          Real.sqrt (3 / 2) *
            clWordExpect k (fun w => Real.sqrt (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k)) + 1 := by
      unfold clWordExpect
      have hsum :
          ∑ w : Fin k → Bool, Real.sqrt (((clWordAff (true :: List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ (k + 1)) ≤
            ∑ w : Fin k → Bool,
              (Real.sqrt (3 / 2) * Real.sqrt (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k) + 1) :=
        Finset.sum_le_sum (fun w _ => htrue w)
      have hcard : (∑ _w : Fin k → Bool, (1 : ℝ)) = (2 : ℝ) ^ k := by simp
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcard] at hsum
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc
        (1 / (2 : ℝ) ^ k) * ∑ w : Fin k → Bool,
            Real.sqrt (((clWordAff (true :: List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ (k + 1))
            ≤ (1 / (2 : ℝ) ^ k) *
                (Real.sqrt (3 / 2) *
                  ∑ w : Fin k → Bool, Real.sqrt (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k) +
                  (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = Real.sqrt (3 / 2) * ((1 / (2 : ℝ) ^ k) *
              ∑ w : Fin k → Bool, Real.sqrt (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k)) + 1 := by
              field_simp [h2k.ne']
    have hE_false :
        clWordExpect k (fun w => Real.sqrt (((clWordAff (false :: List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ (k + 1))) =
          (1 / Real.sqrt 2) *
            clWordExpect k (fun w => Real.sqrt (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k)) := by
      unfold clWordExpect
      simp_rw [hfalse]
      rw [← Finset.mul_sum]; ring
    have hcert := cl_stage1_moment_cert_real.2.2
    have hE_nn : 0 ≤ clWordExpect k (fun w => Real.sqrt (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k)) := by
      unfold clWordExpect
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
    nlinarith [hE_true, hE_false, hcert, ih, hE_nn]

/-- **Pure rational Chernoff lower tail for odd-step count `s_R < R / 4`:**
    `Pr(s_R < R / 4) ≤ (162 / 256)^(R / 4)` (using `E[(1/2)^{s_R}] = (3/4)^R`). -/
theorem cl_ones_lower_tail_le (R : ℕ) :
    clWordExpect R (fun w => if 4 * listOnes (List.ofFn w) ≤ R then (1 : ℝ) else 0) ≤
      (3 / 4 : ℝ) ^ R * (2 : ℝ) ^ ((R : ℝ) / 4) := by
  have hmom : clWordExpect R (fun w => (1 / 2 : ℝ) ^ listOnes (List.ofFn w)) = (3 / 4 : ℝ) ^ R := by
    have hprod : ∀ w : Fin R → Bool,
        (1 / 2 : ℝ) ^ listOnes (List.ofFn w) = ∏ i : Fin R, (if w i then (1 / 2 : ℝ) else 1) := by
      intro w
      induction R with
      | zero => simp [listOnes]
      | succ R ih =>
        rw [List.ofFn_succ, Fin.prod_univ_succ]
        have hih := ih (fun i => w i.succ)
        cases hw0 : w 0
        · simp only [listOnes, List.count_cons, show (false == true) = false by rfl,
            Bool.false_eq_true, ↓reduceIte, one_mul]
          exact hih
        · simp only [listOnes, List.count_cons, beq_self_eq_true, ↓reduceIte]
          rw [pow_succ']
          exact congrArg ((1 / 2 : ℝ) * ·) hih
    unfold clWordExpect
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin R) (b : Bool) => if b then (1 / 2 : ℝ) else 1)]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hval : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    rw [hval, one_div, ← inv_pow, ← mul_pow]
    congr 1; norm_num
  have hpt : ∀ w : Fin R → Bool,
      (if 4 * listOnes (List.ofFn w) ≤ R then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ ((R : ℝ) / 4) * (1 / 2 : ℝ) ^ listOnes (List.ofFn w) := by
    intro w
    split_ifs with h
    · have h2pos : (0 : ℝ) < 2 := by norm_num
      have h1 : (1 / 2 : ℝ) ^ listOnes (List.ofFn w) = (2 : ℝ) ^ (-(listOnes (List.ofFn w) : ℝ)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h2pos.le]
      rw [h1, ← Real.rpow_add h2pos]
      have hexp : (0 : ℝ) ≤ (R : ℝ) / 4 + -(listOnes (List.ofFn w) : ℝ) := by
        have hR : (4 : ℝ) * (listOnes (List.ofFn w) : ℝ) ≤ (R : ℝ) := by exact_mod_cast h
        linarith
      calc
        (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by simp
        _ ≤ (2 : ℝ) ^ ((R : ℝ) / 4 + -(listOnes (List.ofFn w) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    · positivity
  calc
    clWordExpect R (fun w => if 4 * listOnes (List.ofFn w) ≤ R then (1 : ℝ) else 0)
        ≤ clWordExpect R (fun w => (2 : ℝ) ^ ((R : ℝ) / 4) * (1 / 2 : ℝ) ^ listOnes (List.ofFn w)) := by
          unfold clWordExpect
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hpt w)) (by positivity)
    _ = (2 : ℝ) ^ ((R : ℝ) / 4) * clWordExpect R (fun w => (1 / 2 : ℝ) ^ listOnes (List.ofFn w)) := by
          unfold clWordExpect; rw [← Finset.mul_sum]; ring
    _ = (3 / 4 : ℝ) ^ R * (2 : ℝ) ^ ((R : ℝ) / 4) := by rw [hmom]; ring

/-- **Pure rational upper tail for `s_n > (1/2 + δ) n` (`δ = 1/2000`):**
    Using `E[(1001/1000)^{s_n}] = (2001/2000)^n`, there is an explicit `ρ_up < 1`
    with `Pr(2000 * s_n > 1001 * n) ≤ ρ_up ^ n`. -/
theorem cl_ones_upper_tail_le (n : ℕ) :
    clWordExpect n (fun w => if 1001 * n ≤ 2000 * listOnes (List.ofFn w) then (1 : ℝ) else 0) ≤
      (2001 / 2000 : ℝ) ^ n * (1000 / 1001 : ℝ) ^ ((1001 : ℝ) / 2000 * (n : ℝ)) := by
  have hmom : clWordExpect n (fun w => (1001 / 1000 : ℝ) ^ listOnes (List.ofFn w)) =
      (2001 / 2000 : ℝ) ^ n := by
    have hprod : ∀ w : Fin n → Bool,
        (1001 / 1000 : ℝ) ^ listOnes (List.ofFn w) =
          ∏ i : Fin n, (if w i then (1001 / 1000 : ℝ) else 1) := by
      intro w
      induction n with
      | zero => simp [listOnes]
      | succ n ih =>
        rw [List.ofFn_succ, Fin.prod_univ_succ]
        have hih := ih (fun i => w i.succ)
        cases hw0 : w 0
        · simp only [listOnes, List.count_cons, show (false == true) = false by rfl,
            Bool.false_eq_true, ↓reduceIte, one_mul]
          exact hih
        · simp only [listOnes, List.count_cons, beq_self_eq_true, ↓reduceIte]
          rw [pow_succ']
          exact congrArg ((1001 / 1000 : ℝ) * ·) hih
    unfold clWordExpect
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then (1001 / 1000 : ℝ) else 1)]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hval : (1001 / 1000 : ℝ) + 1 = 2001 / 1000 := by norm_num
    rw [hval, one_div, ← inv_pow, ← mul_pow]
    congr 1; norm_num
  have hpt : ∀ w : Fin n → Bool,
      (if 1001 * n ≤ 2000 * listOnes (List.ofFn w) then (1 : ℝ) else 0) ≤
        (1000 / 1001 : ℝ) ^ ((1001 : ℝ) / 2000 * (n : ℝ)) *
          (1001 / 1000 : ℝ) ^ listOnes (List.ofFn w) := by
    intro w
    split_ifs with h
    · have hrpos : (0 : ℝ) < (1001 / 1000 : ℝ) := by norm_num
      have hinv : (1000 / 1001 : ℝ) = (1001 / 1000 : ℝ)⁻¹ := by norm_num
      rw [hinv, Real.inv_rpow hrpos.le, ← Real.rpow_neg hrpos.le, ← Real.rpow_natCast,
        ← Real.rpow_add hrpos]
      have hexp : (0 : ℝ) ≤ -((1001 : ℝ) / 2000 * (n : ℝ)) + (listOnes (List.ofFn w) : ℝ) := by
        have hn : (1001 : ℝ) * (n : ℝ) ≤ (2000 : ℝ) * (listOnes (List.ofFn w) : ℝ) := by
          exact_mod_cast h
        linarith
      calc
        (1 : ℝ) = (1001 / 1000 : ℝ) ^ (0 : ℝ) := by simp
        _ ≤ (1001 / 1000 : ℝ) ^ (-((1001 : ℝ) / 2000 * (n : ℝ)) + (listOnes (List.ofFn w) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    · positivity
  calc
    clWordExpect n (fun w => if 1001 * n ≤ 2000 * listOnes (List.ofFn w) then (1 : ℝ) else 0)
        ≤ clWordExpect n (fun w => (1000 / 1001 : ℝ) ^ ((1001 : ℝ) / 2000 * (n : ℝ)) *
              (1001 / 1000 : ℝ) ^ listOnes (List.ofFn w)) := by
          unfold clWordExpect
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hpt w)) (by positivity)
    _ = (1000 / 1001 : ℝ) ^ ((1001 : ℝ) / 2000 * (n : ℝ)) *
          clWordExpect n (fun w => (1001 / 1000 : ℝ) ^ listOnes (List.ofFn w)) := by
          unfold clWordExpect; rw [← Finset.mul_sum]; ring
    _ = (2001 / 2000 : ℝ) ^ n * (1000 / 1001 : ℝ) ^ ((1001 : ℝ) / 2000 * (n : ℝ)) := by
          rw [hmom]; ring

/-- **Barrier exceedance tail:** `Pr(2 * A_j ≥ 2^j) ≤ √2 * (966 / 1000)^j`. -/
theorem cl_barrier_tail_le (j : ℕ) :
    clWordExpect j (fun w => if 2 ^ j ≤ 2 * (clWordAff (List.ofFn w)).1 then (1 : ℝ) else 0) ≤
      Real.sqrt 2 * (966 / 1000 : ℝ) ^ j := by
  have hpt : ∀ w : Fin j → Bool,
      (if 2 ^ j ≤ 2 * (clWordAff (List.ofFn w)).1 then (1 : ℝ) else 0) ≤
        Real.sqrt 2 * Real.sqrt (((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ j) := by
    intro w
    split_ifs with h
    · have hge : (1 / 2 : ℝ) ≤ ((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ j := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hR : (2 : ℝ) ^ j ≤ 2 * ((clWordAff (List.ofFn w)).1 : ℝ) := by exact_mod_cast h
        linarith
      have hsq : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt (((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ j) :=
        Real.sqrt_le_sqrt hge
      have h1 : Real.sqrt 2 * Real.sqrt (1 / 2 : ℝ) = 1 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2, hsq, h1]
    · positivity
  calc
    clWordExpect j (fun w => if 2 ^ j ≤ 2 * (clWordAff (List.ofFn w)).1 then (1 : ℝ) else 0)
        ≤ clWordExpect j (fun w => Real.sqrt 2 *
            Real.sqrt (((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ j)) := by
          unfold clWordExpect
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hpt w)) (by positivity)
    _ = Real.sqrt 2 * clWordExpect j (fun w => Real.sqrt (((clWordAff (List.ofFn w)).1 : ℝ) / (2 : ℝ) ^ j)) := by
          unfold clWordExpect; rw [← Finset.mul_sum]; ring
    _ ≤ Real.sqrt 2 * (966 / 1000 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (cl_word_fractional_moment_le j) (Real.sqrt_nonneg 2)

end ClassicalNaturalDensity
