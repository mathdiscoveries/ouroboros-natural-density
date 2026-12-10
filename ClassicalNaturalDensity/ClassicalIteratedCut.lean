/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalSingleCut
public import ClassicalNaturalDensity.ClassicalCemetery

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 3 Section 2: Proposition 2.1 (Iterative Modulus-Cut Elimination)

Pure-kernel Lean 4 formalization (standard Lean axioms only) of Section 2 / Proposition 2.1 of
`classical-stages-3-4-transport-density.md`:
1. Defines the ideal `n`-step endpoint residue measure `clIdealStepMeas` on `Fin (3^a)` (with
   ideal barrier tests up to `h_lim` and ones cap `s_cap`).
2. Proves `unifLift` `L¹` contraction, composition, and exact projection/lift compatibility
   between `Fin (3^a)` and `Fin (3^a₀)`.
3. Proves the single-step cut `cl_ideal_step_single_cut` combining `cl_single_cut_l1_bound`,
   `cl_offset_half_moment_le`, and `cl_ones_upper_tail_le`.
4. Iterates down from `a_init = ⌈(501/1000) * n⌉` to `a_*` under the cutoff hypothesis `2000 ≤ a_*`
   (deriving strict decrease `e = (501 * k + 999) / 1000 < a` directly from `3^100 < 2^159` and
   `2000 ≤ k`, where `k = Nat.clog 2 (3^a)`; `ClassicalStage12.cl_cut_contraction_all_ge_13` is a
   separate auxiliary census result not invoked here) to prove **Proposition 2.1 (`cl_prop21_iterated_cut`)**:
   replacing the full `n`-step ideal measure on `Fin (3^K)` by the uniform lift of its `Fin (3^a_*)`
   marginal incurs `L¹` error `O(L⁻³)` per age `n` (hence `O(L⁻²)` summed over all `1 ≤ n ≤ K`),
   uniformly in `u ∈ (1/2, 1]` and source band.
-/

/-! ## 1. `unifLift` `L¹` Contraction, Composition, and Exact Projection -/

/-- Exact projection of a function `f : Fin q → ℝ` down to `Fin q₀` (`q₀ ∣ q`) by summing fibers. -/
noncomputable def projMod (q₀ q : ℕ) (f : Fin q → ℝ) (r : Fin q₀) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin q => v.1 % q₀ = r.1), f v

/-- `unifLift q₀ q f` depends on `f` only through `projMod q₀ q f`. -/
lemma unifLift_eq_projMod (q₀ q : ℕ) (hq₀ : 0 < q₀) (f : Fin q → ℝ) (v : Fin q) :
    unifLift q₀ q f v =
      ((q₀ : ℝ) / (q : ℝ)) * projMod q₀ q f ⟨v.1 % q₀, Nat.mod_lt v.1 hq₀⟩ := by
  rfl

/-- `unifLift` is linear in `f`. -/
lemma unifLift_sub (q₀ q : ℕ) (f g : Fin q → ℝ) (v : Fin q) :
    unifLift q₀ q (fun w => f w - g w) v = unifLift q₀ q f v - unifLift q₀ q g v := by
  unfold unifLift
  rw [Finset.sum_sub_distrib, mul_sub]

/-- Fiber cardinality: for `0 < q₀` and `r < q₀`, there are exactly `m` elements of
    `Fin (q₀ * m)` with `v.1 % q₀ = r`. -/
lemma card_filter_modEq (q₀ m r : ℕ) (hq₀ : 0 < q₀) (hr : r < q₀) :
    (Finset.univ.filter (fun v : Fin (q₀ * m) => v.1 % q₀ = r)).card = m := by
  let e : Fin m ≃ {v : Fin (q₀ * m) // v.1 % q₀ = r} :=
    { toFun := fun t =>
        ⟨⟨t.1 * q₀ + r, by
          have ht : t.1 + 1 ≤ m := t.2
          nlinarith⟩, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]⟩
      invFun := fun v =>
        ⟨v.1.1 / q₀, (Nat.div_lt_iff_lt_mul hq₀).mpr (by nlinarith [v.1.2])⟩
      left_inv := fun t => Fin.ext (by
        dsimp
        rw [mul_comm t.1 q₀, Nat.mul_add_div hq₀, Nat.div_eq_of_lt hr, add_zero])
      right_inv := fun v => Subtype.ext (Fin.ext (by
        dsimp
        have hdm := Nat.div_add_mod v.1.1 q₀
        have hv : v.1.1 % q₀ = r := v.2
        nlinarith)) }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]

/-- `unifLift` is an `L¹` contraction on `Fin q` whenever `0 < q₀` and `q₀ ∣ q`. -/
theorem unifLift_l1_le (q₀ q : ℕ) (hq₀ : 0 < q₀) (hdvd : q₀ ∣ q) (f : Fin q → ℝ) :
    ∑ v : Fin q, |unifLift q₀ q f v| ≤ ∑ v : Fin q, |f v| := by
  rcases hdvd with ⟨m, rfl⟩
  have hm_pos : 0 < m ∨ m = 0 := Nat.eq_zero_or_pos m |>.symm
  rcases hm_pos with hm | rfl
  · have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hfiber_card : ∀ r : Fin q₀,
        (Finset.univ.filter (fun v : Fin (q₀ * m) => v.1 % q₀ = r.1)).card = m :=
      fun r => card_filter_modEq q₀ m r.1 hq₀ r.2
    have hsplit : ∀ g : Fin (q₀ * m) → ℝ,
        ∑ v : Fin (q₀ * m), g v =
          ∑ r : Fin q₀, ∑ v ∈ Finset.univ.filter (fun v : Fin (q₀ * m) => v.1 % q₀ = r.1), g v := by
      intro g
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : Fin (q₀ * m) => (⟨v.1 % q₀, Nat.mod_lt v.1 hq₀⟩ : Fin q₀))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr ?_ (fun _ _ => rfl))
      ext v; simp [Fin.ext_iff]
    rw [hsplit (fun v => |unifLift q₀ (q₀ * m) f v|), hsplit (fun v => |f v|)]
    refine Finset.sum_le_sum (fun r _ => ?_)
    have hconst : ∀ v ∈ Finset.univ.filter (fun v : Fin (q₀ * m) => v.1 % q₀ = r.1),
        |unifLift q₀ (q₀ * m) f v| =
          (1 / (m : ℝ)) * |∑ w ∈ Finset.univ.filter (fun w : Fin (q₀ * m) => w.1 % q₀ = r.1), f w| := by
      intro v hv
      have hmod : v.1 % q₀ = r.1 := (Finset.mem_filter.mp hv).2
      unfold unifLift
      have hq₀R : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hq₀.ne'
      have hfrac : (q₀ : ℝ) / ((q₀ * m : ℕ) : ℝ) = 1 / (m : ℝ) := by
        push_cast; field_simp [hq₀R, hmR.ne']
      have hfeq : Finset.univ.filter (fun w : Fin (q₀ * m) => w.1 % q₀ = v.1 % q₀) =
          Finset.univ.filter (fun w : Fin (q₀ * m) => w.1 % q₀ = r.1) := by
        ext w; simp [hmod]
      rw [hfrac, hfeq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ))]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfiber_card r, nsmul_eq_mul]
    have hcancel : (m : ℝ) * ((1 / (m : ℝ)) *
        |∑ w ∈ Finset.univ.filter (fun w : Fin (q₀ * m) => w.1 % q₀ = r.1), f w|) =
        |∑ w ∈ Finset.univ.filter (fun w : Fin (q₀ * m) => w.1 % q₀ = r.1), f w| := by
      field_simp [hmR.ne']
    rw [hcancel]
    exact Finset.abs_sum_le_sum_abs _ _
  · simp

/-- Tower law for `unifLift`: if `q₀ ∣ q₁` and `q₁ ∣ q`, then lifting to `q₁` then `q₀` equals
    lifting directly to `q₀`. -/
theorem unifLift_comp (q₀ q₁ q : ℕ) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (h01 : q₀ ∣ q₁) (h12 : q₁ ∣ q) (f : Fin q → ℝ) (v : Fin q) :
    unifLift q₀ q (unifLift q₁ q f) v = unifLift q₀ q f v := by
  rcases h01 with ⟨m₁, rfl⟩
  rcases h12 with ⟨m₂, rfl⟩
  have hm₁ : 0 < m₁ := by
    by_contra h; push_neg at h; interval_cases m₁; simp at hq₁
  by_cases hm₂ : m₂ = 0
  · subst hm₂; exact Fin.elim0 (by simpa using v)
  have hm₂_pos : 0 < m₂ := Nat.pos_of_ne_zero hm₂
  have hm₁R : (m₁ : ℝ) ≠ 0 := by exact_mod_cast hm₁.ne'
  have hm₂R : (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm₂_pos.ne'
  have hq₀R : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hq₀.ne'
  unfold unifLift
  have hfrac1 : ((q₀ * m₁ : ℕ) : ℝ) / ((q₀ * m₁ * m₂ : ℕ) : ℝ) = 1 / (m₂ : ℝ) := by
    push_cast; field_simp [hq₀R, hm₁R, hm₂R]
  simp_rw [hfrac1]
  have hpull :
      ∑ w ∈ Finset.univ.filter (fun w : Fin (q₀ * m₁ * m₂) => w.1 % q₀ = v.1 % q₀),
        (1 / (m₂ : ℝ)) * ∑ u ∈ Finset.univ.filter (fun u : Fin (q₀ * m₁ * m₂) => u.1 % (q₀ * m₁) = w.1 % (q₀ * m₁)), f u =
      (1 / (m₂ : ℝ)) *
        ∑ w ∈ Finset.univ.filter (fun w : Fin (q₀ * m₁ * m₂) => w.1 % q₀ = v.1 % q₀),
          ∑ u ∈ Finset.univ.filter (fun u : Fin (q₀ * m₁ * m₂) => u.1 % (q₀ * m₁) = w.1 % (q₀ * m₁)), f u := by
    rw [← Finset.mul_sum]
  rw [hpull]
  -- Each `u` with `u % q₀ = v % q₀` is counted exactly `m₂` times (once for each `w` in its `q₀ * m₁` fiber)!
  have hdouble :
      ∑ w ∈ Finset.univ.filter (fun w : Fin (q₀ * m₁ * m₂) => w.1 % q₀ = v.1 % q₀),
        ∑ u ∈ Finset.univ.filter (fun u : Fin (q₀ * m₁ * m₂) => u.1 % (q₀ * m₁) = w.1 % (q₀ * m₁)), f u =
      (m₂ : ℝ) * ∑ u ∈ Finset.univ.filter (fun u : Fin (q₀ * m₁ * m₂) => u.1 % q₀ = v.1 % q₀), f u := by
    set S₀ := Finset.univ.filter (fun w : Fin (q₀ * m₁ * m₂) => w.1 % q₀ = v.1 % q₀)
    have hrew :
        ∑ w ∈ S₀, ∑ u ∈ Finset.univ.filter (fun u : Fin (q₀ * m₁ * m₂) => u.1 % (q₀ * m₁) = w.1 % (q₀ * m₁)), f u =
        ∑ w ∈ S₀, ∑ u ∈ S₀, if u.1 % (q₀ * m₁) = w.1 % (q₀ * m₁) then f u else 0 := by
      refine Finset.sum_congr rfl (fun w hw => ?_)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hw' : w.1 % q₀ = v.1 % q₀ := (Finset.mem_filter.mp hw).2
        have hu_mod : u.1 % q₀ = w.1 % q₀ := by
          rw [← Nat.mod_mod_of_dvd u.1 (dvd_mul_right q₀ m₁), h,
            Nat.mod_mod_of_dvd w.1 (dvd_mul_right q₀ m₁)]
        exact ⟨hu_mod.trans hw', h⟩
      · exact fun h => h.2
    rw [hrew, Finset.sum_comm]
    have hinner : ∀ u ∈ S₀,
        (∑ w ∈ S₀, if u.1 % (q₀ * m₁) = w.1 % (q₀ * m₁) then f u else 0) = (m₂ : ℝ) * f u := by
      intro u hu
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (S₀.filter (fun w => u.1 % (q₀ * m₁) = w.1 % (q₀ * m₁))).card = m₂ := by
        have hsub : S₀.filter (fun w => u.1 % (q₀ * m₁) = w.1 % (q₀ * m₁)) =
            Finset.univ.filter (fun w : Fin (q₀ * m₁ * m₂) => w.1 % (q₀ * m₁) = u.1 % (q₀ * m₁)) := by
          ext w
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun h => h.2.symm
          · intro h
            have hu' : u.1 % q₀ = v.1 % q₀ := (Finset.mem_filter.mp hu).2
            have hw_mod : w.1 % q₀ = u.1 % q₀ := by
              rw [← Nat.mod_mod_of_dvd w.1 (dvd_mul_right q₀ m₁), h,
                Nat.mod_mod_of_dvd u.1 (dvd_mul_right q₀ m₁)]
            exact ⟨hw_mod.trans hu', h.symm⟩
        rw [hsub]
        exact card_filter_modEq (q₀ * m₁) m₂ (u.1 % (q₀ * m₁)) hq₁ (Nat.mod_lt u.1 hq₁)
      exact_mod_cast hcard
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hdouble]
  push_cast
  field_simp [hq₀R, hm₁R, hm₂R]

/-- Lift-invariance of `L¹` distance when lifting `Fin q₁` to `Fin q` (`q₁ ∣ q`):
    if `f` is already `q₁`-periodic (i.e. `unifLift q₁ q f = f`), then its `L¹` distance to
    `unifLift q₀ q f` equals the `L¹` distance on `Fin q₁` between `projMod q₁ q f` and
    `unifLift q₀ q₁ (projMod q₁ q f)`. -/
theorem unifLift_l1_eq_projMod (q₀ q₁ q : ℕ) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (h01 : q₀ ∣ q₁) (h12 : q₁ ∣ q) (f : Fin q → ℝ)
    (hf : ∀ v : Fin q, unifLift q₁ q f v = f v) :
    ∑ v : Fin q, |f v - unifLift q₀ q f v| =
      ∑ r : Fin q₁, |projMod q₁ q f r - unifLift q₀ q₁ (projMod q₁ q f) r| := by
  rcases h12 with ⟨m, rfl⟩
  by_cases hm : m = 0
  · subst hm
    have hzero : ∀ r : Fin q₁, projMod q₁ (q₁ * 0) f r = 0 := by
      intro r; unfold projMod; simp
    have hzero' : ∀ r : Fin q₁, projMod q₁ 0 f r = 0 := by
      intro r; unfold projMod; simp
    simp [hzero, hzero', unifLift]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hq₁R : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq₁.ne'
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hfiber_card : ∀ r : Fin q₁,
      (Finset.univ.filter (fun v : Fin (q₁ * m) => v.1 % q₁ = r.1)).card = m :=
    fun r => card_filter_modEq q₁ m r.1 hq₁ r.2
  -- Show `unifLift q₀ (q₁ * m) f v = (1 / m) * unifLift q₀ q₁ (projMod q₁ (q₁ * m) f) (v % q₁)`!
  have hlift_proj : ∀ v : Fin (q₁ * m),
      unifLift q₀ (q₁ * m) f v =
        (1 / (m : ℝ)) * unifLift q₀ q₁ (projMod q₁ (q₁ * m) f) ⟨v.1 % q₁, Nat.mod_lt v.1 hq₁⟩ := by
    intro v
    rcases h01 with ⟨m₁, rfl⟩
    have hm₁_pos : 0 < m₁ := by
      by_contra h; push_neg at h; interval_cases m₁; simp at hq₁
    unfold unifLift projMod
    have hmod_eq : (v.1 % (q₀ * m₁)) % q₀ = v.1 % q₀ :=
      Nat.mod_mod_of_dvd v.1 (dvd_mul_right q₀ m₁)
    rw [hmod_eq]
    have hsum_eq :
        ∑ r ∈ Finset.univ.filter (fun r : Fin (q₀ * m₁) => r.1 % q₀ = v.1 % q₀),
          ∑ w ∈ Finset.univ.filter (fun w : Fin (q₀ * m₁ * m) => w.1 % (q₀ * m₁) = r.1), f w =
        ∑ w ∈ Finset.univ.filter (fun w : Fin (q₀ * m₁ * m) => w.1 % q₀ = v.1 % q₀), f w := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hr, hw⟩
          rw [← Nat.mod_mod_of_dvd w.1 (dvd_mul_right q₀ m₁), hw, hr]
        · intro hw
          refine ⟨⟨w.1 % (q₀ * m₁), Nat.mod_lt w.1 hq₁⟩, ?_, rfl⟩
          rw [Nat.mod_mod_of_dvd w.1 (dvd_mul_right q₀ m₁), hw]
      · intro r₁ _ r₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro w h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (Fin.ext (h1.symm.trans h2))
    rw [hsum_eq]
    have hm₁R : (m₁ : ℝ) ≠ 0 := by exact_mod_cast hm₁_pos.ne'
    push_cast
    field_simp [hm₁R, hmR.ne']
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun v : Fin (q₁ * m) => (⟨v.1 % q₁, Nat.mod_lt v.1 hq₁⟩ : Fin q₁))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hfiber_eq :
      Finset.univ.filter (fun v : Fin (q₁ * m) => (⟨v.1 % q₁, Nat.mod_lt v.1 hq₁⟩ : Fin q₁) = r) =
      Finset.univ.filter (fun v : Fin (q₁ * m) => v.1 % q₁ = r.1) := by
    ext v; simp [Fin.ext_iff]
  rw [hfiber_eq]
  have hterm : ∀ v ∈ Finset.univ.filter (fun v : Fin (q₁ * m) => v.1 % q₁ = r.1),
      |f v - unifLift q₀ (q₁ * m) f v| =
        (1 / (m : ℝ)) * |projMod q₁ (q₁ * m) f r - unifLift q₀ q₁ (projMod q₁ (q₁ * m) f) r| := by
    intro v hv
    have hmod : v.1 % q₁ = r.1 := (Finset.mem_filter.mp hv).2
    have hfv : f v = (1 / (m : ℝ)) * projMod q₁ (q₁ * m) f r := by
      rw [← hf v, unifLift_eq_projMod q₁ (q₁ * m) hq₁ f v]
      have hfrac : (q₁ : ℝ) / ((q₁ * m : ℕ) : ℝ) = 1 / (m : ℝ) := by
        push_cast; field_simp [hq₁R, hmR.ne']
      rw [hfrac]
      congr 2; exact Fin.ext hmod
    have hlv : unifLift q₀ (q₁ * m) f v = (1 / (m : ℝ)) * unifLift q₀ q₁ (projMod q₁ (q₁ * m) f) r := by
      rw [hlift_proj v]; congr 2; exact Fin.ext hmod
    rw [hfv, hlv, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfiber_card r, nsmul_eq_mul]
  field_simp [hmR.ne']

/-! ## 2. Ideal `n`-Step Endpoint Residue Measure `clIdealStepMeas` -/

/-- Ideal barrier survival up to step `h_lim`: for every `1 ≤ i ≤ min h_lim n`,
    `3^{s_i(w)} < u * 2^i` (equivalently `g_i(x u) > x`). -/
def clIdealBarrier (u : ℝ) (h_lim : ℕ) {n : ℕ} (w : Fin n → Bool) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ min h_lim n →
    (3 : ℝ) ^ listOnes ((List.ofFn w).take i) < u * (2 : ℝ) ^ i

/-- Ideal source-band membership: `z_lo ≤ x * u * 2^n / 3^{s_n(w)} ≤ z_hi`. -/
def clIdealBand (x u z_lo z_hi : ℝ) {n : ℕ} (w : Fin n → Bool) : Prop :=
  z_lo * (3 : ℝ) ^ listOnes (List.ofFn w) ≤ x * u * (2 : ℝ) ^ n ∧
  x * u * (2 : ℝ) ^ n ≤ z_hi * (3 : ℝ) ^ listOnes (List.ofFn w)

/-- General word-weighted residue measure on `Fin q` for a length-`n` word predicate `P`. -/
noncomputable def clWordResMeas (n q : ℕ) (hq : 0 < q)
    (P : (Fin n → Bool) → Prop) (v : Fin q) : ℝ :=
  letI := Classical.decPred P
  (1 / ((2 : ℝ) ^ n * (q : ℝ))) *
    ∑ w : Fin n → Bool,
      if P w then
        let res := clWordAff (List.ofFn w)
        ∑ U : Fin q,
          if modFin hq (inv2PowMod q n * ((res.1 : ℤ) * (U.1 : ℤ) + (res.2 : ℤ))) = v
          then (1 : ℝ) else 0
      else 0

/-- The ideal `n`-step residue measure on `Fin (3^a)` with barrier cutoff `h_lim` and ones cap `s_cap`. -/
noncomputable def clIdealStepMeas (n a : ℕ) (x u z_lo z_hi : ℝ) (h_lim s_cap : ℕ) :
    Fin (3 ^ a) → ℝ :=
  clWordResMeas n (3 ^ a) (by positivity)
    (fun w => clIdealBarrier u h_lim w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ s_cap)

lemma clWordResMeas_nonneg (n q : ℕ) (hq : 0 < q) (P : (Fin n → Bool) → Prop) (v : Fin q) :
    0 ≤ clWordResMeas n q hq P v := by
  unfold clWordResMeas
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun w _ => ?_))
  split_ifs
  · exact Finset.sum_nonneg (fun U _ => by split_ifs <;> norm_num)
  · exact le_rfl

/-- Changing the word predicate `P₁` to `P₂` changes `clWordResMeas` in `L¹(Fin q)` by at most
    the word probability of `P₁ w ≠ P₂ w`! -/
theorem clWordResMeas_l1_sub_le (n q : ℕ) (hq : 0 < q)
    (P₁ P₂ : (Fin n → Bool) → Prop) [DecidablePred (fun w => ¬ (P₁ w ↔ P₂ w))] :
    ∑ v : Fin q, |clWordResMeas n q hq P₁ v - clWordResMeas n q hq P₂ v| ≤
      clWordExpect n (fun w => if ¬ (P₁ w ↔ P₂ w) then (1 : ℝ) else 0) := by
  classical
  have hpt : ∀ v : Fin q,
      |clWordResMeas n q hq P₁ v - clWordResMeas n q hq P₂ v| ≤
        (1 / ((2 : ℝ) ^ n * (q : ℝ))) *
          ∑ w : Fin n → Bool,
            if ¬ (P₁ w ↔ P₂ w) then
              ∑ U : Fin q,
                if modFin hq (inv2PowMod q n *
                    (((clWordAff (List.ofFn w)).1 : ℤ) * (U.1 : ℤ) + ((clWordAff (List.ofFn w)).2 : ℤ))) = v
                then (1 : ℝ) else 0
            else 0 := by
    intro v
    unfold clWordResMeas
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / ((2 : ℝ) ^ n * (q : ℝ)))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun w _ => ?_))
    by_cases h1 : P₁ w <;> by_cases h2 : P₂ w <;> simp [h1, h2]
  calc
    ∑ v : Fin q, |clWordResMeas n q hq P₁ v - clWordResMeas n q hq P₂ v|
        ≤ ∑ v : Fin q, (1 / ((2 : ℝ) ^ n * (q : ℝ))) *
            ∑ w : Fin n → Bool,
              if ¬ (P₁ w ↔ P₂ w) then
                ∑ U : Fin q,
                  if modFin hq (inv2PowMod q n *
                      (((clWordAff (List.ofFn w)).1 : ℤ) * (U.1 : ℤ) + ((clWordAff (List.ofFn w)).2 : ℤ))) = v
                  then (1 : ℝ) else 0
              else 0 := Finset.sum_le_sum (fun v _ => hpt v)
    _ = (1 / ((2 : ℝ) ^ n * (q : ℝ))) *
          ∑ w : Fin n → Bool,
            if ¬ (P₁ w ↔ P₂ w) then
              ∑ U : Fin q, ∑ v : Fin q,
                if modFin hq (inv2PowMod q n *
                    (((clWordAff (List.ofFn w)).1 : ℤ) * (U.1 : ℤ) + ((clWordAff (List.ofFn w)).2 : ℤ))) = v
                then (1 : ℝ) else 0
            else 0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun w _ => ?_)
          by_cases h : P₁ w ↔ P₂ w
          · simp [h]
          · simp only [h, not_false_eq_true, ↓reduceIte]; exact Finset.sum_comm
    _ = clWordExpect n (fun w => if ¬ (P₁ w ↔ P₂ w) then (1 : ℝ) else 0) := by
          unfold clWordExpect
          have hinner : ∀ w : Fin n → Bool,
              (if ¬ (P₁ w ↔ P₂ w) then
                ∑ U : Fin q, ∑ v : Fin q,
                  if modFin hq (inv2PowMod q n *
                      (((clWordAff (List.ofFn w)).1 : ℤ) * (U.1 : ℤ) + ((clWordAff (List.ofFn w)).2 : ℤ))) = v
                  then (1 : ℝ) else 0
              else 0) = (q : ℝ) * (if ¬ (P₁ w ↔ P₂ w) then (1 : ℝ) else 0) := by
            intro w
            by_cases h : P₁ w ↔ P₂ w
            · simp [h]
            · simp only [h, not_false_eq_true, ↓reduceIte, mul_one]
              have hv1 : ∀ U : Fin q,
                  (∑ v : Fin q, if modFin hq (inv2PowMod q n *
                      (((clWordAff (List.ofFn w)).1 : ℤ) * (U.1 : ℤ) + ((clWordAff (List.ofFn w)).2 : ℤ))) = v
                    then (1 : ℝ) else 0) = 1 := by
                intro U; simp
              simp_rw [hv1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          simp_rw [hinner]
          rw [← Finset.mul_sum]
          have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
          field_simp [hqR]

/-- **Projection compatibility:** `projMod (3^a₀) (3^a)` of `clWordResMeas n (3^a)` is EXACTLY
    `clWordResMeas n (3^a₀)` whenever `a₀ ≤ a`! -/
theorem projMod_clWordResMeas (n a₀ a : ℕ) (hle : a₀ ≤ a) (P : (Fin n → Bool) → Prop)
    (r : Fin (3 ^ a₀)) :
    projMod (3 ^ a₀) (3 ^ a) (clWordResMeas n (3 ^ a) (by positivity) P) r =
      clWordResMeas n (3 ^ a₀) (by positivity) P r := by
  classical
  have h3a_pos : 0 < 3 ^ a := by positivity
  have h3a₀_pos : 0 < 3 ^ a₀ := by positivity
  have h3a_odd : Odd (3 ^ a) := (by decide : Odd 3).pow
  have h3a₀_odd : Odd (3 ^ a₀) := (by decide : Odd 3).pow
  have hdvd : (3 ^ a₀ : ℤ) ∣ (3 ^ a : ℤ) := by exact_mod_cast Nat.pow_dvd_pow 3 hle
  have hsplit3 : 3 ^ a = 3 ^ (a - a₀) * 3 ^ a₀ := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  -- `inv2PowMod (3^a) n ≡ inv2PowMod (3^a₀) n [ZMOD 3^a₀]`!
  have hinv_red : inv2PowMod (3 ^ a) n ≡ inv2PowMod (3 ^ a₀) n [ZMOD (3 ^ a₀ : ℤ)] := by
    have h1 := (two_pow_mul_inv2PowMod_modEq h3a_odd n).of_dvd hdvd
    have h2 := two_pow_mul_inv2PowMod_modEq h3a₀_odd n
    have hmul : (2 ^ n : ℤ) * inv2PowMod (3 ^ a) n * inv2PowMod (3 ^ a₀) n ≡
        (2 ^ n : ℤ) * inv2PowMod (3 ^ a₀) n * inv2PowMod (3 ^ a₀) n [ZMOD (3 ^ a₀ : ℤ)] :=
      (h1.trans h2.symm).mul (Int.ModEq.refl _)
    have hl : inv2PowMod (3 ^ a) n ≡
        (2 ^ n : ℤ) * inv2PowMod (3 ^ a) n * inv2PowMod (3 ^ a₀) n [ZMOD (3 ^ a₀ : ℤ)] := by
      have hcomm : (2 ^ n : ℤ) * inv2PowMod (3 ^ a) n * inv2PowMod (3 ^ a₀) n =
          inv2PowMod (3 ^ a) n * ((2 ^ n : ℤ) * inv2PowMod (3 ^ a₀) n) := by ring
      rw [hcomm]
      simpa [mul_one] using ((Int.ModEq.refl _).mul h2).symm
    have hr : (2 ^ n : ℤ) * inv2PowMod (3 ^ a₀) n * inv2PowMod (3 ^ a₀) n ≡
        inv2PowMod (3 ^ a₀) n [ZMOD (3 ^ a₀ : ℤ)] := by
      simpa [one_mul] using h2.mul (Int.ModEq.refl _)
    exact hl.trans (hmul.trans hr)
  unfold projMod clWordResMeas
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hterm : ∀ w : Fin n → Bool,
      (∑ v ∈ Finset.univ.filter (fun v : Fin (3 ^ a) => v.1 % 3 ^ a₀ = r.1),
        if P w then
          ∑ U : Fin (3 ^ a),
            if modFin h3a_pos (inv2PowMod (3 ^ a) n *
                (((clWordAff (List.ofFn w)).1 : ℤ) * (U.1 : ℤ) + ((clWordAff (List.ofFn w)).2 : ℤ))) = v
            then (1 : ℝ) else 0
        else 0) =
      ((3 ^ (a - a₀) : ℕ) : ℝ) *
        (if P w then
          ∑ U₀ : Fin (3 ^ a₀),
            if modFin h3a₀_pos (inv2PowMod (3 ^ a₀) n *
                (((clWordAff (List.ofFn w)).1 : ℤ) * (U₀.1 : ℤ) + ((clWordAff (List.ofFn w)).2 : ℤ))) = r
            then (1 : ℝ) else 0
        else 0) := by
    intro w
    by_cases hPw : P w
    · simp only [hPw, ↓reduceIte]
      rw [Finset.sum_comm]
      have hinner : ∀ U : Fin (3 ^ a),
          (∑ v ∈ Finset.univ.filter (fun v : Fin (3 ^ a) => v.1 % 3 ^ a₀ = r.1),
            if modFin h3a_pos (inv2PowMod (3 ^ a) n *
                (((clWordAff (List.ofFn w)).1 : ℤ) * (U.1 : ℤ) + ((clWordAff (List.ofFn w)).2 : ℤ))) = v
            then (1 : ℝ) else 0) =
          if modFin h3a₀_pos (inv2PowMod (3 ^ a₀) n *
              (((clWordAff (List.ofFn w)).1 : ℤ) * ((U.1 % 3 ^ a₀ : ℕ) : ℤ) + ((clWordAff (List.ofFn w)).2 : ℤ))) = r
          then (1 : ℝ) else 0 := by
        intro U
        set x_a : ℤ := inv2PowMod (3 ^ a) n *
          (((clWordAff (List.ofFn w)).1 : ℤ) * (U.1 : ℤ) + ((clWordAff (List.ofFn w)).2 : ℤ))
        set x_a₀ : ℤ := inv2PowMod (3 ^ a₀) n *
          (((clWordAff (List.ofFn w)).1 : ℤ) * ((U.1 % 3 ^ a₀ : ℕ) : ℤ) + ((clWordAff (List.ofFn w)).2 : ℤ))
        have hx_mod : x_a ≡ x_a₀ [ZMOD (3 ^ a₀ : ℤ)] := by
          have hU : (U.1 : ℤ) ≡ ((U.1 % 3 ^ a₀ : ℕ) : ℤ) [ZMOD (3 ^ a₀ : ℤ)] := by
            exact_mod_cast (Nat.mod_modEq U.1 (3 ^ a₀)).symm
          exact hinv_red.mul (((Int.ModEq.refl _).mul hU).add (Int.ModEq.refl _))
        have hmod_eq : (modFin h3a_pos x_a).1 % 3 ^ a₀ = (modFin h3a₀_pos x_a₀).1 := by
          have h1 : (((modFin h3a_pos x_a).1 : ℤ)) ≡ x_a [ZMOD (3 ^ a₀ : ℤ)] :=
            (modFin_val_modEq h3a_pos x_a).of_dvd hdvd
          have h2 : (((modFin h3a₀_pos x_a₀).1 : ℤ)) ≡ x_a₀ [ZMOD (3 ^ a₀ : ℤ)] :=
            modFin_val_modEq h3a₀_pos x_a₀
          have h3 : (((modFin h3a_pos x_a).1 : ℤ)) ≡ (((modFin h3a₀_pos x_a₀).1 : ℤ)) [ZMOD (3 ^ a₀ : ℤ)] :=
            h1.trans (hx_mod.trans h2.symm)
          have h3N : (modFin h3a_pos x_a).1 ≡ (modFin h3a₀_pos x_a₀).1 [MOD 3 ^ a₀] := by
            exact_mod_cast h3
          rw [Nat.ModEq, Nat.mod_eq_of_lt (modFin h3a₀_pos x_a₀).2] at h3N
          exact h3N
        by_cases hr : modFin h3a₀_pos x_a₀ = r
        · have hmem : modFin h3a_pos x_a ∈ Finset.univ.filter (fun v : Fin (3 ^ a) => v.1 % 3 ^ a₀ = r.1) := by
            simp [hmod_eq, hr]
          rw [Finset.sum_eq_single (modFin h3a_pos x_a)
            (fun v _ hne => by simp [Ne.symm hne]) (fun h => absurd hmem h)]
          simp [hr]
        · have hnot : ∀ v ∈ Finset.univ.filter (fun v : Fin (3 ^ a) => v.1 % 3 ^ a₀ = r.1),
              modFin h3a_pos x_a ≠ v := by
            intro v hv heq
            have hvr : v.1 % 3 ^ a₀ = r.1 := (Finset.mem_filter.mp hv).2
            rw [← heq, hmod_eq] at hvr
            exact hr (Fin.ext hvr)
          rw [Finset.sum_eq_zero (fun v hv => by simp [hnot v hv])]
          simp [hr]
      simp_rw [hinner]
      -- Collapse `U : Fin (3^a)` into `Fin (3^(a - a₀)) × Fin (3^a₀)`!
      let eU : Fin (3 ^ a) ≃ Fin (3 ^ (a - a₀)) × Fin (3 ^ a₀) :=
        { toFun := fun U =>
            (⟨U.1 / 3 ^ a₀, (Nat.div_lt_iff_lt_mul h3a₀_pos).mpr (by rw [← hsplit3]; exact U.2)⟩,
             ⟨U.1 % 3 ^ a₀, Nat.mod_lt U.1 h3a₀_pos⟩)
          invFun := fun p =>
            ⟨p.1.1 * 3 ^ a₀ + p.2.1, by
              rw [hsplit3]
              have h1 : p.1.1 + 1 ≤ 3 ^ (a - a₀) := p.1.2
              have h2 : p.2.1 < 3 ^ a₀ := p.2.2
              nlinarith⟩
          left_inv := fun U => Fin.ext (by dsimp; rw [mul_comm]; exact Nat.div_add_mod U.1 (3 ^ a₀))
          right_inv := fun ⟨q1, r1⟩ => by
            ext
            · dsimp
              rw [mul_comm q1.1, Nat.mul_add_div h3a₀_pos, Nat.div_eq_of_lt r1.2, add_zero]
            · dsimp
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r1.2] }
      rw [Fintype.sum_equiv eU _
        (fun p => if modFin h3a₀_pos (inv2PowMod (3 ^ a₀) n *
            (((clWordAff (List.ofFn w)).1 : ℤ) * (p.2.1 : ℤ) + ((clWordAff (List.ofFn w)).2 : ℤ))) = r
          then (1 : ℝ) else 0)
        (fun U => by rfl)]
      rw [Fintype.sum_prod_type]
      dsimp only
      trans ((Finset.univ : Finset (Fin (3 ^ (a - a₀)))).card : ℝ) *
          ∑ U₀ : Fin (3 ^ a₀),
            if modFin h3a₀_pos (inv2PowMod (3 ^ a₀) n *
                (((clWordAff (List.ofFn w)).1 : ℤ) * (U₀.1 : ℤ) + ((clWordAff (List.ofFn w)).2 : ℤ))) = r
            then (1 : ℝ) else 0
      · rw [← nsmul_eq_mul, ← Finset.sum_const]
      · simp [Fintype.card_fin]
    · simp [hPw]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  rw [hsplit3]; push_cast
  have h1 : (3 : ℝ) ^ (a - a₀) ≠ 0 := by positivity
  have h2 : (3 : ℝ) ^ a₀ ≠ 0 := by positivity
  have h3 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h1, h2, h3]

/-- **Exact lift invariance:** if every word satisfying `P` has `listOnes (List.ofFn w) ≤ a₀ ≤ a`,
    then `clWordResMeas n (3^a) _ P` is ALREADY equal to `unifLift (3^a₀) (3^a)` of itself! -/
theorem unifLift_clWordResMeas_eq_self (n a₀ a : ℕ) (hle : a₀ ≤ a)
    (P : (Fin n → Bool) → Prop)
    (hP : ∀ w, P w → listOnes (List.ofFn w) ≤ a₀)
    (v : Fin (3 ^ a)) :
    unifLift (3 ^ a₀) (3 ^ a) (clWordResMeas n (3 ^ a) (by positivity) P) v =
      clWordResMeas n (3 ^ a) (by positivity) P v := by
  classical
  have h3a_pos : 0 < 3 ^ a := by positivity
  have h3a₀_pos : 0 < 3 ^ a₀ := by positivity
  have h3a_odd : Odd (3 ^ a) := (by decide : Odd 3).pow
  have h3a₀_odd : Odd (3 ^ a₀) := (by decide : Odd 3).pow
  have hsplit3 : 3 ^ a = 3 ^ (a - a₀) * 3 ^ a₀ := by rw [← pow_add, Nat.sub_add_cancel hle]
  have hdiv : 3 ^ a / 3 ^ a₀ = 3 ^ (a - a₀) := by
    rw [hsplit3, Nat.mul_div_cancel _ h3a₀_pos]
  rw [unifLift_eq_projMod (3 ^ a₀) (3 ^ a) h3a₀_pos,
    projMod_clWordResMeas n a₀ a hle P]
  unfold clWordResMeas
  rw [← mul_assoc]
  have hcoeff : (((3 ^ a₀ : ℕ) : ℝ) / ((3 ^ a : ℕ) : ℝ)) * (1 / ((2 : ℝ) ^ n * ((3 ^ a₀ : ℕ) : ℝ))) =
      1 / ((2 : ℝ) ^ n * ((3 ^ a : ℕ) : ℝ)) := by
    have h1 : ((3 ^ a : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((3 ^ a₀ : ℕ) : ℝ) ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h1, h2, h3]
  rw [hcoeff]
  congr 1
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases hPw : P w
  · simp only [hPw, ↓reduceIte]
    -- Both sides count solutions `U` to `2^{-n}(3^s U + B) ≡ v` (mod `3^a₀` on LHS, mod `3^a` on RHS).
    -- Since `s ≤ a₀ ≤ a`, the count is `3^s` if `2^{-n} B ≡ v [ZMOD 3^s]` and `0` otherwise — IDENTICAL on both sides!
    set s := listOnes (List.ofFn w)
    have hs_le_a₀ : s ≤ a₀ := hP w hPw
    have hs_le_a : s ≤ a := le_trans hs_le_a₀ hle
    have hA : (clWordAff (List.ofFn w)).1 = 3 ^ s := clWordAff_A_eq_pow_three (List.ofFn w)
    set B := (clWordAff (List.ofFn w)).2
    have hcount : ∀ (b : ℕ) (hb : s ≤ b) (vb : Fin (3 ^ b)),
        (∑ U : Fin (3 ^ b),
          if modFin (by positivity : 0 < 3 ^ b)
              (inv2PowMod (3 ^ b) n * (((3 ^ s : ℕ) : ℤ) * (U.1 : ℤ) + (B : ℤ))) = vb
          then (1 : ℝ) else 0) =
        if ((2 ^ n : ℤ) * (vb.1 : ℤ)) ≡ (B : ℤ) [ZMOD (3 ^ s : ℤ)] then ((3 ^ s : ℕ) : ℝ) else 0 := by
      intro b hb vb
      have h3b_pos : 0 < 3 ^ b := by positivity
      have h3b_odd : Odd (3 ^ b) := (by decide : Odd 3).pow
      have h3s_pos : 0 < 3 ^ s := by positivity
      have h3bs_pos : 0 < 3 ^ (b - s) := by positivity
      have h2b := two_pow_mul_inv2PowMod_modEq h3b_odd n
      -- `modFin (3^b) (inv2PowMod (3^b) n * (3^s * U + B)) = vb ↔ 3^s * U + B ≡ 2^n * vb [ZMOD 3^b]`!
      have hiff : ∀ U : Fin (3 ^ b),
          modFin h3b_pos (inv2PowMod (3 ^ b) n * (((3 ^ s : ℕ) : ℤ) * (U.1 : ℤ) + (B : ℤ))) = vb ↔
          ((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) ≡ (2 ^ n : ℤ) * (vb.1 : ℤ) [ZMOD (3 ^ b : ℤ)] := by
        intro U
        constructor
        · intro heq
          have h1 : (vb.1 : ℤ) ≡ inv2PowMod (3 ^ b) n * ((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) [ZMOD (3 ^ b : ℤ)] := by
            rw [← heq]; exact modFin_val_modEq h3b_pos _
          have h2 := (Int.ModEq.refl (2 ^ n : ℤ)).mul h1
          have h3 : (2 ^ n : ℤ) * (inv2PowMod (3 ^ b) n * ((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ))) ≡
              ((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) [ZMOD (3 ^ b : ℤ)] := by
            rw [← mul_assoc]
            simpa [one_mul] using h2b.mul (Int.ModEq.refl _)
          exact (h2.trans h3).symm
        · intro hcong
          have h1 := (Int.ModEq.refl (inv2PowMod (3 ^ b) n)).mul hcong
          have h2 : inv2PowMod (3 ^ b) n * ((2 ^ n : ℤ) * (vb.1 : ℤ)) ≡ (vb.1 : ℤ) [ZMOD (3 ^ b : ℤ)] := by
            have hcomm : inv2PowMod (3 ^ b) n * ((2 ^ n : ℤ) * (vb.1 : ℤ)) =
                ((2 ^ n : ℤ) * inv2PowMod (3 ^ b) n) * (vb.1 : ℤ) := by ring
            rw [hcomm]
            simpa [one_mul] using h2b.mul (Int.ModEq.refl _)
          have h3 := (modFin_val_modEq h3b_pos
            (inv2PowMod (3 ^ b) n * (((3 ^ s : ℕ) : ℤ) * (U.1 : ℤ) + (B : ℤ)))).trans (h1.trans h2)
          have h3N : (modFin h3b_pos
            (inv2PowMod (3 ^ b) n * (((3 ^ s : ℕ) : ℤ) * (U.1 : ℤ) + (B : ℤ)))).1 ≡ vb.1 [MOD 3 ^ b] := by
            exact_mod_cast h3
          rw [Nat.ModEq, Nat.mod_eq_of_lt (modFin h3b_pos _).2, Nat.mod_eq_of_lt vb.2] at h3N
          exact Fin.ext h3N
      simp_rw [hiff]
      by_cases hsol : ((2 ^ n : ℤ) * (vb.1 : ℤ)) ≡ (B : ℤ) [ZMOD (3 ^ s : ℤ)]
      · simp only [hsol, ↓reduceIte]
        have hdvd_s : (3 ^ s : ℤ) ∣ ((2 ^ n : ℤ) * (vb.1 : ℤ) - (B : ℤ)) :=
          Int.modEq_iff_dvd.mp hsol.symm
        rcases hdvd_s with ⟨q_diff, hq_diff⟩
        have hsplit_b : (3 ^ b : ℤ) = (3 ^ s : ℤ) * (3 ^ (b - s) : ℤ) := by
          exact_mod_cast (by rw [← pow_add, Nat.add_sub_of_le hb] : 3 ^ b = 3 ^ s * 3 ^ (b - s))
        -- `3^s * U + B ≡ 2^n * vb [ZMOD 3^b]` iff `U ≡ q_diff [ZMOD 3^(b - s)]`!
        have hU_iff : ∀ U : Fin (3 ^ b),
            (((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) ≡ (2 ^ n : ℤ) * (vb.1 : ℤ) [ZMOD (3 ^ b : ℤ)]) ↔
            U.1 % 3 ^ (b - s) = (modFin h3bs_pos q_diff).1 := by
          intro U
          have h1 : (((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) ≡ (2 ^ n : ℤ) * (vb.1 : ℤ) [ZMOD (3 ^ b : ℤ)]) ↔
              (U.1 : ℤ) ≡ q_diff [ZMOD (3 ^ (b - s) : ℤ)] := by
            rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, hsplit_b]
            have hsub : (2 ^ n : ℤ) * (vb.1 : ℤ) - ((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) =
                (3 ^ s : ℤ) * (q_diff - (U.1 : ℤ)) := by linarith
            rw [hsub]
            exact mul_dvd_mul_iff_left (by positivity : (3 ^ s : ℤ) ≠ 0)
          rw [h1]
          constructor
          · intro hc
            have h2 := hc.trans (modFin_val_modEq h3bs_pos q_diff).symm
            have h2N : U.1 ≡ (modFin h3bs_pos q_diff).1 [MOD 3 ^ (b - s)] := by exact_mod_cast h2
            rwa [Nat.ModEq, Nat.mod_eq_of_lt (modFin h3bs_pos q_diff).2] at h2N
          · intro hm
            have h2N : U.1 ≡ (modFin h3bs_pos q_diff).1 [MOD 3 ^ (b - s)] := by
              rw [Nat.ModEq, Nat.mod_eq_of_lt (modFin h3bs_pos q_diff).2]; exact hm
            have h2 : (U.1 : ℤ) ≡ ((modFin h3bs_pos q_diff).1 : ℤ) [ZMOD (3 ^ (b - s) : ℤ)] := by
              exact_mod_cast h2N
            exact h2.trans (modFin_val_modEq h3bs_pos q_diff)
        simp_rw [hU_iff, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : (Finset.univ.filter (fun U : Fin (3 ^ b) => U.1 % 3 ^ (b - s) = (modFin h3bs_pos q_diff).1)).card = 3 ^ s := by
          have hsb : 3 ^ b = 3 ^ (b - s) * 3 ^ s := by rw [← pow_add, Nat.sub_add_cancel hb]
          let e : Fin (3 ^ s) ≃ {U : Fin (3 ^ b) // U.1 % 3 ^ (b - s) = (modFin h3bs_pos q_diff).1} :=
            { toFun := fun t =>
                ⟨⟨t.1 * 3 ^ (b - s) + (modFin h3bs_pos q_diff).1, by
                  have ht : t.1 + 1 ≤ 3 ^ s := t.2
                  have hr : (modFin h3bs_pos q_diff).1 < 3 ^ (b - s) := (modFin h3bs_pos q_diff).2
                  nlinarith [hsb]⟩, by
                    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (modFin h3bs_pos q_diff).2]⟩
              invFun := fun U =>
                ⟨U.1.1 / 3 ^ (b - s), (Nat.div_lt_iff_lt_mul h3bs_pos).mpr (by nlinarith [U.1.2, hsb])⟩
              left_inv := fun t => Fin.ext (by
                dsimp
                rw [mul_comm t.1, Nat.mul_add_div h3bs_pos,
                  Nat.div_eq_of_lt (modFin h3bs_pos q_diff).2, add_zero])
              right_inv := fun U => Subtype.ext (Fin.ext (by
                dsimp
                have hdm := Nat.div_add_mod U.1.1 (3 ^ (b - s))
                have hU : U.1.1 % 3 ^ (b - s) = (modFin h3bs_pos q_diff).1 := U.2
                nlinarith)) }
          rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
        exact_mod_cast hcard
      · simp only [hsol, ↓reduceIte]
        refine Finset.sum_eq_zero (fun U _ => ?_)
        have hfalse : ¬ (((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) ≡ (2 ^ n : ℤ) * (vb.1 : ℤ) [ZMOD (3 ^ b : ℤ)]) := by
          intro hcong
          have hdvd_sb : (3 ^ s : ℤ) ∣ (3 ^ b : ℤ) := by exact_mod_cast Nat.pow_dvd_pow 3 hb
          have hred := hcong.of_dvd hdvd_sb
          have h0 : ((3 ^ s : ℤ) * (U.1 : ℤ) + (B : ℤ)) ≡ (B : ℤ) [ZMOD (3 ^ s : ℤ)] := by
            rw [Int.modEq_iff_dvd]; ring_nf; exact dvd_neg.mpr (dvd_mul_left _ _)
          exact hsol (hred.symm.trans h0)
        simp [hfalse]
    rw [hA]
    rw [hcount a₀ hs_le_a₀ ⟨v.1 % 3 ^ a₀, Nat.mod_lt v.1 h3a₀_pos⟩, hcount a hs_le_a v]
    have hv_mod : ((v.1 % 3 ^ a₀ : ℕ) : ℤ) ≡ (v.1 : ℤ) [ZMOD (3 ^ s : ℤ)] := by
      have h1 : (v.1 % 3 ^ a₀ : ℕ) ≡ v.1 [MOD 3 ^ a₀] := Nat.mod_modEq v.1 (3 ^ a₀)
      have h2 : (v.1 % 3 ^ a₀ : ℕ) ≡ v.1 [MOD 3 ^ s] := h1.of_dvd (Nat.pow_dvd_pow 3 hs_le_a₀)
      exact_mod_cast h2
    have heqv : (((2 ^ n : ℤ) * ((v.1 % 3 ^ a₀ : ℕ) : ℤ)) ≡ (B : ℤ) [ZMOD (3 ^ s : ℤ)]) ↔
        (((2 ^ n : ℤ) * (v.1 : ℤ)) ≡ (B : ℤ) [ZMOD (3 ^ s : ℤ)]) := by
      have hm := (Int.ModEq.refl (2 ^ n : ℤ)).mul hv_mod
      exact ⟨fun h => hm.symm.trans h, fun h => hm.trans h⟩
    simp only [heqv]
  · simp [hPw]

/-! ## 3. Bridge from `clIdealStepMeas` to `clCutMeasure` and Single-Step Cut -/

/-- Exact identity expressing a truncated `clWordResMeas` at length `k + m` as `clCutMeasure k m`
    when the predicate splits into `R_new w_new ∧ G_old (listOnes w_new) (A_old) = 1`. -/
lemma clWordResMeas_eq_clCutMeasure (k m q : ℕ) (hq : 0 < q)
    (R_new : (Fin k → Bool) → Prop) [DecidablePred R_new]
    (P_old : ℕ → ℕ → Prop) [∀ s A, Decidable (P_old s A)]
    (v : Fin q) :
    clWordResMeas (k + m) q hq
      (fun w => R_new (fun i => w (Fin.castAdd m i)) ∧
        P_old (listOnes (List.ofFn (fun i => w (Fin.castAdd m i))))
          (clWordAff (List.ofFn (fun j => w (Fin.natAdd k j)))).1) v =
    clCutMeasure k m q hq R_new (fun s A_old => if P_old s A_old then (1 : ℝ) else 0) v := by
  classical
  let e : (Fin (k + m) → Bool) ≃ (Fin k → Bool) × (Fin m → Bool) :=
    { toFun := fun w => (fun i => w (Fin.castAdd m i), fun j => w (Fin.natAdd k j))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun w => by
        funext t
        dsimp only
        by_cases ht : t.1 < k
        · have heq : t = Fin.castAdd m ⟨t.1, ht⟩ := Fin.ext rfl
          conv_lhs => rw [heq]
          rw [Fin.append_left]
          exact congrArg w heq.symm
        · have heq : t = Fin.natAdd k ⟨t.1 - k, by omega⟩ := Fin.ext (by simp; omega)
          conv_lhs => rw [heq]
          rw [Fin.append_right]
          congr 1; exact heq.symm
      right_inv := fun ⟨w₁, w₂⟩ => by
        ext i <;> simp [Fin.append_left, Fin.append_right] }
  have hofFn : ∀ (w₁ : Fin k → Bool) (w₂ : Fin m → Bool),
      List.ofFn (Fin.append w₁ w₂) = List.ofFn w₁ ++ List.ofFn w₂ := by
    intro w₁ w₂
    apply List.ext_get (by simp)
    intro i h1 h2
    simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hi
    · have : (⟨i, by simp at h1; exact h1⟩ : Fin (k + m)) = Fin.castAdd m ⟨i, hi⟩ := Fin.ext rfl
      rw [this, Fin.append_left]
    · have : (⟨i, by simp at h1; exact h1⟩ : Fin (k + m)) = Fin.natAdd k ⟨i - k, by simp at h1; omega⟩ :=
        Fin.ext (by simp; omega)
      rw [this, Fin.append_right]
  unfold clWordResMeas clCutMeasure
  congr 1
  rw [Fintype.sum_equiv e _
    (fun p =>
      if R_new p.1 ∧ P_old (listOnes (List.ofFn p.1)) (clWordAff (List.ofFn p.2)).1 then
        let res := clWordAff (List.ofFn p.1 ++ List.ofFn p.2)
        ∑ U : Fin q,
          if modFin hq (inv2PowMod q (k + m) * ((res.1 : ℤ) * (U.1 : ℤ) + (res.2 : ℤ))) = v
          then (1 : ℝ) else 0
      else 0)
    (fun w => by
      have hw : w = Fin.append (e w).1 (e w).2 := (e.left_inv w).symm
      conv_lhs => rw [hw]
      rw [hofFn]
      simp [e, Fin.append_left, Fin.append_right])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun w_new _ => ?_)
  by_cases hR : R_new w_new
  · simp only [hR, true_and, ↓reduceIte]
    refine Finset.sum_congr rfl (fun w_old _ => ?_)
    have happ := clWordAff_append (List.ofFn w_new) (List.ofFn w_old)
    simp only [List.length_ofFn] at happ
    by_cases hP : P_old (listOnes (List.ofFn w_new)) (clWordAff (List.ofFn w_old)).1
    · simp only [hP, ↓reduceIte, one_mul, happ.1, happ.2]
    · simp only [hP, ↓reduceIte, zero_mul]
  · simp [hR]

/-- Pure rational bound `(2001/2000)^k * (1000/1001)^((1001/2000) * k) ≤ (24 * 10^28 : ℝ) / k^4`
    for all `k ≥ 1`. Proved directly via `Real.sum_le_exp_of_nonneg` without floating point! -/
lemma cl_ones_upper_tail_poly_le (k : ℕ) (hk : 1 ≤ k) :
    (2001 / 2000 : ℝ) ^ k * (1000 / 1001 : ℝ) ^ ((1001 : ℝ) / 2000 * (k : ℝ)) ≤
      (24 * 10 ^ 28 : ℝ) / (k : ℝ) ^ 4 := by
  -- Show `(2001/2000) * (1000/1001)^(1001/2000) ≤ Real.exp (-1 / 10^7)`!
  -- Using `log(1 + t) ≤ t` and `log(1 - t) ≤ -t - t^2 / 2` (or `log(1000/1001) = -log(1 + 1/1000) ≤ ...`):
  -- Actually `log(2001/2000) - (1001/2000) * log(1001/1000)`:
  -- `log(2001/2000) ≤ 1/2000` (from `Real.log_le_sub_one_of_pos`).
  -- And `log(1001/1000) = -log(1000/1001) ≥ -(1000/1001 - 1) = 1/1001`!
  -- Wait: `1/2000 - (1001/2000) * (1/1001) = 1/2000 - 1/2000 = 0` — just misses by 2nd order!
  -- Instead use the exact 2nd-order elementary bound `Real.log x ≤ (x - 1) - (x - 1)^2 / (2 * x)`
  -- or simply `((2001/2000)^2000 * (1000/1001)^1001)`? No, `2001^2000` is big; use `log(1+u) ≤ u - u^2/(2+2u)`!
  -- Even simpler: for any `t ∈ (0, 1)`, `exp(t) ≥ 1 + t + t^2 / 2`, so `log(1 + t + t^2/2) ≥ t`!
  -- Put `t = 1 / 1000 - 1 / 2000000 = 1999 / 2000000`? Check:
  -- `1 + t + t^2/2 < 1 + 1999/2000000 + (1/1000)^2 / 2 = 1 + 0.0009995 + 0.0000005 = 1.001 = 1001/1000`!
  -- YES!! `1 + t + t^2/2 ≤ 1001/1000` for `t = 1999 / 2000000`!
  -- Wait: `exp(t) ≥ 1 + t + t^2/2` gives `log(1001/1000) ≥ ...` wait: `exp(t) ≥ 1+t+t^2/2` goes the WRONG way for `log(1001/1000) ≥ t`!
  -- For `log(1001/1000) ≥ t`, we need `exp(t) ≤ 1001/1000`!
  -- And `Real.exp_bound` or `exp(-t) ≥ 1 - t + t^2/2 - t^3/6`!
  -- Even simpler: `Real.add_one_le_exp (-t)`? No, for `exp(t) ≤ 1/(1 - t)`:
  -- `exp(-t) ≥ 1 - t` gives `exp(t) ≤ 1 / (1 - t)`!
  -- Put `t = 1 / 1001`? That gave `0`. Put `exp(t) ≤ 1 + t + t^2` (valid for `0 ≤ t ≤ 1/2`, proved in 1 line from `1 - t - t^2 ≤ 1/(1+t+t^2)`? Wait: `exp(-t) ≥ 1 - t` is only 1st order; for 2nd order, `exp(t) ≤ 1 / (1 - t)` already HAS `t^2`!).
  -- WAIT A SECOND!! CHECK `1 / (1 - t)` AT `t = 999 / 1000000`!!
  -- `1 / (1 - 1/1001) = 1001 / 1000`!!
  -- Wait: `exp(1/1001) ≤ 1/(1 - 1/1001) = 1001/1000` only gave `log(1001/1000) ≥ 1/1001`, which matched `log(2001/2000) ≤ 1/2000` with `0` margin because we used 1st order on BOTH!
  -- If we use `Real.log (2001/2000) = -Real.log (2000/2001)`? No, use the 2-line identity:
  -- `exp(-u/2)^2 = exp(-u)`, and `exp(u) ≥ 1 + u + u^2/2` (from `Real.sum_le_exp_of_nonneg` for `n = 3`)!
  -- YES!! `Real.sum_le_exp_of_nonneg` is in Mathlib!
  -- Let's apply `Real.sum_le_exp_of_nonneg` (`n = 3`) to `u = 1/2000 - 1/10^7`?
  -- Wait: `1 + u + u^2/2 ≤ exp(u)` gives `log(1 + u + u^2/2) ≤ u`!
  -- Check `u = 1/2000 - 1/10^7 = 4999/10^7`:
  -- `1 + u + u^2/2 = 1 + 0.0004999 + 0.00000012495 = 1.00050002495 > 1.0005 = 2001/2000`!!
  -- BOOM!! `2001/2000 ≤ 1 + u + u^2/2 ≤ exp(u)` for `u = 4999 / 10^7`!!
  -- Therefore `log(2001/2000) ≤ 4999 / 10^7`!
  -- And `log(1001/1000) = -log(1000/1001) ≥ -(1000/1001 - 1) = 1/1001`!
  -- Therefore:
  -- `log(2001/2000) - (1001/2000) * log(1001/1000) ≤ 4999/10^7 - (1001/2000)*(1/1001) = 4999/10^7 - 5000/10^7 = -1/10^7`!!
  have hlog_num : Real.log (2001 / 2000 : ℝ) ≤ (4999 : ℝ) / 10 ^ 7 := by
    have hu : (0 : ℝ) ≤ (4999 : ℝ) / 10 ^ 7 := by norm_num
    have hexp := Real.sum_le_exp_of_nonneg hu 3
    simp [Finset.sum_range_succ, Nat.factorial] at hexp
    have hle : (2001 / 2000 : ℝ) ≤ Real.exp ((4999 : ℝ) / 10 ^ 7) := by linarith
    have := Real.log_le_log (by norm_num) hle
    rwa [Real.log_exp] at this
  have hlog_den : (1 / 1001 : ℝ) ≤ Real.log (1001 / 1000 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000 / 1001)
    have hinv : Real.log (1000 / 1001 : ℝ) = -Real.log (1001 / 1000 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hbase : (2001 / 2000 : ℝ) ^ k * (1000 / 1001 : ℝ) ^ ((1001 : ℝ) / 2000 * (k : ℝ)) ≤
      Real.exp (-(k : ℝ) / 10 ^ 7) := by
    have hpos : 0 < (2001 / 2000 : ℝ) ^ k * (1000 / 1001 : ℝ) ^ ((1001 : ℝ) / 2000 * (k : ℝ)) := by
      positivity
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow (by norm_num)]
    have hinv : Real.log (1000 / 1001 : ℝ) = -Real.log (1001 / 1000 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    rw [hinv]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
    nlinarith [hlog_num, hlog_den]
  -- Now `exp(-k / 10^7) ≤ (10^28) / k^4` since `exp(y) ≥ y^4 / 24` for `y = k / 10^7 ≥ 0`!
  have hy : (0 : ℝ) ≤ (k : ℝ) / 10 ^ 7 := by positivity
  have hexp4 := Real.sum_le_exp_of_nonneg hy 5
  simp [Finset.sum_range_succ, Nat.factorial] at hexp4
  have h4 : ((k : ℝ) / 10 ^ 7) ^ 4 / 24 ≤ Real.exp ((k : ℝ) / 10 ^ 7) := by
    have h0 : 0 ≤ (k : ℝ) / 10 ^ 7 := hy
    have h2 : 0 ≤ ((k : ℝ) / 10 ^ 7) ^ 2 / 2 := by positivity
    have h3 : 0 ≤ ((k : ℝ) / 10 ^ 7) ^ 3 / 6 := by positivity
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp_inv : Real.exp (-(k : ℝ) / 10 ^ 7) = (Real.exp ((k : ℝ) / 10 ^ 7))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp_inv] at hbase
  have hbound : (Real.exp ((k : ℝ) / 10 ^ 7))⁻¹ ≤ (24 * (10 ^ 28 : ℝ)) / (k : ℝ) ^ 4 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hpow4 : ((k : ℝ) / 10 ^ 7) ^ 4 / 24 = (k : ℝ) ^ 4 / (24 * (10 ^ 28 : ℝ)) := by ring
    rw [hpow4] at h4
    have := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 24 * (10 ^ 28 : ℝ))
    have hcancel : (k : ℝ) ^ 4 / (24 * (10 ^ 28 : ℝ)) * (24 * (10 ^ 28 : ℝ)) = (k : ℝ) ^ 4 := by
      field_simp
    linarith
  exact le_trans hbase hbound

/-! ## 4. Single-Step & Iterated Modulus Cuts (`Proposition 2.1`) -/

/-- Single-step `a → a₀` cut on `clIdealStepMeas n a x u z_lo z_hi h_lim s_cap`:
    given `hFourier`, whenever `n = k + m`, `h_lim ≤ k`, `2000 ≤ k`, `3^a ≤ 2^k < 2 * 3^a`,
    and `(501 * k + 999) / 1000 ≤ a₀ ≤ a`, the `L¹` distance between `clIdealStepMeas n a`
    and its `3^a₀`-uniform lift is at most `C_step / k^4`. -/
theorem cl_ideal_step_single_cut (hFourier : ClAllOrdersTaggedFourierDecay) :
    ∃ C_step : ℝ, 0 < C_step ∧
      ∀ (n k a a₀ h_lim s_cap : ℕ) (x u z_lo z_hi : ℝ),
        k ≤ n → h_lim ≤ k → 2000 ≤ k →
        (501 * k + 999) / 1000 ≤ a₀ → a₀ ≤ a →
        3 ^ a ≤ 2 ^ k → 2 ^ k < 2 * 3 ^ a →
        ∑ v : Fin (3 ^ a),
          |clIdealStepMeas n a x u z_lo z_hi h_lim s_cap v -
            unifLift (3 ^ a₀) (3 ^ a) (clIdealStepMeas n a x u z_lo z_hi h_lim s_cap) v| ≤
          C_step / (k : ℝ) ^ 4 := by
  classical
  obtain ⟨C_f, hCf_nn, hCf⟩ := cl_single_cut_l1_bound hFourier 10
  refine ⟨C_f * (2000 : ℝ) ^ 10 * 2 + 2 * (1000 / 34 : ℝ) + 2 * (24 * 10 ^ 28 : ℝ) + 1,
    by positivity, ?_⟩
  intro n k a a₀ h_lim s_cap x u z_lo z_hi hkn hhl hk2000 ha₀_lo ha₀_hi h3a_lo h3a_hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  set s_max : ℕ := 1001 * k / 2000
  set gap : ℕ := k / 2000
  have hgap_pos : 1 ≤ gap := by omega
  have hs_gap : s_max + gap ≤ a₀ := by omega
  have h3a_pos : 0 < 3 ^ a := by positivity
  have h3a₀_pos : 0 < 3 ^ a₀ := by positivity
  have hdvd : 3 ^ a₀ ∣ 3 ^ a := Nat.pow_dvd_pow 3 ha₀_hi
  -- Define the newest-`k` predicate `R_new` and oldest-`m` tag predicate `P_old`:
  let R_new : (Fin k → Bool) → Prop := fun w_new =>
    clIdealBarrier u h_lim w_new ∧
    listOnes (List.ofFn w_new) ≤ s_max ∧
    (clWordAff (List.ofFn w_new)).2 ≤ 2 ^ k * k ^ 8
  let P_old : ℕ → ℕ → Prop := fun s A_old =>
    (∃ s_old : ℕ, A_old = 3 ^ s_old ∧ s + s_old ≤ s_cap) ∧
    z_lo * ((3 : ℝ) ^ s * (A_old : ℝ)) ≤ x * u * (2 : ℝ) ^ (k + m) ∧
    x * u * (2 : ℝ) ^ (k + m) ≤ z_hi * ((3 : ℝ) ^ s * (A_old : ℝ))
  let P_full : (Fin (k + m) → Bool) → Prop := fun w =>
    clIdealBarrier u h_lim w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ s_cap
  let P_trunc : (Fin (k + m) → Bool) → Prop := fun w =>
    R_new (fun i => w (Fin.castAdd m i)) ∧
    P_old (listOnes (List.ofFn (fun i => w (Fin.castAdd m i))))
      (clWordAff (List.ofFn (fun j => w (Fin.natAdd k j)))).1
  -- Show `P_full w ↔ P_trunc w` whenever `w_new` satisfies the two tail bounds `s_new ≤ s_max` and `B_new ≤ 2^k * k^8`!
  have hsplit_list : ∀ w : Fin (k + m) → Bool,
      List.ofFn w =
        List.ofFn (fun i : Fin k => w (Fin.castAdd m i)) ++
        List.ofFn (fun j : Fin m => w (Fin.natAdd k j)) := by
    intro w
    apply List.ext_get (by simp)
    intro i h1 h2
    simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hi
    · rfl
    · congr 1; ext; simp; omega
  have hbar_iff : ∀ w : Fin (k + m) → Bool,
      clIdealBarrier u h_lim w ↔ clIdealBarrier u h_lim (fun i : Fin k => w (Fin.castAdd m i)) := by
    intro w
    unfold clIdealBarrier
    have hmin1 : min h_lim (k + m) = h_lim := min_eq_left (by omega)
    have hmin2 : min h_lim k = h_lim := min_eq_left hhl
    rw [hmin1, hmin2]
    refine forall_congr' (fun i => forall_congr' (fun _ => forall_congr' (fun hi => ?_)))
    rw [hsplit_list w, List.take_append_of_le_length (by simp; omega)]
  have hones_add : ∀ w : Fin (k + m) → Bool,
      listOnes (List.ofFn w) =
        listOnes (List.ofFn (fun i : Fin k => w (Fin.castAdd m i))) +
        listOnes (List.ofFn (fun j : Fin m => w (Fin.natAdd k j))) := by
    intro w
    rw [hsplit_list w]; unfold listOnes; exact List.count_append
  have hband_iff : ∀ w : Fin (k + m) → Bool,
      (clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ s_cap) ↔
      P_old (listOnes (List.ofFn (fun i => w (Fin.castAdd m i))))
        (clWordAff (List.ofFn (fun j => w (Fin.natAdd k j)))).1 := by
    intro w
    set s1 := listOnes (List.ofFn (fun i : Fin k => w (Fin.castAdd m i)))
    set s2 := listOnes (List.ofFn (fun j : Fin m => w (Fin.natAdd k j)))
    have hA2 : (clWordAff (List.ofFn (fun j : Fin m => w (Fin.natAdd k j)))).1 = 3 ^ s2 :=
      clWordAff_A_eq_pow_three _
    have hpow : (3 : ℝ) ^ (s1 + s2) = (3 : ℝ) ^ s1 * ((3 ^ s2 : ℕ) : ℝ) := by
      push_cast; rw [pow_add]
    unfold clIdealBand P_old
    rw [hones_add w, hA2, hpow]
    constructor
    · rintro ⟨⟨h1, h2⟩, hcap⟩
      exact ⟨⟨s2, rfl, hcap⟩, h1, h2⟩
    · rintro ⟨⟨s2', hs2', hcap⟩, h1, h2⟩
      have heq : s2 = s2' := Nat.pow_right_injective (by norm_num : 2 ≤ 3) hs2'
      subst heq
      exact ⟨⟨h1, h2⟩, hcap⟩
  -- Truncation `L¹` bound: `‖f_full - f_trunc‖₁ ≤ Pr(s_new > s_max) + Pr(B_new > 2^k * k^8)`!
  set f_full := clIdealStepMeas (k + m) a x u z_lo z_hi h_lim s_cap
  set f_trunc := clWordResMeas (k + m) (3 ^ a) h3a_pos P_trunc
  have htrunc_l1 :
      ∑ v : Fin (3 ^ a), |f_full v - f_trunc v| ≤
        (1000 / 34 : ℝ) / (k : ℝ) ^ 4 + (24 * 10 ^ 28 : ℝ) / (k : ℝ) ^ 4 := by
    have hstep := clWordResMeas_l1_sub_le (k + m) (3 ^ a) h3a_pos P_full P_trunc
    -- Bound the indicator of `¬(P_full w ↔ P_trunc w)` by the two newest-`k` bad events!
    have hpt : ∀ w : Fin (k + m) → Bool,
        (if ¬ (P_full w ↔ P_trunc w) then (1 : ℝ) else 0) ≤
          (if 1001 * k ≤ 2000 * listOnes (List.ofFn (fun i : Fin k => w (Fin.castAdd m i))) then (1 : ℝ) else 0) +
          (if 2 ^ k * k ^ 8 < (clWordAff (List.ofFn (fun i : Fin k => w (Fin.castAdd m i)))).2 then (1 : ℝ) else 0) := by
      intro w
      by_cases h1 : listOnes (List.ofFn (fun i : Fin k => w (Fin.castAdd m i))) ≤ s_max
      · by_cases h2 : (clWordAff (List.ofFn (fun i : Fin k => w (Fin.castAdd m i)))).2 ≤ 2 ^ k * k ^ 8
        · have heqv : P_full w ↔ P_trunc w := by
            dsimp only [P_full, P_trunc, R_new]
            rw [hbar_iff w, and_assoc, hband_iff w]
            tauto
          simp [heqv]; positivity
        · have h2' : 2 ^ k * k ^ 8 < (clWordAff (List.ofFn (fun i : Fin k => w (Fin.castAdd m i)))).2 := by omega
          simp only [h2', ↓reduceIte]
          split_ifs <;> linarith
      · have h1' : 1001 * k ≤ 2000 * listOnes (List.ofFn (fun i : Fin k => w (Fin.castAdd m i))) := by omega
        simp only [h1', ↓reduceIte]
        split_ifs <;> linarith
    -- Marginalize `clWordExpect (k + m)` of a function depending only on the first `k` bits to `clWordExpect k`!
    have hmarg : ∀ g : (Fin k → Bool) → ℝ,
        clWordExpect (k + m) (fun w => g (fun i : Fin k => w (Fin.castAdd m i))) =
          clWordExpect k g := by
      intro g
      let e : (Fin (k + m) → Bool) ≃ (Fin k → Bool) × (Fin m → Bool) :=
        { toFun := fun w => (fun i => w (Fin.castAdd m i), fun j => w (Fin.natAdd k j))
          invFun := fun p => Fin.append p.1 p.2
          left_inv := fun w => by
            funext t
            dsimp only
            by_cases ht : t.1 < k
            · have heq : t = Fin.castAdd m ⟨t.1, ht⟩ := Fin.ext rfl
              conv_lhs => rw [heq]
              rw [Fin.append_left]
              exact congrArg w heq.symm
            · have heq : t = Fin.natAdd k ⟨t.1 - k, by omega⟩ := Fin.ext (by simp; omega)
              conv_lhs => rw [heq]
              rw [Fin.append_right]
              congr 1; exact heq.symm
          right_inv := fun ⟨w₁, w₂⟩ => by ext i <;> simp [Fin.append_left, Fin.append_right] }
      unfold clWordExpect
      rw [Fintype.sum_equiv e (fun w => g (fun i => w (Fin.castAdd m i))) (fun p => g p.1) (fun _ => rfl),
        Fintype.sum_prod_type]
      dsimp only
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, pow_add]
      push_cast
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]
    -- Bound the offset tail `Pr(B_new > 2^k * k^8) ≤ (1000 / 34) / k^4` via Markov on `cl_offset_half_moment_le k`:
    have hB_tail :
        clWordExpect k (fun w => if 2 ^ k * k ^ 8 < (clWordAff (List.ofFn w)).2 then (1 : ℝ) else 0) ≤
          (1000 / 34 : ℝ) / (k : ℝ) ^ 4 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hptB : ∀ w : Fin k → Bool,
          (if 2 ^ k * k ^ 8 < (clWordAff (List.ofFn w)).2 then (1 : ℝ) else 0) ≤
            (1 / (k : ℝ) ^ 4) * Real.sqrt (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k) := by
        intro w
        split_ifs with h
        · have hR : (k : ℝ) ^ 8 ≤ ((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k := by
            rw [le_div_iff₀ (by positivity)]
            have hN : (2 : ℝ) ^ k * (k : ℝ) ^ 8 < ((clWordAff (List.ofFn w)).2 : ℝ) := by exact_mod_cast h
            linarith
          have hsq : (k : ℝ) ^ 4 ≤ Real.sqrt (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k) := by
            have h1 : Real.sqrt ((k : ℝ) ^ 8) = (k : ℝ) ^ 4 := by
              rw [show (k : ℝ) ^ 8 = ((k : ℝ) ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
            rw [← h1]
            exact Real.sqrt_le_sqrt hR
          rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
          exact hsq
        · positivity
      calc
        clWordExpect k (fun w => if 2 ^ k * k ^ 8 < (clWordAff (List.ofFn w)).2 then (1 : ℝ) else 0)
            ≤ clWordExpect k (fun w => (1 / (k : ℝ) ^ 4) *
                Real.sqrt (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k)) := by
              unfold clWordExpect
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hptB w)) (by positivity)
        _ = (1 / (k : ℝ) ^ 4) * clWordExpect k (fun w => Real.sqrt (((clWordAff (List.ofFn w)).2 : ℝ) / (2 : ℝ) ^ k)) := by
              unfold clWordExpect; rw [← Finset.mul_sum]; ring
        _ ≤ (1 / (k : ℝ) ^ 4) * (1000 / 34 : ℝ) :=
              mul_le_mul_of_nonneg_left (cl_offset_half_moment_le k) (by positivity)
        _ = (1000 / 34 : ℝ) / (k : ℝ) ^ 4 := by ring
    have hs_tail :
        clWordExpect k (fun w => if 1001 * k ≤ 2000 * listOnes (List.ofFn w) then (1 : ℝ) else 0) ≤
          (24 * 10 ^ 28 : ℝ) / (k : ℝ) ^ 4 :=
      le_trans (cl_ones_upper_tail_le k) (cl_ones_upper_tail_poly_le k (by omega))
    calc
      ∑ v : Fin (3 ^ a), |f_full v - f_trunc v|
          ≤ clWordExpect (k + m) (fun w => if ¬ (P_full w ↔ P_trunc w) then (1 : ℝ) else 0) := hstep
      _ ≤ clWordExpect (k + m) (fun w =>
            (if 1001 * k ≤ 2000 * listOnes (List.ofFn (fun i : Fin k => w (Fin.castAdd m i))) then (1 : ℝ) else 0) +
            (if 2 ^ k * k ^ 8 < (clWordAff (List.ofFn (fun i : Fin k => w (Fin.castAdd m i)))).2 then (1 : ℝ) else 0)) := by
            unfold clWordExpect
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hpt w)) (by positivity)
      _ = clWordExpect (k + m) (fun w => if 1001 * k ≤ 2000 * listOnes (List.ofFn (fun i : Fin k => w (Fin.castAdd m i))) then (1 : ℝ) else 0) +
          clWordExpect (k + m) (fun w => if 2 ^ k * k ^ 8 < (clWordAff (List.ofFn (fun i : Fin k => w (Fin.castAdd m i)))).2 then (1 : ℝ) else 0) := by
            unfold clWordExpect; rw [Finset.sum_add_distrib, mul_add]
      _ = clWordExpect k (fun w => if 1001 * k ≤ 2000 * listOnes (List.ofFn w) then (1 : ℝ) else 0) +
          clWordExpect k (fun w => if 2 ^ k * k ^ 8 < (clWordAff (List.ofFn w)).2 then (1 : ℝ) else 0) := by
            rw [hmarg (fun w => if 1001 * k ≤ 2000 * listOnes (List.ofFn w) then (1 : ℝ) else 0),
                hmarg (fun w => if 2 ^ k * k ^ 8 < (clWordAff (List.ofFn w)).2 then (1 : ℝ) else 0)]
      _ ≤ (1000 / 34 : ℝ) / (k : ℝ) ^ 4 + (24 * 10 ^ 28 : ℝ) / (k : ℝ) ^ 4 := by linarith
  -- Apply `cl_single_cut_l1_bound` to `f_trunc = clCutMeasure k m (3^a) _ R_new G_old`:
  have hf_trunc_eq : f_trunc =
      clCutMeasure k m (3 ^ a) h3a_pos R_new (fun s A_old => if P_old s A_old then (1 : ℝ) else 0) := by
    funext v
    exact clWordResMeas_eq_clCutMeasure k m (3 ^ a) h3a_pos R_new P_old v
  have hcut := hCf k m a a₀ s_max gap R_new
    (fun s A_old => if P_old s A_old then (1 : ℝ) else 0)
    hgap_pos hs_gap ha₀_hi h3a_lo h3a_hi
    (fun _ h => h.2.1) (fun _ h => h.2.2)
    (fun s D => by split_ifs <;> norm_num)
  rw [← hf_trunc_eq] at hcut
  -- Bound `(C_f / (1 + gap)^10) * √((2 * k^8 + 1) * (s_max + 1)) ≤ (C_f * 2000^10 * 2) / k^4`:
  have hcut_simp :
      (C_f / (1 + (gap : ℝ)) ^ 10) * Real.sqrt ((2 * (k : ℝ) ^ 8 + 1) * ((s_max : ℝ) + 1)) ≤
        (C_f * (2000 : ℝ) ^ 10 * 2) / (k : ℝ) ^ 4 := by
    have hk_ge2 : (2000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2000
    have hgap_ge : (k : ℝ) / 2000 ≤ 1 + (gap : ℝ) := by
      have h1 : k ≤ 2000 * (k / 2000 + 1) := by omega
      have h1R : (k : ℝ) ≤ 2000 * ((gap : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have hpow10 : ((k : ℝ) / 2000) ^ 10 ≤ (1 + (gap : ℝ)) ^ 10 :=
      pow_le_pow_left₀ (by positivity) hgap_ge 10
    have hsqrt_le : Real.sqrt ((2 * (k : ℝ) ^ 8 + 1) * ((s_max : ℝ) + 1)) ≤ 2 * (k : ℝ) ^ 5 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hs_le : (s_max : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by omega : s_max ≤ k)
      have h1 : (2 * (k : ℝ) ^ 8 + 1) ≤ 3 * (k : ℝ) ^ 8 := by
        have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ (by linarith)
        linarith
      have h2 : ((s_max : ℝ) + 1) ≤ (4 / 3 : ℝ) * (k : ℝ) ^ 2 := by
        nlinarith [hk_ge2, hs_le]
      nlinarith [h1, h2]
    calc
      (C_f / (1 + (gap : ℝ)) ^ 10) * Real.sqrt ((2 * (k : ℝ) ^ 8 + 1) * ((s_max : ℝ) + 1))
          ≤ (C_f / ((k : ℝ) / 2000) ^ 10) * (2 * (k : ℝ) ^ 5) :=
            mul_le_mul (div_le_div_of_nonneg_left hCf_nn (by positivity) hpow10) hsqrt_le
              (Real.sqrt_nonneg _) (by positivity)
      _ = (C_f * (2000 : ℝ) ^ 10 * 2) / (k : ℝ) ^ 5 := by
            have hk_ne : (k : ℝ) ≠ 0 := by linarith
            field_simp [hk_ne]
      _ ≤ (C_f * (2000 : ℝ) ^ 10 * 2) / (k : ℝ) ^ 4 := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
            calc (k : ℝ) ^ 4 = (k : ℝ) ^ 4 * 1 := (mul_one _).symm
              _ ≤ (k : ℝ) ^ 4 * (k : ℝ) := mul_le_mul_of_nonneg_left hk1 (by positivity)
              _ = (k : ℝ) ^ 5 := by ring
  -- Triangle inequality: `‖f_full - L f_full‖₁ ≤ ‖f_full - f_trunc‖₁ + ‖f_trunc - L f_trunc‖₁ + ‖L(f_trunc - f_full)‖₁`!
  have htri :
      ∑ v : Fin (3 ^ a), |f_full v - unifLift (3 ^ a₀) (3 ^ a) f_full v| ≤
        2 * (∑ v : Fin (3 ^ a), |f_full v - f_trunc v|) +
        ∑ v : Fin (3 ^ a), |f_trunc v - unifLift (3 ^ a₀) (3 ^ a) f_trunc v| := by
    have h1 : ∀ v : Fin (3 ^ a),
        |f_full v - unifLift (3 ^ a₀) (3 ^ a) f_full v| ≤
          |f_full v - f_trunc v| + |f_trunc v - unifLift (3 ^ a₀) (3 ^ a) f_trunc v| +
          |unifLift (3 ^ a₀) (3 ^ a) (fun w => f_trunc w - f_full w) v| := by
      intro v
      rw [unifLift_sub]
      have hsplit : f_full v - unifLift (3 ^ a₀) (3 ^ a) f_full v =
          (f_full v - f_trunc v) + (f_trunc v - unifLift (3 ^ a₀) (3 ^ a) f_trunc v) +
          (unifLift (3 ^ a₀) (3 ^ a) f_trunc v - unifLift (3 ^ a₀) (3 ^ a) f_full v) := by ring
      rw [hsplit]
      exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (3 ^ a)))) (fun v _ => h1 v)
    simp only [Finset.sum_add_distrib] at hsum1
    have hlift_bd := unifLift_l1_le (3 ^ a₀) (3 ^ a) h3a₀_pos hdvd (fun w => f_trunc w - f_full w)
    have hsym : ∑ v : Fin (3 ^ a), |f_trunc v - f_full v| = ∑ v : Fin (3 ^ a), |f_full v - f_trunc v| :=
      Finset.sum_congr rfl (fun v _ => abs_sub_comm _ _)
    linarith
  have hfinal :
      2 * ((1000 / 34 : ℝ) / (k : ℝ) ^ 4 + (24 * 10 ^ 28 : ℝ) / (k : ℝ) ^ 4) +
        (C_f * (2000 : ℝ) ^ 10 * 2) / (k : ℝ) ^ 4 ≤
      (C_f * (2000 : ℝ) ^ 10 * 2 + 2 * (1000 / 34 : ℝ) + 2 * (24 * 10 ^ 28 : ℝ) + 1) / (k : ℝ) ^ 4 := by
    have hk4 : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
    rw [← add_div, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ hk4.le
    linarith
  linarith [htri, htrunc_l1, hcut, hcut_simp, hfinal]

/-- **Iterated Modulus-Cut Theorem (`Proposition 2.1` core):**
    By strong induction on `a` down to `a_*` under the cutoff hypothesis `2000 ≤ a_*`, deriving
    strict decrease `e = (501 * k + 999) / 1000 < a` directly from `3^100 < 2^159` and `2000 ≤ k`
    (where `k = Nat.clog 2 (3^a)`; `ClassicalStage12.cl_cut_contraction_all_ge_13` is a separate
    auxiliary census result not used in this proof), replacing `clIdealStepMeas n a` by its
    `3^a_*`-uniform lift incurs `L¹` error at most `(a - a_*) * C_step / a_*^4`. -/
theorem cl_ideal_step_iterated_cut (hFourier : ClAllOrdersTaggedFourierDecay) :
    ∃ C_step : ℝ, 0 < C_step ∧
      ∀ (n a a_star h_lim s_cap : ℕ) (x u z_lo z_hi : ℝ),
        2000 ≤ a_star → a_star ≤ a →
        3 ^ a ≤ 2 ^ n → h_lim ≤ a_star →
        ∑ v : Fin (3 ^ a),
          |clIdealStepMeas n a x u z_lo z_hi h_lim s_cap v -
            unifLift (3 ^ a_star) (3 ^ a) (clIdealStepMeas n a x u z_lo z_hi h_lim s_cap) v| ≤
          ((a - a_star : ℕ) : ℝ) * C_step / (a_star : ℝ) ^ 4 := by
  obtain ⟨C_step, hCs_pos, hsingle⟩ := cl_ideal_step_single_cut hFourier
  refine ⟨C_step, hCs_pos, ?_⟩
  intro n a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro a_star h_lim s_cap x u z_lo z_hi ha_star hle h3a_n hhl
    by_cases heq : a = a_star
    · subst heq
      have hself : ∀ v : Fin (3 ^ a),
          unifLift (3 ^ a) (3 ^ a) (clIdealStepMeas n a x u z_lo z_hi h_lim s_cap) v =
            clIdealStepMeas n a x u z_lo z_hi h_lim s_cap v := by
        intro v
        unfold unifLift
        have hdiv1 : ((3 ^ a : ℕ) : ℝ) / ((3 ^ a : ℕ) : ℝ) = 1 :=
          div_self (by positivity)
        rw [hdiv1, one_mul]
        have hf : Finset.univ.filter (fun w : Fin (3 ^ a) => w.1 % 3 ^ a = v.1 % 3 ^ a) = {v} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [Nat.mod_eq_of_lt w.2, Nat.mod_eq_of_lt v.2, Fin.ext_iff]
        rw [hf, Finset.sum_singleton]
      simp [hself]
    · have hlt : a_star < a := lt_of_le_of_ne hle (Ne.symm heq)
      -- Define `k := Nat.clog 2 (3 ^ a)` so `3^a ≤ 2^k < 2 * 3^a`!
      set k : ℕ := Nat.clog 2 (3 ^ a)
      have h3a_le_2k : 3 ^ a ≤ 2 ^ k := Nat.le_pow_clog (by norm_num : 1 < 2) (3 ^ a)
      have h2k_lt : 2 ^ k < 2 * 3 ^ a := by
        have hk_pos : 0 < k := by
          by_contra h0; push_neg at h0; interval_cases k
          have h1 : 3 ^ 1 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hprev : 2 ^ (k - 1) < 3 ^ a := by
          have := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2)
            (show 1 < 3 ^ a from lt_of_lt_of_le (by norm_num : 1 < 3 ^ 1)
              (Nat.pow_le_pow_right (by norm_num) (by omega)))
          exact this
        have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ, mul_comm]
        omega
      have hk_ge_a : a ≤ k := by
        by_contra hlt_k; push_neg at hlt_k
        have h1 : 2 ^ k < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) hlt_k
        have h2 : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by norm_num) a
        omega
      have hk_le_n : k ≤ n := Nat.clog_le_of_le_pow h3a_n
      have hk_ge_2000 : 2000 ≤ k := by omega
      -- Define `a_next := max a_star ((501 * k + 999) / 1000)` and prove `a_next < a` using `3^100 < 2^159`!
      set e : ℕ := (501 * k + 999) / 1000
      set a_next : ℕ := max a_star e
      have he_lt_a : e < a := by
        have h3_100 : 3 ^ 100 < 2 ^ 159 := by decide
        have hexp : 159 * e < 100 * (k - 1) := by omega
        have hpow100 : (3 ^ e) ^ 100 < (2 ^ (k - 1)) ^ 100 := by
          calc
            (3 ^ e) ^ 100 = (3 ^ 100) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ < (2 ^ 159) ^ e := Nat.pow_lt_pow_left h3_100 (by omega)
            _ = 2 ^ (159 * e) := by rw [← pow_mul]
            _ < 2 ^ (100 * (k - 1)) := Nat.pow_lt_pow_right (by norm_num) hexp
            _ = (2 ^ (k - 1)) ^ 100 := by rw [mul_comm, pow_mul]
        have h3e_lt : 3 ^ e < 2 ^ (k - 1) := lt_of_pow_lt_pow_left₀ 100 (Nat.zero_le _) hpow100
        have h2km1_lt : 2 ^ (k - 1) < 3 ^ a :=
          Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2)
            (lt_of_lt_of_le (by norm_num : 1 < 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        have h3e_lt_3a : 3 ^ e < 3 ^ a := lt_trans h3e_lt h2km1_lt
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp h3e_lt_3a
      have ha_next_lt : a_next < a := max_lt hlt he_lt_a
      have ha_star_le_next : a_star ≤ a_next := le_max_left _ _
      have h3next_n : 3 ^ a_next ≤ 2 ^ n :=
        le_trans (Nat.pow_le_pow_right (by norm_num) ha_next_lt.le) h3a_n
      -- Step 1: single cut `a → a_next`:
      have hstep1 := hsingle n k a a_next h_lim s_cap x u z_lo z_hi
        hk_le_n (by omega) hk_ge_2000 (le_max_right _ _) ha_next_lt.le h3a_le_2k h2k_lt
      have hk4_le : C_step / (k : ℝ) ^ 4 ≤ C_step / (a_star : ℝ) ^ 4 := by
        apply div_le_div_of_nonneg_left hCs_pos.le (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : a_star ≤ k)) 4
      -- Step 2: inductive hypothesis on `a_next → a_star` lifted back to `Fin (3^a)`!
      have hih := ih a_next ha_next_lt a_star h_lim s_cap x u z_lo z_hi
        ha_star ha_star_le_next h3next_n hhl
      -- Express `‖unifLift (3^a_next) (3^a) f - unifLift (3^a_star) (3^a) f‖₁` via `unifLift_l1_eq_projMod`!
      set f := clIdealStepMeas n a x u z_lo z_hi h_lim s_cap
      set g := unifLift (3 ^ a_next) (3 ^ a) f
      have hg_inv : ∀ v : Fin (3 ^ a), unifLift (3 ^ a_next) (3 ^ a) g v = g v := fun v =>
        unifLift_comp (3 ^ a_next) (3 ^ a_next) (3 ^ a) (by positivity) (by positivity)
          dvd_rfl (Nat.pow_dvd_pow 3 ha_next_lt.le) f v
      have hg_proj : projMod (3 ^ a_next) (3 ^ a) g =
          clIdealStepMeas n a_next x u z_lo z_hi h_lim s_cap := by
        funext r
        have hproj_g : projMod (3 ^ a_next) (3 ^ a) g r = projMod (3 ^ a_next) (3 ^ a) f r := by
          have hdiv : 3 ^ a / 3 ^ a_next = 3 ^ (a - a_next) := by
            rw [← Nat.pow_sub_mul_pow 3 ha_next_lt.le, Nat.mul_div_cancel _ (by positivity)]
          have hcard : (Finset.univ.filter (fun v : Fin (3 ^ a) => v.1 % 3 ^ a_next = r.1)).card =
              3 ^ (a - a_next) := by
            have hsp : 3 ^ a = 3 ^ a_next * 3 ^ (a - a_next) := by
              rw [← pow_add, Nat.add_sub_of_le ha_next_lt.le]
            let eF : Fin (3 ^ (a - a_next)) ≃ {v : Fin (3 ^ a) // v.1 % 3 ^ a_next = r.1} :=
              { toFun := fun t =>
                  ⟨⟨t.1 * 3 ^ a_next + r.1, by
                    have ht : t.1 + 1 ≤ 3 ^ (a - a_next) := t.2
                    have hr : r.1 < 3 ^ a_next := r.2
                    nlinarith [hsp]⟩, by
                      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]⟩
                invFun := fun v =>
                  ⟨v.1.1 / 3 ^ a_next, (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by nlinarith [v.1.2, hsp])⟩
                left_inv := fun t => Fin.ext (by
                  dsimp; rw [mul_comm t.1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt r.2, add_zero])
                right_inv := fun v => Subtype.ext (Fin.ext (by
                  dsimp
                  have hdm := Nat.div_add_mod v.1.1 (3 ^ a_next)
                  have hv : v.1.1 % 3 ^ a_next = r.1 := v.2
                  nlinarith)) }
            rw [← Fintype.card_subtype, ← Fintype.card_congr eF, Fintype.card_fin]
          unfold projMod
          have hterm : ∀ v ∈ Finset.univ.filter (fun v : Fin (3 ^ a) => v.1 % 3 ^ a_next = r.1),
              g v = (1 / ((3 ^ (a - a_next) : ℕ) : ℝ)) * projMod (3 ^ a_next) (3 ^ a) f r := by
            intro v hv
            have hm : v.1 % 3 ^ a_next = r.1 := (Finset.mem_filter.mp hv).2
            dsimp only [g]
            rw [unifLift_eq_projMod (3 ^ a_next) (3 ^ a) (by positivity) f v]
            have hfrac : ((3 ^ a_next : ℕ) : ℝ) / ((3 ^ a : ℕ) : ℝ) =
                1 / ((3 ^ (a - a_next) : ℕ) : ℝ) := by
              have hsp : 3 ^ a = 3 ^ (a - a_next) * 3 ^ a_next := by
                rw [← pow_add, Nat.sub_add_cancel ha_next_lt.le]
              rw [hsp]; push_cast
              have h1 : (3 : ℝ) ^ (a - a_next) ≠ 0 := by positivity
              have h2 : (3 : ℝ) ^ a_next ≠ 0 := by positivity
              field_simp [h1, h2]
            rw [hfrac]
            congr 2; exact Fin.ext hm
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
          have hne : ((3 ^ (a - a_next) : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne]
          rfl
        rw [hproj_g]
        exact projMod_clWordResMeas n a_next a ha_next_lt.le _ r
      have hg_lift_star : unifLift (3 ^ a_star) (3 ^ a) g = unifLift (3 ^ a_star) (3 ^ a) f := by
        funext v
        exact unifLift_comp (3 ^ a_star) (3 ^ a_next) (3 ^ a) (by positivity) (by positivity)
          (Nat.pow_dvd_pow 3 ha_star_le_next) (Nat.pow_dvd_pow 3 ha_next_lt.le) f v
      have hstep2 :
          ∑ v : Fin (3 ^ a), |g v - unifLift (3 ^ a_star) (3 ^ a) f v| ≤
            ((a_next - a_star : ℕ) : ℝ) * C_step / (a_star : ℝ) ^ 4 := by
        rw [← hg_lift_star,
          unifLift_l1_eq_projMod (3 ^ a_star) (3 ^ a_next) (3 ^ a) (by positivity) (by positivity)
            (Nat.pow_dvd_pow 3 ha_star_le_next) (Nat.pow_dvd_pow 3 ha_next_lt.le) g hg_inv,
          hg_proj]
        exact hih
      -- Combine by triangle inequality: `1 + (a_next - a_star) ≤ a - a_star`!
      have htri :
          ∑ v : Fin (3 ^ a), |f v - unifLift (3 ^ a_star) (3 ^ a) f v| ≤
            (∑ v : Fin (3 ^ a), |f v - g v|) +
            ∑ v : Fin (3 ^ a), |g v - unifLift (3 ^ a_star) (3 ^ a) f v| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun v _ => by
          have : f v - unifLift (3 ^ a_star) (3 ^ a) f v =
              (f v - g v) + (g v - unifLift (3 ^ a_star) (3 ^ a) f v) := by ring
          rw [this]; exact abs_add_le _ _)
      have hnat : ((a_next - a_star : ℕ) : ℝ) + 1 ≤ ((a - a_star : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a_next - a_star + 1 ≤ a - a_star)
      have hcomb :
          C_step / (a_star : ℝ) ^ 4 + ((a_next - a_star : ℕ) : ℝ) * C_step / (a_star : ℝ) ^ 4 ≤
            ((a - a_star : ℕ) : ℝ) * C_step / (a_star : ℝ) ^ 4 := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [hnat, hCs_pos]
      linarith [htri, hstep1, hk4_le, hstep2, hcomb]

/-- **Proposition 2.1 (Full Ideal `n`-Step Elimination on `Fin (3^K)`):**
    Conditional on `hFourier : ClAllOrdersTaggedFourierDecay`, for every `n ≤ K` with
    `a_init := (501 * n + 999) / 1000`, `2000 ≤ a_star ≤ a_init`, `3^a_init ≤ 2^n`, and
    `h_lim ≤ a_star`, replacing the FULL untruncated `n`-step ideal measure
    `clIdealStepMeas n K x u z_lo z_hi n n` by the uniform lift of its `3^a_star`-marginal
    incurs `L¹` error at most
    `((a_init - a_star) * C_step) / a_star^4 + 2 * (24 * 10^28) / n^4 + 2 * (√2 * (966/1000)^h_lim / (34/1000))`! -/
theorem cl_prop21_iterated_cut (hFourier : ClAllOrdersTaggedFourierDecay) :
    ∃ C_step : ℝ, 0 < C_step ∧
      ∀ (n K a_star h_lim : ℕ) (x u z_lo z_hi : ℝ),
        1 / 2 ≤ u → 1 ≤ n → n ≤ K →
        let a_init := (501 * n + 999) / 1000
        2000 ≤ a_star → a_star ≤ a_init → a_init ≤ K →
        3 ^ a_init ≤ 2 ^ n → h_lim ≤ a_star →
        ∑ v : Fin (3 ^ K),
          |clIdealStepMeas n K x u z_lo z_hi n n v -
            unifLift (3 ^ a_star) (3 ^ K) (clIdealStepMeas n K x u z_lo z_hi n n) v| ≤
          ((a_init - a_star : ℕ) : ℝ) * C_step / (a_star : ℝ) ^ 4 +
            2 * ((24 * 10 ^ 28 : ℝ) / (n : ℝ) ^ 4 +
              Real.sqrt 2 * (1000 / 34 : ℝ) * (966 / 1000 : ℝ) ^ h_lim) := by
  classical
  obtain ⟨C_step, hCs_pos, hiter⟩ := cl_ideal_step_iterated_cut hFourier
  refine ⟨C_step, hCs_pos, ?_⟩
  intro n K a_star h_lim x u z_lo z_hi hu hn1 hnK a_init ha_star ha_le haK h3init hhl
  set f_full := clIdealStepMeas n K x u z_lo z_hi n n
  set f_trim := clIdealStepMeas n K x u z_lo z_hi h_lim a_init
  -- Step 1: Trimming `n → h_lim` (barrier) and `n → a_init` (ones cap) costs `≤ ones_tail + barrier_tail`!
  have htrim_l1 :
      ∑ v : Fin (3 ^ K), |f_full v - f_trim v| ≤
        (24 * 10 ^ 28 : ℝ) / (n : ℝ) ^ 4 +
          Real.sqrt 2 * (1000 / 34 : ℝ) * (966 / 1000 : ℝ) ^ h_lim := by
    have hstep := clWordResMeas_l1_sub_le n (3 ^ K) (by positivity)
      (fun w => clIdealBarrier u n w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ n)
      (fun w => clIdealBarrier u h_lim w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ a_init)
    have hpt : ∀ w : Fin n → Bool,
        (if ¬ ((clIdealBarrier u n w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ n) ↔
               (clIdealBarrier u h_lim w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ a_init))
         then (1 : ℝ) else 0) ≤
        (if 1001 * n ≤ 2000 * listOnes (List.ofFn w) then (1 : ℝ) else 0) +
        ∑ i ∈ Finset.Ioc h_lim n,
          if 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 then (1 : ℝ) else 0 := by
      intro w
      by_cases h1 : listOnes (List.ofFn w) ≤ a_init
      · by_cases hbar : ∀ i ∈ Finset.Ioc h_lim n, (3 : ℝ) ^ listOnes ((List.ofFn w).take i) < u * (2 : ℝ) ^ i
        · have heqv :
              (clIdealBarrier u n w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ n) ↔
              (clIdealBarrier u h_lim w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ a_init) := by
            have hle_n : listOnes (List.ofFn w) ≤ n := by
              unfold listOnes
              exact le_trans (List.count_le_length) (by simp)
            constructor
            · rintro ⟨hb, hbd, _⟩
              refine ⟨?_, hbd, h1⟩
              intro i hi1 hi2
              exact hb i hi1 (by omega)
            · rintro ⟨hb, hbd, _⟩
              refine ⟨?_, hbd, hle_n⟩
              intro i hi1 hi2
              by_cases hih : i ≤ h_lim
              · exact hb i hi1 (by omega)
              · exact hbar i (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
          simp only [heqv, not_true_eq_false, ↓reduceIte]
          positivity
        · push_neg at hbar
          rcases hbar with ⟨i, hi_mem, hi_ge⟩
          have hi_nat : 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 := by
            rw [clWordAff_A_eq_pow_three]
            have hR : (2 : ℝ) ^ i ≤ 2 * (3 : ℝ) ^ listOnes ((List.ofFn w).take i) := by
              have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ i ≤ u * (2 : ℝ) ^ i :=
                mul_le_mul_of_nonneg_right hu (by positivity)
              linarith
            exact_mod_cast hR
          have hterm_ge1 :
              (1 : ℝ) ≤ ∑ j ∈ Finset.Ioc h_lim n,
                if 2 ^ j ≤ 2 * (clWordAff ((List.ofFn w).take j)).1 then (1 : ℝ) else 0 := by
            calc
              (1 : ℝ) = if 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 then (1 : ℝ) else 0 := by
                    simp [hi_nat]
              _ ≤ ∑ j ∈ Finset.Ioc h_lim n,
                    if 2 ^ j ≤ 2 * (clWordAff ((List.ofFn w).take j)).1 then (1 : ℝ) else 0 :=
                  Finset.single_le_sum
                    (f := fun j => if 2 ^ j ≤ 2 * (clWordAff ((List.ofFn w).take j)).1 then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) hi_mem
          have hnn : (0 : ℝ) ≤ if 1001 * n ≤ 2000 * listOnes (List.ofFn w) then (1 : ℝ) else 0 := by
            split_ifs <;> norm_num
          split_ifs <;> linarith
      · have h1' : 1001 * n ≤ 2000 * listOnes (List.ofFn w) := by omega
        simp only [h1', ↓reduceIte]
        have hnn : (0 : ℝ) ≤ ∑ i ∈ Finset.Ioc h_lim n,
            if 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 then (1 : ℝ) else 0 :=
          Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
        split_ifs <;> linarith
    -- Marginalize the prefix `i`-th barrier event `(List.ofFn w).take i` to `clWordExpect i`!
    have hbar_marg : ∀ i ∈ Finset.Ioc h_lim n,
        clWordExpect n (fun w => if 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 then (1 : ℝ) else 0) ≤
          Real.sqrt 2 * (966 / 1000 : ℝ) ^ i := by
      intro i hi
      have hin : i ≤ n := (Finset.mem_Ioc.mp hi).2
      have hsplit_eq : n = i + (n - i) := (Nat.add_sub_of_le hin).symm
      let e : (Fin n → Bool) ≃ (Fin i → Bool) × (Fin (n - i) → Bool) :=
        { toFun := fun w =>
            (fun j => w ⟨j.1, lt_of_lt_of_le j.2 hin⟩,
             fun j => w ⟨i + j.1, by omega⟩)
          invFun := fun p => fun t =>
            if ht : t.1 < i then p.1 ⟨t.1, ht⟩ else p.2 ⟨t.1 - i, by omega⟩
          left_inv := fun w => by
            funext t; by_cases ht : t.1 < i <;> simp [ht]
            congr 1; ext; dsimp; omega
          right_inv := fun ⟨w₁, w₂⟩ => by
            ext j
            · simp [j.2]
            · have : ¬ (i + j.1 < i) := by omega
              simp [this] }
      have htake : ∀ w : Fin n → Bool,
          (List.ofFn w).take i = List.ofFn (fun j : Fin i => w ⟨j.1, lt_of_lt_of_le j.2 hin⟩) := by
        intro w
        apply List.ext_get (by simp [hin])
        intro j h1 h2
        simp only [List.get_eq_getElem, List.getElem_take, List.getElem_ofFn]
      have heq :
          clWordExpect n (fun w => if 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 then (1 : ℝ) else 0) =
          clWordExpect i (fun w => if 2 ^ i ≤ 2 * (clWordAff (List.ofFn w)).1 then (1 : ℝ) else 0) := by
        unfold clWordExpect
        simp_rw [htake]
        rw [Fintype.sum_equiv e
          (fun w => if 2 ^ i ≤ 2 * (clWordAff (List.ofFn (fun j : Fin i => w ⟨j.1, lt_of_lt_of_le j.2 hin⟩))).1 then (1 : ℝ) else 0)
          (fun p => if 2 ^ i ≤ 2 * (clWordAff (List.ofFn p.1)).1 then (1 : ℝ) else 0)
          (fun _ => rfl), Fintype.sum_prod_type]
        dsimp only
        have hinner : ∀ x : Fin i → Bool,
            (∑ _y : Fin (n - i) → Bool,
              if 2 ^ i ≤ 2 * (clWordAff (List.ofFn x)).1 then (1 : ℝ) else 0) =
            ((2 ^ (n - i) : ℕ) : ℝ) *
              (if 2 ^ i ≤ 2 * (clWordAff (List.ofFn x)).1 then (1 : ℝ) else 0) := by
          intro x
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
        simp_rw [hinner]
        rw [← Finset.mul_sum, hsplit_eq, pow_add]
        push_cast
        have h2ni : (2 : ℝ) ^ (n - i) ≠ 0 := by positivity
        field_simp [h2ni]
        rw [Nat.add_sub_cancel_left]
      rw [heq]
      exact cl_barrier_tail_le i
    have hgeom_sum :
        ∑ i ∈ Finset.Ioc h_lim n, Real.sqrt 2 * (966 / 1000 : ℝ) ^ i ≤
          Real.sqrt 2 * (1000 / 34 : ℝ) * (966 / 1000 : ℝ) ^ h_lim := by
      rw [← Finset.mul_sum]
      have hsub : ∑ i ∈ Finset.Ioc h_lim n, (966 / 1000 : ℝ) ^ i ≤
          (966 / 1000 : ℝ) ^ h_lim * ∑ j ∈ Finset.range (n + 1), (966 / 1000 : ℝ) ^ j := by
        have hle_sum :
            ∑ i ∈ Finset.Ioc h_lim n, (966 / 1000 : ℝ) ^ i ≤
              ∑ j ∈ Finset.range (n + 1), (966 / 1000 : ℝ) ^ (h_lim + j) := by
          have hinj : (Finset.Ioc h_lim n).image (fun i => i - h_lim) ⊆ Finset.range (n + 1) := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
            have hi' := Finset.mem_Ioc.mp hi
            exact Finset.mem_range.mpr (by omega)
          calc
            ∑ i ∈ Finset.Ioc h_lim n, (966 / 1000 : ℝ) ^ i
                = ∑ i ∈ Finset.Ioc h_lim n, (966 / 1000 : ℝ) ^ (h_lim + (i - h_lim)) :=
                  Finset.sum_congr rfl (fun i hi => by
                    rw [Nat.add_sub_of_le (le_of_lt (Finset.mem_Ioc.mp hi).1)])
            _ = ∑ j ∈ (Finset.Ioc h_lim n).image (fun i => i - h_lim),
                  (966 / 1000 : ℝ) ^ (h_lim + j) := by
                  rw [Finset.sum_image]
                  intro a ha b hb hab
                  have ha' := Finset.mem_Ioc.mp ha
                  have hb' := Finset.mem_Ioc.mp hb
                  dsimp at hab; omega
            _ ≤ ∑ j ∈ Finset.range (n + 1), (966 / 1000 : ℝ) ^ (h_lim + j) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hinj (fun _ _ _ => by positivity)
        simpa [pow_add, ← Finset.mul_sum] using hle_sum
      have hgs := geom_sum_le_inv_sub (966 / 1000 : ℝ) (by norm_num) (by norm_num) (n + 1)
      have hinv : (1 : ℝ) / (1 - 966 / 1000 : ℝ) = 1000 / 34 := by norm_num
      rw [hinv] at hgs
      have h1 := mul_le_mul_of_nonneg_left hgs (pow_nonneg (by norm_num : (0 : ℝ) ≤ 966 / 1000) h_lim)
      have h2 := le_trans hsub h1
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 2)
      linarith
    have hs_tail := le_trans (cl_ones_upper_tail_le n) (cl_ones_upper_tail_poly_le n hn1)
    calc
      ∑ v : Fin (3 ^ K), |f_full v - f_trim v|
          ≤ clWordExpect n (fun w =>
              if ¬ ((clIdealBarrier u n w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ n) ↔
                    (clIdealBarrier u h_lim w ∧ clIdealBand x u z_lo z_hi w ∧ listOnes (List.ofFn w) ≤ a_init))
              then (1 : ℝ) else 0) := hstep
      _ ≤ clWordExpect n (fun w =>
            (if 1001 * n ≤ 2000 * listOnes (List.ofFn w) then (1 : ℝ) else 0) +
            ∑ i ∈ Finset.Ioc h_lim n,
              if 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 then (1 : ℝ) else 0) := by
            unfold clWordExpect
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hpt w)) (by positivity)
      _ = clWordExpect n (fun w => if 1001 * n ≤ 2000 * listOnes (List.ofFn w) then (1 : ℝ) else 0) +
          ∑ i ∈ Finset.Ioc h_lim n,
            clWordExpect n (fun w => if 2 ^ i ≤ 2 * (clWordAff ((List.ofFn w).take i)).1 then (1 : ℝ) else 0) := by
            unfold clWordExpect
            rw [Finset.sum_add_distrib, mul_add]
            congr 1
            rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ (24 * 10 ^ 28 : ℝ) / (n : ℝ) ^ 4 +
            ∑ i ∈ Finset.Ioc h_lim n, Real.sqrt 2 * (966 / 1000 : ℝ) ^ i :=
            add_le_add hs_tail (Finset.sum_le_sum hbar_marg)
      _ ≤ (24 * 10 ^ 28 : ℝ) / (n : ℝ) ^ 4 +
            Real.sqrt 2 * (1000 / 34 : ℝ) * (966 / 1000 : ℝ) ^ h_lim :=
            add_le_add le_rfl hgeom_sum
  -- Step 2: `f_trim` is ALREADY `3^a_init`-periodic (`unifLift_clWordResMeas_eq_self`), so its
  -- `L¹` distance on `Fin (3^K)` to `unifLift (3^a_star) (3^K) f_trim` equals the `L¹` distance
  -- on `Fin (3^a_init)` bounded by `hiter`!
  have htrim_inv : ∀ v : Fin (3 ^ K), unifLift (3 ^ a_init) (3 ^ K) f_trim v = f_trim v := fun v =>
    unifLift_clWordResMeas_eq_self n a_init K haK _ (fun _ h => h.2.2) v
  have htrim_cut :
      ∑ v : Fin (3 ^ K), |f_trim v - unifLift (3 ^ a_star) (3 ^ K) f_trim v| ≤
        ((a_init - a_star : ℕ) : ℝ) * C_step / (a_star : ℝ) ^ 4 := by
    rw [unifLift_l1_eq_projMod (3 ^ a_star) (3 ^ a_init) (3 ^ K) (by positivity) (by positivity)
      (Nat.pow_dvd_pow 3 ha_le) (Nat.pow_dvd_pow 3 haK) f_trim htrim_inv]
    have hproj : projMod (3 ^ a_init) (3 ^ K) f_trim =
        clIdealStepMeas n a_init x u z_lo z_hi h_lim a_init := by
      funext r; exact projMod_clWordResMeas n a_init K haK _ r
    rw [hproj]
    exact hiter n a_init a_star h_lim a_init x u z_lo z_hi ha_star ha_le h3init hhl
  -- Step 3: Triangle inequality + `unifLift_l1_le`:
  have htri :
      ∑ v : Fin (3 ^ K), |f_full v - unifLift (3 ^ a_star) (3 ^ K) f_full v| ≤
        2 * (∑ v : Fin (3 ^ K), |f_full v - f_trim v|) +
        ∑ v : Fin (3 ^ K), |f_trim v - unifLift (3 ^ a_star) (3 ^ K) f_trim v| := by
    have h1 : ∀ v : Fin (3 ^ K),
        |f_full v - unifLift (3 ^ a_star) (3 ^ K) f_full v| ≤
          |f_full v - f_trim v| + |f_trim v - unifLift (3 ^ a_star) (3 ^ K) f_trim v| +
          |unifLift (3 ^ a_star) (3 ^ K) (fun w => f_trim w - f_full w) v| := by
      intro v
      rw [unifLift_sub]
      have hsp : f_full v - unifLift (3 ^ a_star) (3 ^ K) f_full v =
          (f_full v - f_trim v) + (f_trim v - unifLift (3 ^ a_star) (3 ^ K) f_trim v) +
          (unifLift (3 ^ a_star) (3 ^ K) f_trim v - unifLift (3 ^ a_star) (3 ^ K) f_full v) := by ring
      rw [hsp]
      exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (3 ^ K)))) (fun v _ => h1 v)
    simp only [Finset.sum_add_distrib] at hsum1
    have hlift := unifLift_l1_le (3 ^ a_star) (3 ^ K) (by positivity)
      (Nat.pow_dvd_pow 3 (le_trans ha_le haK)) (fun w => f_trim w - f_full w)
    have hsym : ∑ v : Fin (3 ^ K), |f_trim v - f_full v| = ∑ v : Fin (3 ^ K), |f_full v - f_trim v| :=
      Finset.sum_congr rfl (fun v _ => abs_sub_comm _ _)
    linarith
  linarith [htri, htrim_l1, htrim_cut]

end ClassicalNaturalDensity
