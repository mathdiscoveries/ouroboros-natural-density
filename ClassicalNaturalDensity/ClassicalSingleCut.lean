/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClassicalNaturalDensity.ClassicalTransport

@[expose] public section

namespace ClassicalNaturalDensity

open OuroborosNaturalDensity

/-!
# Classical Collatz (`3x + 1`) Stage 3 Core: Single-Cut Parseval + Tagged Fourier Elimination

Pure-kernel Lean 4 formalization (standard Lean axioms only) of the single-cut engine of
Proposition 2.1 (`classical-stages-3-4-transport-density.md`, Section 2):
given `hFourier : ClAllOrdersTaggedFourierDecay`, a newest-`k` restriction `R_new` with
`listOnes w_new ≤ s_max` and `B_new ≤ 2^k * k^8`, and a 1-bounded oldest-`m` tag `G_old`,
replacing the joint residue measure `clCutMeasure` on `Fin (3^a)` by the uniform lift of its
`Fin (3^a₀)` marginal (`a₀ ≥ s_max + gap`, `3^a ≤ 2^k < 2 * 3^a`) incurs `L¹` error at most
`(C / (1 + gap)^A_ord) * √((2 * k^8 + 1) * (s_max + 1))`.
-/

/-- Nonnegative residue `((x % q) : ℤ).toNat` in `Fin q` for `0 < q`. -/
def modFin {q : ℕ} (hq : 0 < q) (x : ℤ) : Fin q :=
  ⟨(x % (q : ℤ)).toNat, by
    have hnn : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x (by positivity)
    have hlt : x % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos x (by positivity)
    omega⟩

lemma modFin_val_modEq {q : ℕ} (hq : 0 < q) (x : ℤ) :
    ((modFin hq x).1 : ℤ) ≡ x [ZMOD (q : ℤ)] := by
  have hnn : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x (by positivity)
  have heq : ((modFin hq x).1 : ℤ) = x % (q : ℤ) := Int.toNat_of_nonneg hnn
  rw [heq]
  exact Int.mod_modEq x (q : ℤ)

/-- Joint residue distribution on `Fin q` after cutting a length-`(k + m)` word into
    newest `k` bits `w_new` (subject to `R_new`) and oldest `m` bits `w_old` (weighted by `G_old`). -/
noncomputable def clCutMeasure (k m q : ℕ) (hq : 0 < q)
    (R_new : (Fin k → Bool) → Prop) [DecidablePred R_new]
    (G_old : ℕ → ℕ → ℝ) (v : Fin q) : ℝ :=
  (1 / ((2 : ℝ) ^ (k + m) * (q : ℝ))) *
    ∑ w_new : Fin k → Bool,
      if R_new w_new then
        let res_new := clWordAff (List.ofFn w_new)
        let s := listOnes (List.ofFn w_new)
        ∑ w_old : Fin m → Bool,
          let res_old := clWordAff (List.ofFn w_old)
          G_old s res_old.1 *
            ∑ U : Fin q,
              if modFin hq (inv2PowMod q (k + m) *
                  (((res_new.1 * res_old.1 : ℕ) : ℤ) * (U.1 : ℤ) +
                    ((res_new.1 * res_old.2 + 2 ^ m * res_new.2 : ℕ) : ℤ))) = v
              then (1 : ℝ) else 0
      else 0

/-- Tag-`s` newest-`k` offset residue measure `p_{3^s}(v)` on `Fin q`. -/
noncomputable def clTagOffsetProb (k q : ℕ) (hq : 0 < q)
    (R_new : (Fin k → Bool) → Prop) [DecidablePred R_new]
    (s : ℕ) (v : Fin q) : ℝ :=
  (1 / (2 : ℝ) ^ k) *
    ∑ w_new : Fin k → Bool,
      if R_new w_new ∧ listOnes (List.ofFn w_new) = s ∧
          modFin hq (inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ)) = v
      then (1 : ℝ) else 0

/-- Total mass `w_s = ∑_{v < q} p_{3^s}(v)` of tag `s`. -/
noncomputable def clTagMass (k q : ℕ) (hq : 0 < q)
    (R_new : (Fin k → Bool) → Prop) [DecidablePred R_new] (s : ℕ) : ℝ :=
  ∑ v : Fin q, clTagOffsetProb k q hq R_new s v

lemma clTagOffsetProb_nonneg (k q : ℕ) (hq : 0 < q)
    (R_new : (Fin k → Bool) → Prop) [DecidablePred R_new] (s : ℕ) (v : Fin q) :
    0 ≤ clTagOffsetProb k q hq R_new s v := by
  unfold clTagOffsetProb
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))

lemma clTagMass_nonneg (k q : ℕ) (hq : 0 < q)
    (R_new : (Fin k → Bool) → Prop) [DecidablePred R_new] (s : ℕ) :
    0 ≤ clTagMass k q hq R_new s :=
  Finset.sum_nonneg (fun v _ => clTagOffsetProb_nonneg k q hq R_new s v)

/-- Sum of all tag masses `∑_{s ≤ s_max} w_s ≤ 1`. -/
lemma sum_clTagMass_le_one (k q s_max : ℕ) (hq : 0 < q)
    (R_new : (Fin k → Bool) → Prop) [DecidablePred R_new] :
    ∑ s ∈ Finset.range (s_max + 1), clTagMass k q hq R_new s ≤ 1 := by
  unfold clTagMass clTagOffsetProb
  have hswap :
      ∑ s ∈ Finset.range (s_max + 1), ∑ v : Fin q,
        (1 / (2 : ℝ) ^ k) * (∑ w_new : Fin k → Bool,
          if R_new w_new ∧ listOnes (List.ofFn w_new) = s ∧
              modFin hq (inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ)) = v
          then (1 : ℝ) else 0) =
      (1 / (2 : ℝ) ^ k) * ∑ w_new : Fin k → Bool,
        ∑ s ∈ Finset.range (s_max + 1), ∑ v : Fin q,
          if R_new w_new ∧ listOnes (List.ofFn w_new) = s ∧
              modFin hq (inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ)) = v
          then (1 : ℝ) else 0 := by
    simp_rw [← Finset.mul_sum]
    congr 1
    calc
      ∑ s ∈ Finset.range (s_max + 1), ∑ v : Fin q, ∑ w_new : Fin k → Bool,
          (if R_new w_new ∧ listOnes (List.ofFn w_new) = s ∧
              modFin hq (inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ)) = v
          then (1 : ℝ) else 0)
          = ∑ s ∈ Finset.range (s_max + 1), ∑ w_new : Fin k → Bool, ∑ v : Fin q,
              (if R_new w_new ∧ listOnes (List.ofFn w_new) = s ∧
                  modFin hq (inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ)) = v
              then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hswap]
  have hinner : ∀ w_new : Fin k → Bool,
      ∑ s ∈ Finset.range (s_max + 1), ∑ v : Fin q,
        (if R_new w_new ∧ listOnes (List.ofFn w_new) = s ∧
            modFin hq (inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ)) = v
        then (1 : ℝ) else 0) ≤ 1 := by
    intro w_new
    set v₀ := modFin hq (inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ))
    have hv : ∀ s : ℕ,
        ∑ v : Fin q, (if R_new w_new ∧ listOnes (List.ofFn w_new) = s ∧ v₀ = v then (1 : ℝ) else 0) =
          if R_new w_new ∧ listOnes (List.ofFn w_new) = s then (1 : ℝ) else 0 := by
      intro s
      rw [Finset.sum_eq_single v₀ (fun v _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ v₀) h)]
      simp
    simp_rw [hv]
    by_cases hmem : listOnes (List.ofFn w_new) ∈ Finset.range (s_max + 1)
    · rw [Finset.sum_eq_single (listOnes (List.ofFn w_new))
        (fun s _ hne => by simp [Ne.symm hne]) (fun h => absurd hmem h)]
      split_ifs <;> norm_num
    · have hzero : ∀ s ∈ Finset.range (s_max + 1),
          (if R_new w_new ∧ listOnes (List.ofFn w_new) = s then (1 : ℝ) else 0) = 0 := by
        intro s hs
        have hne : listOnes (List.ofFn w_new) ≠ s := fun heq => hmem (heq ▸ hs)
        simp [hne]
      rw [Finset.sum_eq_zero hzero]; norm_num
  calc
    (1 / (2 : ℝ) ^ k) * ∑ w_new : Fin k → Bool, _
        ≤ (1 / (2 : ℝ) ^ k) * ∑ _w_new : Fin k → Bool, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hinner w)) (by positivity)
    _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
          field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]

/-- **Pointwise residue density bound (`p_{3^s}(v) ≤ (2 * k^8 + 1) / q`):**
    Uses `clWordAff_unique_of_A_B` and `q ≤ 2^k < 2 * q`. -/
theorem clTagOffsetProb_le (k q s : ℕ) (hq_odd : Odd q)
    (hq_lo : q ≤ 2 ^ k) (hq_hi : 2 ^ k < 2 * q)
    (R_new : (Fin k → Bool) → Prop) [DecidablePred R_new]
    (hR_B : ∀ w, R_new w → (clWordAff (List.ofFn w)).2 ≤ 2 ^ k * k ^ 8)
    (v : Fin q) :
    clTagOffsetProb k q (Odd.pos hq_odd) R_new s v ≤ (2 * (k : ℝ) ^ 8 + 1) / (q : ℝ) := by
  have hq_pos : 0 < q := Odd.pos hq_odd
  unfold clTagOffsetProb
  set S : Finset (Fin k → Bool) :=
    Finset.univ.filter (fun w => R_new w ∧ listOnes (List.ofFn w) = s ∧
      modFin hq_pos (inv2PowMod q k * ((clWordAff (List.ofFn w)).2 : ℤ)) = v)
  have hsum :
      (∑ w : Fin k → Bool,
        if R_new w ∧ listOnes (List.ofFn w) = s ∧
            modFin hq_pos (inv2PowMod q k * ((clWordAff (List.ofFn w)).2 : ℤ)) = v
        then (1 : ℝ) else 0) = (S.card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    split_ifs <;> simp
  rw [hsum]
  -- Map `S` injectively into `Finset.range (2 * k^8 + 1)` via `w ↦ (clWordAff (List.ofFn w)).2 / q`!
  have hinj : Set.InjOn (fun w : Fin k → Bool => (clWordAff (List.ofFn w)).2 / q) S := by
    intro w₁ hw₁ w₂ hw₂ hdiv
    dsimp only at hdiv
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    have hA : (clWordAff (List.ofFn w₁)).1 = (clWordAff (List.ofFn w₂)).1 := by
      rw [clWordAff_A_eq_pow_three, clWordAff_A_eq_pow_three, hw₁.2.1, hw₂.2.1]
    -- Show `B₁ ≡ B₂ [MOD q]` from `inv2PowMod q k * B₁ ≡ v ≡ inv2PowMod q k * B₂ [ZMOD q]`.
    have hmod_inv : inv2PowMod q k * ((clWordAff (List.ofFn w₁)).2 : ℤ) ≡
        inv2PowMod q k * ((clWordAff (List.ofFn w₂)).2 : ℤ) [ZMOD (q : ℤ)] := by
      have h1 := (modFin_val_modEq hq_pos (inv2PowMod q k * ((clWordAff (List.ofFn w₁)).2 : ℤ))).symm
      have h2 := (modFin_val_modEq hq_pos (inv2PowMod q k * ((clWordAff (List.ofFn w₂)).2 : ℤ))).symm
      rw [hw₁.2.2] at h1
      rw [hw₂.2.2] at h2
      exact h1.trans h2.symm
    have hmod_B_Z : ((clWordAff (List.ofFn w₁)).2 : ℤ) ≡
        ((clWordAff (List.ofFn w₂)).2 : ℤ) [ZMOD (q : ℤ)] := by
      have hmul := (Int.ModEq.refl ((2 ^ k : ℤ))).mul hmod_inv
      have hinv := two_pow_mul_inv2PowMod_modEq hq_odd k
      have hleft : (2 ^ k : ℤ) * (inv2PowMod q k * ((clWordAff (List.ofFn w₁)).2 : ℤ)) ≡
          ((clWordAff (List.ofFn w₁)).2 : ℤ) [ZMOD (q : ℤ)] := by
        rw [← mul_assoc]
        simpa [one_mul] using hinv.mul (Int.ModEq.refl ((clWordAff (List.ofFn w₁)).2 : ℤ))
      have hright : (2 ^ k : ℤ) * (inv2PowMod q k * ((clWordAff (List.ofFn w₂)).2 : ℤ)) ≡
          ((clWordAff (List.ofFn w₂)).2 : ℤ) [ZMOD (q : ℤ)] := by
        rw [← mul_assoc]
        simpa [one_mul] using hinv.mul (Int.ModEq.refl ((clWordAff (List.ofFn w₂)).2 : ℤ))
      exact hleft.symm.trans (hmul.trans hright)
    have hmod_B : (clWordAff (List.ofFn w₁)).2 % q = (clWordAff (List.ofFn w₂)).2 % q := by
      exact Int.natCast_modEq_iff.mp hmod_B_Z
    have hB : (clWordAff (List.ofFn w₁)).2 = (clWordAff (List.ofFn w₂)).2 := by
      have h1 := Nat.div_add_mod (clWordAff (List.ofFn w₁)).2 q
      have h2 := Nat.div_add_mod (clWordAff (List.ofFn w₂)).2 q
      rw [hdiv, hmod_B] at h1
      omega
    have hlist := clWordAff_unique_of_A_B (List.ofFn w₁) (List.ofFn w₂) (by simp) hA hB
    exact List.ofFn_injective hlist
  have hmaps : Set.MapsTo (fun w : Fin k → Bool => (clWordAff (List.ofFn w)).2 / q) S
      (Finset.range (2 * k ^ 8 + 1)) := by
    intro w hw
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_coe, Finset.mem_range]
    have hB := hR_B w hw.1
    have hlt : (clWordAff (List.ofFn w)).2 < q * (2 * k ^ 8 + 1) := by
      have h1 : 2 ^ k * k ^ 8 ≤ (2 * q) * k ^ 8 := Nat.mul_le_mul_right _ hq_hi.le
      nlinarith
    exact (Nat.div_lt_iff_lt_mul hq_pos).mpr (by rw [mul_comm]; exact hlt)
  have hcard : S.card ≤ 2 * k ^ 8 + 1 := by
    have h := Finset.card_le_card_of_injOn _ hmaps hinj
    simpa using h
  have hcardR : (S.card : ℝ) ≤ 2 * (k : ℝ) ^ 8 + 1 := by exact_mod_cast hcard
  have hq_le_2k : (q : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hq_lo
  calc
    (1 / (2 : ℝ) ^ k) * (S.card : ℝ)
        ≤ (1 / (q : ℝ)) * (2 * (k : ℝ) ^ 8 + 1) :=
          mul_le_mul (one_div_le_one_div_of_le (by positivity) hq_le_2k) hcardR (by positivity) (by positivity)
    _ = (2 * (k : ℝ) ^ 8 + 1) / (q : ℝ) := by ring

/-- Exact Fourier factorization of `clCutMeasure` at any frequency `ξ : Fin q`. -/
noncomputable def clOldTagCharSum (k m q : ℕ) (ξ : Fin q) (s : ℕ) (F : ℕ → ℂ) : ℂ :=
  ((1 : ℂ) / (2 : ℂ) ^ m) *
    ∑ w_old : Fin m → Bool,
      let res_old := clWordAff (List.ofFn w_old)
      F res_old.1 *
        clHaarCharAvg m q ((ξ.1 : ℤ) * inv2PowMod q k * (3 ^ s : ℤ)) res_old.1 res_old.2

theorem dft_clCutMeasure (k m q s_max : ℕ) (hq_odd : Odd q)
    (R_new : (Fin k → Bool) → Prop) [DecidablePred R_new]
    (hR_ones : ∀ w, R_new w → listOnes (List.ofFn w) ≤ s_max)
    (G_old : ℕ → ℕ → ℝ) (ξ : Fin q) :
    dft q (fun v => (clCutMeasure k m q (Odd.pos hq_odd) R_new G_old v : ℂ)) ξ =
      ∑ s ∈ Finset.range (s_max + 1),
        dft q (fun v => (clTagOffsetProb k q (Odd.pos hq_odd) R_new s v : ℂ)) ξ *
          clOldTagCharSum k m q ξ s (fun A_old => (G_old s A_old : ℂ)) := by
  have hq_pos : 0 < q := Odd.pos hq_odd
  -- Expand LHS by moving the `v`-sum inside the `(w_new, w_old, U)` sum (each `(w_new, w_old, U)` hits a unique `v`)!
  unfold dft clCutMeasure
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero]
  have hinv_add := inv2PowMod_add_modEq hq_odd k m
  have hLHS :
      ∑ v : Fin q,
        (((1 / ((2 : ℝ) ^ (k + m) * (q : ℝ)) : ℝ) : ℂ) *
          ∑ w_new : Fin k → Bool,
            if R_new w_new then
              ∑ w_old : Fin m → Bool,
                (G_old (listOnes (List.ofFn w_new)) (clWordAff (List.ofFn w_old)).1 : ℂ) *
                  ∑ U : Fin q,
                    if modFin hq_pos (inv2PowMod q (k + m) *
                        ((((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).1 : ℕ) : ℤ) * (U.1 : ℤ) +
                          (((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).2 +
                            2 ^ m * (clWordAff (List.ofFn w_new)).2 : ℕ) : ℤ))) = v
                    then (1 : ℂ) else 0
            else 0) * eChar (((ξ.1 * v.1 : ℕ) : ℝ) / (q : ℝ)) =
      ((1 : ℂ) / ((2 : ℂ) ^ (k + m) * (q : ℂ))) *
        ∑ w_new : Fin k → Bool,
          if R_new w_new then
            eChar (((((ξ.1 : ℤ) * inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ) : ℤ)) : ℝ) / (q : ℝ)) *
              ∑ w_old : Fin m → Bool,
                (G_old (listOnes (List.ofFn w_new)) (clWordAff (List.ofFn w_old)).1 : ℂ) *
                  ∑ U : Fin q,
                    eChar ((((((ξ.1 : ℤ) * inv2PowMod q k * (3 ^ listOnes (List.ofFn w_new) : ℤ)) *
                      inv2PowMod q m *
                        (((clWordAff (List.ofFn w_old)).1 : ℤ) * (U.1 : ℤ) +
                          ((clWordAff (List.ofFn w_old)).2 : ℤ)) : ℤ)) : ℝ) / (q : ℝ))
          else 0 := by
    have hcoeff : ((1 / ((2 : ℝ) ^ (k + m) * (q : ℝ)) : ℝ) : ℂ) =
        (1 : ℂ) / ((2 : ℂ) ^ (k + m) * (q : ℂ)) := by push_cast; rfl
    simp_rw [hcoeff, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w_new _ => ?_)
    by_cases hR : R_new w_new
    · simp only [hR, ↓reduceIte]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w_old _ => ?_)
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
      congr 1
      have hswap_vU :
          ∑ v : Fin q, (∑ U : Fin q,
            (if modFin hq_pos (inv2PowMod q (k + m) *
                ((((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).1 : ℕ) : ℤ) * (U.1 : ℤ) +
                  (((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).2 +
                    2 ^ m * (clWordAff (List.ofFn w_new)).2 : ℕ) : ℤ))) = v
            then (1 : ℂ) else 0)) * eChar (((ξ.1 * v.1 : ℕ) : ℝ) / (q : ℝ)) =
          ∑ U : Fin q, ∑ v : Fin q,
            (if modFin hq_pos (inv2PowMod q (k + m) *
                ((((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).1 : ℕ) : ℤ) * (U.1 : ℤ) +
                  (((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).2 +
                    2 ^ m * (clWordAff (List.ofFn w_new)).2 : ℕ) : ℤ))) = v
            then (1 : ℂ) else 0) * eChar (((ξ.1 * v.1 : ℕ) : ℝ) / (q : ℝ)) := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      rw [← Finset.mul_sum]
      congr 1
      rw [hswap_vU, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun U _ => ?_)
      set v₀ := modFin hq_pos (inv2PowMod q (k + m) *
        ((((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).1 : ℕ) : ℤ) * (U.1 : ℤ) +
          (((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).2 +
            2 ^ m * (clWordAff (List.ofFn w_new)).2 : ℕ) : ℤ)))
      rw [Finset.sum_eq_single v₀ (fun v _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ v₀) h)]
      simp only [↓reduceIte, Complex.ofReal_one, one_mul]
      rw [← eChar_mul_eq_add, ← add_div]
      have hcast_lhs : (((ξ.1 * v₀.1 : ℕ) : ℝ) / (q : ℝ)) =
          (((ξ.1 : ℤ) * (v₀.1 : ℤ) : ℤ) : ℝ) / (q : ℝ) := by push_cast; rfl
      rw [hcast_lhs]
      simp only [← Int.cast_add]
      apply eChar_div_congr hq_pos
      have hv0_mod := modFin_val_modEq hq_pos (inv2PowMod q (k + m) *
        ((((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).1 : ℕ) : ℤ) * (U.1 : ℤ) +
          (((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).2 +
            2 ^ m * (clWordAff (List.ofFn w_new)).2 : ℕ) : ℤ)))
      have hstep1 := (Int.ModEq.refl (ξ.1 : ℤ)).mul hv0_mod
      have hstep2 :
          (ξ.1 : ℤ) * (inv2PowMod q (k + m) *
            ((((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).1 : ℕ) : ℤ) * (U.1 : ℤ) +
              (((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).2 +
                2 ^ m * (clWordAff (List.ofFn w_new)).2 : ℕ) : ℤ))) ≡
          (ξ.1 : ℤ) * ((inv2PowMod q k * inv2PowMod q m) *
            ((((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).1 : ℕ) : ℤ) * (U.1 : ℤ) +
              (((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).2 +
                2 ^ m * (clWordAff (List.ofFn w_new)).2 : ℕ) : ℤ))) [ZMOD (q : ℤ)] :=
        (Int.ModEq.refl _).mul (hinv_add.mul (Int.ModEq.refl _))
      have h2m_inv := two_pow_mul_inv2PowMod_modEq hq_odd m
      have hA_new : ((clWordAff (List.ofFn w_new)).1 : ℤ) = (3 ^ listOnes (List.ofFn w_new) : ℤ) := by
        rw [clWordAff_A_eq_pow_three]; push_cast; rfl
      have hstep3 :
          (ξ.1 : ℤ) * ((inv2PowMod q k * inv2PowMod q m) *
            ((((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).1 : ℕ) : ℤ) * (U.1 : ℤ) +
              (((clWordAff (List.ofFn w_new)).1 * (clWordAff (List.ofFn w_old)).2 +
                2 ^ m * (clWordAff (List.ofFn w_new)).2 : ℕ) : ℤ))) ≡
          (ξ.1 : ℤ) * inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ) +
            ((ξ.1 : ℤ) * inv2PowMod q k * (3 ^ listOnes (List.ofFn w_new) : ℤ)) * inv2PowMod q m *
              (((clWordAff (List.ofFn w_old)).1 : ℤ) * (U.1 : ℤ) +
                ((clWordAff (List.ofFn w_old)).2 : ℤ)) [ZMOD (q : ℤ)] := by
        push_cast
        rw [hA_new]
        have hterm1 :
            (ξ.1 : ℤ) * inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ) * ((2 ^ m : ℤ) * inv2PowMod q m) ≡
              (ξ.1 : ℤ) * inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ) * 1 [ZMOD (q : ℤ)] :=
          (Int.ModEq.refl _).mul h2m_inv
        rw [mul_one] at hterm1
        have hrew :
            (ξ.1 : ℤ) * (inv2PowMod q k * inv2PowMod q m *
              (3 ^ listOnes (List.ofFn w_new) * (clWordAff (List.ofFn w_old)).1 * (U.1 : ℤ) +
                (3 ^ listOnes (List.ofFn w_new) * (clWordAff (List.ofFn w_old)).2 +
                  2 ^ m * (clWordAff (List.ofFn w_new)).2))) =
            (ξ.1 : ℤ) * inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ) * ((2 ^ m : ℤ) * inv2PowMod q m) +
              ((ξ.1 : ℤ) * inv2PowMod q k * (3 ^ listOnes (List.ofFn w_new) : ℤ)) * inv2PowMod q m *
                (((clWordAff (List.ofFn w_old)).1 : ℤ) * (U.1 : ℤ) +
                  ((clWordAff (List.ofFn w_old)).2 : ℤ)) := by ring
        rw [hrew]
        exact hterm1.add (Int.ModEq.refl _)
      have hfin := hstep1.trans (hstep2.trans hstep3)
      refine hfin.trans ?_
      rw [show (ξ.1 : ℤ) * inv2PowMod q k * ↑(clWordAff (List.ofFn w_new)).2 +
            (ξ.1 : ℤ) * inv2PowMod q k * 3 ^ listOnes (List.ofFn w_new) * inv2PowMod q m *
              (↑(clWordAff (List.ofFn w_old)).1 * ↑U.1 + ↑(clWordAff (List.ofFn w_old)).2) =
          (ξ.1 : ℤ) * (inv2PowMod q k * ↑(clWordAff (List.ofFn w_new)).2) +
            (ξ.1 : ℤ) * (inv2PowMod q k * (3 ^ listOnes (List.ofFn w_new) *
              (inv2PowMod q m * (↑(clWordAff (List.ofFn w_old)).1 * ↑U.1 +
                ↑(clWordAff (List.ofFn w_old)).2)))) by ring]
    · simp [hR]
  -- Simplify RHS into the exact same sum over `w_new` grouped by `s = listOnes (List.ofFn w_new)`!
  have hRHS :
      ∑ s ∈ Finset.range (s_max + 1),
        (∑ v : Fin q, (clTagOffsetProb k q hq_pos R_new s v : ℂ) *
            eChar (((ξ.1 * v.1 : ℕ) : ℝ) / (q : ℝ))) *
          clOldTagCharSum k m q ξ s (fun A_old => (G_old s A_old : ℂ)) =
      ((1 : ℂ) / ((2 : ℂ) ^ (k + m) * (q : ℂ))) *
        ∑ w_new : Fin k → Bool,
          if R_new w_new then
            eChar (((((ξ.1 : ℤ) * inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ) : ℤ)) : ℝ) / (q : ℝ)) *
              ∑ w_old : Fin m → Bool,
                (G_old (listOnes (List.ofFn w_new)) (clWordAff (List.ofFn w_old)).1 : ℂ) *
                  ∑ U : Fin q,
                    eChar ((((((ξ.1 : ℤ) * inv2PowMod q k * (3 ^ listOnes (List.ofFn w_new) : ℤ)) *
                      inv2PowMod q m *
                        (((clWordAff (List.ofFn w_old)).1 : ℤ) * (U.1 : ℤ) +
                          ((clWordAff (List.ofFn w_old)).2 : ℤ)) : ℤ)) : ℝ) / (q : ℝ))
          else 0 := by
    have hdft_p : ∀ s : ℕ,
        ∑ v : Fin q, (clTagOffsetProb k q hq_pos R_new s v : ℂ) *
            eChar (((ξ.1 * v.1 : ℕ) : ℝ) / (q : ℝ)) =
        ((1 : ℂ) / (2 : ℂ) ^ k) *
          ∑ w_new : Fin k → Bool,
            if R_new w_new ∧ listOnes (List.ofFn w_new) = s then
              eChar (((((ξ.1 : ℤ) * inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ) : ℤ)) : ℝ) / (q : ℝ))
            else 0 := by
      intro s
      unfold clTagOffsetProb
      simp_rw [Complex.ofReal_mul, Complex.ofReal_sum]
      have h2k : ((1 / (2 : ℝ) ^ k : ℝ) : ℂ) = (1 : ℂ) / (2 : ℂ) ^ k := by push_cast; rfl
      simp_rw [h2k, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w_new _ => ?_)
      set v₀ := modFin hq_pos (inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ))
      by_cases hcond : R_new w_new ∧ listOnes (List.ofFn w_new) = s
      · simp only [hcond, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single v₀ (fun v _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ v₀) h)]
        simp only [↓reduceIte, Complex.ofReal_one, one_mul]
        have hcast : (((ξ.1 * v₀.1 : ℕ) : ℝ) / (q : ℝ)) =
            (((ξ.1 : ℤ) * (v₀.1 : ℤ) : ℤ) : ℝ) / (q : ℝ) := by push_cast; rfl
        rw [hcast]
        apply eChar_div_congr hq_pos
        exact (Int.ModEq.refl (ξ.1 : ℤ)).mul (modFin_val_modEq hq_pos _)
      · have hnot : ∀ v : Fin q, ¬ (R_new w_new ∧ listOnes (List.ofFn w_new) = s ∧ v₀ = v) :=
          fun v h => hcond ⟨h.1, h.2.1⟩
        simp only [hcond, hnot, ↓reduceIte, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
    simp_rw [hdft_p]
    unfold clOldTagCharSum clHaarCharAvg
    have hpull : ∀ s : ℕ,
        (((1 : ℂ) / (2 : ℂ) ^ k) *
          ∑ w_new : Fin k → Bool,
            if R_new w_new ∧ listOnes (List.ofFn w_new) = s then
              eChar (((((ξ.1 : ℤ) * inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ) : ℤ)) : ℝ) / (q : ℝ))
            else 0) *
          (((1 : ℂ) / (2 : ℂ) ^ m) *
            ∑ w_old : Fin m → Bool,
              (G_old s (clWordAff (List.ofFn w_old)).1 : ℂ) *
                (((1 : ℂ) / (q : ℂ)) *
                  ∑ U : Fin q,
                    eChar ((((((ξ.1 : ℤ) * inv2PowMod q k * (3 ^ s : ℤ)) * inv2PowMod q m *
                      (((clWordAff (List.ofFn w_old)).1 : ℤ) * (U.1 : ℤ) +
                        ((clWordAff (List.ofFn w_old)).2 : ℤ)) : ℤ)) : ℝ) / (q : ℝ)))) =
        ((1 : ℂ) / ((2 : ℂ) ^ (k + m) * (q : ℂ))) *
          ∑ w_new : Fin k → Bool,
            if R_new w_new ∧ listOnes (List.ofFn w_new) = s then
              eChar (((((ξ.1 : ℤ) * inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ) : ℤ)) : ℝ) / (q : ℝ)) *
                ∑ w_old : Fin m → Bool,
                  (G_old (listOnes (List.ofFn w_new)) (clWordAff (List.ofFn w_old)).1 : ℂ) *
                    ∑ U : Fin q,
                      eChar ((((((ξ.1 : ℤ) * inv2PowMod q k * (3 ^ listOnes (List.ofFn w_new) : ℤ)) *
                        inv2PowMod q m *
                          (((clWordAff (List.ofFn w_old)).1 : ℤ) * (U.1 : ℤ) +
                            ((clWordAff (List.ofFn w_old)).2 : ℤ)) : ℤ)) : ℝ) / (q : ℝ))
            else 0 := by
      intro s
      have hfactor_q :
          ∑ w_old : Fin m → Bool,
            (G_old s (clWordAff (List.ofFn w_old)).1 : ℂ) *
              (((1 : ℂ) / (q : ℂ)) *
                ∑ U : Fin q,
                  eChar ((((((ξ.1 : ℤ) * inv2PowMod q k * (3 ^ s : ℤ)) * inv2PowMod q m *
                    (((clWordAff (List.ofFn w_old)).1 : ℤ) * (U.1 : ℤ) +
                      ((clWordAff (List.ofFn w_old)).2 : ℤ)) : ℤ)) : ℝ) / (q : ℝ))) =
          ((1 : ℂ) / (q : ℂ)) *
            ∑ w_old : Fin m → Bool,
              (G_old s (clWordAff (List.ofFn w_old)).1 : ℂ) *
                ∑ U : Fin q,
                  eChar ((((((ξ.1 : ℤ) * inv2PowMod q k * (3 ^ s : ℤ)) * inv2PowMod q m *
                    (((clWordAff (List.ofFn w_old)).1 : ℤ) * (U.1 : ℤ) +
                      ((clWordAff (List.ofFn w_old)).2 : ℤ)) : ℤ)) : ℝ) / (q : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hfactor_q]
      have hconst : ((1 : ℂ) / (2 : ℂ) ^ k) * (((1 : ℂ) / (2 : ℂ) ^ m) * ((1 : ℂ) / (q : ℂ))) =
          (1 : ℂ) / ((2 : ℂ) ^ (k + m) * (q : ℂ)) := by
        rw [pow_add]; ring
      calc
        _ = ((1 : ℂ) / ((2 : ℂ) ^ (k + m) * (q : ℂ))) *
              ((∑ w_new : Fin k → Bool,
                if R_new w_new ∧ listOnes (List.ofFn w_new) = s then
                  eChar (((((ξ.1 : ℤ) * inv2PowMod q k * ((clWordAff (List.ofFn w_new)).2 : ℤ) : ℤ)) : ℝ) / (q : ℝ))
                else 0) *
              ∑ w_old : Fin m → Bool,
                (G_old s (clWordAff (List.ofFn w_old)).1 : ℂ) *
                  ∑ U : Fin q,
                    eChar ((((((ξ.1 : ℤ) * inv2PowMod q k * (3 ^ s : ℤ)) * inv2PowMod q m *
                      (((clWordAff (List.ofFn w_old)).1 : ℤ) * (U.1 : ℤ) +
                        ((clWordAff (List.ofFn w_old)).2 : ℤ)) : ℤ)) : ℝ) / (q : ℝ))) := by
              rw [← hconst]; ring
        _ = _ := by
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun w_new _ => ?_)
              by_cases hc : R_new w_new ∧ listOnes (List.ofFn w_new) = s
              · simp only [hc, true_and, ↓reduceIte]
              · simp only [hc, ↓reduceIte, zero_mul]
    simp_rw [hpull]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun w_new _ => ?_)
    by_cases hR : R_new w_new
    · have hmem : listOnes (List.ofFn w_new) ∈ Finset.range (s_max + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hR_ones w_new hR))
      rw [Finset.sum_eq_single (listOnes (List.ofFn w_new))
        (fun s _ hne => by simp [Ne.symm hne]) (fun h => absurd hmem h)]
      simp only [hR, true_and, ↓reduceIte]
    · simp only [hR, false_and, ↓reduceIte, Finset.sum_const_zero]
  simpa only [hLHS] using hRHS.symm

/-- **Reduction of `clOldTagCharSum` to `clTaggedFourierSum` on a reduced `3`-power modulus:**
    When `q = 3^a`, `¬ (3^(a - a₀) ∣ ξ.1)`, and `s + gap ≤ a₀ ≤ a`, `clOldTagCharSum` equals
    `clTaggedFourierSum m (3^a') ξ_eff F` with `a' ≥ gap` and `Nat.Coprime ξ_eff.natAbs 3`. -/
theorem clOldTagCharSum_norm_le
    (A_ord : ℕ) (C : ℝ) (hC_nn : 0 ≤ C)
    (hC : ∀ (m a : ℕ) (ξ : ℤ) (F : ℕ → ℂ),
      1 ≤ a → Nat.Coprime ξ.natAbs 3 → (∀ D, ‖F D‖ ≤ 1) →
      ‖clTaggedFourierSum m (3 ^ a) ξ F‖ ≤ C / (1 + (a : ℝ)) ^ A_ord)
    (k m a a₀ s gap : ℕ) (hgap : 1 ≤ gap) (ha₀ : s + gap ≤ a₀) (ha : a₀ ≤ a)
    (ξ : Fin (3 ^ a)) (hndvd : ¬ (3 ^ (a - a₀) ∣ ξ.1))
    (F : ℕ → ℂ) (hF : ∀ D, ‖F D‖ ≤ 1) :
    ‖clOldTagCharSum k m (3 ^ a) ξ s F‖ ≤ C / (1 + (gap : ℝ)) ^ A_ord := by
  have hξ_ne : ξ.1 ≠ 0 := by
    intro h0; exact hndvd (by rw [h0]; exact dvd_zero _)
  set u := ξ.1.factorization 3
  have hu_lt : u < a - a₀ := by
    by_contra hge
    push_neg at hge
    have hdvd : 3 ^ (a - a₀) ∣ ξ.1 :=
      dvd_trans (Nat.pow_dvd_pow 3 hge) (Nat.ordProj_dvd ξ.1 3)
    exact hndvd hdvd
  set ξ' : ℕ := ξ.1 / 3 ^ u
  have hξ_eq : ξ.1 = 3 ^ u * ξ' := (Nat.mul_div_cancel' (Nat.ordProj_dvd ξ.1 3)).symm
  have hξ'_cop : Nat.Coprime ξ' 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3
    have h3u1 : 3 ^ (u + 1) ∣ ξ.1 := by
      rcases h3 with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [hξ_eq, hc, pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hξ_ne).mp h3u1
    omega
  set a' : ℕ := a - u - s
  have ha'_ge : gap ≤ a' := by omega
  have ha'_pos : 1 ≤ a' := by omega
  have h3a_odd : Odd (3 ^ a) := (by decide : Odd 3).pow
  have h3a'_odd : Odd (3 ^ a') := (by decide : Odd 3).pow
  set ξ_eff : ℤ := (ξ' : ℤ) * inv2PowMod (3 ^ a') k
  have hξ_eff_cop : Nat.Coprime ξ_eff.natAbs 3 := by
    have hinv_cop : Nat.Coprime (inv2PowMod (3 ^ a') k).natAbs 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      intro h3
      have h3Z : (3 : ℤ) ∣ inv2PowMod (3 ^ a') k := Int.natCast_dvd.mpr h3
      have hmod := two_pow_mul_inv2PowMod_modEq h3a'_odd k
      have h3q : (3 : ℤ) ∣ (3 ^ a' : ℤ) := by
        exact_mod_cast dvd_pow_self 3 (by omega : a' ≠ 0)
      rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨t, ht⟩
      have h1 : (3 : ℤ) ∣ 1 := by
        have h2 : (3 : ℤ) ∣ (2 ^ k : ℤ) * inv2PowMod (3 ^ a') k := dvd_mul_of_dvd_right h3Z _
        have h3t : (3 : ℤ) ∣ (3 ^ a' : ℤ) * t := dvd_mul_of_dvd_left h3q t
        have heq : (1 : ℤ) = (2 ^ k : ℤ) * inv2PowMod (3 ^ a') k - (3 ^ a' : ℤ) * t := by
          push_cast at ht; linarith
        rw [heq]; exact dvd_sub h2 h3t
      norm_num at h1
    have hmul : ξ_eff.natAbs = ξ' * (inv2PowMod (3 ^ a') k).natAbs := by
      simp [ξ_eff, Int.natAbs_mul]
    rw [hmul]
    exact hξ'_cop.mul_left hinv_cop
  -- Show `clOldTagCharSum k m (3 ^ a) ξ s F = clTaggedFourierSum m (3 ^ a') ξ_eff F`!
  have heq_sum :
      clOldTagCharSum k m (3 ^ a) ξ s F = clTaggedFourierSum m (3 ^ a') ξ_eff F := by
    unfold clOldTagCharSum clTaggedFourierSum
    congr 1
    refine Finset.sum_congr rfl (fun w_old _ => ?_)
    dsimp only
    congr 1
    -- Compare `clHaarCharAvg m (3^a) (ξ * inv2(3^a, k) * 3^s) A B` and `clHaarCharAvg m (3^a') ξ_eff A B`.
    -- Both equal `if 3^a' ∣ A then eChar(...) else 0`!
    set A := (clWordAff (List.ofFn w_old)).1
    set B := (clWordAff (List.ofFn w_old)).2
    have hcop_a' : Nat.Coprime ξ_eff.natAbs (3 ^ a') := hξ_eff_cop.pow_right a'
    rw [clHaarCharAvg_eq m (3 ^ a') h3a'_odd ξ_eff hcop_a' A B]
    -- Evaluate LHS directly by reducing the fraction `(ξ * inv2(3^a,k) * 3^s) / 3^a` by `3^(u+s)`!
    unfold clHaarCharAvg
    have h3a_split : 3 ^ a = 3 ^ (u + s) * 3 ^ a' := by
      rw [← pow_add]; congr 1; omega
    have hterm_red : ∀ U : Fin (3 ^ a),
        eChar (((((ξ.1 : ℤ) * inv2PowMod (3 ^ a) k * (3 ^ s : ℤ)) * inv2PowMod (3 ^ a) m *
          ((A : ℤ) * (U.1 : ℤ) + (B : ℤ)) : ℤ) : ℝ) / ((3 ^ a : ℕ) : ℝ)) =
        eChar (((ξ_eff * inv2PowMod (3 ^ a') m *
          ((A : ℤ) * ((U.1 % 3 ^ a' : ℕ) : ℤ) + (B : ℤ)) : ℤ) : ℝ) / ((3 ^ a' : ℕ) : ℝ)) := by
      intro U
      have hnum :
          (((((ξ.1 : ℤ) * inv2PowMod (3 ^ a) k * (3 ^ s : ℤ)) * inv2PowMod (3 ^ a) m *
            ((A : ℤ) * (U.1 : ℤ) + (B : ℤ)) : ℤ) : ℝ) / ((3 ^ a : ℕ) : ℝ)) =
          ((((ξ' : ℤ) * inv2PowMod (3 ^ a) k * inv2PowMod (3 ^ a) m *
            ((A : ℤ) * (U.1 : ℤ) + (B : ℤ)) : ℤ) : ℝ) / ((3 ^ a' : ℕ) : ℝ)) := by
        have h3aR : ((3 ^ a : ℕ) : ℝ) = (3 : ℝ) ^ (u + s) * (3 : ℝ) ^ a' := by
          have : ((3 ^ a : ℕ) : ℝ) = ((3 ^ (u + s) * 3 ^ a' : ℕ) : ℝ) := by exact_mod_cast h3a_split
          simpa [Nat.cast_mul, Nat.cast_pow] using this
        rw [hξ_eq, h3aR]
        push_cast
        have h3us : (3 : ℝ) ^ (u + s) ≠ 0 := by positivity
        rw [pow_add] at h3us ⊢
        field_simp [h3us, (by positivity : (3 : ℝ) ^ a' ≠ 0)]
      rw [hnum]
      apply eChar_div_congr (by positivity : 0 < 3 ^ a')
      have hdvd_3 : (3 ^ a' : ℤ) ∣ (3 ^ a : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow 3 (by omega : a' ≤ a)
      have hinv_k : inv2PowMod (3 ^ a) k ≡ inv2PowMod (3 ^ a') k [ZMOD (3 ^ a' : ℤ)] := by
        have h1 : (2 ^ k : ℤ) * inv2PowMod (3 ^ a) k ≡ 1 [ZMOD (3 ^ a' : ℤ)] :=
          (two_pow_mul_inv2PowMod_modEq h3a_odd k).of_dvd hdvd_3
        have h2 := two_pow_mul_inv2PowMod_modEq h3a'_odd k
        have hmul := (Int.ModEq.refl (inv2PowMod (3 ^ a') k)).mul (h1.trans h2.symm)
        have hl : inv2PowMod (3 ^ a') k * ((2 ^ k : ℤ) * inv2PowMod (3 ^ a) k) ≡
            inv2PowMod (3 ^ a) k [ZMOD (3 ^ a' : ℤ)] := by
          have : inv2PowMod (3 ^ a') k * ((2 ^ k : ℤ) * inv2PowMod (3 ^ a) k) =
              ((2 ^ k : ℤ) * inv2PowMod (3 ^ a') k) * inv2PowMod (3 ^ a) k := by ring
          rw [this]
          simpa [one_mul] using h2.mul (Int.ModEq.refl _)
        have hr : inv2PowMod (3 ^ a') k * ((2 ^ k : ℤ) * inv2PowMod (3 ^ a') k) ≡
            inv2PowMod (3 ^ a') k [ZMOD (3 ^ a' : ℤ)] := by
          simpa [mul_one] using (Int.ModEq.refl _).mul h2
        exact hl.symm.trans (hmul.trans hr)
      have hinv_m : inv2PowMod (3 ^ a) m ≡ inv2PowMod (3 ^ a') m [ZMOD (3 ^ a' : ℤ)] := by
        have h1 : (2 ^ m : ℤ) * inv2PowMod (3 ^ a) m ≡ 1 [ZMOD (3 ^ a' : ℤ)] :=
          (two_pow_mul_inv2PowMod_modEq h3a_odd m).of_dvd hdvd_3
        have h2 := two_pow_mul_inv2PowMod_modEq h3a'_odd m
        have hmul := (Int.ModEq.refl (inv2PowMod (3 ^ a') m)).mul (h1.trans h2.symm)
        have hl : inv2PowMod (3 ^ a') m * ((2 ^ m : ℤ) * inv2PowMod (3 ^ a) m) ≡
            inv2PowMod (3 ^ a) m [ZMOD (3 ^ a' : ℤ)] := by
          have : inv2PowMod (3 ^ a') m * ((2 ^ m : ℤ) * inv2PowMod (3 ^ a) m) =
              ((2 ^ m : ℤ) * inv2PowMod (3 ^ a') m) * inv2PowMod (3 ^ a) m := by ring
          rw [this]
          simpa [one_mul] using h2.mul (Int.ModEq.refl _)
        have hr : inv2PowMod (3 ^ a') m * ((2 ^ m : ℤ) * inv2PowMod (3 ^ a') m) ≡
            inv2PowMod (3 ^ a') m [ZMOD (3 ^ a' : ℤ)] := by
          simpa [mul_one] using (Int.ModEq.refl _).mul h2
        exact hl.symm.trans (hmul.trans hr)
      have hU_mod : (U.1 : ℤ) ≡ ((U.1 % 3 ^ a' : ℕ) : ℤ) [ZMOD (3 ^ a' : ℤ)] := by
        exact_mod_cast (Nat.mod_modEq U.1 (3 ^ a')).symm
      dsimp only [ξ_eff]
      exact (((Int.ModEq.refl (ξ' : ℤ)).mul hinv_k).mul hinv_m).mul
        (((Int.ModEq.refl (A : ℤ)).mul hU_mod).add (Int.ModEq.refl (B : ℤ)))
    simp_rw [hterm_red]
    -- Collapse the sum over `U : Fin (3^a)` into `3^(u+s)` identical copies of `Fin (3^a')`!
    let eU : Fin (3 ^ a) ≃ Fin (3 ^ (u + s)) × Fin (3 ^ a') :=
      { toFun := fun U =>
          (⟨U.1 / 3 ^ a', (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← h3a_split]; exact U.2)⟩,
           ⟨U.1 % 3 ^ a', Nat.mod_lt U.1 (by positivity)⟩)
        invFun := fun p =>
          ⟨p.1.1 * 3 ^ a' + p.2.1, by
            rw [h3a_split]
            have h1 : p.1.1 + 1 ≤ 3 ^ (u + s) := p.1.2
            have h2 : p.2.1 < 3 ^ a' := p.2.2
            nlinarith⟩
        left_inv := fun U => Fin.ext (by dsimp; rw [mul_comm]; exact Nat.div_add_mod U.1 (3 ^ a'))
        right_inv := fun ⟨q1, r1⟩ => by
          ext
          · dsimp
            rw [mul_comm q1.1, Nat.mul_add_div (by positivity : 0 < 3 ^ a'),
              Nat.div_eq_of_lt r1.2, add_zero]
          · dsimp
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r1.2] }
    rw [Fintype.sum_equiv eU _
      (fun p => eChar (((ξ_eff * inv2PowMod (3 ^ a') m * ((A : ℤ) * (p.2.1 : ℤ) + (B : ℤ)) : ℤ) : ℝ) /
        ((3 ^ a' : ℕ) : ℝ)))
      (fun U => by rfl)]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← clHaarCharAvg_eq m (3 ^ a') h3a'_odd ξ_eff hcop_a' A B]
    unfold clHaarCharAvg
    have hcancel : ((1 : ℂ) / ((3 ^ a : ℕ) : ℂ)) * ((3 ^ (u + s) : ℕ) : ℂ) =
        (1 : ℂ) / ((3 ^ a' : ℕ) : ℂ) := by
      rw [h3a_split]; push_cast
      have h3usC : (3 : ℂ) ^ (u + s) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h3a'C : (3 : ℂ) ^ a' ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h3usC, h3a'C]
    rw [← mul_assoc, hcancel]
  rw [heq_sum]
  have hbd := hC m a' ξ_eff F ha'_pos hξ_eff_cop hF
  have hden_le : (1 + (gap : ℝ)) ^ A_ord ≤ (1 + (a' : ℝ)) ^ A_ord :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 1 + gap ≤ 1 + a')) A_ord
  exact le_trans hbd (div_le_div_of_nonneg_left hC_nn (by positivity) hden_le)

/-- **Core Single-Cut Elimination Theorem (`Proposition 2.1`):**
    Conditional on `hFourier : ClAllOrdersTaggedFourierDecay`, replacing `clCutMeasure` on `Fin (3^a)`
    by the uniform lift of its `Fin (3^a₀)` marginal (`s_max + gap ≤ a₀ ≤ a`, `3^a ≤ 2^k < 2 * 3^a`)
    incurs `L¹` error at most `(C / (1 + gap)^A_ord) * √((2 * k^8 + 1) * (s_max + 1))`. -/
theorem cl_single_cut_l1_bound
    (hFourier : ClAllOrdersTaggedFourierDecay) (A_ord : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k m a a₀ s_max gap : ℕ)
        (R_new : (Fin k → Bool) → Prop) [DecidablePred R_new]
        (G_old : ℕ → ℕ → ℝ),
        1 ≤ gap → s_max + gap ≤ a₀ → a₀ ≤ a →
        3 ^ a ≤ 2 ^ k → 2 ^ k < 2 * 3 ^ a →
        (∀ w, R_new w → listOnes (List.ofFn w) ≤ s_max) →
        (∀ w, R_new w → (clWordAff (List.ofFn w)).2 ≤ 2 ^ k * k ^ 8) →
        (∀ s D, |G_old s D| ≤ 1) →
        ∑ v : Fin (3 ^ a),
          |clCutMeasure k m (3 ^ a) (by positivity) R_new G_old v -
            unifLift (3 ^ a₀) (3 ^ a) (clCutMeasure k m (3 ^ a) (by positivity) R_new G_old) v| ≤
          (C / (1 + (gap : ℝ)) ^ A_ord) * Real.sqrt ((2 * (k : ℝ) ^ 8 + 1) * ((s_max : ℝ) + 1)) := by
  obtain ⟨C, hC_nn, hC⟩ := hFourier A_ord
  refine ⟨C, hC_nn, ?_⟩
  intro k m a a₀ s_max gap R_new _ G_old hgap hs_a₀ ha₀_a hq_lo hq_hi hR_ones hR_B hG
  have h3a_odd : Odd (3 ^ a) := (by decide : Odd 3).pow
  have h3a_pos : 0 < 3 ^ a := Odd.pos h3a_odd
  have h3a₀_pos : 0 < 3 ^ a₀ := by positivity
  have hdvd : 3 ^ a₀ ∣ 3 ^ a := Nat.pow_dvd_pow 3 ha₀_a
  have hdiv : 3 ^ a / 3 ^ a₀ = 3 ^ (a - a₀) := by
    rw [← Nat.pow_sub_mul_pow 3 ha₀_a, Nat.mul_div_cancel _ h3a₀_pos]
  set disc : Finset (Fin (3 ^ a)) :=
    Finset.univ.filter (fun ξ => ¬ (3 ^ (a - a₀) ∣ ξ.1))
  have hl1 := l1_sub_unifLift_le (3 ^ a₀) (3 ^ a) h3a₀_pos hdvd
    (clCutMeasure k m (3 ^ a) h3a_pos R_new G_old)
  rw [hdiv] at hl1
  -- Bound the discarded `ℓ²` norm via triangle inequality in `ℓ²(disc)` (Cauchy-Schwarz over `s`)!
  set M_fou : ℝ := C / (1 + (gap : ℝ)) ^ A_ord
  have hM_nn : 0 ≤ M_fou := div_nonneg hC_nn (by positivity)
  have hmode : ∀ ξ ∈ disc,
      ‖dft (3 ^ a) (fun v => (clCutMeasure k m (3 ^ a) h3a_pos R_new G_old v : ℂ)) ξ‖ ≤
        M_fou * ∑ s ∈ Finset.range (s_max + 1),
          ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖ := by
    intro ξ hξ
    have hndvd : ¬ (3 ^ (a - a₀) ∣ ξ.1) := (Finset.mem_filter.mp hξ).2
    rw [dft_clCutMeasure k m (3 ^ a) s_max h3a_odd R_new hR_ones G_old ξ]
    calc
      ‖∑ s ∈ Finset.range (s_max + 1),
          dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ *
            clOldTagCharSum k m (3 ^ a) ξ s (fun A_old => (G_old s A_old : ℂ))‖
          ≤ ∑ s ∈ Finset.range (s_max + 1),
              ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖ *
                ‖clOldTagCharSum k m (3 ^ a) ξ s (fun A_old => (G_old s A_old : ℂ))‖ := by
            simpa [norm_mul] using norm_sum_le (Finset.range (s_max + 1)) (fun s =>
              dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ *
                clOldTagCharSum k m (3 ^ a) ξ s (fun A_old => (G_old s A_old : ℂ)))
      _ ≤ ∑ s ∈ Finset.range (s_max + 1),
              ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖ * M_fou := by
            refine Finset.sum_le_sum (fun s hs => ?_)
            have hs_le : s ≤ s_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            have hbound := clOldTagCharSum_norm_le A_ord C hC_nn hC k m a a₀ s gap
              hgap (by omega) ha₀_a ξ hndvd (fun A_old => (G_old s A_old : ℂ))
              (fun D => by rw [Complex.norm_real]; exact hG s D)
            exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ = M_fou * ∑ s ∈ Finset.range (s_max + 1),
              ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖ := by
            rw [← Finset.sum_mul, mul_comm]
  -- By Cauchy-Schwarz over `s ∈ Finset.range (s_max + 1)`:
  -- `(∑_s ‖p̂_s(ξ)‖)^2 ≤ (s_max + 1) * ∑_s ‖p̂_s(ξ)‖^2`!
  -- Summing over `ξ ∈ disc ⊆ Fin (3^a)` and applying `dft_parseval` + `clTagOffsetProb_le` + `sum_clTagMass_le_one`:
  -- `∑_{ξ ∈ disc} ‖Γ̂(ξ)‖^2 ≤ M_fou^2 * (s_max + 1) * (2 * k^8 + 1) * ∑_s w_s ≤ M_fou^2 * (s_max + 1) * (2 * k^8 + 1)`!
  have hl2_sq :
      ∑ ξ ∈ disc, ‖dft (3 ^ a) (fun v => (clCutMeasure k m (3 ^ a) h3a_pos R_new G_old v : ℂ)) ξ‖ ^ 2 ≤
        M_fou ^ 2 * ((2 * (k : ℝ) ^ 8 + 1) * ((s_max : ℝ) + 1)) := by
    have hstep1 :
        ∑ ξ ∈ disc, ‖dft (3 ^ a) (fun v => (clCutMeasure k m (3 ^ a) h3a_pos R_new G_old v : ℂ)) ξ‖ ^ 2 ≤
        M_fou ^ 2 * ((s_max : ℝ) + 1) *
          ∑ s ∈ Finset.range (s_max + 1),
            ∑ ξ : Fin (3 ^ a), ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖ ^ 2 := by
      have hpt_sq : ∀ ξ ∈ disc,
          ‖dft (3 ^ a) (fun v => (clCutMeasure k m (3 ^ a) h3a_pos R_new G_old v : ℂ)) ξ‖ ^ 2 ≤
            M_fou ^ 2 * ((s_max : ℝ) + 1) *
              ∑ s ∈ Finset.range (s_max + 1),
                ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖ ^ 2 := by
        intro ξ hξ
        have hm := hmode ξ hξ
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (s_max + 1))
          (fun _ => (1 : ℝ))
          (fun s => ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, Nat.cast_add, Nat.cast_one] at hcs
        calc
          ‖dft (3 ^ a) (fun v => (clCutMeasure k m (3 ^ a) h3a_pos R_new G_old v : ℂ)) ξ‖ ^ 2
              ≤ (M_fou * ∑ s ∈ Finset.range (s_max + 1),
                  ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hm 2
          _ = M_fou ^ 2 * (∑ s ∈ Finset.range (s_max + 1),
                  ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖) ^ 2 :=
                mul_pow _ _ 2
          _ ≤ M_fou ^ 2 * (((s_max : ℝ) + 1) * ∑ s ∈ Finset.range (s_max + 1),
                  ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = M_fou ^ 2 * ((s_max : ℝ) + 1) * ∑ s ∈ Finset.range (s_max + 1),
                  ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖ ^ 2 := by ring
      calc
        ∑ ξ ∈ disc, ‖dft (3 ^ a) (fun v => (clCutMeasure k m (3 ^ a) h3a_pos R_new G_old v : ℂ)) ξ‖ ^ 2
            ≤ ∑ ξ ∈ disc, M_fou ^ 2 * ((s_max : ℝ) + 1) *
                ∑ s ∈ Finset.range (s_max + 1),
                  ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖ ^ 2 :=
              Finset.sum_le_sum hpt_sq
        _ = M_fou ^ 2 * ((s_max : ℝ) + 1) *
              ∑ s ∈ Finset.range (s_max + 1),
                ∑ ξ ∈ disc, ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖ ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ M_fou ^ 2 * ((s_max : ℝ) + 1) *
              ∑ s ∈ Finset.range (s_max + 1),
                ∑ ξ : Fin (3 ^ a), ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => ?_)) (by positivity)
              exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    have hparseval_s : ∀ s : ℕ,
        ∑ ξ : Fin (3 ^ a), ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖ ^ 2 ≤
          (2 * (k : ℝ) ^ 8 + 1) * clTagMass k (3 ^ a) h3a_pos R_new s := by
      intro s
      rw [dft_parseval (3 ^ a) h3a_pos]
      have hpt : ∀ v : Fin (3 ^ a),
          ‖(clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)‖ ^ 2 ≤
            ((2 * (k : ℝ) ^ 8 + 1) / ((3 ^ a : ℕ) : ℝ)) * clTagOffsetProb k (3 ^ a) h3a_pos R_new s v := by
        intro v
        have hnn := clTagOffsetProb_nonneg k (3 ^ a) h3a_pos R_new s v
        have hle := clTagOffsetProb_le k (3 ^ a) s h3a_odd hq_lo hq_hi R_new hR_B v
        rw [Complex.norm_real, Real.norm_of_nonneg hnn, sq]
        exact mul_le_mul_of_nonneg_right hle hnn
      calc
        ((3 ^ a : ℕ) : ℝ) * ∑ v : Fin (3 ^ a), ‖(clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)‖ ^ 2
            ≤ ((3 ^ a : ℕ) : ℝ) * ∑ v : Fin (3 ^ a),
                ((2 * (k : ℝ) ^ 8 + 1) / ((3 ^ a : ℕ) : ℝ)) * clTagOffsetProb k (3 ^ a) h3a_pos R_new s v :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun v _ => hpt v)) (by positivity)
        _ = (2 * (k : ℝ) ^ 8 + 1) * clTagMass k (3 ^ a) h3a_pos R_new s := by
              unfold clTagMass
              rw [← Finset.mul_sum]
              have h3R : ((3 ^ a : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [h3R]
    have hsum_s :
        ∑ s ∈ Finset.range (s_max + 1),
          ∑ ξ : Fin (3 ^ a), ‖dft (3 ^ a) (fun v => (clTagOffsetProb k (3 ^ a) h3a_pos R_new s v : ℂ)) ξ‖ ^ 2 ≤
        2 * (k : ℝ) ^ 8 + 1 := by
      calc
        _ ≤ ∑ s ∈ Finset.range (s_max + 1), (2 * (k : ℝ) ^ 8 + 1) * clTagMass k (3 ^ a) h3a_pos R_new s :=
              Finset.sum_le_sum (fun s _ => hparseval_s s)
        _ = (2 * (k : ℝ) ^ 8 + 1) * ∑ s ∈ Finset.range (s_max + 1), clTagMass k (3 ^ a) h3a_pos R_new s := by
              rw [← Finset.mul_sum]
        _ ≤ (2 * (k : ℝ) ^ 8 + 1) * 1 :=
              mul_le_mul_of_nonneg_left (sum_clTagMass_le_one k (3 ^ a) s_max h3a_pos R_new) (by positivity)
        _ = 2 * (k : ℝ) ^ 8 + 1 := mul_one _
    calc
      ∑ ξ ∈ disc, ‖dft (3 ^ a) (fun v => (clCutMeasure k m (3 ^ a) h3a_pos R_new G_old v : ℂ)) ξ‖ ^ 2
          ≤ M_fou ^ 2 * ((s_max : ℝ) + 1) * (2 * (k : ℝ) ^ 8 + 1) :=
            le_trans hstep1 (mul_le_mul_of_nonneg_left hsum_s (by positivity))
      _ = M_fou ^ 2 * ((2 * (k : ℝ) ^ 8 + 1) * ((s_max : ℝ) + 1)) := by ring
  calc
    ∑ v : Fin (3 ^ a),
        |clCutMeasure k m (3 ^ a) h3a_pos R_new G_old v -
          unifLift (3 ^ a₀) (3 ^ a) (clCutMeasure k m (3 ^ a) h3a_pos R_new G_old) v|
        ≤ Real.sqrt (∑ ξ ∈ disc, ‖dft (3 ^ a) (fun v => (clCutMeasure k m (3 ^ a) h3a_pos R_new G_old v : ℂ)) ξ‖ ^ 2) :=
          hl1
    _ ≤ Real.sqrt (M_fou ^ 2 * ((2 * (k : ℝ) ^ 8 + 1) * ((s_max : ℝ) + 1))) :=
          Real.sqrt_le_sqrt hl2_sq
    _ = M_fou * Real.sqrt ((2 * (k : ℝ) ^ 8 + 1) * ((s_max : ℝ) + 1)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM_nn]

end ClassicalNaturalDensity
