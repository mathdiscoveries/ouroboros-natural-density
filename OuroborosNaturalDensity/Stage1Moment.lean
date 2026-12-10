/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace OuroborosNaturalDensity

/-- Odd last decimal digit corresponding to residue `s : Fin 5` modulo 5. -/
def oddDig : Fin 5 → ℕ
  | ⟨0, _⟩ => 5
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 7
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 9

/-- Next residue mod 5 after an even shortcut `n ↦ n / 2`. -/
def evenDst : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨3, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨4, by omega⟩
  | ⟨4, _⟩ => ⟨2, by omega⟩

/-- Next residue mod 5 after an odd shortcut `n ↦ (d(n) * n + 1) / 2`. -/
def oddDst : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨3, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩
  | ⟨3, _⟩ => ⟨0, by omega⟩
  | ⟨4, _⟩ => ⟨1, by omega⟩

/-- The decimal Ouroboros shortcut map `T`. -/
def T10 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (oddDig ⟨n % 5, Nat.mod_lt n (by omega)⟩ * n + 1) / 2

lemma oddDig_odd (s : Fin 5) : Odd (oddDig s) := by
  fin_cases s <;> decide

lemma oddDig_pos (s : Fin 5) : 0 < oddDig s := by
  fin_cases s <;> decide

lemma oddDig_eq_mod_ten (n : ℕ) (hn : n % 2 = 1) :
    oddDig ⟨n % 5, Nat.mod_lt n (by omega)⟩ = n % 10 := by
  have h : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 5 ∨ n % 10 = 7 ∨ n % 10 = 9 := by omega
  rcases h with h | h | h | h | h
  · have h5 : n % 5 = 1 := by omega
    simp [oddDig, h, h5]
  · have h5 : n % 5 = 3 := by omega
    simp [oddDig, h, h5]
  · have h5 : n % 5 = 0 := by omega
    simp [oddDig, h, h5]
  · have h5 : n % 5 = 2 := by omega
    simp [oddDig, h, h5]
  · have h5 : n % 5 = 4 := by omega
    simp [oddDig, h, h5]

lemma two_mul_T10_even (n : ℕ) (h : n % 2 = 0) : 2 * T10 n = n := by
  simp [T10, h]
  omega

lemma two_mul_T10_odd (n : ℕ) (h : n % 2 = 1) :
    2 * T10 n = oddDig ⟨n % 5, Nat.mod_lt n (by omega)⟩ * n + 1 := by
  simp [T10, h]
  have hodd : Odd (oddDig ⟨n % 5, Nat.mod_lt n (by omega)⟩) := oddDig_odd _
  rcases hodd with ⟨k, hk⟩
  have hn2 : Odd n := Nat.odd_iff.mpr h
  rcases hn2 with ⟨m, hm⟩
  rw [hk, hm]
  have hev : 2 ∣ ((2 * k + 1) * (2 * m + 1) + 1) := ⟨2 * k * m + k + m + 1, by ring⟩
  exact Nat.mul_div_cancel' hev

lemma T10_mod5_even (n : ℕ) (h : n % 2 = 0) :
    (⟨T10 n % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
      evenDst ⟨n % 5, Nat.mod_lt n (by omega)⟩ := by
  ext
  have h2 := two_mul_T10_even n h
  have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h5 with h5 | h5 | h5 | h5 | h5 <;> simp [evenDst, h5] <;> omega

lemma T10_mod5_odd (n : ℕ) (h : n % 2 = 1) :
    (⟨T10 n % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
      oddDst ⟨n % 5, Nat.mod_lt n (by omega)⟩ := by
  ext
  have h2 := two_mul_T10_odd n h
  have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h5 with h5 | h5 | h5 | h5 | h5 <;> simp [oddDst, oddDig, h5] at h2 ⊢ <;> omega

/-- Affine coefficients `(s_end, A, B)` of a parity word `w` from state `s`,
    satisfying `2^|w| * T^[|w|](n) = A * n + B`. -/
def wordAff : Fin 5 → List Bool → Fin 5 × ℕ × ℕ
  | s, [] => (s, 1, 0)
  | s, b :: w =>
    let (s', A, B) := wordAff s w
    if b then
      (oddDst s', oddDig s' * A, oddDig s' * B + 2 ^ w.length)
    else
      (evenDst s', A, B)

/-- Forward parity word of length `k` (stored newest-first to match `wordAff`). -/
def parityWord (n : ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 => (T10^[k] n % 2 == 1) :: parityWord n k

lemma parityWord_length (n k : ℕ) : (parityWord n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [parityWord, ih]

lemma wordAff_A_odd (s : Fin 5) (w : List Bool) : Odd (wordAff s w).2.1 := by
  induction w with
  | nil => exact ⟨0, rfl⟩
  | cons b w ih =>
    cases b <;> simp only [wordAff]
    · exact ih
    · exact (oddDig_odd _).mul ih

lemma wordAff_A_pos (s : Fin 5) (w : List Bool) : 0 < (wordAff s w).2.1 := by
  have h := wordAff_A_odd s w
  rcases h with ⟨k, hk⟩
  omega

/-- Universal Stage 3 Lemma 1.1(1) bound: `B_k ≤ A_k * (2^k - 1)` for all words. -/
theorem wordAff_B_le (s : Fin 5) (w : List Bool) :
    (wordAff s w).2.2 ≤ (wordAff s w).2.1 * (2 ^ w.length - 1) := by
  induction w with
  | nil => simp [wordAff]
  | cons b w ih =>
    set res := wordAff s w
    have hA : 1 ≤ res.2.1 := wordAff_A_pos s w
    have h2 : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ (by omega)
    cases b
    · simp only [wordAff, Bool.false_eq_true, ↓reduceIte, List.length_cons, pow_succ]
      have hpow : 2 ^ w.length - 1 ≤ 2 ^ w.length * 2 - 1 := by omega
      exact le_trans ih (Nat.mul_le_mul_left _ hpow)
    · simp only [wordAff, ↓reduceIte, List.length_cons, pow_succ]
      have hd : 1 ≤ oddDig res.1 := oddDig_pos res.1
      have hmul : oddDig res.1 * res.2.2 ≤
          oddDig res.1 * (res.2.1 * (2 ^ w.length - 1)) :=
        Nat.mul_le_mul_left _ ih
      have h1 : 2 ^ w.length ≤ oddDig res.1 * res.2.1 * 2 ^ w.length := by
        have hda : 1 ≤ oddDig res.1 * res.2.1 := Nat.mul_pos hd hA
        exact Nat.le_mul_of_pos_left _ hda
      have hstep :
          oddDig res.1 * (res.2.1 * (2 ^ w.length - 1)) +
            oddDig res.1 * res.2.1 * 2 ^ w.length =
          oddDig res.1 * res.2.1 * (2 ^ w.length * 2 - 1) := by
        zify [h2, (by omega : 1 ≤ 2 ^ w.length * 2)]
        ring
      dsimp only [res] at hmul h1 hstep
      exact le_trans (Nat.add_le_add hmul h1) (le_of_eq hstep)

/-- Exact affine formula for `T10^[k] n` for all `k` and `n`. -/
theorem wordAff_correct (n k : ℕ) :
    let res := wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n k)
    (⟨T10^[k] n % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = res.1 ∧
      2 ^ k * T10^[k] n = res.2.1 * n + res.2.2 := by
  induction k with
  | zero =>
    simp [parityWord, wordAff]
  | succ k ih =>
    rcases ih with ⟨hs, haff⟩
    have hlen : (parityWord n k).length = k := parityWord_length n k
    set res := wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n k)
    have hiter : T10^[k + 1] n = T10 (T10^[k] n) := Function.iterate_succ_apply' T10 k n
    by_cases hpar : T10^[k] n % 2 = 0
    · have hb : (T10^[k] n % 2 == 1) = false := by simp [hpar]
      simp only [parityWord, hb, wordAff, Bool.false_eq_true, ↓reduceIte, hiter]
      constructor
      · rw [T10_mod5_even _ hpar, hs]
      · rw [pow_succ, mul_assoc, two_mul_T10_even _ hpar, haff]
    · have hpar1 : T10^[k] n % 2 = 1 := by omega
      have hb : (T10^[k] n % 2 == 1) = true := by simp [hpar1]
      simp only [parityWord, hb, wordAff, ↓reduceIte, hiter, hlen]
      constructor
      · rw [T10_mod5_odd _ hpar1, hs]
      · rw [pow_succ, mul_assoc, two_mul_T10_odd _ hpar1, hs]
        calc
          2 ^ k * (oddDig res.1 * T10^[k] n + 1)
              = oddDig res.1 * (2 ^ k * T10^[k] n) + 2 ^ k := by ring
          _ = oddDig res.1 * (res.2.1 * n + res.2.2) + 2 ^ k := by rw [haff]
          _ = oddDig res.1 * res.2.1 * n + (oddDig res.1 * res.2.2 + 2 ^ k) := by ring

/-- Shifting `n` by `5 * 2^k` preserves `parityWord n k` and shifts `T10^[k] n`
    by `5 * A_k`. -/
theorem parityWord_add_five_mul_two_pow (n k m : ℕ) :
    parityWord (n + 5 * 2 ^ k * m) k = parityWord n k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    have hstep : n + 5 * 2 ^ (k + 1) * m = n + 5 * 2 ^ k * (2 * m) := by ring
    have ih' : parityWord (n + 5 * 2 ^ (k + 1) * m) k = parityWord n k := by
      rw [hstep]
      exact ih (2 * m)
    have hmod5 : (n + 5 * 2 ^ (k + 1) * m) % 5 = n % 5 := by
      have : n + 5 * 2 ^ (k + 1) * m = n + 5 * (2 ^ (k + 1) * m) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    have hc1 := wordAff_correct n k
    have hc2 := wordAff_correct (n + 5 * 2 ^ (k + 1) * m) k
    simp only [hmod5, ih'] at hc2
    set res := wordAff ⟨n % 5, Nat.mod_lt n (by omega)⟩ (parityWord n k)
    have hdiff : 2 ^ k * T10^[k] (n + 5 * 2 ^ (k + 1) * m) =
        2 ^ k * (T10^[k] n + res.2.1 * (5 * 2 * m)) := by
      calc
        2 ^ k * T10^[k] (n + 5 * 2 ^ (k + 1) * m)
            = res.2.1 * (n + 5 * 2 ^ (k + 1) * m) + res.2.2 := hc2.2
        _ = (res.2.1 * n + res.2.2) + res.2.1 * (5 * 2 ^ (k + 1) * m) := by ring
        _ = 2 ^ k * T10^[k] n + 2 ^ k * (res.2.1 * (5 * 2 * m)) := by
              rw [← hc1.2]; ring
        _ = 2 ^ k * (T10^[k] n + res.2.1 * (5 * 2 * m)) := by ring
    have htk : T10^[k] (n + 5 * 2 ^ (k + 1) * m) =
        T10^[k] n + res.2.1 * (5 * 2 * m) :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity)) hdiff
    have hpar : T10^[k] (n + 5 * 2 ^ (k + 1) * m) % 2 = T10^[k] n % 2 := by
      rw [htk]
      have : T10^[k] n + res.2.1 * (5 * 2 * m) = T10^[k] n + 2 * (res.2.1 * 5 * m) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    simp [parityWord, ih', hpar]

/-- Universal Stage 3 word uniqueness: for ANY `k`, two actual words of length `k`
    from the same start state `s` with the same `(A, B)` must be identical. -/
theorem word_unique_of_s_A_B (n₁ n₂ k : ℕ)
    (hs : n₁ % 5 = n₂ % 5)
    (hA : (wordAff ⟨n₁ % 5, Nat.mod_lt n₁ (by omega)⟩ (parityWord n₁ k)).2.1 =
          (wordAff ⟨n₂ % 5, Nat.mod_lt n₂ (by omega)⟩ (parityWord n₂ k)).2.1)
    (hB : (wordAff ⟨n₁ % 5, Nat.mod_lt n₁ (by omega)⟩ (parityWord n₁ k)).2.2 =
          (wordAff ⟨n₂ % 5, Nat.mod_lt n₂ (by omega)⟩ (parityWord n₂ k)).2.2) :
    parityWord n₁ k = parityWord n₂ k := by
  have hc1 := wordAff_correct n₁ k
  have hc2 := wordAff_correct n₂ k
  set A := (wordAff ⟨n₁ % 5, Nat.mod_lt n₁ (by omega)⟩ (parityWord n₁ k)).2.1
  set B := (wordAff ⟨n₁ % 5, Nat.mod_lt n₁ (by omega)⟩ (parityWord n₁ k)).2.2
  have h1 : 2 ^ k * T10^[k] n₁ = A * n₁ + B := hc1.2
  have h2 : 2 ^ k * T10^[k] n₂ = A * n₂ + B := by rw [hA, hB]; exact hc2.2
  have hodd : Odd A := wordAff_A_odd _ _
  have hcop2 : Nat.Coprime A (2 ^ k) := (Nat.coprime_two_right.mpr hodd).pow_right k
  have hmod2 : n₁ ≡ n₂ [MOD 2 ^ k] := by
    have hmul : A * n₁ ≡ A * n₂ [MOD 2 ^ k] := by
      have h1' : (A * n₁ + B) % 2 ^ k = 0 := by rw [← h1]; simp
      have h2' : (A * n₂ + B) % 2 ^ k = 0 := by rw [← h2]; simp
      exact Nat.ModEq.add_right_cancel' B (by rw [Nat.ModEq, h1', h2'])
    exact Nat.ModEq.cancel_left_of_coprime hcop2.symm hmul
  have hmod5 : n₁ ≡ n₂ [MOD 5] := hs
  have hcop52 : Nat.Coprime 5 (2 ^ k) := (by decide : Nat.Coprime 5 2).pow_right k
  have hmod : n₁ ≡ n₂ [MOD 5 * 2 ^ k] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop52).mp ⟨hmod5, hmod2⟩
  set M := 5 * 2 ^ k
  have hM : 0 < M := by positivity
  have hq1 : n₁ = n₁ % M + M * (n₁ / M) := (Nat.mod_add_div n₁ M).symm
  have hq2 : n₂ = n₂ % M + M * (n₂ / M) := (Nat.mod_add_div n₂ M).symm
  have hp1 : parityWord n₁ k = parityWord (n₁ % M) k := by
    conv_lhs => rw [hq1]
    exact parityWord_add_five_mul_two_pow (n₁ % M) k (n₁ / M)
  have hp2 : parityWord n₂ k = parityWord (n₂ % M) k := by
    conv_lhs => rw [hq2]
    exact parityWord_add_five_mul_two_pow (n₂ % M) k (n₂ / M)
  rw [hp1, hp2, hmod]

/-- Surjectivity of `(n % 5, parityWord n k)` onto `Fin 5 × {0,1}^k`:
    every combinatorial word `w` from any start state `s : Fin 5` is realized by an
    actual trajectory `n : ℕ` with `n % 5 = s.val` and `parityWord n w.length = w`. -/
theorem parityWord_surj (s : Fin 5) (w : List Bool) :
    ∃ n : ℕ, n % 5 = s.val ∧ parityWord n w.length = w := by
  induction w with
  | nil =>
    exact ⟨s.val, Nat.mod_eq_of_lt s.isLt, rfl⟩
  | cons b w ih =>
    obtain ⟨n, hmod5, hw⟩ := ih
    by_cases hpar : (T10^[w.length] n % 2 == 1) = b
    · exact ⟨n, hmod5, by simp [parityWord, hw, hpar]⟩
    · set n' := n + 5 * 2 ^ w.length
      have hn'5 : n' % 5 = s.val := by
        have h : n' = n + 5 * 2 ^ w.length := rfl
        rw [h, Nat.add_mul_mod_self_left, hmod5]
      have hn'w : parityWord n' w.length = w := by
        have h := parityWord_add_five_mul_two_pow n w.length 1
        simpa [n', hw] using h
      have hc1 := wordAff_correct n w.length
      have hc2 := wordAff_correct n' w.length
      have hfin1 : (⟨n % 5, Nat.mod_lt n (by omega)⟩ : Fin 5) = s := Fin.ext hmod5
      have hfin2 : (⟨n' % 5, Nat.mod_lt n' (by omega)⟩ : Fin 5) = s := Fin.ext hn'5
      simp only [hfin1, hw] at hc1
      simp only [hfin2, hn'w] at hc2
      set res := wordAff s w
      have hdiff : 2 ^ w.length * T10^[w.length] n' =
          2 ^ w.length * (T10^[w.length] n + 5 * res.2.1) := by
        calc
          2 ^ w.length * T10^[w.length] n'
              = res.2.1 * (n + 5 * 2 ^ w.length) + res.2.2 := hc2.2
          _ = (res.2.1 * n + res.2.2) + 2 ^ w.length * (5 * res.2.1) := by ring
          _ = 2 ^ w.length * T10^[w.length] n + 2 ^ w.length * (5 * res.2.1) := by rw [← hc1.2]
          _ = 2 ^ w.length * (T10^[w.length] n + 5 * res.2.1) := by ring
      have htk : T10^[w.length] n' = T10^[w.length] n + 5 * res.2.1 :=
        Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity)) hdiff
      rcases wordAff_A_odd s w with ⟨a, ha⟩
      have hodd : res.2.1 = 2 * a + 1 := ha
      have hflip : (T10^[w.length] n' % 2 == 1) = b := by
        rw [htk, hodd]
        cases b <;> simp only [beq_iff_eq, beq_eq_false_iff_ne] at hpar ⊢ <;> omega
      exact ⟨n', hn'5, by simp [parityWord, hn'w, hflip]⟩

/-- Arbitrary-word Stage 3 uniqueness: for ANY two combinatorial words `w₁, w₂ : List Bool`
    of equal length from the same start state `s : Fin 5`, equal affine coefficients `(A, B)`
    force `w₁ = w₂`. -/
theorem wordAff_unique_of_s_A_B (s : Fin 5) (w₁ w₂ : List Bool)
    (hlen : w₁.length = w₂.length)
    (hA : (wordAff s w₁).2.1 = (wordAff s w₂).2.1)
    (hB : (wordAff s w₁).2.2 = (wordAff s w₂).2.2) :
    w₁ = w₂ := by
  obtain ⟨n₁, hn₁5, hw₁⟩ := parityWord_surj s w₁
  obtain ⟨n₂, hn₂5, hw₂⟩ := parityWord_surj s w₂
  rw [← hlen] at hw₂
  have hfin₁ : (⟨n₁ % 5, Nat.mod_lt n₁ (by omega)⟩ : Fin 5) = s := Fin.ext hn₁5
  have hfin₂ : (⟨n₂ % 5, Nat.mod_lt n₂ (by omega)⟩ : Fin 5) = s := Fin.ext hn₂5
  have heq := word_unique_of_s_A_B n₁ n₂ w₁.length (hn₁5.trans hn₂5.symm)
    (by simp only [hfin₁, hfin₂, hw₁, hw₂]; exact hA)
    (by simp only [hfin₁, hfin₂, hw₁, hw₂]; exact hB)
  rw [← hw₁, ← hw₂]
  exact heq

/-- Stationary distribution numerator `15 * pi(s) = (5, 3, 1, 4, 2)`. -/
def piNum : Fin 5 → ℕ
  | ⟨0, _⟩ => 5
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 2

/-- Stationary distribution `pi = (5, 3, 1, 4, 2) / 15` is invariant under the
    5-state shortcut chain (`2 * piNum u = ∑_{evenDst s = u} piNum s + ∑_{oddDst s = u} piNum s`). -/
theorem pi_stationary (u : Fin 5) :
    2 * piNum u =
      (∑ s : Fin 5, if evenDst s = u then piNum s else 0) +
      (∑ s : Fin 5, if oddDst s = u then piNum s else 0) := by
  fin_cases u <;> decide

/-- Exact Stage 1 integer drift certificate: `2^30 > 2 * 3^8 * 5^5 * 7`, implying
    `μ = (1/30) * ln(2^30 / (3^8 * 5^5 * 7)) > (ln 2)/30 > 1/60` (lifted to `ℝ` in
    `stage1_drift_gt_one_sixtieth_real`). -/
theorem stage1_drift_gt_one_sixtieth :
    2 * 3 ^ 8 * 5 ^ 5 * 7 < 2 ^ 30 := by
  norm_num

/-- Real-valued Stage 1 drift corollary:
    `1 / 60 < (Real.log 2) / 30 < (1 / 30) * Real.log (2^30 / (3^8 * 5^5 * 7))`. -/
theorem stage1_drift_gt_one_sixtieth_real :
    (1 : ℝ) / 60 < Real.log 2 / 30 ∧
    Real.log 2 / 30 < (1 / 30 : ℝ) * Real.log ((2 : ℝ) ^ 30 / (3 ^ 8 * 5 ^ 5 * 7)) := by
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 : ℝ) / 2 ≠ 1)
    rw [one_div, Real.log_inv] at h
    linarith
  have hnat : ((2 * 3 ^ 8 * 5 ^ 5 * 7 : ℕ) : ℝ) < ((2 ^ 30 : ℕ) : ℝ) := by
    exact_mod_cast stage1_drift_gt_one_sixtieth
  have hgt2 : (2 : ℝ) < (2 : ℝ) ^ 30 / (3 ^ 8 * 5 ^ 5 * 7) := by
    rw [lt_div_iff₀ (by positivity)]
    push_cast at hnat
    linarith
  have hlog_gt : Real.log 2 < Real.log ((2 : ℝ) ^ 30 / (3 ^ 8 * 5 ^ 5 * 7)) :=
    Real.log_lt_log (by norm_num) hgt2
  exact ⟨by linarith, by linarith⟩

/-- Stage 1 positive super-eigenvector (6-digit rounding of the Perron–Frobenius vector):
    `u = (1000000, 837748, 965453, 964025, 944908)`. -/
def stage1U : Fin 5 → ℕ
  | ⟨0, _⟩ => 1000000
  | ⟨1, _⟩ => 837748
  | ⟨2, _⟩ => 965453
  | ⟨3, _⟩ => 964025
  | ⟨4, _⟩ => 944908

/-- Rational upper bounds `h_d / 10^8 >= (d / 2)^(11/100)` for `d in {1, 3, 5, 7, 9}`. -/
def stage1H : Fin 5 → ℕ
  | ⟨0, _⟩ => 110604654  -- d = 5
  | ⟨1, _⟩ => 92658807   -- d = 1
  | ⟨2, _⟩ => 114775049  -- d = 7
  | ⟨3, _⟩ => 104561075  -- d = 3
  | ⟨4, _⟩ => 117992222  -- d = 9

/-- Exact integer 100th-power certificate `(10^8)^100 * d^11 ≤ 2^11 * h_d^100` for all
    5 odd digits (lifted to real `rpow` in `stage1_h_bounds_real`). -/
theorem stage1_h_bounds (s : Fin 5) :
    (10 ^ 8 : ℕ) ^ 100 * (oddDig s) ^ 11 ≤ 2 ^ 11 * (stage1H s) ^ 100 := by
  fin_cases s <;> norm_num [oddDig, stage1H]

/-- Real-valued `rpow` upper bound `((oddDig s) / 2)^(11/100) ≤ stage1H s / 10^8` for all
    5 odd digits. -/
theorem stage1_h_bounds_real (s : Fin 5) :
    ((oddDig s : ℝ) / 2) ^ (11 / 100 : ℝ) ≤ (stage1H s : ℝ) / 10 ^ 8 := by
  have hd_pos : (0 : ℝ) < (oddDig s : ℝ) := Nat.cast_pos.mpr (oddDig_pos s)
  have hpow : (((oddDig s : ℝ) / 2) ^ (11 / 100 : ℝ)) ^ (100 : ℕ) ≤
      ((stage1H s : ℝ) / 10 ^ 8) ^ (100 : ℕ) := by
    rw [← Real.rpow_natCast _ 100, ← Real.rpow_mul (by positivity)]
    have h100 : (11 / 100 : ℝ) * (100 : ℕ) = (11 : ℕ) := by norm_num
    rw [h100, Real.rpow_natCast, div_pow, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hr : (((10 ^ 8 : ℕ) ^ 100 * (oddDig s) ^ 11 : ℕ) : ℝ) ≤
        ((2 ^ 11 * (stage1H s) ^ 100 : ℕ) : ℝ) := by
      exact_mod_cast stage1_h_bounds s
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
    linarith only [hr]
  exact le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) (by positivity) hpow

/-- Scaled integer super-eigenvector contraction
    `10^6 * (h_1 * u(evenDst s) + h_d * u(oddDst s)) ≤ 2 * 10^8 * 996423 * u(s)`
    (lifted to real `M u ≤ λ u` in `stage1_moment_contraction_real`). -/
theorem stage1_moment_contraction (s : Fin 5) :
    10 ^ 6 * (92658807 * stage1U (evenDst s) + stage1H s * stage1U (oddDst s)) ≤
      2 * 10 ^ 8 * 996423 * stage1U s := by
  fin_cases s <;> norm_num [stage1U, stage1H, evenDst, oddDst]

/-- Real-valued Stage 1 super-eigenvector moment contraction `M u ≤ λ u` at
    `t = 11 / 100` and `λ = 996423 / 10^6` for all 5 states `s : Fin 5`. -/
theorem stage1_moment_contraction_real (s : Fin 5) :
    (1 / 2 : ℝ) * (((1 : ℝ) / 2) ^ (11 / 100 : ℝ) * (stage1U (evenDst s) : ℝ) +
      ((oddDig s : ℝ) / 2) ^ (11 / 100 : ℝ) * (stage1U (oddDst s) : ℝ)) ≤
      (996423 / 10 ^ 6 : ℝ) * (stage1U s : ℝ) := by
  have h1 : ((1 : ℝ) / 2) ^ (11 / 100 : ℝ) ≤ (92658807 : ℝ) / 10 ^ 8 := by
    simpa [oddDig, stage1H] using stage1_h_bounds_real ⟨1, by decide⟩
  have hs := stage1_h_bounds_real s
  have hstep1 :
      (1 / 2 : ℝ) * (((1 : ℝ) / 2) ^ (11 / 100 : ℝ) * (stage1U (evenDst s) : ℝ) +
        ((oddDig s : ℝ) / 2) ^ (11 / 100 : ℝ) * (stage1U (oddDst s) : ℝ)) ≤
      (1 / 2 : ℝ) * (((92658807 : ℝ) / 10 ^ 8) * (stage1U (evenDst s) : ℝ) +
        ((stage1H s : ℝ) / 10 ^ 8) * (stage1U (oddDst s) : ℝ)) := by
    have hmul1 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (stage1U (evenDst s)))
    have hmul2 := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (stage1U (oddDst s)))
    linarith only [hmul1, hmul2]
  have hr : ((10 ^ 6 * (92658807 * stage1U (evenDst s) + stage1H s * stage1U (oddDst s)) : ℕ) : ℝ) ≤
      ((2 * 10 ^ 8 * 996423 * stage1U s : ℕ) : ℝ) := by
    exact_mod_cast stage1_moment_contraction s
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
  have hstep2 :
      (1 / 2 : ℝ) * (((92658807 : ℝ) / 10 ^ 8) * (stage1U (evenDst s) : ℝ) +
        ((stage1H s : ℝ) / 10 ^ 8) * (stage1U (oddDst s) : ℝ)) ≤
      (996423 / 10 ^ 6 : ℝ) * (stage1U s : ℝ) := by
    linarith only [hr]
  exact hstep1.trans hstep2

end OuroborosNaturalDensity
