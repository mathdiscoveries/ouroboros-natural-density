/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosNaturalDensity.Stage1Moment

@[expose] public section

namespace OuroborosNaturalDensity

/-- Forward evaluation of a parity word stored oldest-first (`false` = even, `true` = odd). -/
def wordAffFwd (s : Fin 5) (w : List Bool) : Fin 5 × ℕ × ℕ :=
  wordAff s w.reverse

/-- Helper: pad a forward word with `k` even steps. -/
def padZeros (k : ℕ) : List Bool :=
  List.replicate k false

/-- Connector from state `s` to state `0`. -/
def connTo0 : Fin 5 → List Bool
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [false, true]
  | ⟨2, _⟩ => [true]
  | ⟨3, _⟩ => [true]
  | ⟨4, _⟩ => [false, true]

/-- Connector from state `0` back to state `s`. -/
def connFrom0 : Fin 5 → List Bool
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [true, false, false, false]
  | ⟨2, _⟩ => [true, false, false]
  | ⟨3, _⟩ => [true]
  | ⟨4, _⟩ => [true, false]

/-- Build a length-9 loop at state `s` with a length-3 core at state `0`. -/
def makeLoop (s : Fin 5) (core : List Bool) : List Bool :=
  let to0 := connTo0 s
  let fr0 := connFrom0 s
  to0 ++ padZeros (9 - to0.length - fr0.length - 3) ++ core ++ fr0

/-- Length-9 loop pair A (`to0 ++ pad ++ [0,1,1] ++ fr0`) for state `s`. -/
def offsetLoopA (s : Fin 5) : List Bool :=
  makeLoop s [false, true, true]

/-- Length-9 loop pair B (`to0 ++ pad ++ [1,1,0] ++ fr0`) for state `s`. -/
def offsetLoopB (s : Fin 5) : List Bool :=
  makeLoop s [true, true, false]

/-- Expected common odd product for the length-9 offset-difference loop pair at state `s`. -/
def offsetCommonA : Fin 5 → ℕ
  | ⟨0, _⟩ => 15
  | ⟨1, _⟩ => 225
  | ⟨2, _⟩ => 525
  | ⟨3, _⟩ => 225
  | ⟨4, _⟩ => 525

/-- Expected exact offset difference `Delta_s` for state `s`. -/
def offsetDelta : Fin 5 → ℕ
  | ⟨0, _⟩ => 320
  | ⟨1, _⟩ => 100
  | ⟨2, _⟩ => 200
  | ⟨3, _⟩ => 800
  | ⟨4, _⟩ => 400

theorem offsetLoop_lengths (s : Fin 5) :
    (offsetLoopA s).length = 9 ∧ (offsetLoopB s).length = 9 := by
  fin_cases s <;> decide

theorem offsetLoop_returns_to_state (s : Fin 5) :
    (wordAffFwd s (offsetLoopA s)).1 = s ∧ (wordAffFwd s (offsetLoopB s)).1 = s := by
  fin_cases s <;> decide

theorem offsetLoop_common_product (s : Fin 5) :
    (wordAffFwd s (offsetLoopA s)).2.1 = offsetCommonA s ∧
    (wordAffFwd s (offsetLoopB s)).2.1 = offsetCommonA s := by
  fin_cases s <;> decide

theorem offsetLoop_exact_diff (s : Fin 5) :
    (wordAffFwd s (offsetLoopA s)).2.2 =
      (wordAffFwd s (offsetLoopB s)).2.2 + offsetDelta s := by
  fin_cases s <;> decide

theorem offsetDelta_lcm_eq_1600 :
    Nat.lcm (offsetDelta 0)
      (Nat.lcm (offsetDelta 1)
        (Nat.lcm (offsetDelta 2)
          (Nat.lcm (offsetDelta 3) (offsetDelta 4)))) = 1600 := by
  decide

/-- Length-9 ratio-15 product anti-concentration loop (`000` core) for state `s`. -/
def prodLoop000 (s : Fin 5) : List Bool :=
  makeLoop s [false, false, false]

theorem prodLoop000_length_and_return (s : Fin 5) :
    (prodLoop000 s).length = 9 ∧ (wordAffFwd s (prodLoop000 s)).1 = s := by
  fin_cases s <;> decide

/-- Exact ratio-15 product anti-concentration certificate: at every state `s`,
    the two length-9 loops `prodLoop000 s` and `offsetLoopA s` satisfy `A_A = 15 * A_0`. -/
theorem prodLoop_ratio_15 (s : Fin 5) :
    (wordAffFwd s (offsetLoopA s)).2.1 = 15 * (wordAffFwd s (prodLoop000 s)).2.1 := by
  fin_cases s <;> decide

end OuroborosNaturalDensity
