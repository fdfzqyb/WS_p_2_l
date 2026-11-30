import Mathlib
import WSp2l.Basic
import WSp2l.OddUpper2
import WSp2l.OddLower2

/-!
# Main theorem for odd moduli, improved range

**Theorem.** For odd `m ≥ 5` and `4ℓ ≥ m(m+3)`, `WS_m(2,ℓ) = 2ℓ+2`.

(`OddMain.lean` proved the same under the stronger hypothesis `ℓ ≥ m²`.)
-/

open Finset

namespace WSp2l

variable {m l : ℕ}

theorem not_feasible_odd2 [NeZero m] (hodd : Odd m) (hl : m * (m + 3) ≤ 4 * l) :
    ¬ Feasible m l (2 * l + 3) := by
  classical
  rintro ⟨A, B, hU, hD, hA, hB⟩
  have hcardU : (A ∪ B).card = 2 * l + 3 := by rw [hU]; simp
  have hle : (A ∪ B).card ≤ A.card + B.card := card_union_le A B
  by_cases hAc : l + 2 ≤ A.card
  · exact no_big_class2 hodd hl (hU ▸ subset_union_left) hAc hA
  · by_cases hBc : l + 2 ≤ B.card
    · exact no_big_class2 hodd hl (hU ▸ subset_union_right) hBc hB
    · omega

theorem isWS_odd2 [NeZero m] (hodd : Odd m) (hm5 : 5 ≤ m) (hl : m * (m + 3) ≤ 4 * l) :
    IsWS m l (2 * l + 2) := by
  have hl1 : m + 1 ≤ l := by nlinarith [hl, hm5]
  refine ⟨feasible_odd2 hodd hm5 hl1, ?_⟩
  intro k hk
  by_contra h
  push Not at h
  exact not_feasible_odd2 hodd hl (Feasible.mono hk (by omega))

end WSp2l
