import Mathlib
import WSp2l.Basic
import WSp2l.TwoModFour
import WSp2l.SixCheck
import WSp2l.SixMain

/-!
# `WS_6(2,ℓ)` for `ℓ ≥ 36`

`WS_6(2,ℓ) = 2ℓ + f(ℓ mod 18)` where
`f = 4` for `ℓ ≡ 1, 5`, `f = 3` for `ℓ ≡ 0, 9, 10, 12, 15`, and `f = 2` otherwise.
-/

open Finset

namespace WSp2l

/-- The excess `WS_6(2,ℓ) - 2ℓ` as a function of `ℓ mod 18`. -/
def sixVal (i : ℕ) : ℕ :=
  if i = 1 ∨ i = 5 then 4 else if i = 0 ∨ i = 9 ∨ i = 10 ∨ i = 12 ∨ i = 15 then 3 else 2

lemma sixVal_cases : ∀ i < 18, (Fk 4 i → sixVal i = 4) ∧ (¬ Fk 4 i → Fk 3 i → sixVal i = 3) ∧
    (¬ Fk 3 i → sixVal i = 2) := by decide

variable {l : ℕ}

lemma isWS_six_two (hl : 36 ≤ l) (h3 : ¬ Fk 3 (l % 18)) : IsWS 6 l (2 * l + 2) := by
  refine ⟨feasible_two_mod_four (by norm_num) (by norm_num) (by omega), fun k hk => ?_⟩
  by_contra h
  push Not at h
  exact not_feasible_six hl (Or.inl rfl) h3 (hk.mono (by omega))

lemma isWS_six_three (hl : 36 ≤ l) (h3 : Fk 3 (l % 18)) (h4 : ¬ Fk 4 (l % 18)) :
    IsWS 6 l (2 * l + 3) := by
  refine ⟨feasible_six hl (Or.inl rfl) h3, fun k hk => ?_⟩
  by_contra h
  push Not at h
  exact not_feasible_six hl (Or.inr rfl) h4 (hk.mono (by omega))

lemma isWS_six_four (hl : 36 ≤ l) (h4 : Fk 4 (l % 18)) : IsWS 6 l (2 * l + 4) := by
  refine ⟨feasible_six hl (Or.inr rfl) h4, fun k hk => ?_⟩
  by_contra h
  push Not at h
  have hodd : l % 2 = 1 := by
    have : l % 18 = 1 ∨ l % 18 = 5 := by
      unfold Fk at h4
      omega
    omega
  exact (not_feasible_two_mod_four (m := 6) (by norm_num) (by omega)).1 hodd
    (hk.mono (by omega))

/-- **Theorem (modulus 6).**  For `ℓ ≥ 36`, `WS_6(2,ℓ) = 2ℓ + f(ℓ mod 18)`. -/
theorem isWS_six (hl : 36 ≤ l) : IsWS 6 l (2 * l + sixVal (l % 18)) := by
  have hc := sixVal_cases (l % 18) (Nat.mod_lt _ (by norm_num))
  by_cases h4 : Fk 4 (l % 18)
  · rw [hc.1 h4]; exact isWS_six_four hl h4
  · by_cases h3 : Fk 3 (l % 18)
    · rw [hc.2.1 h4 h3]; exact isWS_six_three hl h3 h4
    · rw [hc.2.2 h3]; exact isWS_six_two hl h3

end WSp2l
