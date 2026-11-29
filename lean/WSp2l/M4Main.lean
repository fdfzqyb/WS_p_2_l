import Mathlib
import WSp2l.Basic
import WSp2l.Reduction
import WSp2l.PL4
import WSp2l.M4Constr
import WSp2l.M4Upper

/-!
# Main theorem for the modulus `4`

**Theorem.** For `ℓ ≥ 2`:
* `WS_4(2,ℓ) = 2ℓ+4` if `ℓ` is odd;
* `WS_4(2,ℓ) = 2ℓ+3` if `ℓ ≡ 0 (mod 4)`;
* `WS_4(2,ℓ) = 2ℓ+1` if `ℓ ≡ 2 (mod 4)`.
-/

open Finset

namespace WSp2l

variable {l : ℕ}

private lemma isWS_of {m l n : ℕ} (hf : Feasible m l n) (hnf : ¬ Feasible m l (n + 1)) :
    IsWS m l n := by
  refine ⟨hf, fun k hk => ?_⟩
  by_contra h
  push Not at h
  exact hnf (hk.mono h)

theorem isWS_four_odd (hl : 2 ≤ l) (hodd : l % 2 = 1) : IsWS 4 l (2 * l + 4) := by
  refine isWS_of ?_ ?_
  · by_cases h1 : l % 4 = 1
    · refine feasible4_odd hodd 2 (by norm_num) (by norm_num) (by omega) ?_
      have h2 : ((l + 2) * (l + 2 + 1)) % 4 = 0 := by
        rw [Nat.mul_mod]
        have a : (l + 2) % 4 = 3 := by omega
        have b : (l + 2 + 1) % 4 = 0 := by omega
        rw [a, b]
      generalize (l + 2) * (l + 2 + 1) = P at h2 ⊢
      omega
    · refine feasible4_odd hodd 4 (by norm_num) (by norm_num) (by omega) ?_
      have h2 : ((l + 2) * (l + 2 + 1)) % 4 = 2 := by
        rw [Nat.mul_mod]
        have a : (l + 2) % 4 = 1 := by omega
        have b : (l + 2 + 1) % 4 = 2 := by omega
        rw [a, b]
      generalize (l + 2) * (l + 2 + 1) = P at h2 ⊢
      omega
  · have := not_feasible_odd_l (pl4 (by omega : 1 ≤ l)) (by omega : 2 * 1 ≤ l) hodd
    have e : 2 * l + 4 + 1 = 2 * l + 5 := by ring
    rw [e]; exact this

theorem isWS_four_zero (hl : 2 ≤ l) (h0 : l % 4 = 0) : IsWS 4 l (2 * l + 3) := by
  refine isWS_of (feasible4_zero h0) ?_
  have := not_feasible_even_l (pl4 (by omega : 1 ≤ l)) (by omega : 2 * 1 ≤ l) (by omega)
  have e : 2 * l + 3 + 1 = 2 * l + 4 := by ring
  rw [e]; exact this

theorem isWS_four_two (hl : 2 ≤ l) (h2 : l % 4 = 2) : IsWS 4 l (2 * l + 1) := by
  refine isWS_of (feasible4_two h2) ?_
  have := not_feasible4_two h2
  have e : 2 * l + 1 + 1 = 2 * l + 2 := by ring
  rw [e]; exact this

end WSp2l
