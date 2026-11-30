import Mathlib
import WSp2l.Basic
import WSp2l.FourDvd
import WSp2l.TwoModFour
import WSp2l.SixFinal

/-!
# Moduli `m ≡ 6 (mod 12)`: partial exact values

If `m ≡ 6 (mod 12)` then `6 ∣ m`, so every set that is weakly `ℓ`-sum-free modulo `6` is weakly
`ℓ`-sum-free modulo `m`, i.e. `WS_m(2,ℓ) ≥ WS_6(2,ℓ)`.  Together with the upper bounds for
`m ≡ 2 (mod 4)` this determines `WS_m(2,ℓ)` for `ℓ ≥ m²` in some residue classes of `ℓ` modulo `18`.
-/

namespace WSp2l

variable {m l : ℕ}

theorem isWS_six_dvd (hm12 : m % 12 = 6) (hl : m ^ 2 ≤ l) :
    (l % 18 = 1 ∨ l % 18 = 5 → IsWS m l (2 * l + 4)) ∧
    (l % 18 = 0 ∨ l % 18 = 10 ∨ l % 18 = 12 → IsWS m l (2 * l + 3)) := by
  have hm6 : 6 ≤ m := by omega
  have hm4 : m % 4 = 2 := by omega
  have hdvd : 6 ∣ m := ⟨m / 6, by omega⟩
  have hl36 : 36 ≤ l := by nlinarith [hl, hm6]
  obtain ⟨n, hn, hlo, hhi, hev⟩ := exists_isWS_two_mod_four hm4 hm6 hl
  have hsix := (isWS_six hl36).1
  constructor
  · intro h
    have hv : sixVal (l % 18) = 4 := by rcases h with h | h <;> rw [h] <;> decide
    rw [hv] at hsix
    have hfeas : Feasible m l (2 * l + 4) := Feasible.of_dvd hdvd hsix
    have hle : 2 * l + 4 ≤ n := hn.2 hfeas
    have hn4 : n = 2 * l + 4 := by omega
    rw [← hn4]; exact hn
  · intro h
    have hv : sixVal (l % 18) = 3 := by rcases h with h | h | h <;> rw [h] <;> decide
    rw [hv] at hsix
    have hfeas : Feasible m l (2 * l + 3) := Feasible.of_dvd hdvd hsix
    have hle : 2 * l + 3 ≤ n := hn.2 hfeas
    have hn3 : n = 2 * l + 3 := by
      have := hev (by omega)
      omega
    rw [← hn3]; exact hn

end WSp2l
