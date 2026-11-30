import Mathlib

/-!
# Pure arithmetic for the parity lemma (`4 ∣ m`, `m = 4 s₀`, `ℓ ≥ m² = 16 s₀²`)

Here `c = (2ℓ+5)/(4 s₀) + 1` is the maximal size of a residue class mod `m` in `[1, 2ℓ+5]`, so
* `K1 : c · 4 s₀ ≤ 2ℓ+5+4 s₀`,  `K3 : 2ℓ+5 < c · 4 s₀`.
-/

namespace WSp2l

/-- Lower bound for `c`: `c ≥ 3 s₀ + 2`. -/
lemma arith_c_ge {s0 l c : ℕ} (hs0 : 0 < s0) (hK2 : 16 * s0 ^ 2 ≤ l)
    (hK3 : 2 * l + 5 < c * (4 * s0)) : 3 * s0 + 2 ≤ c := by
  by_contra h
  push Not at h
  have h1 : c ≤ 3 * s0 + 1 := by omega
  have h2 : c * (4 * s0) ≤ (3 * s0 + 1) * (4 * s0) := Nat.mul_le_mul_right _ h1
  nlinarith

/-- Step 3: `2 b ≤ q`. -/
lemma arith_two_b_le_q {s0 l c p q a b : ℕ}
    (hK1 : c * (4 * s0) ≤ 2 * l + 5 + 4 * s0) (hK2 : 16 * s0 ^ 2 ≤ l)
    (hK3 : 2 * l + 5 < c * (4 * s0))
    (hb : b ≤ s0) (hp : p = a + b) (ha : a ≤ s0)
    (E1 : l + 2 ≤ p + c * q + 2 * c * (s0 - b)) : 2 * b ≤ q := by
  by_contra hcon
  push Not at hcon
  obtain ⟨b', hb'⟩ : ∃ b', s0 = b + b' := ⟨s0 - b, by omega⟩
  have hsub : s0 - b = b' := by omega
  rw [hsub] at E1
  have hq : q + 2 * b' + 1 ≤ 2 * s0 := by omega
  have h1 : c * (q + 2 * b' + 1) ≤ c * (2 * s0) := Nat.mul_le_mul_left c hq
  have hp2 : p ≤ 2 * s0 := by omega
  have h2 : 2 * (l + 2 + c) ≤ 4 * s0 + 4 * (c * s0) := by nlinarith
  have h3 : 2 * c ≤ 8 * s0 + 1 := by nlinarith
  have h4 : c ≤ 4 * s0 := by omega
  have h5 : c * (4 * s0) ≤ (4 * s0) * (4 * s0) := Nat.mul_le_mul_right _ h4
  nlinarith

/-- Unsaturated case: `q < s₀` forces `2 (p + c q) ≤ ℓ`. -/
lemma arith_unsat {s0 l c p q a b : ℕ} (hs0 : 0 < s0)
    (hK1 : c * (4 * s0) ≤ 2 * l + 5 + 4 * s0) (hK2 : 16 * s0 ^ 2 ≤ l)
    (hK3 : 2 * l + 5 < c * (4 * s0))
    (hb : b ≤ s0) (hp : p = a + b) (ha : a ≤ s0) (hq : q + 1 ≤ s0) :
    2 * (p + c * q) ≤ l := by
  have hc := arith_c_ge hs0 hK2 hK3
  have hp2 : p ≤ 2 * s0 := by omega
  have h1 : c * (q + 1) ≤ c * s0 := Nat.mul_le_mul_left c hq
  nlinarith

/-- The saturated case: `q = s₀` forces `2a = s₀ = 2b` and `p = s₀`. -/
lemma arith_sat {s0 p q a b : ℕ} (hp : p = a + b) (hqs : q = s0)
    (h2b : 2 * b ≤ q) (E2 : q + 2 * a ≤ 2 * s0) (E3 : q ≤ a + b) :
    2 * a = s0 ∧ 2 * b = s0 ∧ p = s0 := by
  omega

end WSp2l
