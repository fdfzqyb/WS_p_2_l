import Mathlib
import WSp2l.Basic
import WSp2l.Parity
import WSp2l.Reduction
import WSp2l.PLTwo
import WSp2l.LowerEven

/-!
# Moduli `m ≡ 2 (mod 4)`: bounds `2ℓ+2 ≤ WS_m(2,ℓ) ≤ 2ℓ+4`

For `m ≡ 2 (mod 4)`, `m ≥ 6`, `8ℓ ≥ m(m+18)`:

* `feasible_two_mod_four`  : `{1,…,2ℓ+2}` is `Feasible` (lower bound);
* `not_feasible_two_mod_four` : `{1,…,2ℓ+5}` is not `Feasible` if `ℓ` is odd, and `{1,…,2ℓ+4}` is not
  `Feasible` if `ℓ` is even (upper bound, from the parity lemma `pl_two_mod_four` and the generic
  reduction of `Reduction.lean`);
* `exists_isWS_two_mod_four` : the value `WS_m(2,ℓ)` exists and lies in `[2ℓ+2, 2ℓ+4]`, and in
  `[2ℓ+2, 2ℓ+3]` when `ℓ` is even.

The exact value is **not** determined here; computationally it takes all three values `2ℓ+2`, `2ℓ+3`,
`2ℓ+4` and depends on `ℓ` modulo `m²/2` (see `notes/WS_p_2_l.md`).
-/

namespace WSp2l

variable {m l : ℕ}

theorem feasible_two_mod_four (hm4 : m % 4 = 2) (hm6 : 6 ≤ m) (hl : m * (m + 18) ≤ 8 * l) :
    Feasible m l (2 * l + 2) := by
  have : NeZero m := ⟨by omega⟩
  exact feasible_even (M := m / 2) (by omega) (by omega) (by nlinarith)

theorem not_feasible_two_mod_four (hm4 : m % 4 = 2) (hl : m * (m + 18) ≤ 8 * l) :
    (l % 2 = 1 → ¬ Feasible m l (2 * l + 5)) ∧ (l % 2 = 0 → ¬ Feasible m l (2 * l + 4)) := by
  have hPL := pl_two_mod_four hm4 hl
  have hK : 2 * (l / 2) ≤ l := by omega
  exact ⟨fun h => not_feasible_odd_l hPL hK h, fun h => not_feasible_even_l hPL hK h⟩

/-- **Bounds for `m ≡ 2 (mod 4)`.** -/
theorem exists_isWS_two_mod_four (hm4 : m % 4 = 2) (hm6 : 6 ≤ m) (hl : m * (m + 18) ≤ 8 * l) :
    ∃ n, IsWS m l n ∧ 2 * l + 2 ≤ n ∧ n ≤ 2 * l + 4 ∧ (l % 2 = 0 → n ≤ 2 * l + 3) := by
  obtain ⟨hodd, heven⟩ := not_feasible_two_mod_four hm4 hl
  have hfeas := feasible_two_mod_four hm4 hm6 hl
  -- every feasible `k` is at most `2ℓ+4`, and at most `2ℓ+3` for even `ℓ`
  have hbd : ∀ k, Feasible m l k → k ≤ 2 * l + 4 ∧ (l % 2 = 0 → k ≤ 2 * l + 3) := by
    intro k hk
    refine ⟨?_, fun he => ?_⟩
    · by_contra h
      push Not at h
      rcases Nat.mod_two_eq_zero_or_one l with h0 | h1
      · exact heven h0 (hk.mono (by omega))
      · exact hodd h1 (hk.mono (by omega))
    · by_contra h
      push Not at h
      exact heven he (hk.mono (by omega))
  have hbdd : BddAbove {k | Feasible m l k} := ⟨2 * l + 4, fun k hk => (hbd k hk).1⟩
  have hne : ({k | Feasible m l k} : Set ℕ).Nonempty := ⟨_, hfeas⟩
  have hmem : sSup {k | Feasible m l k} ∈ {k | Feasible m l k} := Nat.sSup_mem hne hbdd
  refine ⟨sSup {k | Feasible m l k}, ⟨hmem, fun k hk => le_csSup hbdd hk⟩, ?_, ?_, ?_⟩
  · exact le_csSup hbdd hfeas
  · exact (hbd _ hmem).1
  · exact (hbd _ hmem).2

end WSp2l
