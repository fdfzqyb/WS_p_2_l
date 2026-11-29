import Mathlib
import WSp2l.Basic
import WSp2l.OddUpper
import WSp2l.OddLower

/-!
# Main theorem for odd moduli

**Theorem.** For odd `m ≥ 5` and `ℓ ≥ m²`, `WS_m(2,ℓ) = 2ℓ+2`; that is, `2ℓ+2` is the largest `n` such
that `{1,…,n}` can be split into two sets that are weakly `ℓ`-sum-free modulo `m`.
-/

namespace WSp2l

variable {m l : ℕ}

theorem isWS_odd [NeZero m] (hodd : Odd m) (hm5 : 5 ≤ m) (hl : m ^ 2 ≤ l) :
    IsWS m l (2 * l + 2) := by
  refine ⟨feasible_odd hodd hm5 hl, ?_⟩
  intro k hk
  by_contra h
  push Not at h
  exact not_feasible_odd hodd hl (Feasible.mono hk (by omega))

end WSp2l
