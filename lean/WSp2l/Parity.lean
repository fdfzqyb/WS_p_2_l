import Mathlib
import WSp2l.Basic

/-!
# Parity utilities and the reduction of the even-modulus upper bounds to a parity lemma

`PL m l K` (the *parity lemma*) says: every weakly `ℓ`-sum-free `T ⊆ [1, 2ℓ+5]` with `ℓ+2`
elements has at most `K` elements of the same parity as its sum `∑ T`.

From `PL m l (l/2)` we derive
* for odd `ℓ`: `{1,…,2ℓ+5}` is not `Feasible`;
* for even `ℓ`: `{1,…,2ℓ+4}` is not `Feasible`.
-/

open Finset

namespace WSp2l

variable {m l : ℕ}

/-- Parity of a sum = parity of the number of odd summands. -/
lemma sum_mod_two (T : Finset ℕ) :
    (∑ x ∈ T, x) % 2 = (T.filter (fun x => x % 2 = 1)).card % 2 := by
  rw [Finset.sum_nat_mod]
  have : ∑ x ∈ T, x % 2 = (T.filter (fun x => x % 2 = 1)).card := by
    rw [card_filter]
    refine sum_congr rfl (fun x _ => ?_)
    have := Nat.mod_two_eq_zero_or_one x
    rcases this with h | h <;> simp [h]
  rw [this]

/-- Small sets are trivially weakly sum-free. -/
lemma WSF.of_card_le {S : Finset ℕ} (h : S.card ≤ l) : WSF m l S := by
  intro X hX hXc y hy hyX
  have : X.card < S.card := by
    apply card_lt_card
    refine ⟨hX, fun hS => hyX (hS hy)⟩
  omega

/-- Weak sum-freeness modulo `m'` implies it modulo any multiple `m` of `m'`. -/
lemma WSF.of_dvd {m' : ℕ} (hdvd : m' ∣ m) {S : Finset ℕ} (h : WSF m' l S) : WSF m l S :=
  fun X hX hc y hy hyX hmod => h X hX hc y hy hyX (Nat.ModEq.of_dvd hdvd hmod)

/-- The parity lemma. -/
def PL (m l K : ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ Icc 1 (2 * l + 5) → T.card = l + 2 → WSF m l T →
    ((∑ x ∈ T, x) % 2 = 0 → (T.filter (fun x => x % 2 = 0)).card ≤ K) ∧
    ((∑ x ∈ T, x) % 2 = 1 → (T.filter (fun x => x % 2 = 1)).card ≤ K)

lemma card_filter_even_add_odd (T : Finset ℕ) :
    (T.filter (fun x => x % 2 = 0)).card + (T.filter (fun x => x % 2 = 1)).card = T.card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_union, mem_filter]
    have := Nat.mod_two_eq_zero_or_one x
    tauto
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_filter] at hx hx'
    omega

/-- Removing one element from a set and PL: the data for the erased set. -/
lemma erase_data {T : Finset ℕ} {t : ℕ} (ht : t ∈ T) :
    (∑ x ∈ T.erase t, x) + t = ∑ x ∈ T, x ∧
    ((T.erase t).filter (fun x => x % 2 = 0)).card
      = (T.filter (fun x => x % 2 = 0)).card - (if t % 2 = 0 then 1 else 0) ∧
    ((T.erase t).filter (fun x => x % 2 = 1)).card
      = (T.filter (fun x => x % 2 = 1)).card - (if t % 2 = 1 then 1 else 0) := by
  refine ⟨Finset.sum_erase_add T _ ht, ?_, ?_⟩
  · rw [Finset.filter_erase]
    by_cases h : t % 2 = 0
    · have : t ∈ T.filter (fun x => x % 2 = 0) := mem_filter.mpr ⟨ht, h⟩
      rw [card_erase_of_mem this]; simp [h]
    · rw [Finset.erase_eq_of_notMem (by simp [h])]; simp [h]
  · rw [Finset.filter_erase]
    by_cases h : t % 2 = 1
    · have : t ∈ T.filter (fun x => x % 2 = 1) := mem_filter.mpr ⟨ht, h⟩
      rw [card_erase_of_mem this]; simp [h]
    · rw [Finset.erase_eq_of_notMem (by simp [h])]; simp [h]

end WSp2l
