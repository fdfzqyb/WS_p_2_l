import Mathlib
import WSp2l.OddUpper

/-!
# Exact residue-class sizes

In `[1,N]` every residue class modulo `m` has between `N / m` and `N / m + 1` elements, and the class
sizes add up to `N`.
-/

open Finset

namespace WSp2l

variable {m : ℕ}

/-- Sharp lower bound for the size of a residue class in `[1,n]`. -/
lemma card_residue_class_ge' [NeZero m] (n : ℕ) (r : ZMod m) :
    n / m ≤ ((Icc 1 n).filter (fun x : ℕ => (x : ZMod m) = r)).card := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmn : m * (n / m) ≤ n := Nat.mul_div_le _ _
  have hrv : r.val < m := ZMod.val_lt r
  obtain ⟨b, hb⟩ : ∃ b, b = (if r.val = 0 then m else r.val) := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by rw [hb]; split_ifs <;> omega
  have hbm : b ≤ m := by rw [hb]; split_ifs <;> omega
  have hbcast : (b : ZMod m) = r := by
    rw [hb]
    by_cases h0 : r.val = 0
    · simp only [h0, ite_true, ZMod.natCast_self]
      exact ((ZMod.val_eq_zero r).mp h0).symm
    · simp [h0]
  have hmaps : ∀ t ∈ range (n / m),
      b + m * t ∈ (Icc 1 n).filter (fun x : ℕ => (x : ZMod m) = r) := by
    intro t ht
    have htl : t + 1 ≤ n / m := mem_range.mp ht
    have h1 : m * (t + 1) ≤ m * (n / m) := Nat.mul_le_mul_left m htl
    rw [mem_filter, mem_Icc]
    refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
    push_cast
    rw [hbcast, ZMod.natCast_self]; ring
  have hinj : Set.InjOn (fun t : ℕ => b + m * t) (range (n / m) : Set ℕ) := by
    intro s _ t _ hst
    simp only at hst
    exact Nat.eq_of_mul_eq_mul_left hm (by omega)
  have := card_le_card_of_injOn (fun t : ℕ => b + m * t) hmaps hinj
  simpa using this

/-- The class sizes add up to `N`. -/
lemma sum_card_classes [NeZero m] (N : ℕ) :
    ∑ a : ZMod m, ((Icc 1 N).filter (fun x : ℕ => (x : ZMod m) = a)).card = N := by
  classical
  have := card_eq_sum_card_fiberwise (s := Icc 1 N) (t := (univ : Finset (ZMod m)))
    (f := fun x : ℕ => (x : ZMod m)) (fun _ _ => mem_univ _)
  rw [← this]; simp

end WSp2l
