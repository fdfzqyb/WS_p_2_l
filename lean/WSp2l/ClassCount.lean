import Mathlib
import WSp2l.Basic
import WSp2l.SixCls

/-!
# Class sizes in `[1,n]`

A residue class modulo `m` has between `n/m - 1` and `n/m + 1` elements in `[1,n]`, and `cnt` is
additive on disjoint unions.
-/

open Finset

namespace WSp2l

/-- A residue class has at most `n/m + 1` elements in `[1,n]`. -/
lemma cnt_Icc_le {m n r : ℕ} : cnt m (Icc 1 n) r ≤ n / m + 1 := by
  unfold cnt
  have : ((Icc 1 n).filter (fun x => x % m = r)).card ≤ (range (n / m + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x / m)
    · intro x hx
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx
      simp only [coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hx.1.2)
    · intro x hx y hy hxy
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx hy
      simp only at hxy
      have h := Nat.div_add_mod x m
      have h' := Nat.div_add_mod y m
      rw [hxy, hx.2, ← hy.2] at h
      exact h.symm.trans h'
  simpa using this

/-- A residue class has at least `n/m - 1` elements in `[1,n]`. -/
lemma cnt_Icc_ge {m n r : ℕ} (hm : 0 < m) (hr : r < m) : n / m - 1 ≤ cnt m (Icc 1 n) r := by
  unfold cnt
  have hq : m * (n / m) ≤ n := Nat.mul_div_le n m
  have : (range (n / m - 1)).card ≤ ((Icc 1 n).filter (fun x => x % m = r)).card := by
    apply Finset.card_le_card_of_injOn (fun j => r + m * (j + 1))
    · intro j hj
      simp only [coe_range, Set.mem_Iio] at hj
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
      refine ⟨⟨by nlinarith, ?_⟩, ?_⟩
      · have : m * (j + 1) ≤ m * (n / m - 1) := Nat.mul_le_mul_left m (by omega)
        have h2 : m * (n / m - 1) + m = m * (n / m) := by
          rw [Nat.mul_sub_one]; have : m ≤ m * (n / m) := by nlinarith [Nat.pos_of_ne_zero (by omega : n / m ≠ 0)]
          omega
        omega
      · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hr
    · intro j hj k hk h
      simp only at h
      have : m * (j + 1) = m * (k + 1) := by omega
      have := Nat.eq_of_mul_eq_mul_left hm this
      omega
  simpa using this

lemma cnt_union_of_disjoint {m : ℕ} {A B : Finset ℕ} (h : Disjoint A B) (r : ℕ) :
    cnt m (A ∪ B) r = cnt m A r + cnt m B r := by
  unfold cnt
  rw [Finset.filter_union, card_union_of_disjoint (Finset.disjoint_filter_filter h)]

end WSp2l
