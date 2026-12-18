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


lemma cnt_Icc_succ {m n r : ℕ} :
    cnt m (Icc 1 (n + 1)) r = cnt m (Icc 1 n) r + (if (n + 1) % m = r then 1 else 0) := by
  classical
  unfold cnt
  have h : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have hnot : n + 1 ∉ (Icc 1 n).filter (fun x => x % m = r) := by
    simp
  rw [h, Finset.filter_insert]
  split_ifs with h1
  · rw [card_insert_of_notMem hnot]
  · rw [add_zero]

lemma succ_div_mod {m n : ℕ} (hm : 0 < m) :
    (n % m + 1 = m → (n + 1) / m = n / m + 1 ∧ (n + 1) % m = 0) ∧
    (n % m + 1 ≠ m → (n + 1) / m = n / m ∧ (n + 1) % m = n % m + 1) := by
  have h := Nat.div_add_mod n m
  have hlt := Nat.mod_lt n hm
  constructor
  · intro h1
    exact (Nat.div_mod_unique hm).mpr ⟨by linarith, hm⟩
  · intro h1
    exact (Nat.div_mod_unique hm).mpr ⟨by linarith, by omega⟩

/-- **Exact class sizes.**  The class of `r` modulo `m` has `n/m + [1 ≤ r ≤ n mod m]` elements in `[1,n]`. -/
theorem cnt_Icc_exact {m r : ℕ} (hm : 0 < m) (hr : r < m) :
    ∀ n, cnt m (Icc 1 n) r = n / m + (if 1 ≤ r ∧ r ≤ n % m then 1 else 0) := by
  intro n
  induction n with
  | zero => simp [cnt]; omega
  | succ n ih =>
    rw [cnt_Icc_succ, ih]
    obtain ⟨hA, hB⟩ := succ_div_mod (m := m) (n := n) hm
    have hlt := Nat.mod_lt n hm
    by_cases h : n % m + 1 = m
    · obtain ⟨e1, e2⟩ := hA h
      rw [e1, e2]
      generalize n % m = t at *
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := hB h
      rw [e1, e2]
      generalize n % m = t at *
      split_ifs <;> omega

/-- The sum of the class sizes over a set `R` of classes. -/
lemma sum_cnt_Icc {m : ℕ} (hm : 0 < m) (n : ℕ) {R : Finset ℕ} (hR : R ⊆ range m) :
    ∑ r ∈ R, cnt m (Icc 1 n) r =
      R.card * (n / m) + (R.filter (fun r => 1 ≤ r ∧ r ≤ n % m)).card := by
  classical
  rw [sum_congr rfl (fun r hr => cnt_Icc_exact hm (mem_range.mp (hR hr)) n)]
  rw [sum_add_distrib, sum_const, smul_eq_mul, Finset.sum_boole]
  simp [mul_comm]

lemma card_filter_le_mod {m n : ℕ} (R : Finset ℕ) :
    (R.filter (fun r => 1 ≤ r ∧ r ≤ n % m)).card ≤ n % m := by
  classical
  calc (R.filter (fun r => 1 ≤ r ∧ r ≤ n % m)).card ≤ (Icc 1 (n % m)).card := by
        apply card_le_card
        intro r hr
        have := (mem_filter.mp hr).2
        exact mem_Icc.mpr this
    _ = n % m := by simp

/-- If all elements of `R` have the same parity, at most `s/2 + 1` of them lie in `[1,s]`. -/
lemma card_filter_le_half {R : Finset ℕ} {p s : ℕ} (hR : ∀ r ∈ R, r % 2 = p) :
    (R.filter (fun r => 1 ≤ r ∧ r ≤ s)).card ≤ s / 2 + 1 := by
  classical
  have : (R.filter (fun r => 1 ≤ r ∧ r ≤ s)).card ≤ (range (s / 2 + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun r => r / 2)
    · intro r hr
      simp only [coe_filter, Set.mem_ofPred_eq] at hr
      simp only [coe_range, Set.mem_Iio]
      omega
    · intro r hr r' hr' h
      simp only [coe_filter, Set.mem_ofPred_eq] at hr hr'
      simp only at h
      have := hR r hr.1
      have := hR r' hr'.1
      omega
  simpa using this

end WSp2l
