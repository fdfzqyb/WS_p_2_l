import Mathlib

/-!
# A one-replacement subset-sum lemma

Suppose `P` has at least two elements in every residue class of a set `Q` of classes, and for every
non-zero `d` there are `a, a + d ∈ Q`.  Then for `|Q| ≤ w ≤ |P| - |Q|` the `w`-element subsets of `P`
realize every residue as their sum: start with a `w`-element set `W₀` containing one representative of
every class of `Q` and avoiding another one, and replace one element to shift the sum by `d`.
-/

open Finset

namespace WSp2l

variable {m : ℕ}

lemma exists_sum_subset2 [NeZero m] {P : Finset ℕ} {Q : Finset (ZMod m)}
    (h2 : ∀ q ∈ Q, 2 ≤ (P.filter (fun x : ℕ => (x : ZMod m) = q)).card)
    (hpair : ∀ d : ZMod m, d ≠ 0 → ∃ a ∈ Q, a + d ∈ Q)
    {w : ℕ} (hw1 : Q.card ≤ w) (hw2 : w + Q.card ≤ P.card) (τ : ZMod m) :
    ∃ W ⊆ P, W.card = w ∧ ((∑ x ∈ W, x : ℕ) : ZMod m) = τ := by
  classical
  have hrep : ∀ q ∈ Q, ∃ x y : ℕ, x ∈ P ∧ y ∈ P ∧ x ≠ y ∧ (x : ZMod m) = q ∧ (y : ZMod m) = q := by
    intro q hq
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two (h2 q hq))
    exact ⟨x, y, (mem_filter.mp hx).1, (mem_filter.mp hy).1, hne,
      (mem_filter.mp hx).2, (mem_filter.mp hy).2⟩
  choose! xs ys hxP hyP hxy hxq hyq using hrep
  have hxsinj : Set.InjOn xs (Q : Set (ZMod m)) := by
    intro q hq q' hq' h
    rw [← hxq q (Finset.mem_coe.mp hq), ← hxq q' (Finset.mem_coe.mp hq'), h]
  have hysinj : Set.InjOn ys (Q : Set (ZMod m)) := by
    intro q hq q' hq' h
    rw [← hyq q (Finset.mem_coe.mp hq), ← hyq q' (Finset.mem_coe.mp hq'), h]
  obtain ⟨X0, hX0⟩ : ∃ X0, X0 = Q.image xs := ⟨_, rfl⟩
  obtain ⟨Y0, hY0⟩ : ∃ Y0, Y0 = Q.image ys := ⟨_, rfl⟩
  have hX0c : X0.card = Q.card := by rw [hX0, card_image_of_injOn hxsinj]
  have hY0c : Y0.card = Q.card := by rw [hY0, card_image_of_injOn hysinj]
  have hX0P : X0 ⊆ P := by
    intro x hx; rw [hX0, mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx; exact hxP q hq
  have hY0P : Y0 ⊆ P := by
    intro x hx; rw [hY0, mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx; exact hyP q hq
  have hXY : Disjoint X0 Y0 := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [hX0, mem_image] at hx
    rw [hY0, mem_image] at hy
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨q', hq', hqq⟩ := hy
    have hcast : q' = q := by
      have h1 := hyq q' hq'
      have h2' := hxq q hq
      rw [hqq] at h1
      rw [← h1, h2']
    subst hcast
    exact hxy q' hq' hqq.symm
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = P \ (X0 ∪ Y0) := ⟨_, rfl⟩
  have hXYc : (X0 ∪ Y0).card = 2 * Q.card := by
    rw [card_union_of_disjoint hXY, hX0c, hY0c]; ring
  have hZc : Z.card = P.card - 2 * Q.card := by
    rw [hZ, card_sdiff_of_subset (union_subset hX0P hY0P), hXYc]
  obtain ⟨Z0, hZ0Z, hZ0c⟩ := exists_subset_card_eq (s := Z) (n := w - Q.card) (by omega)
  have hZ0X : Disjoint X0 Z0 := by
    rw [Finset.disjoint_left]; intro x hx hz
    have := hZ0Z hz; rw [hZ] at this
    exact (mem_sdiff.mp this).2 (mem_union_left _ hx)
  have hZ0Y : ∀ y ∈ Y0, y ∉ Z0 := by
    intro y hy hz
    have := hZ0Z hz; rw [hZ] at this
    exact (mem_sdiff.mp this).2 (mem_union_right _ hy)
  obtain ⟨W0, hW0⟩ : ∃ W0, W0 = X0 ∪ Z0 := ⟨_, rfl⟩
  have hW0c : W0.card = w := by
    rw [hW0, card_union_of_disjoint hZ0X, hX0c, hZ0c]; omega
  have hW0P : W0 ⊆ P := by
    rw [hW0]; exact union_subset hX0P (hZ0Z.trans (by rw [hZ]; exact sdiff_subset))
  have hmem : ∀ z ∈ W0, z ∈ X0 ∨ z ∈ Z0 := by
    intro z hz; rw [hW0] at hz; exact mem_union.mp hz
  obtain ⟨d0, hd0⟩ : ∃ d0 : ZMod m, d0 = τ - ((∑ x ∈ W0, x : ℕ) : ZMod m) := ⟨_, rfl⟩
  by_cases hd : d0 = 0
  · refine ⟨W0, hW0P, hW0c, ?_⟩
    rw [hd0, sub_eq_zero] at hd; exact hd.symm
  · obtain ⟨a, haQ, hadQ⟩ := hpair d0 hd
    have hxaW0 : xs a ∈ W0 := by
      rw [hW0]; exact mem_union_left _ (by rw [hX0]; exact mem_image_of_mem xs haQ)
    have hyaY : ys (a + d0) ∈ Y0 := by
      rw [hY0]; exact mem_image_of_mem ys hadQ
    have hynotW0 : ys (a + d0) ∉ W0.erase (xs a) := by
      intro h
      rcases hmem _ (mem_of_mem_erase h) with h' | h'
      · exact (Finset.disjoint_left.mp hXY) h' hyaY
      · exact hZ0Y _ hyaY h'
    refine ⟨insert (ys (a + d0)) (W0.erase (xs a)), ?_, ?_, ?_⟩
    · exact insert_subset (hY0P hyaY) ((erase_subset _ _).trans hW0P)
    · rw [card_insert_of_notMem hynotW0, card_erase_of_mem hxaW0, hW0c]
      have : 0 < Q.card := card_pos.mpr ⟨a, haQ⟩
      omega
    · rw [sum_insert hynotW0, Nat.cast_add]
      have hs := Finset.sum_erase_add W0 (fun x => x) hxaW0
      have hcast : ((xs a : ℕ) : ZMod m) = a := hxq a haQ
      have hs' : ((∑ x ∈ W0.erase (xs a), x : ℕ) : ZMod m) + (a : ZMod m)
          = ((∑ x ∈ W0, x : ℕ) : ZMod m) := by
        have := congrArg (Nat.cast : ℕ → ZMod m) hs
        rw [Nat.cast_add, hcast] at this
        exact this
      rw [hyq _ hadQ]
      have h3 : ((∑ x ∈ W0.erase (xs a), x : ℕ) : ZMod m) = ((∑ x ∈ W0, x : ℕ) : ZMod m) - a := by
        rw [← hs']; ring
      rw [h3, hd0]; ring

end WSp2l
