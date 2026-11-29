import Mathlib

/-!
# A subset-sum lemma by swapping

If a finite set `P ⊆ ℕ` contains `m-1` elements `E` of residue class `r` and `m-1` elements `F` of
residue class `r+1` (modulo `m`), then for every `w` with `m-1 ≤ w ≤ |P| - (m-1)` and every target
residue `τ`, there is a `w`-element subset of `P` whose sum is `τ` modulo `m`.
-/

open Finset

namespace WSp2l

variable {m : ℕ}

/-- Sum of the residues over a set in a single residue class. -/
lemma cast_sum_of_class [NeZero m] {S : Finset ℕ} {r : ZMod m}
    (h : ∀ x ∈ S, (x : ZMod m) = r) : ((∑ x ∈ S, x : ℕ) : ZMod m) = S.card • r := by
  rw [Nat.cast_sum]
  rw [sum_congr rfl h, sum_const]

lemma exists_sum_subset [NeZero m] {P E F : Finset ℕ} {r : ZMod m}
    (hE : E ⊆ P) (hF : F ⊆ P) (hEc : E.card = m - 1) (hFc : F.card = m - 1)
    (hEr : ∀ x ∈ E, (x : ZMod m) = r) (hFr : ∀ x ∈ F, (x : ZMod m) = r + 1)
    {w : ℕ} (hw1 : m - 1 ≤ w) (hw2 : w + (m - 1) ≤ P.card) (τ : ZMod m) :
    ∃ W ⊆ P, W.card = w ∧ ((∑ x ∈ W, x : ℕ) : ZMod m) = τ := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hEF : Disjoint E F := by
    rw [Finset.disjoint_left]
    intro x hxE hxF
    have h1 := hEr x hxE
    have h2 := hFr x hxF
    rw [h1] at h2
    -- r = r + 1 is impossible only if 1 ≠ 0 in ZMod m; handle m = 1 separately below
    have : (1 : ZMod m) = 0 := by
      have := congrArg (fun z => z - r) h2
      simpa using this.symm
    have hm1 : m = 1 := by
      have := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using this)
      exact Nat.dvd_one.mp this
    subst hm1
    simp at hEc
    simp [hEc] at hxE
  -- the extra part
  set Z := P \ (E ∪ F) with hZ
  have hEFc : (E ∪ F).card = 2 * (m - 1) := by
    rw [card_union_of_disjoint hEF, hEc, hFc]; ring
  have hZc : Z.card = P.card - 2 * (m - 1) := by
    rw [hZ, card_sdiff_of_subset (union_subset hE hF), hEFc]
  obtain ⟨X, hXZ, hXc⟩ := exists_subset_card_eq (s := Z) (n := w - (m - 1)) (by omega)
  have hXE : Disjoint X E := by
    rw [Finset.disjoint_left]; intro x hx hxE
    have := hXZ hx; rw [hZ] at this
    exact (mem_sdiff.mp this).2 (mem_union_left _ hxE)
  have hXF : Disjoint X F := by
    rw [Finset.disjoint_left]; intro x hx hxF
    have := hXZ hx; rw [hZ] at this
    exact (mem_sdiff.mp this).2 (mem_union_right _ hxF)
  set W0 := E ∪ X with hW0
  have hW0c : W0.card = w := by
    rw [hW0, card_union_of_disjoint hXE.symm, hEc, hXc]; omega
  have hW0P : W0 ⊆ P := union_subset hE (hXZ.trans sdiff_subset)
  have hFW0 : Disjoint F W0 := by
    rw [hW0, Finset.disjoint_union_right]; exact ⟨hEF.symm, hXF.symm⟩
  -- choose the number of swaps
  set s0 : ZMod m := ((∑ x ∈ W0, x : ℕ) : ZMod m) with hs0
  set j : ℕ := (τ - s0).val with hj
  have hjlt : j < m := ZMod.val_lt _
  obtain ⟨Ej, hEjE, hEjc⟩ := exists_subset_card_eq (s := E) (n := j) (by omega)
  obtain ⟨Fj, hFjF, hFjc⟩ := exists_subset_card_eq (s := F) (n := j) (by omega)
  have hEjW0 : Ej ⊆ W0 := hEjE.trans subset_union_left
  refine ⟨(W0 \ Ej) ∪ Fj, ?_, ?_, ?_⟩
  · exact union_subset (sdiff_subset.trans hW0P) (hFjF.trans hF)
  · have hdis : Disjoint (W0 \ Ej) Fj := by
      rw [Finset.disjoint_left]; intro x hx hxF
      exact (Finset.disjoint_left.mp hFW0) (hFjF hxF) (mem_sdiff.mp hx).1
    rw [card_union_of_disjoint hdis, card_sdiff_of_subset hEjW0, hW0c, hEjc, hFjc]
    omega
  · have hdis : Disjoint (W0 \ Ej) Fj := by
      rw [Finset.disjoint_left]; intro x hx hxF
      exact (Finset.disjoint_left.mp hFW0) (hFjF hxF) (mem_sdiff.mp hx).1
    rw [sum_union hdis]
    have hsplit : ∑ x ∈ W0 \ Ej, x + ∑ x ∈ Ej, x = ∑ x ∈ W0, x := sum_sdiff hEjW0
    have hcE : ((∑ x ∈ Ej, x : ℕ) : ZMod m) = j • r := by
      rw [cast_sum_of_class (fun x hx => hEr x (hEjE hx)), hEjc]
    have hcF : ((∑ x ∈ Fj, x : ℕ) : ZMod m) = j • (r + 1) := by
      rw [cast_sum_of_class (fun x hx => hFr x (hFjF hx)), hFjc]
    have hcsplit : ((∑ x ∈ W0 \ Ej, x : ℕ) : ZMod m) + ((∑ x ∈ Ej, x : ℕ) : ZMod m) = s0 := by
      rw [← Nat.cast_add, hsplit]
    have hjcast : (j : ZMod m) = τ - s0 := by rw [hj, ZMod.natCast_zmod_val]
    have e1 : ((∑ x ∈ W0 \ Ej, x : ℕ) : ZMod m) = s0 - j • r := by
      rw [← hcsplit, hcE]; ring
    rw [Nat.cast_add, e1, hcF]
    simp only [nsmul_eq_mul]
    rw [hjcast]; ring

end WSp2l
