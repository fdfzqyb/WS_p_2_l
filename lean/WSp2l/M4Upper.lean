import Mathlib
import WSp2l.Basic
import WSp2l.Parity
import WSp2l.Reduction
import WSp2l.PL4
import WSp2l.M4Constr

/-!
# Modulus 4: the extra upper bound for `ℓ ≡ 2 (mod 4)`

For `ℓ ≡ 2 (mod 4)`, `{1,…,2ℓ+2}` is not `Feasible` for the modulus `4`.
-/

open Finset

namespace WSp2l

variable {l : ℕ}

/-- A class of size `ℓ+1` with even sum is impossible when it has to be all-even with sum `≡ 0`. -/
lemma even_sum_class_false (hl : l % 4 = 2) {Y : Finset ℕ}
    (hYI : Y ⊆ Icc 1 (2 * l + 2)) (hYc : Y.card = l + 1) (hW : WSF 4 l Y)
    (hσ : (∑ x ∈ Y, x) % 2 = 0) : False := by
  classical
  have hcrit := (wsf_iff_of_card_eq_add_one hYc).mp hW
  have hpar := sum_mod_two Y
  by_cases h0 : (∑ x ∈ Y, x) % 4 = 0
  · -- no even element
    have hall : ∀ y ∈ Y, y % 2 = 1 := by
      intro y hy
      by_contra hye
      apply hcrit y hy
      unfold Nat.ModEq; omega
    have hfilt : Y.filter (fun x => x % 2 = 1) = Y := filter_true_of_mem hall
    rw [hfilt, hYc] at hpar
    omega
  · -- sum ≡ 2 mod 4: no odd element, so Y is the set of all evens
    have h2 : (∑ x ∈ Y, x) % 4 = 2 := by omega
    have hall : ∀ y ∈ Y, y % 2 = 0 := by
      intro y hy
      by_contra hye
      apply hcrit y hy
      unfold Nat.ModEq; omega
    have hEvc : ((Icc 1 (2 * (l + 1))).filter (fun x : ℕ => x % 2 = 0)).card = l + 1 :=
      card_evens (l + 1)
    have hsub : Y ⊆ (Icc 1 (2 * (l + 1))).filter (fun x : ℕ => x % 2 = 0) := by
      intro x hx
      have := hYI hx
      rw [mem_filter]; refine ⟨?_, hall x hx⟩
      simp only [mem_Icc] at this ⊢; omega
    have heq : Y = (Icc 1 (2 * (l + 1))).filter (fun x : ℕ => x % 2 = 0) :=
      eq_of_subset_of_card_le hsub (by rw [hEvc, hYc])
    have hs : ∑ x ∈ Y, x = (l + 1) * (l + 1 + 1) := by rw [heq, sum_evens]
    have hprod : ((l + 1) * (l + 1 + 1)) % 4 = 0 := by
      rw [Nat.mul_mod]
      have h1 : (l + 1) % 4 = 3 := by omega
      have h2 : (l + 1 + 1) % 4 = 0 := by omega
      rw [h1, h2]
    rw [hs] at h2
    omega


/-- Sizes `ℓ+2` and `ℓ`. -/
lemma two_zero (hl : l % 4 = 2) {X Y : Finset ℕ} (hU : X ∪ Y = Icc 1 (2 * l + 2))
    (hD : Disjoint X Y) (hXc : X.card = l + 2) (hYc : Y.card = l) (hWX : WSF 4 l X) : False := by
  classical
  have hXI : X ⊆ Icc 1 (2 * l + 5) := by
    intro z hz
    have : z ∈ Icc 1 (2 * l + 2) := by rw [← hU]; exact mem_union_left Y hz
    simp only [mem_Icc] at this ⊢; omega
  have hpl := pl4 (by omega : 1 ≤ l) X hXI hXc hWX
  have hσ := sum_mod_two X
  have hEOX := card_filter_even_add_odd X
  have hEOY := card_filter_even_add_odd Y
  have hn : 2 * l + 2 = 2 * (l + 1) := by ring
  have hEvc : ((Icc 1 (2 * l + 2)).filter (fun x : ℕ => x % 2 = 0)).card = l + 1 := by
    rw [hn, card_evens]
  have hOdc : ((Icc 1 (2 * l + 2)).filter (fun x : ℕ => x % 2 = 1)).card = l + 1 := by
    rw [hn, card_odds]
  have hsplitE : (X.filter (fun x => x % 2 = 0)).card + (Y.filter (fun x => x % 2 = 0)).card
      = l + 1 := by
    rw [← card_union_of_disjoint (hD.mono (filter_subset _ _) (filter_subset _ _)),
      ← filter_union, hU, hEvc]
  have hsplitO : (X.filter (fun x => x % 2 = 1)).card + (Y.filter (fun x => x % 2 = 1)).card
      = l + 1 := by
    rw [← card_union_of_disjoint (hD.mono (filter_subset _ _) (filter_subset _ _)),
      ← filter_union, hU, hOdc]
  by_cases hs : (∑ x ∈ X, x) % 2 = 0
  · have := hpl.1 hs
    omega
  · have hs1 : (∑ x ∈ X, x) % 2 = 1 := by omega
    have hO1 := hpl.2 hs1
    -- X contains all evens, plus exactly one odd number `o`
    have hEX : (X.filter (fun x => x % 2 = 0)).card = l + 1 := by omega
    have hOX : (X.filter (fun x => x % 2 = 1)).card = 1 := by omega
    obtain ⟨o, ho⟩ := Finset.card_eq_one.mp hOX
    have hEvX : X.filter (fun x => x % 2 = 0) =
        (Icc 1 (2 * (l + 1))).filter (fun x : ℕ => x % 2 = 0) := by
      apply eq_of_subset_of_card_le
      · intro x hx
        rw [mem_filter] at hx ⊢
        have := hXI hx.1
        simp only [mem_Icc] at this ⊢
        have hxI : x ∈ Icc 1 (2 * l + 2) := by rw [← hU]; exact mem_union_left Y hx.1
        simp only [mem_Icc] at hxI
        exact ⟨⟨hxI.1, by omega⟩, hx.2⟩
      · rw [card_evens, hEX]
    have hsumX : ∑ x ∈ X, x = (l + 1) * (l + 1 + 1) + o := by
      have h1 := Finset.sum_filter_add_sum_filter_not X (fun x => x % 2 = 0) (fun x => x)
      have h2 : X.filter (fun x => ¬ x % 2 = 0) = X.filter (fun x => x % 2 = 1) :=
        filter_congr (fun x _ => by omega)
      rw [h2, ho, sum_singleton, hEvX, sum_evens] at h1
      omega
    have hoX : o ∈ X := by
      have : o ∈ X.filter (fun x => x % 2 = 1) := by rw [ho]; exact mem_singleton_self o
      exact (mem_filter.mp this).1
    have ho2 : o % 2 = 1 := by
      have : o ∈ X.filter (fun x => x % 2 = 1) := by rw [ho]; exact mem_singleton_self o
      exact (mem_filter.mp this).2
    have h2X : 2 ∈ X := by
      have : 2 ∈ X.filter (fun x => x % 2 = 0) := by
        rw [hEvX, mem_filter, mem_Icc]; exact ⟨⟨by norm_num, by omega⟩, by norm_num⟩
      exact (mem_filter.mp this).1
    have hcrit := (wsf_iff_of_card_eq_add_two hXc).mp hWX o hoX 2 h2X (by omega)
    apply hcrit
    unfold Nat.ModEq
    have hprod : ((l + 1) * (l + 1 + 1)) % 4 = 0 := by
      rw [Nat.mul_mod]
      have h1 : (l + 1) % 4 = 3 := by omega
      have h2 : (l + 1 + 1) % 4 = 0 := by omega
      rw [h1, h2]
    rw [hsumX]
    generalize (l + 1) * (l + 1 + 1) = P at hprod ⊢
    omega

/-- Both sizes `ℓ+1`. -/
lemma mid_mid (hl : l % 4 = 2) {X Y : Finset ℕ} (hU : X ∪ Y = Icc 1 (2 * l + 2))
    (hD : Disjoint X Y) (hXc : X.card = l + 1) (hYc : Y.card = l + 1)
    (hWX : WSF 4 l X) (hWY : WSF 4 l Y) : False := by
  classical
  have hXI : X ⊆ Icc 1 (2 * l + 2) := hU ▸ subset_union_left
  have hYI : Y ⊆ Icc 1 (2 * l + 2) := hU ▸ subset_union_right
  have htot : (∑ x ∈ X, x) + (∑ x ∈ Y, x) = (l + 1) * (2 * l + 3) := by
    rw [← sum_union hD, hU]
    have : (∑ x ∈ Icc 1 (2 * l + 2), x) * 2 = ((l + 1) * (2 * l + 3)) * 2 := by
      rw [sum_Icc_id]; ring
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) this
  have hodd : ((l + 1) * (2 * l + 3)) % 2 = 1 := by
    rw [Nat.mul_mod]
    have h1 : (l + 1) % 2 = 1 := by omega
    have h2 : (2 * l + 3) % 2 = 1 := by omega
    rw [h1, h2]
  rw [← htot] at hodd
  by_cases hs : (∑ x ∈ X, x) % 2 = 0
  · exact even_sum_class_false hl hXI hXc hWX hs
  · have : (∑ x ∈ Y, x) % 2 = 0 := by omega
    exact even_sum_class_false hl hYI hYc hWY this

theorem not_feasible4_two (hl : l % 4 = 2) : ¬ Feasible 4 l (2 * l + 2) := by
  classical
  rintro ⟨A, B, hU, hD, hA, hB⟩
  have hcardU : (A ∪ B).card = 2 * l + 2 := by rw [hU]; simp
  have hcard : A.card + B.card = 2 * l + 2 := by
    rw [← card_union_of_disjoint hD]; exact hcardU
  have hIcc : Icc 1 (2 * l + 2) ⊆ Icc 1 (2 * l + 5) := Icc_subset_Icc le_rfl (by omega)
  have hn : 2 * l + 2 = 2 * (l + 1) := by ring
  -- a class with at least `ℓ+3` elements is impossible
  have big : ∀ (X Y : Finset ℕ), X ∪ Y = Icc 1 (2 * l + 2) → WSF 4 l X →
      l + 3 ≤ X.card → X.card + Y.card = 2 * l + 2 → False := by
    intro X Y hXY hWX hXc hsz
    have hXI : X ⊆ Icc 1 (2 * l + 5) := by
      intro z hz; apply hIcc; rw [← hXY]; exact mem_union_left Y hz
    have hodd := all_odd_of_big (pl4 (by omega : 1 ≤ l)) (by omega : 2 * 1 ≤ l) hXI hWX hXc
    have hsub : (Icc 1 (2 * (l + 1))).filter (fun x : ℕ => x % 2 = 0) ⊆ Y := by
      intro x hx
      rw [mem_filter, mem_Icc] at hx
      have : x ∈ X ∪ Y := by rw [hXY, mem_Icc]; omega
      rcases mem_union.mp this with h | h
      · exact absurd (hodd x h) (by omega)
      · exact h
    have := card_le_card hsub
    rw [card_evens] at this
    omega
  by_cases hAc : l + 3 ≤ A.card
  · exact big A B hU hA hAc hcard
  · by_cases hBc : l + 3 ≤ B.card
    · exact big B A (by rw [union_comm]; exact hU) hB hBc (by omega)
    · by_cases h1 : A.card = l + 2
      · exact two_zero hl hU hD h1 (by omega) hA
      · by_cases h2 : B.card = l + 2
        · exact two_zero hl (by rw [union_comm]; exact hU) hD.symm h2 (by omega) hB
        · exact mid_mid hl hU hD (by omega) (by omega) hA hB

end WSp2l
