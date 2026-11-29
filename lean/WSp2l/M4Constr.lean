import Mathlib
import WSp2l.Basic
import WSp2l.Parity
import WSp2l.Reduction
import WSp2l.OddLower

/-!
# Modulus 4: explicit partitions (lower bounds)
-/

open Finset

namespace WSp2l

variable {l : ℕ}

lemma filter_even_succ (k : ℕ) :
    (Icc 1 (2 * k + 1)).filter (fun x : ℕ => x % 2 = 0) = (Icc 1 (2 * k)).filter (fun x : ℕ => x % 2 = 0) := by
  ext x; simp only [mem_filter, mem_Icc]; omega

lemma filter_odd_succ (k : ℕ) :
    (Icc 1 (2 * k + 1)).filter (fun x : ℕ => x % 2 = 1) = (Icc 1 (2 * (k + 1))).filter (fun x : ℕ => x % 2 = 1) := by
  ext x; simp only [mem_filter, mem_Icc]; omega

lemma sum_evens (k : ℕ) : ∑ x ∈ (Icc 1 (2 * k)).filter (fun x : ℕ => x % 2 = 0), x = k * (k + 1) := by
  rw [evens_eq, sum_image (fun a _ b _ h => by simpa using h), ← mul_sum]
  have := sum_Icc_id k
  nlinarith

lemma sum_odd_aux (k : ℕ) : ∑ i ∈ Icc 1 k, (2 * i - 1) = k * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [this]; ring

lemma sum_odds (k : ℕ) : ∑ x ∈ (Icc 1 (2 * k)).filter (fun x : ℕ => x % 2 = 1), x = k * k := by
  rw [odds_eq, sum_image, sum_odd_aux]
  intro a ha b hb h
  simp only [mem_coe, mem_Icc] at ha hb
  simp only at h
  omega

/-- Construction for `ℓ ≡ 2 (mod 4)`: `n = 2ℓ+1`. -/
theorem feasible4_two (hl : l % 4 = 2) : Feasible 4 l (2 * l + 1) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = (Icc 1 (2 * l + 1)).filter (fun x : ℕ => x % 2 = 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (Icc 1 (2 * l + 1)).filter (fun x : ℕ => x % 2 = 0) := ⟨_, rfl⟩
  have hAc : A.card = l + 1 := by
    rw [hA, show 2 * l + 1 = 2 * l + 1 from rfl, filter_odd_succ l, card_odds]
  have hBc : B.card = l := by rw [hB, filter_even_succ l, card_evens]
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · ext x; simp only [hA, hB, mem_union, mem_filter, mem_Icc]; omega
  · rw [Finset.disjoint_left]; intro x hx hx'
    simp only [hA, hB, mem_filter] at hx hx'; omega
  · rw [wsf_iff_of_card_eq_add_one hAc]
    intro y hy hmod
    have hpar := sum_mod_two A
    have hfilt : A.filter (fun x => x % 2 = 1) = A :=
      filter_true_of_mem (fun x hx => by rw [hA] at hx; exact (mem_filter.mp hx).2)
    rw [hfilt, hAc] at hpar
    unfold Nat.ModEq at hmod
    omega
  · exact WSF.of_card_le hBc.le


/-- Construction for `ℓ ≡ 0 (mod 4)`: `n = 2ℓ+3`. -/
theorem feasible4_zero (hl : l % 4 = 0) : Feasible 4 l (2 * l + 3) := by
  classical
  have hn : 2 * l + 3 = 2 * (l + 1) + 1 := by ring
  obtain ⟨Ev, hEv⟩ : ∃ Ev, Ev = (Icc 1 (2 * l + 3)).filter (fun x : ℕ => x % 2 = 0) := ⟨_, rfl⟩
  obtain ⟨Od, hOd⟩ : ∃ Od, Od = (Icc 1 (2 * l + 3)).filter (fun x : ℕ => x % 2 = 1) := ⟨_, rfl⟩
  have hEv' : Ev = (Icc 1 (2 * (l + 1))).filter (fun x : ℕ => x % 2 = 0) := by
    rw [hEv, hn, filter_even_succ]
  have hOd' : Od = (Icc 1 (2 * (l + 2))).filter (fun x : ℕ => x % 2 = 1) := by
    rw [hOd, hn, filter_odd_succ]
  have hEvc : Ev.card = l + 1 := by rw [hEv', card_evens]
  have hOdc : Od.card = l + 2 := by rw [hOd', card_odds]
  have hEvs : ∑ x ∈ Ev, x = (l + 1) * (l + 1 + 1) := by rw [hEv', sum_evens]
  have h1Od : 1 ∈ Od := by rw [hOd]; simp only [mem_filter, mem_Icc]; exact ⟨⟨le_rfl, by omega⟩, trivial⟩
  have h1Ev : 1 ∉ Ev := by rw [hEv]; simp only [mem_filter, mem_Icc]; omega
  obtain ⟨A, hA⟩ : ∃ A, A = Od.erase 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = insert 1 Ev := ⟨_, rfl⟩
  have hAc : A.card = l + 1 := by rw [hA, card_erase_of_mem h1Od, hOdc]; rfl
  have hBc : B.card = l + 2 := by rw [hB, card_insert_of_notMem h1Ev, hEvc]
  have hprod : ((l + 1) * (l + 1 + 1)) % 4 = 2 := by
    rw [Nat.mul_mod]
    have h1 : (l + 1) % 4 = 1 := by omega
    have h2 : (l + 1 + 1) % 4 = 2 := by omega
    rw [h1, h2]
  have hσB : (∑ x ∈ B, x) % 4 = 3 := by
    rw [hB, sum_insert h1Ev, hEvs]
    generalize (l + 1) * (l + 1 + 1) = P at hprod ⊢
    omega
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [hA, hB, hEv, hOd, mem_union, mem_erase, mem_insert, mem_filter, mem_Icc]
    omega
  · rw [Finset.disjoint_left]; intro x hx hx'
    simp only [hA, hB, hEv, hOd, mem_erase, mem_insert, mem_filter, mem_Icc] at hx hx'
    omega
  · rw [wsf_iff_of_card_eq_add_one hAc]
    intro y hy hmod
    have hpar := sum_mod_two A
    have hfilt : A.filter (fun x => x % 2 = 1) = A :=
      filter_true_of_mem (fun x hx => by
        rw [hA, mem_erase, hOd, mem_filter] at hx; exact hx.2.2)
    rw [hfilt, hAc] at hpar
    unfold Nat.ModEq at hmod
    omega
  · rw [wsf_iff_of_card_eq_add_two hBc]
    intro x hx y hy hxy hmod
    unfold Nat.ModEq at hmod
    rw [hσB] at hmod
    have hx' : x = 1 ∨ x % 2 = 0 := by
      rw [hB, mem_insert, hEv, mem_filter] at hx; omega
    have hy' : y = 1 ∨ y % 2 = 0 := by
      rw [hB, mem_insert, hEv, mem_filter] at hy; omega
    omega

/-- Construction for odd `ℓ`: `n = 2ℓ+4`; `e₀` is an even number with the right residue mod 4. -/
theorem feasible4_odd (hl : l % 2 = 1) (e0 : ℕ) (he0 : e0 % 2 = 0) (he0a : 2 ≤ e0)
    (he0b : e0 ≤ 2 * l + 4) (hcond : ((l + 2) * (l + 2 + 1) + 2) % 4 = e0 % 4) :
    Feasible 4 l (2 * l + 4) := by
  classical
  have hn : 2 * l + 4 = 2 * (l + 2) := by ring
  obtain ⟨Ev, hEv⟩ : ∃ Ev, Ev = (Icc 1 (2 * l + 4)).filter (fun x : ℕ => x % 2 = 0) := ⟨_, rfl⟩
  obtain ⟨Od, hOd⟩ : ∃ Od, Od = (Icc 1 (2 * l + 4)).filter (fun x : ℕ => x % 2 = 1) := ⟨_, rfl⟩
  have hEvc : Ev.card = l + 2 := by rw [hEv, hn, card_evens]
  have hOdc : Od.card = l + 2 := by rw [hOd, hn, card_odds]
  have hEvs : ∑ x ∈ Ev, x = (l + 2) * (l + 2 + 1) := by rw [hEv, hn, sum_evens]
  have hOds : ∑ x ∈ Od, x = (l + 2) * (l + 2) := by rw [hOd, hn, sum_odds]
  have h1Od : 1 ∈ Od := by rw [hOd]; simp only [mem_filter, mem_Icc]; exact ⟨⟨le_rfl, by omega⟩, trivial⟩
  have he0Ev : e0 ∈ Ev := by rw [hEv]; simp only [mem_filter, mem_Icc]; omega
  have he0Od : e0 ∉ Od.erase 1 := by
    rw [hOd]; simp only [mem_erase, mem_filter]; omega
  have h1Ev : 1 ∉ Ev.erase e0 := by
    rw [hEv]; simp only [mem_erase, mem_filter]; omega
  obtain ⟨A, hA⟩ : ∃ A, A = insert e0 (Od.erase 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = insert 1 (Ev.erase e0) := ⟨_, rfl⟩
  have hAc : A.card = l + 2 := by
    rw [hA, card_insert_of_notMem he0Od, card_erase_of_mem h1Od, hOdc]; omega
  have hBc : B.card = l + 2 := by
    rw [hB, card_insert_of_notMem h1Ev, card_erase_of_mem he0Ev, hEvc]; omega
  have hsqr : ((l + 2) * (l + 2)) % 4 = 1 := by
    rw [Nat.mul_mod]
    have : (l + 2) % 4 = 1 ∨ (l + 2) % 4 = 3 := by omega
    rcases this with h | h <;> rw [h]
  have hsumA : ∑ x ∈ Od.erase 1, x + 1 = (l + 2) * (l + 2) := by
    rw [Finset.sum_erase_add _ _ h1Od, hOds]
  have hsumB : ∑ x ∈ Ev.erase e0, x + e0 = (l + 2) * (l + 2 + 1) := by
    rw [Finset.sum_erase_add _ _ he0Ev, hEvs]
  have hσA : (∑ x ∈ A, x) % 4 = e0 % 4 := by
    rw [hA, sum_insert he0Od]
    generalize (l + 2) * (l + 2) = Q at hsqr hsumA ⊢
    omega
  have hσB : (∑ x ∈ B, x) % 4 = 3 := by
    rw [hB, sum_insert h1Ev]
    generalize (l + 2) * (l + 2 + 1) = P at hcond hsumB ⊢
    omega
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [hA, hB, hEv, hOd, mem_union, mem_insert, mem_erase, mem_filter, mem_Icc]
    omega
  · rw [Finset.disjoint_left]; intro x hx hx'
    simp only [hA, hB, hEv, hOd, mem_insert, mem_erase, mem_filter, mem_Icc] at hx hx'
    omega
  · rw [wsf_iff_of_card_eq_add_two hAc]
    intro x hx y hy hxy hmod
    unfold Nat.ModEq at hmod
    rw [hσA] at hmod
    have hx' : x = e0 ∨ x % 2 = 1 := by
      rw [hA, mem_insert, mem_erase, hOd, mem_filter] at hx; omega
    have hy' : y = e0 ∨ y % 2 = 1 := by
      rw [hA, mem_insert, mem_erase, hOd, mem_filter] at hy; omega
    omega
  · rw [wsf_iff_of_card_eq_add_two hBc]
    intro x hx y hy hxy hmod
    unfold Nat.ModEq at hmod
    rw [hσB] at hmod
    have hx' : x = 1 ∨ x % 2 = 0 := by
      rw [hB, mem_insert, mem_erase, hEv, mem_filter] at hx; omega
    have hy' : y = 1 ∨ y % 2 = 0 := by
      rw [hB, mem_insert, mem_erase, hEv, mem_filter] at hy; omega
    omega

end WSp2l
