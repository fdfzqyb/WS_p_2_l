import Mathlib
import WSp2l.Basic
import WSp2l.Parity

/-!
# Reduction of the even-modulus upper bounds to the parity lemma

Assume `PL m l K` with `2 K ≤ l`.  Then
* for odd `ℓ` the set `{1,…,2ℓ+5}` is not `Feasible`;
* for even `ℓ` the set `{1,…,2ℓ+4}` is not `Feasible`.
-/

open Finset

namespace WSp2l

variable {m l K : ℕ}

/-- Evens in `[1,2k]`. -/
lemma evens_eq (k : ℕ) :
    (Icc 1 (2 * k)).filter (fun x : ℕ => x % 2 = 0) = (Icc 1 k).image (fun i => 2 * i) := by
  ext x
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨x / 2, ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- Odds in `[1,2k]`. -/
lemma odds_eq (k : ℕ) :
    (Icc 1 (2 * k)).filter (fun x : ℕ => x % 2 = 1) = (Icc 1 k).image (fun i => 2 * i - 1) := by
  ext x
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨(x + 1) / 2, ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, by omega⟩

lemma card_evens (k : ℕ) : ((Icc 1 (2 * k)).filter (fun x : ℕ => x % 2 = 0)).card = k := by
  rw [evens_eq, card_image_of_injective _ (fun a b h => by simpa using h)]; simp

lemma card_odds (k : ℕ) : ((Icc 1 (2 * k)).filter (fun x : ℕ => x % 2 = 1)).card = k := by
  rw [odds_eq, card_image_of_injOn]
  · simp
  · intro a ha b hb h
    simp only [mem_coe, mem_Icc] at ha hb
    simp only at h
    omega

/-- The data obtained by applying `PL` to `T.erase t`. -/
lemma erase_pl (hPL : PL m l K) {T : Finset ℕ} (hT : T ⊆ Icc 1 (2 * l + 5)) (hc : T.card = l + 3)
    (hW : WSF m l T) {t : ℕ} (ht : t ∈ T) :
    ∃ s E' O' : ℕ, s + t = ∑ x ∈ T, x ∧
      E' + (if t % 2 = 0 then 1 else 0) = (T.filter (fun x => x % 2 = 0)).card ∧
      O' + (if t % 2 = 1 then 1 else 0) = (T.filter (fun x => x % 2 = 1)).card ∧
      s % 2 = O' % 2 ∧ (s % 2 = 0 → E' ≤ K) ∧ (s % 2 = 1 → O' ≤ K) := by
  have hc' : (T.erase t).card = l + 2 := by rw [card_erase_of_mem ht, hc]; rfl
  have hsub : T.erase t ⊆ Icc 1 (2 * l + 5) := (erase_subset t T).trans hT
  have hW' : WSF m l (T.erase t) := hW.mono (erase_subset t T)
  obtain ⟨hs, hE, hO⟩ := erase_data ht
  have hpl := hPL (T.erase t) hsub hc' hW'
  have hpar := sum_mod_two (T.erase t)
  have hEc : ((T.erase t).filter (fun x => x % 2 = 0)).card + (if t % 2 = 0 then 1 else 0)
      = (T.filter (fun x => x % 2 = 0)).card := by
    rw [hE]
    have : 0 < (T.filter (fun x => x % 2 = 0)).card ∨ ¬ t % 2 = 0 := by
      by_cases h : t % 2 = 0
      · left; exact card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, h⟩⟩
      · right; exact h
    by_cases h : t % 2 = 0
    · simp only [h, ite_true]; rcases this with h1 | h1
      · omega
      · exact absurd h h1
    · simp [h]
  have hOc : ((T.erase t).filter (fun x => x % 2 = 1)).card + (if t % 2 = 1 then 1 else 0)
      = (T.filter (fun x => x % 2 = 1)).card := by
    rw [hO]
    by_cases h : t % 2 = 1
    · have : 0 < (T.filter (fun x => x % 2 = 1)).card := card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, h⟩⟩
      simp only [h, ite_true]; omega
    · simp [h]
  exact ⟨∑ x ∈ T.erase t, x, ((T.erase t).filter (fun x => x % 2 = 0)).card,
    ((T.erase t).filter (fun x => x % 2 = 1)).card, hs, hEc, hOc, hpar, hpl.1, hpl.2⟩

/-- A weakly `ℓ`-sum-free set with `ℓ+3` elements in `[1,2ℓ+5]` consists of odd numbers only,
and then `ℓ` is even. -/
lemma big_class (hPL : PL m l K) (hK : 2 * K ≤ l) {T : Finset ℕ} (hT : T ⊆ Icc 1 (2 * l + 5))
    (hc : T.card = l + 3) (hW : WSF m l T) : (∀ x ∈ T, x % 2 = 1) ∧ l % 2 = 0 := by
  classical
  have hEO := card_filter_even_add_odd T
  have hσ := sum_mod_two T
  by_cases hex : ∃ e ∈ T, e % 2 = 0
  · obtain ⟨e, he, he2⟩ := hex
    exfalso
    by_cases hox : ∃ o ∈ T, o % 2 = 1
    · obtain ⟨o, ho, ho2⟩ := hox
      obtain ⟨s1, E1, O1, h1a, h1b, h1c, h1d, h1e, h1f⟩ := erase_pl hPL hT hc hW he
      obtain ⟨s2, E2, O2, h2a, h2b, h2c, h2d, h2e, h2f⟩ := erase_pl hPL hT hc hW ho
      simp only [he2, ho2, ite_true, ite_false, show ¬ (1 = 0) from by omega,
        show ¬ (0 = 1) from by omega] at h1b h1c h2b h2c
      omega
    · push Not at hox
      have hO0 : (T.filter (fun x => x % 2 = 1)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro x hx; have := hox x hx; omega
      obtain ⟨s1, E1, O1, h1a, h1b, h1c, h1d, h1e, h1f⟩ := erase_pl hPL hT hc hW he
      simp only [he2, ite_true, ite_false] at h1b h1c
      omega
  · push Not at hex
    refine ⟨fun x hx => by have := hex x hx; omega, ?_⟩
    by_contra hlodd
    have hE0 : (T.filter (fun x => x % 2 = 0)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro x hx; have := hex x hx; omega
    have hne : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨t, ht⟩ := hne
    have ht2 : t % 2 = 1 := by have := hex t ht; omega
    obtain ⟨s1, E1, O1, h1a, h1b, h1c, h1d, h1e, h1f⟩ := erase_pl hPL hT hc hW ht
    simp only [ht2, ite_true, ite_false, show ¬ (1 = 0) from by omega] at h1b h1c
    omega

/-- A weakly `ℓ`-sum-free set with at least `ℓ+3` elements in `[1,2ℓ+5]` consists of odd numbers. -/
lemma all_odd_of_big (hPL : PL m l K) (hK : 2 * K ≤ l) {X : Finset ℕ}
    (hXI : X ⊆ Icc 1 (2 * l + 5)) (hWX : WSF m l X) (hXc : l + 3 ≤ X.card) :
    ∀ x ∈ X, x % 2 = 1 := by
  classical
  intro x hx
  by_contra hxe
  have hxe' : x % 2 = 0 := by omega
  obtain ⟨T0, hT0, hT0c⟩ := exists_subset_card_eq (s := X.erase x) (n := l + 2)
    (by rw [card_erase_of_mem hx]; omega)
  have hxT0 : x ∉ T0 := fun h => by simpa using hT0 h
  have hTc : (insert x T0).card = l + 3 := by rw [card_insert_of_notMem hxT0, hT0c]
  have hTX : insert x T0 ⊆ X := insert_subset hx (hT0.trans (erase_subset x X))
  have := (big_class hPL hK (hTX.trans hXI) hTc (hWX.mono hTX)).1 x (mem_insert_self x T0)
  omega

/-- Upper bound for odd `ℓ`. -/
theorem not_feasible_odd_l (hPL : PL m l K) (hK : 2 * K ≤ l) (hl : l % 2 = 1) :
    ¬ Feasible m l (2 * l + 5) := by
  classical
  rintro ⟨A, B, hU, hD, hA, hB⟩
  have hcardU : (A ∪ B).card = 2 * l + 5 := by rw [hU]; simp
  have hle : (A ∪ B).card ≤ A.card + B.card := card_union_le A B
  have key : ∀ (X : Finset ℕ), X ⊆ Icc 1 (2 * l + 5) → WSF m l X → l + 3 ≤ X.card → False := by
    intro X hX hWX hXc
    obtain ⟨T, hTX, hTc⟩ := exists_subset_card_eq hXc
    have := (big_class hPL hK (hTX.trans hX) hTc (hWX.mono hTX)).2
    omega
  by_cases hAc : l + 3 ≤ A.card
  · exact key A (hU ▸ subset_union_left) hA hAc
  · by_cases hBc : l + 3 ≤ B.card
    · exact key B (hU ▸ subset_union_right) hB hBc
    · omega

/-- Upper bound for even `ℓ`. -/
theorem not_feasible_even_l (hPL : PL m l K) (hK : 2 * K ≤ l) (hl : l % 2 = 0) :
    ¬ Feasible m l (2 * l + 4) := by
  classical
  rintro ⟨A, B, hU, hD, hA, hB⟩
  have hn : 2 * l + 4 = 2 * (l + 2) := by ring
  have hcardU : (A ∪ B).card = 2 * l + 4 := by rw [hU]; simp
  have hle : (A ∪ B).card ≤ A.card + B.card := card_union_le A B
  have hIcc : Icc 1 (2 * l + 4) ⊆ Icc 1 (2 * l + 5) := Icc_subset_Icc le_rfl (by omega)
  -- the even numbers in the interval
  obtain ⟨Ev, hEv⟩ : ∃ Ev, Ev = (Icc 1 (2 * l + 4)).filter (fun x : ℕ => x % 2 = 0) := ⟨_, rfl⟩
  have hEvc : Ev.card = l + 2 := by rw [hEv, hn, card_evens]
  have hOdc : ((Icc 1 (2 * l + 4)).filter (fun x : ℕ => x % 2 = 1)).card = l + 2 := by
    rw [hn, card_odds]
  -- a class with at least `ℓ+3` elements is impossible
  have big : ∀ (X Y : Finset ℕ), X ∪ Y = Icc 1 (2 * l + 4) → WSF m l X → WSF m l Y →
      l + 3 ≤ X.card → False := by
    intro X Y hXY hWX hWY hXc
    have hXI : X ⊆ Icc 1 (2 * l + 5) := by
      intro z hz; apply hIcc; rw [← hXY]; exact mem_union_left Y hz
    have hYI : Y ⊆ Icc 1 (2 * l + 5) := by
      intro z hz; apply hIcc; rw [← hXY]; exact mem_union_right X hz
    have hXodd : ∀ x ∈ X, x % 2 = 1 := by
      intro x hx
      by_contra hxe
      have hxe' : x % 2 = 0 := by omega
      obtain ⟨T0, hT0, hT0c⟩ := exists_subset_card_eq (s := X.erase x) (n := l + 2)
        (by rw [card_erase_of_mem hx]; omega)
      have hxT0 : x ∉ T0 := fun h => by simpa using hT0 h
      have hTc : (insert x T0).card = l + 3 := by rw [card_insert_of_notMem hxT0, hT0c]
      have hTX : insert x T0 ⊆ X := insert_subset hx (hT0.trans (erase_subset x X))
      have hTI : insert x T0 ⊆ Icc 1 (2 * l + 5) := hTX.trans hXI
      have := (big_class hPL hK hTI hTc (hWX.mono hTX)).1 x (mem_insert_self x T0)
      omega
    have hEvY : Ev ⊆ Y := by
      intro x hx
      have hx' := hx
      rw [hEv, mem_filter] at hx'
      have : x ∈ X ∪ Y := by rw [hXY]; exact hx'.1
      rcases mem_union.mp this with h | h
      · exact absurd (hXodd x h) (by omega)
      · exact h
    have hpl := hPL Ev (hEvY.trans hYI) hEvc (hWY.mono hEvY)
    have hσ := sum_mod_two Ev
    have hO0 : (Ev.filter (fun x => x % 2 = 1)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx; rw [hEv, mem_filter] at hx; omega
    have hE : (Ev.filter (fun x => x % 2 = 0)).card = l + 2 := by
      rw [filter_true_of_mem (fun x hx => by rw [hEv, mem_filter] at hx; exact hx.2), hEvc]
    have := hpl.1 (by omega)
    omega
  by_cases hAc : l + 3 ≤ A.card
  · exact big A B hU hA hB hAc
  · by_cases hBc : l + 3 ≤ B.card
    · exact big B A (by rw [union_comm]; exact hU) hB hA hBc
    · have hAc2 : A.card = l + 2 := by omega
      have hBc2 : B.card = l + 2 := by omega
      have hAI : A ⊆ Icc 1 (2 * l + 5) := (hU ▸ subset_union_left : A ⊆ Icc 1 (2 * l + 4)).trans hIcc
      have hBI : B ⊆ Icc 1 (2 * l + 5) := (hU ▸ subset_union_right : B ⊆ Icc 1 (2 * l + 4)).trans hIcc
      have hplA := hPL A hAI hAc2 hA
      have hplB := hPL B hBI hBc2 hB
      have hσA := sum_mod_two A
      have hσB := sum_mod_two B
      have hEOA := card_filter_even_add_odd A
      have hEOB := card_filter_even_add_odd B
      have hsplitE : (A.filter (fun x => x % 2 = 0)).card + (B.filter (fun x => x % 2 = 0)).card
          = l + 2 := by
        rw [← card_union_of_disjoint (hD.mono (filter_subset _ _) (filter_subset _ _)),
          ← filter_union, hU, ← hEv, hEvc]
      have hsplitO : (A.filter (fun x => x % 2 = 1)).card + (B.filter (fun x => x % 2 = 1)).card
          = l + 2 := by
        rw [← card_union_of_disjoint (hD.mono (filter_subset _ _) (filter_subset _ _)),
          ← filter_union, hU, hOdc]
      omega

end WSp2l
