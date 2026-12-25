import Mathlib
import WSp2l.Basic
import WSp2l.Parity
import WSp2l.Reduction
import WSp2l.PL4
import WSp2l.M4Constr
import WSp2l.M4Main
import WSp2l.PLMain

/-!
# Moduli divisible by 4 (`m ≥ 8`)

`isWS_four_dvd` determines `WS_m(2,ℓ)` for `4 ∣ m`, `m ≥ 8`, `8ℓ ≥ m(m+16)`.  It combines

* the reduction `isWS_four_dvd_of_PL`, which assumes the parity lemma `PL m ℓ (ℓ/2)`, and
* the parity lemma itself, `pl_four_dvd` (`PLMain.lean`).
-/

open Finset

namespace WSp2l

variable {m l : ℕ}

lemma Feasible.of_dvd {m' : ℕ} (hdvd : m' ∣ m) {n : ℕ} (h : Feasible m' l n) : Feasible m l n := by
  obtain ⟨A, B, hU, hD, hA, hB⟩ := h
  exact ⟨A, B, hU, hD, hA.of_dvd hdvd, hB.of_dvd hdvd⟩

/-- For `ℓ ≡ 2 (mod 4)`, `4 ∣ m`, `m ≥ 8`: `{1,…,2ℓ+3}` is `Feasible`. -/
theorem feasible_four_dvd_two (hdvd : 4 ∣ m) (hm8 : 8 ≤ m) (hl : l % 4 = 2) (hlm : m ≤ l) :
    Feasible m l (2 * l + 3) := by
  classical
  have hm : 0 < m := by omega
  have hm4 : m % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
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
  obtain ⟨S, hS⟩ : ∃ S, S = (l + 1) * (l + 1 + 1) := ⟨_, rfl⟩
  have hS4 : S % 4 = 0 := by
    rw [hS, Nat.mul_mod]
    have h1 : (l + 1) % 4 = 3 := by omega
    have h2 : (l + 1 + 1) % 4 = 0 := by omega
    rw [h1, h2]
  -- two even numbers `e1 = 4`, `e2 ∈ {8, 12}` with `e1 + e2 ≢ S (mod m)`
  obtain ⟨e2, he2, hne⟩ : ∃ e2, (e2 = 8 ∨ e2 = 12) ∧ ¬ (4 + e2 ≡ S [MOD m]) := by
    by_cases h : 4 + 8 ≡ S [MOD m]
    · refine ⟨12, Or.inr rfl, fun h' => ?_⟩
      have h3 : 4 + 8 ≡ 4 + 12 [MOD m] := h.trans h'.symm
      have := (Nat.modEq_iff_dvd' (by norm_num)).mp h3
      have h4 : m ∣ 4 := by simpa using this
      have := Nat.le_of_dvd (by norm_num) h4
      omega
    · exact ⟨8, Or.inl rfl, h⟩
  have h4Ev : 4 ∈ Ev := by
    rw [hEv, mem_filter, mem_Icc]; exact ⟨⟨by norm_num, by omega⟩, by norm_num⟩
  have he2Ev : e2 ∈ Ev := by
    rw [hEv, mem_filter, mem_Icc]
    rcases he2 with rfl | rfl <;> exact ⟨⟨by norm_num, by omega⟩, by norm_num⟩
  have h4e2 : 4 ≠ e2 := by rcases he2 with rfl | rfl <;> norm_num
  obtain ⟨Eres, hEres⟩ : ∃ Eres, Eres = (Ev.erase 4).erase e2 := ⟨_, rfl⟩
  have hEresc : Eres.card = l - 1 := by
    have h1 : e2 ∈ Ev.erase 4 := mem_erase.mpr ⟨h4e2.symm, he2Ev⟩
    rw [hEres, card_erase_of_mem h1, card_erase_of_mem h4Ev, hEvc]; omega
  have hEressum : ∑ x ∈ Eres, x + 4 + e2 = S := by
    have h1 : e2 ∈ Ev.erase 4 := mem_erase.mpr ⟨h4e2.symm, he2Ev⟩
    have := Finset.sum_erase_add (Ev.erase 4) (fun x => x) h1
    have h2 := Finset.sum_erase_add Ev (fun x => x) h4Ev
    rw [hEres]; omega
  -- the three odd numbers
  obtain ⟨O, hO⟩ : ∃ O, O = ({1, 1 + m, 1 + 2 * m} : Finset ℕ) := ⟨_, rfl⟩
  have hOsub : O ⊆ Od := by
    intro x hx
    rw [hO] at hx
    simp only [mem_insert, mem_singleton] at hx
    rw [hOd, mem_filter, mem_Icc]
    rcases hx with rfl | rfl | rfl <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
  have hOc : O.card = 3 := by
    rw [hO]; rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega)]
    simp
  have hOs : ∑ x ∈ O, x = 3 + 3 * m := by
    rw [hO, sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]; ring
  have hEO : Disjoint Eres O := by
    rw [Finset.disjoint_left]; intro x hx hxO
    have := hOsub hxO
    rw [hOd, mem_filter] at this
    have hxe : x ∈ Ev := (mem_erase.mp (mem_erase.mp (hEres ▸ hx)).2).2
    rw [hEv, mem_filter] at hxe
    omega
  obtain ⟨B, hB⟩ : ∃ B, B = Eres ∪ O := ⟨_, rfl⟩
  have hBc : B.card = l + 2 := by rw [hB, card_union_of_disjoint hEO, hEresc, hOc]; omega
  have hBs : ∑ x ∈ B, x + 4 + e2 = S + 3 + 3 * m := by
    rw [hB, sum_union hEO, hOs]; omega
  have hBI : B ⊆ Icc 1 (2 * l + 3) := by
    intro x hx
    rw [hB, mem_union] at hx
    rcases hx with hx | hx
    · have hxe : x ∈ Ev := (mem_erase.mp (mem_erase.mp (hEres ▸ hx)).2).2
      rw [hEv, mem_filter] at hxe; exact hxe.1
    · have := hOsub hx; rw [hOd, mem_filter] at this; exact this.1
  obtain ⟨A, hA⟩ : ∃ A, A = Icc 1 (2 * l + 3) \ B := ⟨_, rfl⟩
  have hAc : A.card = l + 1 := by
    rw [hA, card_sdiff_of_subset hBI, hBc]; simp; omega
  have hEresEv : ∀ z ∈ Eres, z ∈ Ev := fun z hz => (mem_erase.mp (mem_erase.mp (hEres ▸ hz)).2).2
  have hEresEven : ∀ z ∈ Eres, z % 2 = 0 := fun z hz => by
    have := hEresEv z hz; rw [hEv, mem_filter] at this; exact this.2
  have hOmem : ∀ z ∈ O, z = 1 ∨ z = 1 + m ∨ z = 1 + 2 * m := fun z hz => by
    rw [hO] at hz; simpa using hz
  have hOodd : ∀ z ∈ O, z % 2 = 1 ∧ z % 4 = 1 := fun z hz => by
    rcases hOmem z hz with rfl | rfl | rfl <;> omega
  have hOmod : ∀ z ∈ O, z ≡ 1 [MOD m] := fun z hz => by
    rcases hOmem z hz with rfl | rfl | rfl
    · exact Nat.ModEq.refl _
    · simp [Nat.ModEq]
    · simp [Nat.ModEq, Nat.add_mod]
  have hBmem : ∀ z ∈ B, z ∈ Eres ∨ z ∈ O := fun z hz => by
    rw [hB, mem_union] at hz; exact hz
  have hOA : ∀ z ∈ O, z ∈ B := fun z hz => by rw [hB]; exact mem_union_right _ hz
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · rw [hA]; exact sdiff_union_of_subset hBI
  · rw [hA]; exact Finset.sdiff_disjoint
  · -- `A` has `ℓ+1` elements and odd sum
    rw [wsf_iff_of_card_eq_add_one hAc]
    intro y hy hmod
    have hpar := sum_mod_two A
    have hfilt : A.filter (fun x => x % 2 = 1) = Od \ O := by
      ext x
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hxA, hxo⟩
        rw [hA, mem_sdiff] at hxA
        refine ⟨?_, fun hxO => hxA.2 (hOA x hxO)⟩
        rw [hOd, mem_filter]; exact ⟨hxA.1, hxo⟩
      · rintro ⟨hxOd, hxO⟩
        rw [hOd, mem_filter] at hxOd
        refine ⟨?_, hxOd.2⟩
        rw [hA, mem_sdiff]
        refine ⟨hxOd.1, fun hxB => ?_⟩
        rcases hBmem x hxB with h | h
        · have := hEresEven x h; omega
        · exact hxO h
    have hcardf : (Od \ O).card = l - 1 := by
      rw [card_sdiff_of_subset hOsub, hOdc, hOc]; omega
    rw [hfilt, hcardf] at hpar
    have hmod2 := Nat.ModEq.of_dvd (by omega : 2 ∣ m) hmod
    unfold Nat.ModEq at hmod2
    omega
  · rw [wsf_iff_of_card_eq_add_two hBc]
    intro x hx y hy hxy hmod
    have hsig4 : (∑ z ∈ B, z) % 4 = 3 := by
      rcases he2 with rfl | rfl <;> omega
    have hsig2 : (∑ z ∈ B, z) % 2 = 1 := by omega
    rcases hBmem x hx with hxE | hxO
    · -- x even: parity
      have hmod2 := Nat.ModEq.of_dvd (by omega : 2 ∣ m) hmod
      unfold Nat.ModEq at hmod2
      have := hEresEven x hxE
      omega
    · rcases hBmem y hy with hyE | hyO
      · -- y even, x ≡ 1 (mod 4)
        have hmod4 := Nat.ModEq.of_dvd hdvd hmod
        unfold Nat.ModEq at hmod4
        have := hEresEven y hyE
        have := hOodd x hxO
        omega
      · -- x, y ∈ O: both ≡ 1 mod m
        have h1 : (∑ z ∈ B, z) ≡ 3 [MOD m] := by
          refine hmod.trans ?_
          have := ((hOmod y hyO).mul_left 2).add (hOmod x hxO)
          simpa using this
        have h2 : (∑ z ∈ B, z) + (4 + e2) ≡ S + 3 [MOD m] := by
          have : (∑ z ∈ B, z) + (4 + e2) = (S + 3) + m * 3 := by omega
          rw [this]; exact Nat.add_mul_mod_self_left (S + 3) m 3
        have h3 : 3 + (4 + e2) ≡ S + 3 [MOD m] := (h1.add_right (4 + e2)).symm.trans h2
        have h4 : (4 + e2) + 3 ≡ S + 3 [MOD m] := by rwa [add_comm (4 + e2) 3]
        exact hne (Nat.ModEq.add_right_cancel' 3 h4)


/-- **Reduction for `4 ∣ m`, `m ≥ 8`.**  If the parity lemma `PL m ℓ (ℓ/2)` holds, then for
`8ℓ ≥ m(m+16)`: `WS_m(2,ℓ) = 2ℓ+4` (`ℓ` odd) and `2ℓ+3` (`ℓ` even).  The parity lemma is proved
in `pl_four_dvd`; see `isWS_four_dvd` for the unconditional statement. -/
theorem isWS_four_dvd_of_PL (hdvd : 4 ∣ m) (hm8 : 8 ≤ m) (hl : m * (m + 16) ≤ 8 * l)
    (hPL : PL m l (l / 2)) :
    (l % 2 = 1 → IsWS m l (2 * l + 4)) ∧ (l % 2 = 0 → IsWS m l (2 * l + 3)) := by
  have hml : m ≤ l := by nlinarith
  have hl2 : 2 ≤ l := by omega
  have hK : 2 * (l / 2) ≤ l := by omega
  constructor
  · intro hodd
    refine ⟨?_, fun k hk => ?_⟩
    · have := (isWS_four_odd hl2 hodd).1
      exact Feasible.of_dvd hdvd this
    · by_contra h
      push Not at h
      exact not_feasible_odd_l hPL hK hodd (hk.mono (by omega))
  · intro heven
    refine ⟨?_, fun k hk => ?_⟩
    · by_cases h0 : l % 4 = 0
      · have := (isWS_four_zero hl2 h0).1
        exact Feasible.of_dvd hdvd this
      · exact feasible_four_dvd_two hdvd hm8 (by omega) hml
    · by_contra h
      push Not at h
      exact not_feasible_even_l hPL hK heven (hk.mono (by omega))

/-- **Theorem for `4 ∣ m`, `m ≥ 8`.**  For `8ℓ ≥ m(m+16)`: `WS_m(2,ℓ) = 2ℓ+4` (`ℓ` odd) and `2ℓ+3`
(`ℓ` even).  No hypotheses beyond the stated ones: the parity lemma is `pl_four_dvd`. -/
theorem isWS_four_dvd (hdvd : 4 ∣ m) (hm8 : 8 ≤ m) (hl : m * (m + 16) ≤ 8 * l) :
    (l % 2 = 1 → IsWS m l (2 * l + 4)) ∧ (l % 2 = 0 → IsWS m l (2 * l + 3)) :=
  isWS_four_dvd_of_PL hdvd hm8 hl (pl_four_dvd hdvd (by omega) hl)

end WSp2l
