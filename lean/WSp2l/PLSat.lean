import Mathlib

/-!
# The saturated case of the parity lemma: an alternating set cannot exist

Let `m` be even, `σ : ℕ`, and `ρ : ℕ → ℕ` a map into `[0,m)` with `ρ r + 2 r ≡ σ (mod m)`
(i.e. `ρ r ≡ σ - 2 r`).  There is **no** finite set `P` such that for every residue `r < m` with
`r ≡ σ (mod 2)`:   `r ∈ P ↔ ρ r ∉ P`.

Proof idea.  Write `m = 2^j · o` with `o` odd, and pick `r₂` with `3 r₂ ≡ σ (mod 2^j)`.  The set
`S = {r < m | r ≡ r₂ (mod 2^j)}` has `o` (odd!) elements, consists of residues `≡ σ (mod 2)`, is
mapped into itself by `ρ`, and `ρ` is injective on it, hence a bijection of `S`.  The alternation
then pairs `S ∖ P` with `S ∩ P` via `ρ`, so `|S|` is even.  Contradiction.
-/

open Finset

namespace WSp2l

/-- The set `S` has exactly `o` elements. -/
lemma card_residue_class {q o : ℕ} (hq : 0 < q) (c : ℕ) :
    ((Finset.range (q * o)).filter (fun r : ℕ => r % q = c % q)).card = o := by
  have hset : (Finset.range (q * o)).filter (fun r : ℕ => r % q = c % q)
      = (Finset.range o).image (fun i => q * i + c % q) := by
    ext r
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hr, hrc⟩
      refine ⟨r / q, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hq).mpr (by rw [mul_comm]; exact hr)
      · have := Nat.div_add_mod r q
        omega
    · rintro ⟨i, hi, rfl⟩
      have hc : c % q < q := Nat.mod_lt _ hq
      refine ⟨?_, ?_⟩
      · calc q * i + c % q < q * i + q := by omega
          _ = q * (i + 1) := by ring
          _ ≤ q * o := Nat.mul_le_mul_left q hi
      · rw [Nat.mul_add_mod, Nat.mod_mod]
  rw [hset, card_image_of_injective, card_range]
  intro i i' h
  simp only at h
  have : q * i = q * i' := by omega
  exact Nat.eq_of_mul_eq_mul_left hq this

/-- **No alternating set.** -/
theorem no_alternating_set {m σ : ℕ} (hm : 0 < m) (h2 : 2 ∣ m) (ρ : ℕ → ℕ)
    (hρlt : ∀ r, ρ r < m) (hρ : ∀ r, ρ r + 2 * r ≡ σ [MOD m]) (P : Finset ℕ)
    (halt : ∀ r, r < m → r % 2 = σ % 2 → (r ∈ P ↔ ρ r ∉ P)) : False := by
  classical
  obtain ⟨j, o, hodd, hmo⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have ho2 : o % 2 = 1 := Nat.odd_iff.mp hodd
  have hj : 1 ≤ j := by
    by_contra hj
    have hj0 : j = 0 := by omega
    subst hj0
    obtain ⟨k, hk⟩ := h2
    simp only [pow_zero, one_mul] at hmo
    omega
  set q := 2 ^ j with hq
  have hqpos : 0 < q := by positivity
  have hq2 : 2 ∣ q := by
    rw [hq]; exact dvd_pow_self 2 (by omega)
  have hqm : q ∣ m := ⟨o, hmo⟩
  -- a solution of `3 r₂ ≡ σ (mod q)`
  have hcop : Nat.Coprime 3 q := by
    rw [hq]; exact Nat.Coprime.pow_right _ (by norm_num)
  have hq1 : 1 < q := by
    have : 2 ≤ q := Nat.le_of_dvd hqpos hq2
    omega
  obtain ⟨u, hu, hu1⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hq1
  obtain ⟨r₂, hr₂⟩ : ∃ r₂, 3 * r₂ ≡ σ [MOD q] := by
    refine ⟨σ * u, ?_⟩
    have h1 : 3 * u ≡ 1 [MOD q] := by
      unfold Nat.ModEq; rw [hu1]; exact (Nat.mod_eq_of_lt hq1).symm
    calc 3 * (σ * u) = σ * (3 * u) := by ring
      _ ≡ σ * 1 [MOD q] := h1.mul_left σ
      _ = σ := by ring
  have hr₂par : r₂ % 2 = σ % 2 := by
    have h := Nat.ModEq.of_dvd hq2 hr₂
    unfold Nat.ModEq at h
    omega
  -- the set `S`
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.range m).filter (fun r : ℕ => r % q = r₂ % q) :=
    ⟨_, rfl⟩
  have hScard : S.card = o := by
    rw [hS, hmo]; exact card_residue_class hqpos r₂
  have hSmem : ∀ r, r ∈ S ↔ r < m ∧ r % q = r₂ % q := by
    intro r; rw [hS, mem_filter, mem_range]
  -- `S` consists of residues with the parity of `σ`
  have hSpar : ∀ r ∈ S, r % 2 = σ % 2 := by
    intro r hr
    have h1 : r ≡ r₂ [MOD q] := ((hSmem r).mp hr).2
    have h2' := Nat.ModEq.of_dvd hq2 h1
    unfold Nat.ModEq at h2'
    omega
  -- `ρ` maps `S` into `S`
  have hmaps : ∀ r ∈ S, ρ r ∈ S := by
    intro r hr
    have h1 : r ≡ r₂ [MOD q] := ((hSmem r).mp hr).2
    have h2' : ρ r + 2 * r ≡ σ [MOD q] := Nat.ModEq.of_dvd hqm (hρ r)
    have h3 : 2 * r ≡ 2 * r₂ [MOD q] := h1.mul_left 2
    have h4 : ρ r + 2 * r₂ ≡ r₂ + 2 * r₂ [MOD q] := by
      have e : r₂ + 2 * r₂ = 3 * r₂ := by ring
      rw [e]
      exact ((Nat.ModEq.add_left (ρ r) h3.symm).trans h2').trans hr₂.symm
    have h5 : ρ r ≡ r₂ [MOD q] := Nat.ModEq.add_right_cancel' _ h4
    exact (hSmem _).mpr ⟨hρlt r, h5⟩
  -- `ρ` is injective on `S`
  have hinj : Set.InjOn ρ (S : Set ℕ) := by
    intro r hr r' hr' hrr'
    simp only [Finset.mem_coe] at hr hr'
    obtain ⟨hrm, hrq⟩ := (hSmem r).mp hr
    obtain ⟨hrm', hrq'⟩ := (hSmem r').mp hr'
    -- `2 r ≡ 2 r' (mod m)`
    have h1 : ρ r + 2 * r ≡ ρ r' + 2 * r' [MOD m] := (hρ r).trans (hρ r').symm
    rw [hrr'] at h1
    have h2' : 2 * r ≡ 2 * r' [MOD m] := Nat.ModEq.add_left_cancel' _ h1
    obtain ⟨M, hM⟩ := h2
    have h3 : r ≡ r' [MOD M] := by
      rw [hM] at h2'
      exact Nat.ModEq.mul_left_cancel' (by norm_num) h2'
    -- `r`, `r'` are `< 2 M` and congruent mod `M`
    have hM0 : 0 < M := by omega
    have hr2 : r = r' ∨ r = r' + M ∨ r' = r + M := by
      have e1 := Nat.div_add_mod r M
      have e2 := Nat.div_add_mod r' M
      have d1 : r / M < 2 := (Nat.div_lt_iff_lt_mul hM0).mpr (by rw [hM] at hrm; omega)
      have d2 : r' / M < 2 := (Nat.div_lt_iff_lt_mul hM0).mpr (by rw [hM] at hrm'; omega)
      have h3' : r % M = r' % M := h3
      interval_cases hd1 : r / M <;> interval_cases hd2 : r' / M <;> omega
    rcases hr2 with h | h | h
    · exact h
    · -- `q ∣ M`, impossible since `M = 2^(j-1) o` with `o` odd
      exfalso
      have hq' : r ≡ r' [MOD q] := hrq.trans hrq'.symm
      rw [h] at hq'
      have : q ∣ M := by
        have := (Nat.modEq_iff_dvd' (Nat.le_add_right r' M)).mp hq'.symm
        simpa using this
      obtain ⟨t, ht⟩ := this
      -- `2 M = q o`
      have hmM : q * o = 2 * M := by rw [← hmo, hM]
      rw [ht] at hmM
      have : o = 2 * t := by
        apply Nat.eq_of_mul_eq_mul_left hqpos
        linarith
      omega
    · exfalso
      have hq' : r' ≡ r [MOD q] := hrq'.trans hrq.symm
      rw [h] at hq'
      have : q ∣ M := by
        have := (Nat.modEq_iff_dvd' (Nat.le_add_right r M)).mp hq'.symm
        simpa using this
      obtain ⟨t, ht⟩ := this
      have hmM : q * o = 2 * M := by rw [← hmo, hM]
      rw [ht] at hmM
      have : o = 2 * t := by
        apply Nat.eq_of_mul_eq_mul_left hqpos
        linarith
      omega
  -- `ρ` is a bijection of `S`
  have himg : S.image ρ = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
      exact hmaps r hr
    · rw [card_image_of_injOn hinj]
  -- count
  have hA : (S.filter (fun r => r ∈ P)).card ≤ (S.filter (fun r => r ∉ P)).card := by
    have hsub : S.filter (fun r => r ∈ P) ⊆ (S.filter (fun r => r ∉ P)).image ρ := by
      intro x hx
      obtain ⟨hxS, hxP⟩ := mem_filter.mp hx
      have hxS' : x ∈ S.image ρ := by rw [himg]; exact hxS
      obtain ⟨r, hr, hrx⟩ := mem_image.mp hxS'
      refine mem_image.mpr ⟨r, mem_filter.mpr ⟨hr, ?_⟩, hrx⟩
      intro hrP
      have hrm := ((hSmem r).mp hr).1
      have := (halt r hrm (hSpar r hr)).mp hrP
      rw [hrx] at this
      exact this hxP
    exact (card_le_card hsub).trans card_image_le
  have hB : (S.filter (fun r => r ∉ P)).card ≤ (S.filter (fun r => r ∈ P)).card := by
    have hsub : (S.filter (fun r => r ∉ P)).image ρ ⊆ S.filter (fun r => r ∈ P) := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
      obtain ⟨hrS, hrP⟩ := mem_filter.mp hr
      refine mem_filter.mpr ⟨hmaps r hrS, ?_⟩
      have hrm := ((hSmem r).mp hrS).1
      by_contra hcon
      exact hrP ((halt r hrm (hSpar r hrS)).mpr hcon)
    have hinj' : Set.InjOn ρ ((S.filter (fun r => r ∉ P) : Finset ℕ) : Set ℕ) :=
      hinj.mono (by intro x hx; exact (mem_filter.mp hx).1)
    calc (S.filter (fun r => r ∉ P)).card = ((S.filter (fun r => r ∉ P)).image ρ).card :=
          (card_image_of_injOn hinj').symm
      _ ≤ _ := card_le_card hsub
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun r => r ∈ P)
  omega

end WSp2l
