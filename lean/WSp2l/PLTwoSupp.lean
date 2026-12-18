import Mathlib
import WSp2l.Basic
import WSp2l.Parity
import WSp2l.SixCls
import WSp2l.Support
import WSp2l.ClassCount

/-!
# The parity lemma for `m ≡ 2 (mod 4)`, from the support argument

Let `m = 2M`, `M` odd, and `T ⊆ [1,2ℓ+5]` weakly `ℓ`-sum-free with `ℓ+2` elements, `σ = ∑ T`.  Put
`P` = the residue classes met by `T`, `PE` = those of the parity of `σ`, and `F ⊆ PE` the classes with
`σ ≡ 3r (mod m)` (the fixed points of `r ↦ σ - 2r`); a fixed class contains one element of `T` only.
For `r ∈ PE \ F` the class `σ - 2r` is a class of the parity of `σ` that `T` does not meet, and
`r ↦ σ - 2r` is injective; hence `2 |PE \ F| + |F| ≤ M`.  The elements of `T` of the parity of `σ`
lie in the classes of `PE`, so there are at most `|PE \ F| (q+1) + |F|` of them, where `q = ⌊(2ℓ+5)/m⌋`.
If `q ≥ M+3` this is at most `ℓ/2`.

`pl_two_supp : q ≥ M+3 → |X| ≤ ℓ/2`.
-/

open Finset

namespace WSp2l

/-- Class-level consequence of freeness: if `r` and `σ - 2r` are both met by `T` and differ, we
get a violation. -/
lemma refl_not_mem {M : ℕ} {T : Finset ℕ} (hmpos : 0 < 2 * M)
    (hcrit : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ (∑ t ∈ T, t ≡ 2 * y + x [MOD 2 * M]))
    {r : ℕ} (hr : r ∈ T.image (fun x => x % (2 * M)))
    (hne : refl (2 * M) (∑ t ∈ T, t) r ≠ r) :
    refl (2 * M) (∑ t ∈ T, t) r ∉ T.image (fun x => x % (2 * M)) := by
  intro hrefl
  obtain ⟨y, hy, hyr⟩ := mem_image.mp hr
  obtain ⟨x, hx, hxr⟩ := mem_image.mp hrefl
  have hrlt : r < 2 * M := by rw [← hyr]; exact Nat.mod_lt _ hmpos
  have hxy : x ≠ y := by
    intro h
    apply hne
    rw [← hxr, h]
    exact hyr
  apply hcrit x hx y hy hxy
  have h1 : y ≡ r [MOD 2 * M] := by
    unfold Nat.ModEq; rw [hyr, Nat.mod_eq_of_lt hrlt]
  have h2 : x ≡ refl (2 * M) (∑ t ∈ T, t) r [MOD 2 * M] := by
    unfold Nat.ModEq; rw [hxr, Nat.mod_eq_of_lt (refl_lt hmpos _ _)]
  have h3 := refl_modEq (σ := ∑ t ∈ T, t) (show r ≤ 2 * M by omega)
  calc (∑ t ∈ T, t) ≡ refl (2 * M) (∑ t ∈ T, t) r + 2 * r [MOD 2 * M] := h3.symm
    _ ≡ x + 2 * y [MOD 2 * M] := Nat.ModEq.add h2.symm (Nat.ModEq.mul_left 2 h1.symm)
    _ = 2 * y + x := by ring

/-- A fixed class (`σ ≡ 3r`) contains at most one element of `T`. -/
lemma fixed_cnt_le_one {M : ℕ} {T : Finset ℕ} (hmpos : 0 < 2 * M)
    (hcrit : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ (∑ t ∈ T, t ≡ 2 * y + x [MOD 2 * M]))
    {r : ℕ} (hr : r < 2 * M) (hfix : refl (2 * M) (∑ t ∈ T, t) r = r) :
    cnt (2 * M) T r ≤ 1 := by
  by_contra hcon
  push Not at hcon
  unfold cnt at hcon
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcon
  rw [mem_filter] at hx hy
  apply hcrit x hx.1 y hy.1 hxy
  have h3 := refl_modEq (σ := ∑ t ∈ T, t) (show r ≤ 2 * M by omega)
  rw [hfix] at h3
  have h1 : y ≡ r [MOD 2 * M] := by
    unfold Nat.ModEq; rw [hy.2, Nat.mod_eq_of_lt hr]
  have h2 : x ≡ r [MOD 2 * M] := by
    unfold Nat.ModEq; rw [hx.2, Nat.mod_eq_of_lt hr]
  calc (∑ t ∈ T, t) ≡ r + 2 * r [MOD 2 * M] := h3.symm
    _ ≡ x + 2 * y [MOD 2 * M] := Nat.ModEq.add h2.symm (Nat.ModEq.mul_left 2 h1.symm)
    _ = 2 * y + x := by ring

/-- The final arithmetic of the parity lemma: `a` non-fixed classes of the parity of `σ`, `f` fixed
classes, `h` of the `a` classes among the `s/2+1` possible heavy residues in `[1,s]`, where
`2ℓ+5 = 2Mq + s`. -/
lemma pl_arith {M l q s a f h : ℕ} (hModd : M % 2 = 1) (hs : s % 2 = 1) (hq : M + 9 ≤ 2 * q)
    (hrel : 2 * (M * q) + s = 2 * l + 5) (h1 : 2 * a + f ≤ M) (h2 : h ≤ a)
    (h3 : h ≤ s / 2 + 1) : 2 * (a * q + h + f) ≤ l := by
  have hq1 : 0 < q := by omega
  rcases Nat.lt_or_ge f 2 with hf | hf
  · have h2a : 2 * a + 1 ≤ M := by omega
    have e1 : (2 * a + 1) * q ≤ M * q := Nat.mul_le_mul_right q h2a
    have e2 : (2 * a + 1) * q = 2 * (a * q) + q := by ring
    generalize a * q = P at *
    generalize M * q = Q at *
    omega
  · obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    have e1 : (2 * a + (g + 2)) * q ≤ M * q := Nat.mul_le_mul_right q h1
    have e2 : (2 * a + (g + 2)) * q = 2 * (a * q) + g * q + 2 * q := by ring
    have e3 : g ≤ g * q := Nat.le_mul_of_pos_right g hq1
    generalize a * q = P at *
    generalize M * q = Q at *
    generalize g * q = G at *
    omega

/-- **The parity lemma for `m = 2M`, `M` odd, in the range `2q ≥ M + 9`.** -/
theorem pl_two_supp {M l : ℕ} (hM : Odd M) {T : Finset ℕ} (hT : T ⊆ Icc 1 (2 * l + 5))
    (hc : T.card = l + 2) (hW : WSF (2 * M) l T) (hq : M + 9 ≤ 2 * ((2 * l + 5) / (2 * M))) :
    (T.filter (fun x => x % 2 = (∑ t ∈ T, t) % 2)).card ≤ l / 2 := by
  classical
  obtain ⟨k, hk⟩ := hM
  have hMpos : 0 < M := by omega
  have hmpos : 0 < 2 * M := by omega
  have hcrit := (wsf_iff_of_card_eq_add_two (m := 2 * M) (l := l) hc).mp hW
  set σ := ∑ t ∈ T, t with hσ
  set q := (2 * l + 5) / (2 * M) with hqdef
  have hMq : M * q ≤ l + 2 := by
    have h := Nat.mul_div_le (2 * l + 5) (2 * M)
    rw [← hqdef] at h
    nlinarith
  set P := T.image (fun x => x % (2 * M)) with hP
  set X := T.filter (fun x => x % 2 = σ % 2) with hX
  set PE := P.filter (fun r => r % 2 = σ % 2) with hPE
  set F := PE.filter (fun r => refl (2 * M) σ r = r) with hF
  set Ef := (range (2 * M)).filter (fun r => r % 2 = σ % 2) with hEf
  have hPlt : ∀ r ∈ P, r < 2 * M := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := mem_image.mp hr
    exact Nat.mod_lt _ hmpos
  -- `|Ef| ≤ M`
  have hEfcard : Ef.card ≤ M := by
    have : Ef.card ≤ (range M).card := by
      apply Finset.card_le_card_of_injOn (fun r => r / 2)
      · intro r hr
        simp only [hEf, coe_filter, mem_range, Set.mem_ofPred_eq] at hr
        simp only [coe_range, Set.mem_Iio]
        omega
      · intro r hr r' hr' h
        simp only [hEf, coe_filter, mem_range, Set.mem_ofPred_eq] at hr hr'
        simp only at h
        omega
    simpa using this
  have hPEsub : PE ⊆ Ef := by
    intro r hr
    rw [hPE, mem_filter] at hr
    rw [hEf, mem_filter, mem_range]
    exact ⟨hPlt r hr.1, hr.2⟩
  have hFsub : F ⊆ PE := filter_subset _ _
  -- `PE \ F` injects into `Ef \ P`
  have hmap : (PE \ F).card ≤ (Ef \ P).card := by
    apply Finset.card_le_card_of_injOn (fun r => refl (2 * M) σ r)
    · intro r hr
      rw [coe_sdiff, Set.mem_sdiff] at hr
      obtain ⟨hrPE, hrF⟩ := hr
      have hrPE' := mem_filter.mp (Finset.mem_coe.mp hrPE)
      have hrF' : ¬ refl (2 * M) σ r = r := fun h =>
        hrF (Finset.mem_coe.mpr (mem_filter.mpr ⟨Finset.mem_coe.mp hrPE, h⟩))
      have hrlt := hPlt r hrPE'.1
      rw [coe_sdiff, Set.mem_sdiff, hEf, coe_filter, Set.mem_ofPred_eq]
      refine ⟨⟨mem_range.mpr (refl_lt hmpos σ r), ?_⟩, ?_⟩
      · rw [refl_parity hrlt]
      · exact fun h => refl_not_mem hmpos hcrit hrPE'.1 hrF' (mem_coe.mp h)
    · intro r hr r' hr' h
      have h1 := mem_filter.mp (mem_sdiff.mp (Finset.mem_coe.mp hr)).1
      have h2 := mem_filter.mp (mem_sdiff.mp (Finset.mem_coe.mp hr')).1
      exact refl_injOn ⟨k, hk⟩ (hPlt r h1.1) (hPlt r' h2.1) (by omega) h
  have hdisj : Disjoint (Ef \ P) PE := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact (mem_sdiff.mp h1).2 (mem_filter.mp h2).1
  have hunion : ((Ef \ P) ∪ PE).card ≤ Ef.card :=
    Finset.card_le_card (union_subset sdiff_subset hPEsub)
  rw [card_union_of_disjoint hdisj] at hunion
  have hPEF : (PE \ F).card + F.card = PE.card := by
    exact Finset.card_sdiff_add_card_eq_card hFsub
  set a := (PE \ F).card with ha
  set f := F.card with hf
  have h2af : 2 * a + f ≤ M := by omega
  -- the elements of `X` lie in the classes of `PE`
  have hmaps : ∀ x ∈ X, x % (2 * M) ∈ PE := by
    intro x hx
    have hx' := mem_filter.mp hx
    rw [hPE, mem_filter]
    refine ⟨mem_image_of_mem _ hx'.1, ?_⟩
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M)]
    exact hx'.2
  have hXsum : X.card ≤ ∑ r ∈ PE, cnt (2 * M) T r := by
    rw [card_eq_sum_card_fiberwise (f := fun x => x % (2 * M)) (s := X) (t := PE)
      (fun x hx => hmaps x hx)]
    apply sum_le_sum
    intro r hr
    unfold cnt
    apply card_le_card
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨(mem_filter.mp hx.1).1, hx.2⟩
  have hsplit : ∑ r ∈ PE \ F, cnt (2 * M) T r + ∑ r ∈ F, cnt (2 * M) T r =
      ∑ r ∈ PE, cnt (2 * M) T r := Finset.sum_sdiff hFsub
  have hsdef' : ∃ s, s = (2 * l + 5) % (2 * M) := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ := hsdef'
  have hs : s % 2 = 1 := by
    rw [hsdef, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M)]; omega
  have hrel : 2 * (M * q) + s = 2 * l + 5 := by
    have := Nat.div_add_mod (2 * l + 5) (2 * M)
    rw [← hqdef, ← hsdef] at this
    linarith
  have hRsub : PE \ F ⊆ range (2 * M) := by
    intro r hr
    have hr1 := (mem_sdiff.mp hr).1
    exact mem_range.mpr (hPlt r (mem_filter.mp hr1).1)
  have hRpar : ∀ r ∈ PE \ F, r % 2 = σ % 2 := fun r hr => (mem_filter.mp (mem_sdiff.mp hr).1).2
  have hcleT : ∀ r, cnt (2 * M) T r ≤ cnt (2 * M) (Icc 1 (2 * l + 5)) r := by
    intro r; unfold cnt; exact card_le_card (filter_subset_filter _ hT)
  have hNF : ∑ r ∈ PE \ F, cnt (2 * M) T r ≤
      a * q + ((PE \ F).filter (fun r => 1 ≤ r ∧ r ≤ s)).card := by
    calc ∑ r ∈ PE \ F, cnt (2 * M) T r
        ≤ ∑ r ∈ PE \ F, cnt (2 * M) (Icc 1 (2 * l + 5)) r := sum_le_sum (fun r _ => hcleT r)
      _ = a * q + ((PE \ F).filter (fun r => 1 ≤ r ∧ r ≤ s)).card := by
        rw [sum_cnt_Icc hmpos (2 * l + 5) hRsub, ← hqdef, ← hsdef]
  have hFsum : ∑ r ∈ F, cnt (2 * M) T r ≤ f := by
    have := Finset.sum_le_card_nsmul F (fun r => cnt (2 * M) T r) 1 (fun r hr => by
      have hr' := mem_filter.mp hr
      exact fixed_cnt_le_one hmpos hcrit (hPlt r (mem_filter.mp hr'.1).1) hr'.2)
    simpa [hf] using this
  obtain ⟨h, hh⟩ : ∃ h, h = ((PE \ F).filter (fun r => 1 ≤ r ∧ r ≤ s)).card := ⟨_, rfl⟩
  have hha : h ≤ a := by rw [hh]; exact card_filter_le _ _
  have hhs : h ≤ s / 2 + 1 := by rw [hh]; exact card_filter_le_half hRpar
  have hXle : X.card ≤ a * q + h + f := by rw [← hh] at hNF; omega
  have key := pl_arith (by omega) hs hq hrel h2af hha hhs
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  nlinarith [hXle, key]

end WSp2l
