import Mathlib
import WSp2l.Basic
import WSp2l.Parity
import WSp2l.SixCls
import WSp2l.Support
import WSp2l.ClassCount
import WSp2l.PLTwoSupp
import WSp2l.PLSat

/-!
# The parity lemma for `4 ∣ m`, from the support argument with exact class sizes

Let `m = 2M` with `M` even, `T ⊆ [1,2ℓ+5]` weakly `ℓ`-sum-free with `ℓ+2` elements, `σ = ∑ T`,
`ρ r = σ - 2r`.  The map `ρ` is `2`-to-`1` on residues: `ρ r = ρ r'` iff `r ≡ r' (mod M)`, i.e.
`r' ∈ {r, r+M}`, and `r, r+M` have the same parity.  Let `P_E`, `P_O` be the classes met by `T` of the
parity of `σ`, resp. the other parity, and `F ⊆ P_E` the fixed classes (`3r ≡ σ`, at most three).

* `ρ (P_E∖F) ∪ ρ P_O ⊆ E ∖ P_E` (disjoint union), so `a/2 + o/2 + a + f ≤ M`;
* capacity: `a + o ≥ M` when `2q ≥ M + 8`; hence `a + f ≤ M/2`;
* if `f ≥ 1` or `a < M/2` the elements of the parity of `σ` number at most `ℓ/2`;
* if `f = 0` and `a = M/2`, the set `P_E` is an *alternating set* (`r ∈ P_E ↔ ρ r ∉ P_E`), which cannot
  exist (`no_alternating_set`).
-/

open Finset

namespace WSp2l

/-- The twin class `r + M` modulo `2M`. -/
def twin (M r : ℕ) : ℕ := (r + M) % (2 * M)

lemma twin_lt {M r : ℕ} (hM : 0 < M) : twin M r < 2 * M := Nat.mod_lt _ (by omega)

lemma twin_eq_of_lt {M r : ℕ} (h : r < M) : twin M r = r + M := by
  unfold twin; exact Nat.mod_eq_of_lt (by omega)

lemma twin_eq_of_ge {M r : ℕ} (h : M ≤ r) (hr : r < 2 * M) : twin M r = r - M := by
  unfold twin
  rw [show r + M = (r - M) + 2 * M by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

lemma twin_twin {M r : ℕ} (hr : r < 2 * M) : twin M (twin M r) = r := by
  rcases lt_or_ge r M with h | h
  · rw [twin_eq_of_lt h, twin_eq_of_ge (by omega) (by omega)]; omega
  · rw [twin_eq_of_ge h hr, twin_eq_of_lt (by omega)]; omega

lemma twin_par {M r : ℕ} (hMe : M % 2 = 0) (hr : r < 2 * M) : twin M r % 2 = r % 2 := by
  rcases lt_or_ge r M with h | h
  · rw [twin_eq_of_lt h]; omega
  · rw [twin_eq_of_ge h hr]; omega

lemma twin_ne {M r : ℕ} (hM : 0 < M) (hr : r < 2 * M) : twin M r ≠ r := by
  rcases lt_or_ge r M with h | h
  · rw [twin_eq_of_lt h]; omega
  · rw [twin_eq_of_ge h hr]; omega

lemma twin_mod {M r : ℕ} (hM : 0 < M) (hr : r < 2 * M) : twin M r % M = r % M := by
  unfold twin
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left M 2), Nat.add_mod_right]

/-- `ρ b = ρ r` iff `b ≡ r (mod M)`. -/
lemma refl_eq_iff {M σ b r : ℕ} (hb : b < 2 * M) (hr : r < 2 * M) :
    refl (2 * M) σ b = refl (2 * M) σ r ↔ b % M = r % M := by
  have hMpos : 0 < M := by omega
  have e1 := refl_modEq (σ := σ) (show b ≤ 2 * M by omega)
  have e2 := refl_modEq (σ := σ) (show r ≤ 2 * M by omega)
  constructor
  · intro h
    rw [h] at e1
    have e3 : refl (2 * M) σ r + 2 * b ≡ refl (2 * M) σ r + 2 * r [MOD 2 * M] := e1.trans e2.symm
    have e4 : 2 * b ≡ 2 * r [MOD 2 * M] := Nat.ModEq.add_left_cancel' _ e3
    exact Nat.ModEq.mul_left_cancel' (two_ne_zero) e4
  · intro h
    have e3 : 2 * b ≡ 2 * r [MOD 2 * M] := Nat.ModEq.mul_left' 2 h
    have e4 : refl (2 * M) σ b + 2 * b ≡ refl (2 * M) σ r + 2 * b [MOD 2 * M] :=
      e1.trans (e2.symm.trans (Nat.ModEq.add_left _ e3.symm))
    have e5 : refl (2 * M) σ b ≡ refl (2 * M) σ r [MOD 2 * M] := Nat.ModEq.add_right_cancel' _ e4
    unfold Nat.ModEq at e5
    rwa [Nat.mod_eq_of_lt (refl_lt (by omega) σ b), Nat.mod_eq_of_lt (refl_lt (by omega) σ r)] at e5

/-- The two classes with the same `ρ`-value are `r` and its twin. -/
lemma refl_eq_cases {M σ b r : ℕ} (hb : b < 2 * M) (hr : r < 2 * M)
    (h : refl (2 * M) σ b = refl (2 * M) σ r) : b = r ∨ b = twin M r := by
  have hMpos : 0 < M := by omega
  have h1 := (refl_eq_iff hb hr).mp h
  have d1 := Nat.div_add_mod b M
  have d2 := Nat.div_add_mod r M
  have q1 : b / M < 2 := Nat.div_lt_of_lt_mul (by omega)
  have q2 : r / M < 2 := Nat.div_lt_of_lt_mul (by omega)
  rcases lt_or_ge r M with hr' | hr'
  · rw [twin_eq_of_lt hr']
    generalize b / M = u at d1 q1
    generalize r / M = v at d2 q2
    generalize b % M = t at d1 h1
    generalize r % M = t' at d2 h1
    subst h1
    interval_cases u <;> interval_cases v <;> omega
  · rw [twin_eq_of_ge hr' hr]
    generalize b / M = u at d1 q1
    generalize r / M = v at d2 q2
    generalize b % M = t at d1 h1
    generalize r % M = t' at d2 h1
    subst h1
    interval_cases u <;> interval_cases v <;> omega

lemma refl_twin {M σ r : ℕ} (hM : 0 < M) (hr : r < 2 * M) :
    refl (2 * M) σ (twin M r) = refl (2 * M) σ r :=
  (refl_eq_iff (twin_lt hM) hr).mpr (twin_mod hM hr)

/-- At most three classes are fixed by `ρ`. -/
lemma fixed_card_le_three {M σ : ℕ} (hM : 0 < M) {F : Finset ℕ}
    (hF : ∀ r ∈ F, r < 2 * M ∧ refl (2 * M) σ r = r) : F.card ≤ 3 := by
  classical
  have hm : 0 < 2 * M := by omega
  set g := 2 * M / Nat.gcd (2 * M) 3 with hg
  have hgcd : Nat.gcd (2 * M) 3 ∣ 2 * M := Nat.gcd_dvd_left _ _
  have hgcd3 : Nat.gcd (2 * M) 3 ≤ 3 := Nat.gcd_le_right _ (by norm_num)
  have hgcdpos : 0 < Nat.gcd (2 * M) 3 := Nat.gcd_pos_of_pos_left _ hm
  have hgg : g * Nat.gcd (2 * M) 3 = 2 * M := Nat.div_mul_cancel hgcd
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · rw [h0, zero_mul] at hgg; omega
    · exact h0
  have hlt : ∀ r ∈ F, r < 3 * g := by
    intro r hr
    have := (hF r hr).1
    nlinarith
  have hcong : ∀ r ∈ F, 3 * r ≡ σ [MOD 2 * M] := by
    intro r hr
    have h1 := refl_modEq (σ := σ) (show r ≤ 2 * M by have := (hF r hr).1; omega)
    rw [(hF r hr).2] at h1
    have : 3 * r = r + 2 * r := by ring
    rw [this]; exact h1
  have : F.card ≤ (range 3).card := by
    apply Finset.card_le_card_of_injOn (fun r => r / g)
    · intro r hr
      have := hlt r (Finset.mem_coe.mp hr)
      simp only [coe_range, Set.mem_Iio]
      exact (Nat.div_lt_iff_lt_mul hgpos).mpr (by linarith)
    · intro r hr r' hr' h
      have hr1 := Finset.mem_coe.mp hr
      have hr1' := Finset.mem_coe.mp hr'
      simp only at h
      have e : 3 * r ≡ 3 * r' [MOD 2 * M] := (hcong r hr1).trans (hcong r' hr1').symm
      have e2 : r ≡ r' [MOD 2 * M / Nat.gcd (2 * M) 3] := Nat.ModEq.cancel_left_div_gcd hm e
      rw [← hg] at e2
      unfold Nat.ModEq at e2
      have d1 := Nat.div_add_mod r g
      have d2 := Nat.div_add_mod r' g
      rw [h, e2] at d1
      exact d1.symm.trans d2
  simpa using this

lemma card_E_eq {M p : ℕ} (hp : p < 2) :
    ((range (2 * M)).filter (fun r => r % 2 = p)).card = M := by
  classical
  apply le_antisymm
  · have : ((range (2 * M)).filter (fun r => r % 2 = p)).card ≤ (range M).card := by
      apply Finset.card_le_card_of_injOn (fun r => r / 2)
      · intro r hr
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hr
        simp only [coe_range, Set.mem_Iio]
        omega
      · intro r hr r' hr' h
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hr hr'
        simp only at h
        omega
    simpa using this
  · have : (range M).card ≤ ((range (2 * M)).filter (fun r => r % 2 = p)).card := by
      apply Finset.card_le_card_of_injOn (fun t => 2 * t + p)
      · intro t ht
        simp only [coe_range, Set.mem_Iio] at ht
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
        omega
      · intro t ht t' ht' h
        simp only at h
        omega
    simpa using this


lemma card_le_two_mul_image_refl {M σ : ℕ} (hM : 0 < M) (S : Finset ℕ) (hS : ∀ r ∈ S, r < 2 * M) :
    S.card ≤ 2 * (S.image (fun r => refl (2 * M) σ r)).card := by
  classical
  apply Finset.card_le_mul_card_image
  intro v hv
  obtain ⟨r0, hr0, rfl⟩ := mem_image.mp hv
  calc (S.filter (fun x => refl (2 * M) σ x = refl (2 * M) σ r0)).card
      ≤ ({r0, twin M r0} : Finset ℕ).card := by
        apply card_le_card
        intro x hx
        rw [mem_filter] at hx
        have := refl_eq_cases (hS x hx.1) (hS r0 hr0) hx.2
        rcases this with h | h
        · rw [h]; exact mem_insert_self _ _
        · rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
    _ ≤ 2 := Finset.card_le_two

/-- Final arithmetic of the parity lemma for `4 ∣ m` (unsaturated case). -/
lemma pl4_arith {M l q s a f h : ℕ} (hs : s % 2 = 1) (hslt : s < 2 * M) (hq : M + 8 ≤ 2 * q)
    (hrel : 2 * (M * q) + s = 2 * l + 5) (hef : 2 * (a + f) ≤ M)
    (hunsat : 1 ≤ f ∨ 2 * a + 2 ≤ M) (h2 : h ≤ a) (h3 : h ≤ s / 2 + 1) :
    2 * (a * q + h + f) ≤ l := by
  rcases Nat.eq_zero_or_pos f with hf | hf
  · have h2a : 2 * a + 2 ≤ M := by omega
    have e1 : (2 * a + 2) * q ≤ M * q := Nat.mul_le_mul_right q h2a
    have e2 : (2 * a + 2) * q = 2 * (a * q) + 2 * q := by ring
    generalize a * q = P at *
    generalize M * q = Q at *
    omega
  · obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hq1 : 0 < q := by omega
    have e1 : (2 * a + 2 * (g + 1)) * q ≤ M * q := Nat.mul_le_mul_right q (by omega)
    have e2 : (2 * a + 2 * (g + 1)) * q = 2 * (a * q) + 2 * (g * q) + 2 * q := by ring
    have e3 : g ≤ g * q := Nat.le_mul_of_pos_right g hq1
    generalize a * q = P at *
    generalize M * q = Q at *
    generalize g * q = G at *
    omega


/-- **The parity lemma for `m = 2M`, `M` even, in the range `2q ≥ M + 8`.** -/
theorem pl_four_supp {M l : ℕ} (hMe : M % 2 = 0) (hMpos : 0 < M) {T : Finset ℕ}
    (hT : T ⊆ Icc 1 (2 * l + 5)) (hc : T.card = l + 2) (hW : WSF (2 * M) l T)
    (hq : M + 8 ≤ 2 * ((2 * l + 5) / (2 * M))) :
    (T.filter (fun x => x % 2 = (∑ t ∈ T, t) % 2)).card ≤ l / 2 := by
  classical
  have hmpos : 0 < 2 * M := by omega
  have hcrit := (wsf_iff_of_card_eq_add_two (m := 2 * M) (l := l) hc).mp hW
  set σ := ∑ t ∈ T, t with hσ
  set q := (2 * l + 5) / (2 * M) with hqdef
  obtain ⟨s, hsdef⟩ : ∃ s, s = (2 * l + 5) % (2 * M) := ⟨_, rfl⟩
  have hs : s % 2 = 1 := by
    rw [hsdef, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M)]; omega
  have hslt : s < 2 * M := by rw [hsdef]; exact Nat.mod_lt _ hmpos
  have hrel : 2 * (M * q) + s = 2 * l + 5 := by
    have := Nat.div_add_mod (2 * l + 5) (2 * M)
    rw [← hqdef, ← hsdef] at this
    linarith
  set P := T.image (fun x => x % (2 * M)) with hP
  set X := T.filter (fun x => x % 2 = σ % 2) with hX
  set PE := P.filter (fun r => r % 2 = σ % 2) with hPE
  set PO := P.filter (fun r => ¬ r % 2 = σ % 2) with hPO
  set F := PE.filter (fun r => refl (2 * M) σ r = r) with hF
  set NF := PE.filter (fun r => ¬ refl (2 * M) σ r = r) with hNF
  set Ef := (range (2 * M)).filter (fun r => r % 2 = σ % 2) with hEf
  have hPlt : ∀ r ∈ P, r < 2 * M := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := mem_image.mp hr
    exact Nat.mod_lt _ hmpos
  have hEfcard : Ef.card = M := card_E_eq (Nat.mod_lt _ (by norm_num))
  have hPEsub : PE ⊆ Ef := by
    intro r hr
    rw [hPE, mem_filter] at hr
    rw [hEf, mem_filter, mem_range]
    exact ⟨hPlt r hr.1, hr.2⟩
  have hPEP : PE ⊆ P := filter_subset _ _
  have hFcard3 : F.card ≤ 3 := by
    apply fixed_card_le_three (σ := σ) hMpos
    intro r hr
    have hr' := mem_filter.mp hr
    exact ⟨hPlt r (mem_filter.mp hr'.1).1, hr'.2⟩
  have hstar : ∀ r ∈ P, refl (2 * M) σ r ≠ r → refl (2 * M) σ r ∉ P :=
    fun r hr hne => refl_not_mem hmpos hcrit hr hne
  -- the sizes
  obtain ⟨a, hadef⟩ : ∃ a, a = NF.card := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f, f = F.card := ⟨_, rfl⟩
  obtain ⟨o, hodef⟩ : ∃ o, o = PO.card := ⟨_, rfl⟩
  have haf : a + f = PE.card := by
    rw [hadef, hfdef, add_comm]; exact card_filter_add_card_filter_not _
  have hf3 : f ≤ 3 := by rw [hfdef]; exact hFcard3
  -- images of `ρ`
  set KE := NF.image (fun r => refl (2 * M) σ r) with hKE
  set KO := PO.image (fun r => refl (2 * M) σ r) with hKO
  have hKEsub : KE ⊆ Ef \ PE := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    have hb' := mem_filter.mp hb
    have hbP := (mem_filter.mp hb'.1).1
    have hblt := hPlt b hbP
    rw [mem_sdiff, hEf, mem_filter, mem_range]
    refine ⟨⟨refl_lt hmpos σ b, refl_parity hblt⟩, ?_⟩
    intro hvPE
    exact hstar b hbP hb'.2 (hPEP hvPE)
  have hKOsub : KO ⊆ Ef \ PE := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    have hb' := mem_filter.mp hb
    have hblt := hPlt b hb'.1
    have hne : refl (2 * M) σ b ≠ b := by
      intro h
      have := refl_parity (σ := σ) hblt
      rw [h] at this
      exact hb'.2 this
    rw [mem_sdiff, hEf, mem_filter, mem_range]
    refine ⟨⟨refl_lt hmpos σ b, refl_parity hblt⟩, ?_⟩
    intro hvPE
    exact hstar b hb'.1 hne (hPEP hvPE)
  have hKdisj : Disjoint KE KO := by
    rw [Finset.disjoint_left]
    intro v hvE hvO
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hvE
    obtain ⟨b', hb', hbb'⟩ := mem_image.mp hvO
    have hb1 := mem_filter.mp hb
    have hb2 := mem_filter.mp hb'
    have hlt1 := hPlt b (mem_filter.mp hb1.1).1
    have hlt2 := hPlt b' hb2.1
    have hp1 := (mem_filter.mp hb1.1).2
    rcases refl_eq_cases hlt2 hlt1 hbb' with h | h
    · rw [h] at hb2; exact hb2.2 hp1
    · have := twin_par hMe hlt1
      rw [← h] at this
      exact hb2.2 (by omega)
  have haKE : a ≤ 2 * KE.card := by
    rw [hadef]
    exact card_le_two_mul_image_refl hMpos NF (fun r hr => hPlt r (mem_filter.mp (mem_filter.mp hr).1).1)
  have hoKO : o ≤ 2 * KO.card := by
    rw [hodef]
    exact card_le_two_mul_image_refl hMpos PO (fun r hr => hPlt r (mem_filter.mp hr).1)
  have hKsum : KE.card + KO.card + PE.card ≤ M := by
    have h1 : (KE ∪ KO).card ≤ (Ef \ PE).card := card_le_card (union_subset hKEsub hKOsub)
    rw [card_union_of_disjoint hKdisj, card_sdiff_of_subset hPEsub, hEfcard] at h1
    have h2 : PE.card ≤ M := by rw [← hEfcard]; exact card_le_card hPEsub
    omega
  -- capacity of the classes
  have hcardT : T.card = ∑ r ∈ P, cnt (2 * M) T r := by
    rw [card_eq_sum_card_fiberwise (f := fun x => x % (2 * M)) (s := T) (t := P)
      (fun x hx => mem_image_of_mem _ hx)]
    rfl
  have hsplitP : ∑ r ∈ PE, cnt (2 * M) T r + ∑ r ∈ PO, cnt (2 * M) T r =
      ∑ r ∈ P, cnt (2 * M) T r := Finset.sum_filter_add_sum_filter_not P _ _
  have hsplitE : ∑ r ∈ F, cnt (2 * M) T r + ∑ r ∈ NF, cnt (2 * M) T r =
      ∑ r ∈ PE, cnt (2 * M) T r := Finset.sum_filter_add_sum_filter_not PE _ _
  have hFsum : ∑ r ∈ F, cnt (2 * M) T r ≤ f := by
    have := Finset.sum_le_card_nsmul F (fun r => cnt (2 * M) T r) 1 (fun r hr => by
      have hr' := mem_filter.mp hr
      exact fixed_cnt_le_one hmpos hcrit (hPlt r (mem_filter.mp hr'.1).1) hr'.2)
    simpa [hfdef] using this
  have hcleT : ∀ r, cnt (2 * M) T r ≤ cnt (2 * M) (Icc 1 (2 * l + 5)) r := by
    intro r; unfold cnt; exact card_le_card (filter_subset_filter _ hT)
  have hNFPO : Disjoint NF PO := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp (mem_filter.mp h1).1).2
  have hRsub : NF ∪ PO ⊆ range (2 * M) := by
    intro r hr
    rcases mem_union.mp hr with h | h
    · exact mem_range.mpr (hPlt r (mem_filter.mp (mem_filter.mp h).1).1)
    · exact mem_range.mpr (hPlt r (mem_filter.mp h).1)
  have hRcard : (NF ∪ PO).card = a + o := by
    rw [card_union_of_disjoint hNFPO, hadef, hodef]
  have hRcap : ∑ r ∈ NF ∪ PO, cnt (2 * M) T r ≤
      (a + o) * q + ((NF ∪ PO).filter (fun r => 1 ≤ r ∧ r ≤ s)).card := by
    calc ∑ r ∈ NF ∪ PO, cnt (2 * M) T r
        ≤ ∑ r ∈ NF ∪ PO, cnt (2 * M) (Icc 1 (2 * l + 5)) r := sum_le_sum (fun r _ => hcleT r)
      _ = (a + o) * q + ((NF ∪ PO).filter (fun r => 1 ≤ r ∧ r ≤ s)).card := by
        rw [sum_cnt_Icc hmpos (2 * l + 5) hRsub, ← hqdef, ← hsdef, hRcard]
  have hhv1 : ((NF ∪ PO).filter (fun r => 1 ≤ r ∧ r ≤ s)).card ≤ a + o := by
    rw [← hRcard]; exact card_filter_le _ _
  have hhv2 : ((NF ∪ PO).filter (fun r => 1 ≤ r ∧ r ≤ s)).card ≤ s := by
    have := card_filter_le_mod (m := 2 * M) (n := 2 * l + 5) (NF ∪ PO)
    rw [← hsdef] at this; exact this
  have hsumR : ∑ r ∈ NF ∪ PO, cnt (2 * M) T r =
      ∑ r ∈ NF, cnt (2 * M) T r + ∑ r ∈ PO, cnt (2 * M) T r := sum_union hNFPO
  obtain ⟨hv, hvdef⟩ : ∃ hv, hv = ((NF ∪ PO).filter (fun r => 1 ≤ r ∧ r ≤ s)).card := ⟨_, rfl⟩
  have hcapT : l + 2 ≤ f + (a + o) * q + hv := by
    rw [← hvdef] at hRcap hhv1 hhv2
    omega
  have hAO : M ≤ a + o := by
    by_contra hlt
    push Not at hlt
    have e1 : (a + o + 1) * q ≤ M * q := Nat.mul_le_mul_right q (by omega)
    have e2 : (a + o + 1) * q = (a + o) * q + q := by ring
    generalize (a + o) * q = P1 at *
    generalize M * q = Q at *
    omega
  have hef : 2 * (a + f) ≤ M := by omega
  -- the elements of the parity of `σ`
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
  have hNFsub : NF ⊆ range (2 * M) := fun r hr =>
    mem_range.mpr (hPlt r (mem_filter.mp (mem_filter.mp hr).1).1)
  have hNFcap : ∑ r ∈ NF, cnt (2 * M) T r ≤
      a * q + (NF.filter (fun r => 1 ≤ r ∧ r ≤ s)).card := by
    calc ∑ r ∈ NF, cnt (2 * M) T r ≤ ∑ r ∈ NF, cnt (2 * M) (Icc 1 (2 * l + 5)) r :=
          sum_le_sum (fun r _ => hcleT r)
      _ = a * q + (NF.filter (fun r => 1 ≤ r ∧ r ≤ s)).card := by
        rw [sum_cnt_Icc hmpos (2 * l + 5) hNFsub, ← hqdef, ← hsdef, ← hadef]
  obtain ⟨h, hh⟩ : ∃ h, h = (NF.filter (fun r => 1 ≤ r ∧ r ≤ s)).card := ⟨_, rfl⟩
  have hha : h ≤ a := by rw [hh, hadef]; exact card_filter_le _ _
  have hhs : h ≤ s / 2 + 1 := by
    rw [hh]
    exact card_filter_le_half (p := σ % 2) (fun r hr => (mem_filter.mp (mem_filter.mp hr).1).2)
  have hXle : X.card ≤ a * q + h + f := by
    rw [← hh] at hNFcap; omega
  by_cases hunsat : 1 ≤ f ∨ 2 * a + 2 ≤ M
  · have key := pl4_arith hs hslt hq hrel hef hunsat hha hhs
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith [hXle, key]
  · exfalso
    push Not at hunsat
    have hf0 : f = 0 := by omega
    have ha2 : 2 * a = M := by omega
    have hF0 : F = ∅ := Finset.card_eq_zero.mp (by rw [← hfdef]; exact hf0)
    have hNFPE : NF = PE := by
      ext r
      constructor
      · intro hr; exact (mem_filter.mp hr).1
      · intro hr
        refine mem_filter.mpr ⟨hr, fun h => ?_⟩
        have : r ∈ F := mem_filter.mpr ⟨hr, h⟩
        rw [hF0] at this
        simp at this
    have hPEa : PE.card = a := by omega
    have hKeq : KE.card + KO.card = a ∧ a = 2 * KE.card ∧ o = 2 * KO.card := by omega
    have hKU : KE ∪ KO = Ef \ PE := by
      apply Finset.eq_of_subset_of_card_le (union_subset hKEsub hKOsub)
      rw [card_sdiff_of_subset hPEsub, hEfcard, card_union_of_disjoint hKdisj]
      omega
    -- `PE` is closed under twins
    have hKEeq : KE = PE.image (fun r => refl (2 * M) σ r) := by rw [hKE, hNFPE]
    have hPE2lt : ∀ r ∈ PE ∪ PE.image (twin M), r < 2 * M := by
      intro r hr
      rcases mem_union.mp hr with h | h
      · exact hPlt r (hPEP h)
      · obtain ⟨b, _, rfl⟩ := mem_image.mp h
        exact twin_lt hMpos
    have himg2 : (PE ∪ PE.image (twin M)).image (fun r => refl (2 * M) σ r) ⊆ KE := by
      intro v hv
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
      rw [hKEeq]
      rcases mem_union.mp hb with h | h
      · exact mem_image_of_mem _ h
      · obtain ⟨r', hr', rfl⟩ := mem_image.mp h
        rw [refl_twin hMpos (hPlt r' (hPEP hr'))]
        exact mem_image_of_mem _ hr'
    have hPE2card : (PE ∪ PE.image (twin M)).card ≤ PE.card := by
      have h1 := card_le_two_mul_image_refl (σ := σ) hMpos (PE ∪ PE.image (twin M)) hPE2lt
      have h2 := card_le_card himg2
      omega
    have hPEeq : PE = PE ∪ PE.image (twin M) :=
      Finset.eq_of_subset_of_card_le subset_union_left hPE2card
    have hTw : ∀ r ∈ PE, twin M r ∈ PE := by
      intro r hr
      have : twin M r ∈ PE ∪ PE.image (twin M) := mem_union_right _ (mem_image_of_mem _ hr)
      rwa [← hPEeq] at this
    -- `PE` would be an alternating set
    have hP4 : ∀ r, r < 2 * M → r % 2 = σ % 2 →
        (r ∈ PE ↔ refl (2 * M) σ r ∉ PE) := by
      intro r hr hpar
      constructor
      · intro hrPE hρPE
        have hrNF : r ∈ NF := by rw [hNFPE]; exact hrPE
        exact hstar r (hPEP hrPE) (mem_filter.mp hrNF).2 (hPEP hρPE)
      · intro hρ
        have hρEf : refl (2 * M) σ r ∈ Ef \ PE := by
          refine mem_sdiff.mpr ⟨?_, hρ⟩
          rw [hEf, mem_filter, mem_range]
          exact ⟨refl_lt hmpos σ r, refl_parity hr⟩
        rw [← hKU] at hρEf
        rcases mem_union.mp hρEf with h | h
        · obtain ⟨b, hb, hbr⟩ := mem_image.mp h
          have hbPE : b ∈ PE := (mem_filter.mp hb).1
          have hblt := hPlt b (hPEP hbPE)
          rcases refl_eq_cases hblt hr hbr with h' | h'
          · rw [h'] at hbPE; exact hbPE
          · have := hTw b hbPE
            rw [h', twin_twin hr] at this
            exact this
        · exfalso
          obtain ⟨b, hb, hbr⟩ := mem_image.mp h
          have hb' := mem_filter.mp hb
          have hblt := hPlt b hb'.1
          rcases refl_eq_cases hblt hr hbr with h' | h'
          · rw [h'] at hb'; exact hb'.2 hpar
          · have := twin_par hMe hr
            rw [← h'] at this
            exact hb'.2 (by omega)
    exact no_alternating_set (m := 2 * M) (σ := σ) hmpos ⟨M, rfl⟩
      (fun r => refl (2 * M) σ (r % (2 * M))) (fun r => refl_lt hmpos σ _)
      (fun r => by
        have e := refl_modEq (σ := σ) (show r % (2 * M) ≤ 2 * M from (Nat.mod_lt _ hmpos).le)
        have e2 : 2 * (r % (2 * M)) ≡ 2 * r [MOD 2 * M] :=
          Nat.ModEq.mul_left 2 (Nat.mod_modEq r (2 * M))
        exact (Nat.ModEq.add_left _ e2.symm).trans e)
      PE (fun r hr hpar => by
        have := hP4 r hr hpar
        rwa [Nat.mod_eq_of_lt hr])

end WSp2l
