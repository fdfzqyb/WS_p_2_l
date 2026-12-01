import Mathlib
import WSp2l.Basic
import WSp2l.SixCls

/-!
# The support lemma for `m = 2M`, `M` odd

Let `m = 2M` with `M` odd.  A weakly `ℓ`-sum-free set `T` modulo `m` with exactly `ℓ+2` elements
meets at most `M` residue classes modulo `m`.

Proof (see `notes/WS_p_2_l.md`).  Put `σ = ∑ T` and `ρ r = σ - 2r`.  By `wsf_iff_of_card_eq_add_two`
no two distinct elements `x, y ∈ T` satisfy `σ ≡ 2y + x`.  Let `E` be the residue classes with the
parity of `σ` (`M` of them) and `O` the others.  For an occupied class `r ∈ O` the class `ρ r ∈ E`
cannot be occupied (the two elements are different since their parities differ), and `ρ` is
injective on `O` because `2` is invertible modulo the odd number `M`.  Hence the number of occupied
classes of `O` is at most the number of unoccupied classes of `E`, i.e. `M` minus the number of
occupied classes of `E`.
-/

open Finset

namespace WSp2l

/-- The reflection `r ↦ σ - 2r` on residues, as a natural number in `[0,m)`. -/
def refl (m σ r : ℕ) : ℕ := (σ + 2 * m - 2 * r) % m

lemma refl_lt {m : ℕ} (hm : 0 < m) (σ r : ℕ) : refl m σ r < m := Nat.mod_lt _ hm

lemma refl_parity {M σ r : ℕ} (hr : r < 2 * M) : refl (2 * M) σ r % 2 = σ % 2 := by
  unfold refl
  have h2 : 2 ∣ 2 * M := dvd_mul_right 2 M
  rw [Nat.mod_mod_of_dvd _ h2]
  omega

lemma refl_modEq {m σ r : ℕ} (hr : r ≤ m) : refl m σ r + 2 * r ≡ σ [MOD m] := by
  unfold refl
  have h1 : (σ + 2 * m - 2 * r) % m + 2 * r ≡ (σ + 2 * m - 2 * r) + 2 * r [MOD m] :=
    Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
  have h2 : (σ + 2 * m - 2 * r) + 2 * r = σ + m * 2 := by omega
  have h3 : σ + m * 2 ≡ σ [MOD m] := by
    simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  rw [h2] at h1
  exact h1.trans h3

/-- `ρ` is injective on residues of equal parity (modulus `2M`, `M` odd). -/
lemma refl_injOn {M σ r r' : ℕ} (hM : Odd M) (hr : r < 2 * M) (hr' : r' < 2 * M)
    (hpar : r % 2 = r' % 2) (h : refl (2 * M) σ r = refl (2 * M) σ r') : r = r' := by
  obtain ⟨k, hk⟩ := hM
  have hMpos : 0 < M := by omega
  have e1 := refl_modEq (σ := σ) (show r ≤ 2 * M by omega)
  have e2 := refl_modEq (σ := σ) (show r' ≤ 2 * M by omega)
  rw [h] at e1
  have e3 : refl (2 * M) σ r' + 2 * r ≡ refl (2 * M) σ r' + 2 * r' [MOD 2 * M] := e1.trans e2.symm
  have e4 : 2 * r ≡ 2 * r' [MOD 2 * M] := Nat.ModEq.add_left_cancel' _ e3
  have e5 : r ≡ r' [MOD M] := Nat.ModEq.mul_left_cancel' (two_ne_zero) e4
  unfold Nat.ModEq at e5
  have d1 := Nat.div_add_mod r M
  have d2 := Nat.div_add_mod r' M
  have q1 : r / M < 2 := Nat.div_lt_of_lt_mul (by omega)
  have q2 : r' / M < 2 := Nat.div_lt_of_lt_mul (by omega)
  generalize r / M = q at d1 q1
  generalize r' / M = q' at d2 q2
  generalize r % M = t at d1 e5
  generalize r' % M = t' at d2 e5
  subst e5
  interval_cases q <;> interval_cases q' <;> omega

/-- The main combinatorial statement on the set `P` of occupied residues. -/
theorem support_card {M σ : ℕ} (hM : Odd M) (P : Finset ℕ) (hP : ∀ r ∈ P, r < 2 * M)
    (hfree : ∀ r ∈ P, r % 2 ≠ σ % 2 → refl (2 * M) σ r ∉ P) : P.card ≤ M := by
  classical
  obtain ⟨k, hk⟩ := hM
  have hMpos : 0 < 2 * M := by omega
  set Ef : Finset ℕ := (range (2 * M)).filter (fun r => r % 2 = σ % 2) with hEf
  set PE : Finset ℕ := P.filter (fun r => r % 2 = σ % 2) with hPE
  set PO : Finset ℕ := P.filter (fun r => ¬ r % 2 = σ % 2) with hPO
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
  have hsplit : PE.card + PO.card = P.card := Finset.card_filter_add_card_filter_not _
  have hPEsub : PE ⊆ Ef := by
    intro r hr
    rw [hPE, mem_filter] at hr
    rw [hEf, mem_filter, mem_range]
    exact ⟨hP r hr.1, hr.2⟩
  -- `ρ` maps `PO` injectively into `Ef \ P`
  have hmap : PO.card ≤ (Ef \ P).card := by
    apply Finset.card_le_card_of_injOn (fun r => refl (2 * M) σ r)
    · intro r hr
      rw [hPO, coe_filter, Set.mem_ofPred_eq] at hr
      obtain ⟨hrP, hrpar⟩ := hr
      have hrlt := hP r hrP
      rw [coe_sdiff, Set.mem_sdiff, hEf, coe_filter, Set.mem_ofPred_eq]
      refine ⟨⟨mem_range.mpr (refl_lt hMpos σ r), refl_parity hrlt⟩, ?_⟩
      exact fun h => hfree r hrP hrpar (mem_coe.mp h)
    · intro r hr r' hr' h
      rw [hPO, coe_filter, Set.mem_ofPred_eq] at hr hr'
      have := hP r hr.1
      have := hP r' hr'.1
      exact refl_injOn ⟨k, hk⟩ (hP r hr.1) (hP r' hr'.1) (by omega) h
  have hdisj : Disjoint (Ef \ P) PE := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact (mem_sdiff.mp h1).2 (mem_filter.mp h2).1
  have hunion : ((Ef \ P) ∪ PE).card ≤ Ef.card :=
    Finset.card_le_card (union_subset sdiff_subset hPEsub)
  rw [card_union_of_disjoint hdisj] at hunion
  omega

/-- A weakly `ℓ`-sum-free set modulo `2M` with `ℓ+2` elements meets at most `M` residue classes. -/
theorem support_le {M l : ℕ} (hM : Odd M) {T : Finset ℕ} (hT : T.card = l + 2)
    (hfree : WSF (2 * M) l T) : (T.image (fun x => x % (2 * M))).card ≤ M := by
  classical
  obtain ⟨k, hk⟩ := hM
  have hMpos : 0 < 2 * M := by omega
  have hcrit := (wsf_iff_of_card_eq_add_two (m := 2 * M) (l := l) hT).mp hfree
  apply support_card ⟨k, hk⟩ (σ := ∑ t ∈ T, t)
  · intro r hr
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hr
    exact Nat.mod_lt _ hMpos
  · intro r hr hpar hrefl
    obtain ⟨y, hy, hyr⟩ := mem_image.mp hr
    obtain ⟨x, hx, hxr⟩ := mem_image.mp hrefl
    have hrlt : r < 2 * M := by rw [← hyr]; exact Nat.mod_lt _ hMpos
    have hx2 : x % 2 = (∑ t ∈ T, t) % 2 := by
      have : x % (2 * M) % 2 = x % 2 := Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M)
      rw [← this, hxr]; exact refl_parity hrlt
    have hy2 : y % 2 ≠ (∑ t ∈ T, t) % 2 := by
      have : y % (2 * M) % 2 = y % 2 := Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M)
      rw [← this, hyr]; exact hpar
    have hxy : x ≠ y := by
      intro h; apply hy2; rw [← h]; exact hx2
    apply hcrit x hx y hy hxy
    have h1 : y ≡ r [MOD 2 * M] := by
      unfold Nat.ModEq; rw [hyr, Nat.mod_eq_of_lt hrlt]
    have h2 : x ≡ refl (2 * M) (∑ t ∈ T, t) r [MOD 2 * M] := by
      unfold Nat.ModEq; rw [hxr, Nat.mod_eq_of_lt (refl_lt hMpos _ _)]
    have h3 := refl_modEq (σ := ∑ t ∈ T, t) (show r ≤ 2 * M by omega)
    calc (∑ t ∈ T, t) ≡ refl (2 * M) (∑ t ∈ T, t) r + 2 * r [MOD 2 * M] := h3.symm
      _ ≡ x + 2 * y [MOD 2 * M] := Nat.ModEq.add h2.symm (Nat.ModEq.mul_left 2 h1.symm)
      _ = 2 * y + x := by ring


/-- Class-level form of the support lemma: a class pattern `v` that is free (for `ℓ+2` elements, in
the sense of `free2P`) occupies at most `M` of the `2M` residue classes. -/
theorem support_le_cls {M σ : ℕ} (hM : Odd M) {v : ℕ → ℕ} (h : free2P (2 * M) v σ) :
    ((range (2 * M)).filter (fun r => 1 ≤ v r)).card ≤ M := by
  classical
  obtain ⟨k, hk⟩ := hM
  have hMpos : 0 < 2 * M := by omega
  apply support_card ⟨k, hk⟩
  · intro r hr
    exact mem_range.mp (mem_filter.mp hr).1
  · intro r hr hpar hrefl
    have hrlt := mem_range.mp (mem_filter.mp hr).1
    have hv : 1 ≤ v r := (mem_filter.mp hr).2
    have hv' : 1 ≤ v (refl (2 * M) σ r) := (mem_filter.mp hrefl).2
    have hlt' := refl_lt hMpos σ r
    have hpar' := refl_parity (σ := σ) hrlt
    have hne : r ≠ refl (2 * M) σ r := by
      intro heq
      omega
    apply h.1 r hrlt (refl (2 * M) σ r) hlt' hne hv hv'
    have := refl_modEq (σ := σ) (show r ≤ 2 * M by omega)
    unfold Nat.ModEq at this
    rw [← this]
    congr 1
    ring

/-- Every weakly `ℓ`-sum-free set modulo `2M` with at least `ℓ+2` elements meets at most `M`
residue classes (provided `M ≤ ℓ+1`). -/
theorem support_big {M l : ℕ} (hM : Odd M) (hl : M ≤ l + 1) {A : Finset ℕ}
    (hA : l + 2 ≤ A.card) (hfree : WSF (2 * M) l A) :
    (A.image (fun x => x % (2 * M))).card ≤ M := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq (s := A.image (fun x => x % (2 * M)))
    (n := M + 1) (by omega)
  have hsurj : Set.SurjOn (fun x => x % (2 * M)) (↑A : Set ℕ) (↑t : Set ℕ) := by
    intro r hr
    obtain ⟨x, hx, hxr⟩ := mem_image.mp (htsub hr)
    exact ⟨x, hx, hxr⟩
  obtain ⟨u, huA, hinj, huimg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := fun x => x % (2 * M)) (↑A : Set ℕ) t hsurj
  have hucard : u.card = M + 1 := by
    rw [← htcard, ← huimg]
    exact (Finset.card_image_of_injOn hinj).symm
  have huA' : u ⊆ A := fun x hx => huA hx
  obtain ⟨T, huT, hTA, hTcard⟩ := Finset.exists_subsuperset_card_eq huA' (n := l + 2)
    (by omega) hA
  have hT : WSF (2 * M) l T := hfree.mono hTA
  have h1 := support_le hM hTcard hT
  have h2 : (u.image (fun x => x % (2 * M))).card ≤ (T.image (fun x => x % (2 * M))).card :=
    Finset.card_le_card (Finset.image_subset_image huT)
  rw [huimg, htcard] at h2
  omega

end WSp2l
