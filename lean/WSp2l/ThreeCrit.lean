import Mathlib
import WSp2l.Basic
import WSp2l.Parity
import WSp2l.Reduction
import WSp2l.SixCls
import WSp2l.Support
import WSp2l.TwoModFour
import WSp2l.HalfSystem

/-!
# The value `≥ 2ℓ+3` for `m ≡ 2 (mod 4)`: a class-level criterion

Helper lemmas on the class sizes of `[1,n]` and on `cnt`.
-/

open Finset

namespace WSp2l

/-- A residue class has at most `n/m + 1` elements in `[1,n]`. -/
lemma cnt_Icc_le {m n r : ℕ} : cnt m (Icc 1 n) r ≤ n / m + 1 := by
  unfold cnt
  have : ((Icc 1 n).filter (fun x => x % m = r)).card ≤ (range (n / m + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x / m)
    · intro x hx
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx
      simp only [coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hx.1.2)
    · intro x hx y hy hxy
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx hy
      simp only at hxy
      have h := Nat.div_add_mod x m
      have h' := Nat.div_add_mod y m
      rw [hxy, hx.2, ← hy.2] at h
      exact h.symm.trans h'
  simpa using this

/-- A residue class has at least `n/m - 1` elements in `[1,n]`. -/
lemma cnt_Icc_ge {m n r : ℕ} (hm : 0 < m) (hr : r < m) : n / m - 1 ≤ cnt m (Icc 1 n) r := by
  unfold cnt
  have hq : m * (n / m) ≤ n := Nat.mul_div_le n m
  have : (range (n / m - 1)).card ≤ ((Icc 1 n).filter (fun x => x % m = r)).card := by
    apply Finset.card_le_card_of_injOn (fun j => r + m * (j + 1))
    · intro j hj
      simp only [coe_range, Set.mem_Iio] at hj
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
      refine ⟨⟨by nlinarith, ?_⟩, ?_⟩
      · have : m * (j + 1) ≤ m * (n / m - 1) := Nat.mul_le_mul_left m (by omega)
        have h2 : m * (n / m - 1) + m = m * (n / m) := by
          rw [Nat.mul_sub_one]; have : m ≤ m * (n / m) := by nlinarith [Nat.pos_of_ne_zero (by omega : n / m ≠ 0)]
          omega
        omega
      · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hr
    · intro j hj k hk h
      simp only at h
      have : m * (j + 1) = m * (k + 1) := by omega
      have := Nat.eq_of_mul_eq_mul_left hm this
      omega
  simpa using this

lemma cnt_union_of_disjoint {m : ℕ} {A B : Finset ℕ} (h : Disjoint A B) (r : ℕ) :
    cnt m (A ∪ B) r = cnt m A r + cnt m B r := by
  unfold cnt
  rw [Finset.filter_union, card_union_of_disjoint (Finset.disjoint_filter_filter h)]


/-- The numerical facts about `q = (2ℓ+3)/m` used below. -/
lemma q_facts {M l : ℕ} (hM3 : 3 ≤ M) (hl : (2 * M) ^ 2 ≤ l) :
    M * ((2 * l + 3) / (2 * M)) ≤ l + 1 ∧ M + 3 ≤ (2 * l + 3) / (2 * M) := by
  have hm : 0 < 2 * M := by omega
  constructor
  · have h := Nat.mul_div_le (2 * l + 3) (2 * M)
    nlinarith
  · rw [Nat.le_div_iff_mul_le hm]
    nlinarith

/-- Forward direction: a splitting of `[1,2ℓ+3]` with parts of sizes `ℓ+2`, `ℓ+1`. -/
lemma three_forward {M l : ℕ} (hM : Odd M) (hM3 : 3 ≤ M) (hl : (2 * M) ^ 2 ≤ l)
    {A B : Finset ℕ} (hU : A ∪ B = Icc 1 (2 * l + 3)) (hD : Disjoint A B)
    (hA : WSF (2 * M) l A) (hB : WSF (2 * M) l B) (hAc : A.card = l + 2) (hBc : B.card = l + 1) :
    ∃ S : Finset ℕ, S ⊆ range (2 * M) ∧ S.card = M ∧
      ∃ (d : ℕ → ℕ) (t u : ℕ),
        ∑ r ∈ S, d r + (l + 2) =
          ((Icc 1 (2 * l + 3)).filter (fun x => x % (2 * M) ∈ S)).card ∧
        t + ∑ r ∈ S, r * d r ≡
          ∑ x ∈ (Icc 1 (2 * l + 3)).filter (fun x => x % (2 * M) ∈ S), x [MOD 2 * M] ∧
        t + u ≡ ∑ x ∈ Icc 1 (2 * l + 3), x [MOD 2 * M] ∧
        (∀ a ∈ S, ∀ b ∈ S, t % (2 * M) ≠ (2 * a + b) % (2 * M)) ∧
        (∀ y ∈ range (2 * M), (y ∉ S ∨ 0 < d y) → u % (2 * M) ≠ (2 * y) % (2 * M)) := by
  classical
  have hmpos : 0 < 2 * M := by omega
  obtain ⟨hq1, hq2⟩ := q_facts hM3 hl
  set q := (2 * l + 3) / (2 * M) with hq
  set f : ℕ → ℕ := fun x => x % (2 * M) with hf
  set S := A.image f with hS
  have hAI : A ⊆ Icc 1 (2 * l + 3) := hU ▸ subset_union_left
  have hBI : B ⊆ Icc 1 (2 * l + 3) := hU ▸ subset_union_right
  have hSle : S.card ≤ M := support_le hM hAc hA
  -- capacity: `A.card ≤ (q+1) * S.card`
  have hcapA : A.card ≤ (q + 1) * S.card := by
    apply Finset.card_le_mul_card_image
    intro a ha
    calc (A.filter (fun x => f x = a)).card ≤ cnt (2 * M) (Icc 1 (2 * l + 3)) a := by
          unfold cnt
          apply card_le_card
          intro x hx
          rw [mem_filter] at hx ⊢
          exact ⟨hAI hx.1, hx.2⟩
      _ ≤ q + 1 := cnt_Icc_le
  have hScard : S.card = M := by
    by_contra hne
    have hlt : S.card + 1 ≤ M := by omega
    have e1 : (q + 1) * (S.card + 1) ≤ (q + 1) * M := Nat.mul_le_mul_left _ hlt
    nlinarith
  have hSr : S ⊆ range (2 * M) := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ hmpos)
  set AS := (Icc 1 (2 * l + 3)).filter (fun x => x % (2 * M) ∈ S) with hAS
  set Dset := B.filter (fun x => x % (2 * M) ∈ S) with hDset
  have hASeq : AS = A ∪ Dset := by
    ext x
    simp only [hAS, hDset, mem_filter, mem_union]
    constructor
    · rintro ⟨hxI, hxS⟩
      have : x ∈ A ∪ B := by rw [hU]; exact hxI
      rcases mem_union.mp this with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hxS⟩
    · rintro (h | ⟨h, hxS⟩)
      · exact ⟨hAI h, mem_image_of_mem f h⟩
      · exact ⟨hBI h, hxS⟩
  have hdisjAD : Disjoint A Dset := Finset.disjoint_of_subset_right (filter_subset _ _) hD
  have hASc : AS.card = l + 2 + Dset.card := by
    rw [hASeq, card_union_of_disjoint hdisjAD, hAc]
  have hcD1 : ∀ r ∈ S, cnt (2 * M) Dset r = cnt (2 * M) B r := by
    intro r hr
    unfold cnt
    congr 1
    ext x
    simp only [hDset, mem_filter]
    constructor
    · rintro ⟨⟨hxB, _⟩, hxr⟩; exact ⟨hxB, hxr⟩
    · rintro ⟨hxB, hxr⟩; exact ⟨⟨hxB, by rw [hxr]; exact hr⟩, hxr⟩
  have hcD0 : ∀ r ∉ S, cnt (2 * M) Dset r = 0 := by
    intro r hr
    unfold cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hxr
    exact hr (by rw [← hxr]; exact (mem_filter.mp hx).2)
  have hDcard : Dset.card = ∑ r ∈ S, cnt (2 * M) B r := by
    rw [card_eq_sum_card_fiberwise (f := f) (s := Dset) (t := S) (fun x hx => (mem_filter.mp hx).2)]
    refine sum_congr rfl (fun r hr => ?_)
    rw [← hcD1 r hr]
    rfl
  -- capacity for `AS`
  have hcapAS : AS.card ≤ (q + 1) * M := by
    have h1 : AS.card ≤ (q + 1) * (AS.image f).card := by
      apply Finset.card_le_mul_card_image
      intro a ha
      calc (AS.filter (fun x => f x = a)).card ≤ cnt (2 * M) (Icc 1 (2 * l + 3)) a := by
            unfold cnt
            apply card_le_card
            intro x hx
            rw [mem_filter] at hx ⊢
            exact ⟨(mem_filter.mp hx.1).1, hx.2⟩
        _ ≤ q + 1 := cnt_Icc_le
    have h2 : (AS.image f).card ≤ M := by
      rw [← hScard]
      apply card_le_card
      intro r hr
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
      exact (mem_filter.mp hx).2
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  have hN : Dset.card + 1 ≤ M := by nlinarith
  -- class counts
  have hUcnt : ∀ a, cnt (2 * M) (Icc 1 (2 * l + 3)) a = cnt (2 * M) A a + cnt (2 * M) B a := by
    intro a
    rw [← hU]; exact cnt_union_of_disjoint hD a
  have hApos : ∀ a ∈ S, 1 ≤ cnt (2 * M) A a := by
    intro a ha
    obtain ⟨x, hx, hxa⟩ := mem_image.mp ha
    unfold cnt
    exact Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxa⟩⟩
  have hAzero : ∀ a ∉ S, cnt (2 * M) A a = 0 := by
    intro a ha
    unfold cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hxa
    exact ha (by rw [← hxa]; exact mem_image_of_mem f hx)
  have hBle : ∀ a ∈ S, cnt (2 * M) B a ≤ Dset.card := by
    intro a ha
    rw [hDcard]
    exact Finset.single_le_sum (f := fun r => cnt (2 * M) B r) (fun _ _ => Nat.zero_le _) ha
  have hA2 : ∀ a ∈ S, 2 ≤ cnt (2 * M) A a := by
    intro a ha
    have h1 := cnt_Icc_ge (n := 2 * l + 3) hmpos (mem_range.mp (hSr ha))
    have h2 := hUcnt a
    have h3 := hBle a ha
    omega
  -- sums
  have hsumAS : ∑ x ∈ AS, x = ∑ x ∈ A, x + ∑ x ∈ Dset, x := by
    rw [hASeq, sum_union hdisjAD]
  have hsumD : (∑ x ∈ Dset, x) % (2 * M) = (∑ r ∈ S, r * cnt (2 * M) B r) % (2 * M) := by
    rw [sum_mod_eq_cnt hmpos Dset]
    congr 1
    rw [← Finset.sum_subset hSr (fun r _ hr => by rw [hcD0 r hr]; simp)]
    exact sum_congr rfl (fun r hr => by rw [hcD1 r hr])
  have hsumU : ∑ x ∈ Icc 1 (2 * l + 3), x = ∑ x ∈ A, x + ∑ x ∈ B, x := by
    rw [← hU, sum_union hD]
  have hAfree := (wsf_iff_free2P hmpos hAc).mp hA
  have hBfree := (wsf_iff_free1P hmpos hBc).mp hB
  refine ⟨S, hSr, hScard, fun r => cnt (2 * M) B r, (∑ x ∈ A, x) % (2 * M),
    (∑ x ∈ B, x) % (2 * M), ?_, ?_, ?_, ?_, ?_⟩
  · show ∑ r ∈ S, cnt (2 * M) B r + (l + 2) = AS.card
    rw [hASc, ← hDcard]; ring
  · show (∑ x ∈ A, x) % (2 * M) + ∑ r ∈ S, r * cnt (2 * M) B r ≡ ∑ x ∈ AS, x [MOD 2 * M]
    rw [hsumAS]
    exact Nat.ModEq.add (Nat.mod_modEq _ _) hsumD.symm
  · show (∑ x ∈ A, x) % (2 * M) + (∑ x ∈ B, x) % (2 * M) ≡ ∑ x ∈ Icc 1 (2 * l + 3), x [MOD 2 * M]
    rw [hsumU]
    exact Nat.ModEq.add (Nat.mod_modEq _ _) (Nat.mod_modEq _ _)
  · intro a ha b hb
    rw [Nat.mod_mod]
    by_cases hab : a = b
    · subst hab
      have := hAfree.2 a (mem_range.mp (hSr ha)) (hA2 a ha)
      rw [show 2 * a + a = 3 * a by ring]
      exact this
    · exact hAfree.1 a (mem_range.mp (hSr ha)) b (mem_range.mp (hSr hb)) hab (hApos a ha) (hApos b hb)
  · intro y hy hyc
    rw [Nat.mod_mod]
    have hy' : y < 2 * M := mem_range.mp hy
    have hpos : 1 ≤ cnt (2 * M) B y := by
      rcases hyc with hyS | hyd
      · have h1 := cnt_Icc_ge (n := 2 * l + 3) hmpos hy'
        have h2 := hUcnt y
        have h3 := hAzero y hyS
        omega
      · exact hyd
    exact hBfree y hy' hpos


/-- Backward direction: the class-level data give a splitting of `[1,2ℓ+3]`. -/
lemma three_backward {M l : ℕ} (hM3 : 3 ≤ M) (hl : (2 * M) ^ 2 ≤ l)
    (S : Finset ℕ) (hSr : S ⊆ range (2 * M)) (hScard : S.card = M) (d : ℕ → ℕ) (t u : ℕ)
    (h1 : ∑ r ∈ S, d r + (l + 2) =
          ((Icc 1 (2 * l + 3)).filter (fun x => x % (2 * M) ∈ S)).card)
    (h2 : t + ∑ r ∈ S, r * d r ≡
          ∑ x ∈ (Icc 1 (2 * l + 3)).filter (fun x => x % (2 * M) ∈ S), x [MOD 2 * M])
    (h3 : t + u ≡ ∑ x ∈ Icc 1 (2 * l + 3), x [MOD 2 * M])
    (h4 : ∀ a ∈ S, ∀ b ∈ S, t % (2 * M) ≠ (2 * a + b) % (2 * M))
    (h5 : ∀ y ∈ range (2 * M), (y ∉ S ∨ 0 < d y) → u % (2 * M) ≠ (2 * y) % (2 * M)) :
    Feasible (2 * M) l (2 * l + 3) := by
  classical
  have hmpos : 0 < 2 * M := by omega
  obtain ⟨hq1, hq2⟩ := q_facts hM3 hl
  set q := (2 * l + 3) / (2 * M) with hq
  set f : ℕ → ℕ := fun x => x % (2 * M) with hf
  set I := Icc 1 (2 * l + 3) with hI
  set AS := I.filter (fun x => x % (2 * M) ∈ S) with hAS
  -- capacity of `AS` and the bound on `∑ d`
  have hcapAS : AS.card ≤ (q + 1) * M := by
    have h1' : AS.card ≤ (q + 1) * (AS.image f).card := by
      apply Finset.card_le_mul_card_image
      intro a ha
      calc (AS.filter (fun x => f x = a)).card ≤ cnt (2 * M) I a := by
            unfold cnt
            apply card_le_card
            intro x hx
            rw [mem_filter] at hx ⊢
            exact ⟨(mem_filter.mp hx.1).1, hx.2⟩
        _ ≤ q + 1 := cnt_Icc_le
    have h2' : (AS.image f).card ≤ M := by
      rw [← hScard]
      apply card_le_card
      intro r hr
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
      exact (mem_filter.mp hx).2
    exact h1'.trans (Nat.mul_le_mul_left _ h2')
  have hN : ∑ r ∈ S, d r + 1 ≤ M := by nlinarith
  have hdle : ∀ r ∈ S, d r ≤ cnt (2 * M) I r := by
    intro r hr
    have hr' : r < 2 * M := mem_range.mp (hSr hr)
    have h7 : q - 1 ≤ cnt (2 * M) I r := cnt_Icc_ge (n := 2 * l + 3) hmpos hr'
    have h6 : d r ≤ ∑ r ∈ S, d r := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hr
    omega
  have hex : ∀ r ∈ S, ∃ E ⊆ I.filter (fun x => x % (2 * M) = r), E.card = d r := by
    intro r hr
    exact Finset.exists_subset_card_eq (by simpa [cnt] using hdle r hr)
  choose! E hEsub hEcard using hex
  set D := S.biUnion E with hD
  have hEcls : ∀ r ∈ S, ∀ x ∈ E r, x ∈ I ∧ x % (2 * M) = r := fun r hr x hx =>
    mem_filter.mp (hEsub r hr hx)
  have hDsub : D ⊆ AS := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := mem_biUnion.mp hx
    obtain ⟨hxI, hxm⟩ := hEcls r hr x hxr
    exact mem_filter.mpr ⟨hxI, by rw [hxm]; exact hr⟩
  have hEdisj : ∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → Disjoint (E r) (E r') := by
    intro r hr r' hr' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hne (by rw [← (hEcls r hr x hx).2, ← (hEcls r' hr' x hx').2])
  have hDcard : D.card = ∑ r ∈ S, d r := by
    rw [hD, card_biUnion (fun r hr r' hr' hne => hEdisj r hr r' hr' hne)]
    exact sum_congr rfl (fun r hr => hEcard r hr)
  -- the two parts
  set A := AS \ D with hA
  set B := I \ A with hB
  have hAsubI : A ⊆ I := fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).1
  have hAc : A.card = l + 2 := by
    rw [hA, card_sdiff_of_subset hDsub, hDcard]; omega
  have hBc : B.card = l + 1 := by
    rw [hB, card_sdiff_of_subset hAsubI, hAc]
    simp only [hI, Nat.card_Icc]; omega
  have hUnion : A ∪ B = I := by rw [hB]; exact union_sdiff_of_subset hAsubI
  have hDisj : Disjoint A B := by rw [hB]; exact Finset.disjoint_sdiff
  -- sums
  have hsumAS : ∑ x ∈ AS, x = ∑ x ∈ A, x + ∑ x ∈ D, x := by
    rw [hA]; exact (sum_sdiff hDsub).symm
  have hcD1 : ∀ r ∈ S, cnt (2 * M) D r = d r := by
    intro r hr
    unfold cnt
    rw [← hEcard r hr]
    congr 1
    ext x
    simp only [hD, mem_filter, mem_biUnion]
    constructor
    · rintro ⟨⟨r', hr', hx⟩, hxr⟩
      have := (hEcls r' hr' x hx).2
      have hrr : r' = r := by rw [← this, hxr]
      subst hrr; exact hx
    · intro hx
      exact ⟨⟨r, hr, hx⟩, (hEcls r hr x hx).2⟩
  have hcD0 : ∀ r ∉ S, cnt (2 * M) D r = 0 := by
    intro r hr
    unfold cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hxr
    obtain ⟨r', hr', hxe⟩ := mem_biUnion.mp hx
    exact hr (by rw [← hxr, (hEcls r' hr' x hxe).2]; exact hr')
  have hsumD : (∑ x ∈ D, x) % (2 * M) = (∑ r ∈ S, r * d r) % (2 * M) := by
    rw [sum_mod_eq_cnt hmpos D]
    congr 1
    rw [← Finset.sum_subset hSr (fun r _ hr => by rw [hcD0 r hr]; simp)]
    exact sum_congr rfl (fun r hr => by rw [hcD1 r hr])
  have hsumI : ∑ x ∈ I, x = ∑ x ∈ A, x + ∑ x ∈ B, x := by
    rw [← hUnion, sum_union hDisj]
  -- `t ≡ σ(A)`, `u ≡ σ(B)`
  have ht : t ≡ ∑ x ∈ A, x [MOD 2 * M] := by
    have e : t + ∑ r ∈ S, r * d r ≡ ∑ x ∈ A, x + ∑ r ∈ S, r * d r [MOD 2 * M] := by
      refine h2.trans ?_
      rw [hsumAS]
      exact Nat.ModEq.add_left _ hsumD
    exact Nat.ModEq.add_right_cancel' _ e
  have hu : u ≡ ∑ x ∈ B, x [MOD 2 * M] := by
    have e : t + u ≡ t + ∑ x ∈ B, x [MOD 2 * M] := by
      refine h3.trans ?_
      rw [hsumI]
      exact Nat.ModEq.add_right _ ht.symm
    exact Nat.ModEq.add_left_cancel' _ e
  -- freeness
  refine ⟨A, B, hUnion, hDisj, ?_, ?_⟩
  · rw [wsf_iff_free2P hmpos hAc]
    have hcls : ∀ a, 1 ≤ cnt (2 * M) A a → a ∈ S := by
      intro a ha
      unfold cnt at ha
      obtain ⟨x, hx⟩ := Finset.card_pos.mp ha
      have hx' := mem_filter.mp hx
      have hxAS := (mem_sdiff.mp hx'.1).1
      have hxS := (mem_filter.mp hxAS).2
      rw [hx'.2] at hxS
      exact hxS
    have ht' : t % (2 * M) = (∑ x ∈ A, x) % (2 * M) := ht
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab h1a h1b
      have haS := hcls a h1a
      have hbS := hcls b h1b
      have := h4 a haS b hbS
      rw [ht'] at this
      exact this
    · intro a ha h2a
      have haS := hcls a (le_trans (by norm_num : 1 ≤ 2) h2a)
      have := h4 a haS a haS
      rw [ht'] at this
      rw [show 3 * a = 2 * a + a by ring]
      exact this
  · rw [wsf_iff_free1P hmpos hBc]
    intro a ha h1a
    have hu' : u % (2 * M) = (∑ x ∈ B, x) % (2 * M) := hu
    unfold cnt at h1a
    obtain ⟨x, hx⟩ := Finset.card_pos.mp h1a
    have hx' := mem_filter.mp hx
    have hxB := mem_sdiff.mp hx'.1
    have hy : a ∉ S ∨ 0 < d a := by
      by_cases haS : a ∈ S
      · right
        have hxAS : x ∈ AS := mem_filter.mpr ⟨hxB.1, by rw [hx'.2]; exact haS⟩
        have hxD : x ∈ D := by
          by_contra hnD
          exact hxB.2 (mem_sdiff.mpr ⟨hxAS, hnD⟩)
        obtain ⟨r', hr', hxe⟩ := mem_biUnion.mp hxD
        have hrr : r' = a := by rw [← (hEcls r' hr' x hxe).2, hx'.2]
        subst hrr
        rw [← hEcard r' hr']
        exact Finset.card_pos.mpr ⟨x, hxe⟩
      · exact Or.inl haS
    have := h5 a (mem_range.mpr ha) hy
    rw [hu'] at this
    exact this


/-- **Exact criterion for `[1, 2ℓ+3]` (`m ≡ 2 (mod 4)`, `ℓ ≥ m²`).**  `[1,2ℓ+3]` splits into two
weakly `ℓ`-sum-free sets iff there are `m/2` residue classes `S` (the classes met by the part with
`ℓ+2` elements) and numbers `d r` of elements of the classes `r ∈ S` that go to the other part, with

* `∑ d + (ℓ+2) = #{x ≤ 2ℓ+3 : x mod m ∈ S}`;
* `t`, the sum of the part with `ℓ+2` elements, is `≡ σ(A_S) - ∑ r d_r`, and is not `≡ 2a+b` (`a,b ∈ S`);
* `u`, the sum of the other part, is `≡ σ([1,2ℓ+3]) - t`, and is not `≡ 2y` for any class `y`
  met by the other part (`y ∉ S`, or `y ∈ S` with `d y > 0`). -/
theorem feasible_three_iff {m l : ℕ} (hm4 : m % 4 = 2) (hm6 : 6 ≤ m) (hl : m ^ 2 ≤ l) :
    Feasible m l (2 * l + 3) ↔ ∃ S : Finset ℕ, S ⊆ range m ∧ S.card = m / 2 ∧
      ∃ (d : ℕ → ℕ) (t u : ℕ),
        ∑ r ∈ S, d r + (l + 2) = ((Icc 1 (2 * l + 3)).filter (fun x => x % m ∈ S)).card ∧
        t + ∑ r ∈ S, r * d r ≡
          ∑ x ∈ (Icc 1 (2 * l + 3)).filter (fun x => x % m ∈ S), x [MOD m] ∧
        t + u ≡ ∑ x ∈ Icc 1 (2 * l + 3), x [MOD m] ∧
        (∀ a ∈ S, ∀ b ∈ S, t % m ≠ (2 * a + b) % m) ∧
        (∀ y ∈ range m, (y ∉ S ∨ 0 < d y) → u % m ≠ (2 * y) % m) := by
  classical
  obtain ⟨M, hmM, hModd⟩ : ∃ M, m = 2 * M ∧ M % 2 = 1 := ⟨m / 2, by omega, by omega⟩
  have hModd' : Odd M := Nat.odd_iff.mpr hModd
  subst hmM
  have hM3 : 3 ≤ M := by omega
  have hhalf : 2 * M / 2 = M := by omega
  rw [hhalf]
  constructor
  · rintro ⟨A, B, hU, hD, hA, hB⟩
    have hAI : A ⊆ Icc 1 (2 * l + 4) :=
      (hU ▸ subset_union_left : A ⊆ Icc 1 (2 * l + 3)).trans (Icc_subset_Icc le_rfl (by omega))
    have hBI : B ⊆ Icc 1 (2 * l + 4) :=
      (hU ▸ subset_union_right : B ⊆ Icc 1 (2 * l + 3)).trans (Icc_subset_Icc le_rfl (by omega))
    have hAc := card_le_two_mod_four hm4 hl hAI hA
    have hBc := card_le_two_mod_four hm4 hl hBI hB
    have hsum : A.card + B.card = 2 * l + 3 := by
      rw [← card_union_of_disjoint hD, hU]; simp
    rcases (by omega : (A.card = l + 2 ∧ B.card = l + 1) ∨ (A.card = l + 1 ∧ B.card = l + 2))
      with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact three_forward hModd' hM3 hl hU hD hA hB h1 h2
    · exact three_forward hModd' hM3 hl (by rw [union_comm]; exact hU) hD.symm hB hA h2 h1
  · rintro ⟨S, hSr, hSc, d, t, u, h1, h2, h3, h4, h5⟩
    exact three_backward hM3 hl S hSr hSc d t u h1 h2 h3 h4 h5

/-- **The three possible values for `m ≡ 2 (mod 4)`.**  For `ℓ ≥ m²` the number `WS_m(2,ℓ)` is `2ℓ+4`
if `[1,2ℓ+4]` is splittable, `2ℓ+3` if only `[1,2ℓ+3]` is, and `2ℓ+2` otherwise. -/
theorem isWS_two_mod_four_cases {m l : ℕ} (hm4 : m % 4 = 2) (hm6 : 6 ≤ m) (hl : m ^ 2 ≤ l) :
    (Feasible m l (2 * l + 4) → IsWS m l (2 * l + 4)) ∧
    (Feasible m l (2 * l + 3) → ¬ Feasible m l (2 * l + 4) → IsWS m l (2 * l + 3)) ∧
    (¬ Feasible m l (2 * l + 3) → IsWS m l (2 * l + 2)) := by
  obtain ⟨n, hn, hn1, hn2, _⟩ := exists_isWS_two_mod_four hm4 hm6 hl
  have hfn : Feasible m l n := hn.1
  have hub : ∀ k, Feasible m l k → k ≤ n := fun k hk => hn.2 hk
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · have := hub _ h
    have hn' : n = 2 * l + 4 := by omega
    rw [hn'] at hn; exact hn
  · have := hub _ h
    have h5 : ¬ n = 2 * l + 4 := fun he => h' (he ▸ hfn)
    have hn' : n = 2 * l + 3 := by omega
    rw [hn'] at hn; exact hn
  · have h6 : ¬ n = 2 * l + 3 := fun he => h (he ▸ hfn)
    have h7 : ¬ n = 2 * l + 4 := fun he => h (Feasible.mono (he ▸ hfn) (by omega))
    have hn' : n = 2 * l + 2 := by omega
    rw [hn'] at hn; exact hn

end WSp2l
