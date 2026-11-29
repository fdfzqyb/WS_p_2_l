import Mathlib
import WSp2l.Basic

/-!
# Odd modulus: upper bound `WS_m(2,ℓ) ≤ 2ℓ+2`

For odd `m` and `ℓ ≥ m²` the set `{1,…,2ℓ+3}` cannot be split into two weakly `ℓ`-sum-free sets
modulo `m`.  The proof is the counting argument followed by a pigeonhole argument.
-/

open Finset

namespace WSp2l

variable {m l : ℕ}

/-- Number of elements of `[1,N]` in a fixed residue class mod `m` is at most `N / m + 1`. -/
lemma card_residue_class_le [NeZero m] (N : ℕ) (r : ZMod m) :
    ((Icc 1 N).filter (fun x : ℕ => (x : ZMod m) = r)).card ≤ N / m + 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmaps : ∀ x ∈ (Icc 1 N).filter (fun x : ℕ => (x : ZMod m) = r),
      x / m ∈ range (N / m + 1) := by
    intro x hx
    have hxN : x ≤ N := (mem_Icc.mp (mem_filter.mp hx).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hxN))
  have hinj : Set.InjOn (fun x : ℕ => x / m)
      ((Icc 1 N).filter (fun x : ℕ => (x : ZMod m) = r) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' := (mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hmod : x % m = y % m := by
      have : (x : ZMod m) = (y : ZMod m) := hx'.trans hy'.symm
      exact (ZMod.natCast_eq_natCast_iff' x y m).mp this
    have h1 := Nat.div_add_mod x m
    have h2 := Nat.div_add_mod y m
    simp only at hxy
    rw [hxy, hmod] at h1
    omega
  have := card_le_card_of_injOn (fun x : ℕ => x / m) hmaps hinj
  simpa using this

/-- Counting bound: if `T ⊆ [1,N]` and `H` is the set of residue classes meeting `T` at least twice,
then `|T| ≤ |H| * (N / m) + m`. -/
lemma card_le_heavy [NeZero m] {T : Finset ℕ} {N : ℕ} (hT : T ⊆ Icc 1 N) :
    T.card ≤ (univ.filter (fun r : ZMod m => 2 ≤ (T.filter (fun x : ℕ => (x : ZMod m) = r)).card)).card
      * (N / m) + m := by
  classical
  set H := univ.filter (fun r : ZMod m => 2 ≤ (T.filter (fun x : ℕ => (x : ZMod m) = r)).card)
    with hH
  have hsplit : T.card = ∑ r : ZMod m, (T.filter (fun x : ℕ => (x : ZMod m) = r)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun x : ℕ => (x : ZMod m)) (t := univ)
      (fun _ _ => mem_univ _)]
  have hterm : ∀ r : ZMod m, (T.filter (fun x : ℕ => (x : ZMod m) = r)).card ≤
      (if r ∈ H then N / m + 1 else 1) := by
    intro r
    by_cases hr : r ∈ H
    · simp only [hr, ite_true]
      calc (T.filter (fun x : ℕ => (x : ZMod m) = r)).card
          ≤ ((Icc 1 N).filter (fun x : ℕ => (x : ZMod m) = r)).card :=
            card_le_card (filter_subset_filter _ hT)
        _ ≤ N / m + 1 := card_residue_class_le N r
    · simp only [hr, ite_false]
      have : ¬ (2 ≤ (T.filter (fun x : ℕ => (x : ZMod m) = r)).card) := by
        intro h2; exact hr (by rw [hH]; simp [h2])
      omega
  calc T.card = ∑ r : ZMod m, (T.filter (fun x : ℕ => (x : ZMod m) = r)).card := hsplit
    _ ≤ ∑ r : ZMod m, (if r ∈ H then N / m + 1 else 1) := sum_le_sum (fun r _ => hterm r)
    _ = H.card * (N / m + 1) + (m - H.card) := by
        rw [← sum_filter_add_sum_filter_not univ (fun r => r ∈ H)]
        have h1 : ∑ r ∈ univ.filter (fun r : ZMod m => r ∈ H), (if r ∈ H then N / m + 1 else 1)
            = H.card * (N / m + 1) := by
          rw [sum_congr rfl (g := fun _ => N / m + 1) (by
            intro r hr; simp [(mem_filter.mp hr).2])]
          have : univ.filter (fun r : ZMod m => r ∈ H) = H := by ext; simp
          rw [sum_const, this, smul_eq_mul]
        have h2 : ∑ r ∈ univ.filter (fun r : ZMod m => r ∉ H), (if r ∈ H then N / m + 1 else 1)
            = m - H.card := by
          rw [sum_congr rfl (g := fun _ => 1) (by
            intro r hr; simp [(mem_filter.mp hr).2])]
          rw [sum_const, smul_eq_mul, mul_one]
          have : univ.filter (fun r : ZMod m => r ∉ H) = univ \ H := by ext; simp
          rw [this, card_sdiff_of_subset (subset_univ H), card_univ, ZMod.card]
        rw [h1, h2]
    _ ≤ H.card * (N / m) + m := by
        have : H.card ≤ m := by
          calc H.card ≤ (univ : Finset (ZMod m)).card := card_le_univ H
            _ = m := by rw [card_univ, ZMod.card]
        have e : H.card * (N / m + 1) + (m - H.card) = H.card * (N / m) + m := by
          rw [mul_add, mul_one]; omega
        omega


/-- Pigeonhole: if `2 |H| > m` and `2` is invertible mod `m` then every residue is `2a + b`. -/
lemma exists_two_mul_add [NeZero m] (hodd : Odd m) {H : Finset (ZMod m)}
    (hH : m < 2 * H.card) (σ : ZMod m) : ∃ a ∈ H, ∃ b ∈ H, 2 * a + b = σ := by
  classical
  have hu : IsUnit (2 : ZMod m) := by
    have hc : Nat.Coprime 2 m := (Nat.coprime_two_left).mpr hodd
    have := (ZMod.isUnit_iff_coprime 2 m).mpr hc
    simpa using this
  have hinj1 : Function.Injective (fun a : ZMod m => 2 * a) := fun a b h =>
    hu.mul_right_injective h
  have hinj2 : Function.Injective (fun b : ZMod m => σ - b) := sub_right_injective
  have hc1 : (H.image (fun a : ZMod m => 2 * a)).card = H.card := card_image_of_injective _ hinj1
  have hc2 : (H.image (fun b : ZMod m => σ - b)).card = H.card := card_image_of_injective _ hinj2
  by_contra hno
  push Not at hno
  have hdisj : Disjoint (H.image (fun a : ZMod m => 2 * a)) (H.image (fun b : ZMod m => σ - b)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz1
    obtain ⟨b, hb, hb2⟩ := mem_image.mp hz2
    apply hno a ha b hb
    have : 2 * a = σ - b := hb2.symm
    rw [this]; ring
  have hcard := card_union_of_disjoint hdisj
  have hle : (H.image (fun a : ZMod m => 2 * a) ∪ H.image (fun b : ZMod m => σ - b)).card ≤ m := by
    calc _ ≤ (univ : Finset (ZMod m)).card := card_le_univ _
      _ = m := by rw [card_univ, ZMod.card]
  rw [hcard, hc1, hc2] at hle
  omega

/-- A weakly `ℓ`-sum-free set inside `[1, 2ℓ+3]` has fewer than `ℓ+2` elements
(odd modulus, `ℓ ≥ m²`). -/
theorem no_big_class [NeZero m] (hodd : Odd m) (hl : m ^ 2 ≤ l) {S : Finset ℕ}
    (hS : S ⊆ Icc 1 (2 * l + 3)) (hcard : l + 2 ≤ S.card) : ¬ WSF m l S := by
  classical
  intro hW
  obtain ⟨T, hTS, hTc⟩ := exists_subset_card_eq hcard
  have hWT : WSF m l T := hW.mono hTS
  have hTN : T ⊆ Icc 1 (2 * l + 3) := hTS.trans hS
  set H := univ.filter (fun r : ZMod m => 2 ≤ (T.filter (fun x : ℕ => (x : ZMod m) = r)).card)
    with hH
  have hcount := card_le_heavy (m := m) hTN
  rw [← hH, hTc] at hcount
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  -- arithmetic: 2 |H| > m
  have hbig : m < 2 * H.card := by
    by_contra hnot
    push Not at hnot
    set k := (2 * l + 3) / m with hk
    have hk1 : m * k ≤ 2 * l + 3 := Nat.mul_div_le _ _
    have hk2 : 2 * m ≤ k := by
      rw [hk, Nat.le_div_iff_mul_le hm]
      nlinarith [hl, sq m]
    have hodd' : m % 2 = 1 := Nat.odd_iff.mp hodd
    have h2 : 2 * H.card + 1 ≤ m := by omega
    have h3 : (2 * H.card + 1) * k ≤ m * k := Nat.mul_le_mul_right k h2
    have h4 : (2 * H.card + 1) * k = 2 * (H.card * k) + k := by ring
    omega
  obtain ⟨a, haH, b, hbH, hab⟩ := exists_two_mul_add hodd hbig ((∑ t ∈ T, t : ℕ) : ZMod m)
  have hFa : 2 ≤ (T.filter (fun x : ℕ => (x : ZMod m) = a)).card := by
    have := haH; rw [hH] at this; simpa using this
  have hFb : 2 ≤ (T.filter (fun x : ℕ => (x : ZMod m) = b)).card := by
    have := hbH; rw [hH] at this; simpa using this
  -- pick distinct `y` with residue `a` and `x` with residue `b`
  have hxy : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ (x : ZMod m) = b ∧ (y : ZMod m) = a := by
    by_cases hab' : a = b
    · subst hab'
      obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two hFa)
      exact ⟨x, (mem_filter.mp hx).1, y, (mem_filter.mp hy).1, hne,
        (mem_filter.mp hx).2, (mem_filter.mp hy).2⟩
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le zero_lt_two hFa)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le zero_lt_two hFb)
      refine ⟨x, (mem_filter.mp hx).1, y, (mem_filter.mp hy).1, ?_,
        (mem_filter.mp hx).2, (mem_filter.mp hy).2⟩
      intro hxy
      apply hab'
      rw [← (mem_filter.mp hy).2, ← (mem_filter.mp hx).2, hxy]
  obtain ⟨x, hx, y, hy, hne, hxb, hya⟩ := hxy
  have hcrit := (wsf_iff_of_card_eq_add_two hTc).mp hWT x hx y hy hne
  apply hcrit
  rw [← ZMod.natCast_eq_natCast_iff, ← hab]
  push_cast
  rw [hxb, hya]

/-- **Upper bound for odd moduli.**  For odd `m` and `ℓ ≥ m²`, `{1,…,2ℓ+3}` cannot be split into
two weakly `ℓ`-sum-free sets modulo `m`. -/
theorem not_feasible_odd [NeZero m] (hodd : Odd m) (hl : m ^ 2 ≤ l) :
    ¬ Feasible m l (2 * l + 3) := by
  classical
  rintro ⟨A, B, hU, hD, hA, hB⟩
  have hcardU : (A ∪ B).card = 2 * l + 3 := by rw [hU]; simp
  have hle : (A ∪ B).card ≤ A.card + B.card := card_union_le A B
  by_cases hAc : l + 2 ≤ A.card
  · exact no_big_class hodd hl (hU ▸ subset_union_left) hAc hA
  · by_cases hBc : l + 2 ≤ B.card
    · exact no_big_class hodd hl (hU ▸ subset_union_right) hBc hB
    · omega

end WSp2l
