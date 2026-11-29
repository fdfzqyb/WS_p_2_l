import Mathlib
import WSp2l.Basic
import WSp2l.OddUpper
import WSp2l.Swap

/-!
# Odd modulus: lower bound `WS_m(2,ℓ) ≥ 2ℓ+2`

For odd `m ≥ 5` and `ℓ ≥ m²` the set `{1,…,2ℓ+2}` can be split into two weakly `ℓ`-sum-free sets
modulo `m`, each with `ℓ+1` elements.
-/

open Finset

namespace WSp2l

variable {m l : ℕ}

/-- A residue class in `[1,n]` has at least `n / m - 1` elements. -/
lemma card_residue_class_ge [NeZero m] (n : ℕ) (r : ZMod m) :
    n / m - 1 ≤ ((Icc 1 n).filter (fun x : ℕ => (x : ZMod m) = r)).card := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmn : m * (n / m) ≤ n := Nat.mul_div_le _ _
  have hrv : r.val < m := ZMod.val_lt r
  have hmaps : ∀ t ∈ range (n / m - 1),
      r.val + m * (t + 1) ∈ (Icc 1 n).filter (fun x : ℕ => (x : ZMod m) = r) := by
    intro t ht
    have htl : t + 1 ≤ n / m - 1 := by have := mem_range.mp ht; omega
    have h1 : m * (t + 1) ≤ m * (n / m - 1) := Nat.mul_le_mul_left m htl
    have h2 : m * (n / m - 1) + m = m * (n / m) := by
      have : 1 ≤ n / m := by have := mem_range.mp ht; omega
      calc m * (n / m - 1) + m = m * (n / m - 1) + m * 1 := by ring
        _ = m * (n / m - 1 + 1) := by ring
        _ = m * (n / m) := by rw [Nat.sub_add_cancel this]
    rw [mem_filter, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · nlinarith
    · omega
    · push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
  have hinj : Set.InjOn (fun t : ℕ => r.val + m * (t + 1)) (range (n / m - 1) : Set ℕ) := by
    intro s _ t _ hst
    simp only at hst
    have : m * (s + 1) = m * (t + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left hm this
    omega
  have := card_le_card_of_injOn (fun t : ℕ => r.val + m * (t + 1)) hmaps hinj
  simpa using this


lemma sum_Icc_id (n : ℕ) : (∑ i ∈ Icc 1 n, i) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]; ring

lemma two_ne_zero_zmod [NeZero m] (hm5 : 5 ≤ m) : (2 : ZMod m) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod m) = 0 := by simpa using h
  have := (ZMod.natCast_eq_zero_iff 2 m).mp this
  have := Nat.le_of_dvd (by norm_num) this
  omega

lemma isUnit_two [NeZero m] (hodd : Odd m) : IsUnit (2 : ZMod m) := by
  have hc : Nat.Coprime 2 m := (Nat.coprime_two_left).mpr hodd
  have := (ZMod.isUnit_iff_coprime 2 m).mpr hc
  simpa using this

lemma exists_u_v [NeZero m] (hodd : Odd m) (hm5 : 5 ≤ m) (T : ZMod m) :
    ∃ u v : ZMod m, u ≠ v ∧ 2 * (u + v) = T := by
  obtain ⟨i, hi⟩ := (isUnit_two hodd).exists_right_inv
  by_cases hv : i * T = 0
  · have hT : T = 0 := by
      have : 2 * (i * T) = T := by rw [← mul_assoc, hi, one_mul]
      rw [← this, hv, mul_zero]
    refine ⟨1, -1, ?_, by rw [hT]; ring⟩
    intro h
    apply two_ne_zero_zmod hm5
    have : (1 : ZMod m) + 1 = 0 := by
      have h2 : (1 : ZMod m) - (-1) = 0 := sub_eq_zero.mpr h
      simpa [sub_neg_eq_add] using h2
    simpa [one_add_one_eq_two] using this
  · refine ⟨0, i * T, fun h => hv h.symm, ?_⟩
    rw [zero_add, ← mul_assoc, hi, one_mul]

lemma exists_r [NeZero m] (hm5 : 5 ≤ m) (u v : ZMod m) :
    ∃ r : ZMod m, r ≠ u ∧ r ≠ v ∧ r + 1 ≠ u ∧ r + 1 ≠ v := by
  classical
  have hcard : ({u, v, u - 1, v - 1} : Finset (ZMod m)).card < (univ : Finset (ZMod m)).card := by
    have h4 := Finset.card_le_four (a := u) (b := v) (c := u - 1) (d := v - 1)
    rw [card_univ, ZMod.card]; omega
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [mem_insert, mem_singleton, not_or] at hr
  refine ⟨r, hr.1, hr.2.1, ?_, ?_⟩
  · intro h; apply hr.2.2.1; rw [← h]; ring
  · intro h; apply hr.2.2.2; rw [← h]; ring


/-- **Lower bound for odd moduli.**  For odd `m ≥ 5` and `ℓ ≥ m²`, `{1,…,2ℓ+2}` splits into two weakly
`ℓ`-sum-free sets modulo `m` (each with `ℓ+1` elements). -/
theorem feasible_odd [NeZero m] (hodd : Odd m) (hm5 : 5 ≤ m) (hl : m ^ 2 ≤ l) :
    Feasible m l (2 * l + 2) := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * l + 2 := ⟨_, rfl⟩
  rw [← hn]
  obtain ⟨c, hc⟩ : ∃ c, c = n / m := ⟨_, rfl⟩
  have hmc : m * c ≤ n := by rw [hc]; exact Nat.mul_div_le _ _
  have hm2 : 5 * m ≤ m ^ 2 := by nlinarith
  have h5m : 5 * m ≤ l := le_trans hm2 hl
  have hc5 : 5 * c ≤ n := by nlinarith
  have hc2 : 2 * m ≤ c := by
    rw [hc, Nat.le_div_iff_mul_le hm]; nlinarith
  have hu2 := isUnit_two (m := m) hodd
  obtain ⟨T, hT⟩ : ∃ T : ZMod m, T = (((l + 1) * (2 * l + 3) : ℕ) : ZMod m) := ⟨_, rfl⟩
  obtain ⟨u, v, huv, huvT⟩ := exists_u_v hodd hm5 T
  obtain ⟨r, hru, hrv, hr1u, hr1v⟩ := exists_r hm5 u v
  let cls : ZMod m → Finset ℕ := fun a => (Icc 1 n).filter (fun x : ℕ => (x : ZMod m) = a)
  have hcls_up : ∀ a, (cls a).card ≤ c + 1 := fun a => by
    rw [hc]; exact card_residue_class_le n a
  have hcls_lo : ∀ a, c - 1 ≤ (cls a).card := fun a => by
    rw [hc]; exact card_residue_class_ge n a
  have hcls_mem : ∀ a x, x ∈ cls a ↔ x ∈ Icc 1 n ∧ (x : ZMod m) = a := fun a x => mem_filter
  have hdisj : Disjoint (cls u) (cls v) := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact huv (((hcls_mem u x).mp hxu).2.symm.trans ((hcls_mem v x).mp hxv).2)
  obtain ⟨P, hP⟩ : ∃ P, P = Icc 1 n \ (cls u ∪ cls v) := ⟨_, rfl⟩
  have hPmem : ∀ x, x ∈ P ↔ x ∈ Icc 1 n ∧ (x : ZMod m) ≠ u ∧ (x : ZMod m) ≠ v := by
    intro x
    rw [hP, mem_sdiff, mem_union, hcls_mem, hcls_mem]
    tauto
  have hclsIcc : ∀ a, cls a ⊆ Icc 1 n := fun a => filter_subset _ _
  have hPcard : P.card + (cls u).card + (cls v).card = n := by
    have h1 : (cls u ∪ cls v).card = (cls u).card + (cls v).card := card_union_of_disjoint hdisj
    have h2 : cls u ∪ cls v ⊆ Icc 1 n := union_subset (hclsIcc u) (hclsIcc v)
    have h3 := card_sdiff_of_subset h2
    rw [← hP, h1] at h3
    have h4 : (Icc 1 n).card = n := by simp
    have h5 : (cls u ∪ cls v).card ≤ (Icc 1 n).card := card_le_card h2
    rw [h1] at h5
    omega
  -- the sets E and F
  obtain ⟨E, hEsub, hEc⟩ := exists_subset_card_eq (s := cls r) (n := m - 1)
    (by have := hcls_lo r; omega)
  obtain ⟨F, hFsub, hFc⟩ := exists_subset_card_eq (s := cls (r + 1)) (n := m - 1)
    (by have := hcls_lo (r + 1); omega)
  have hEr : ∀ x ∈ E, (x : ZMod m) = r := fun x hx => ((hcls_mem r x).mp (hEsub hx)).2
  have hFr : ∀ x ∈ F, (x : ZMod m) = r + 1 := fun x hx => ((hcls_mem (r + 1) x).mp (hFsub hx)).2
  have hEP : E ⊆ P := by
    intro x hx
    rw [hPmem]
    refine ⟨((hcls_mem r x).mp (hEsub hx)).1, ?_, ?_⟩
    · rw [hEr x hx]; exact hru
    · rw [hEr x hx]; exact hrv
  have hFP : F ⊆ P := by
    intro x hx
    rw [hPmem]
    refine ⟨((hcls_mem (r + 1) x).mp (hFsub hx)).1, ?_, ?_⟩
    · rw [hFr x hx]; exact hr1u
    · rw [hFr x hx]; exact hr1v
  -- size of the extra piece
  have hCv := hcls_up v
  have hCu := hcls_up u
  obtain ⟨w, hw⟩ : ∃ w, w = l + 1 - (cls v).card := ⟨_, rfl⟩
  have hw1 : m - 1 ≤ w := by omega
  have hw2 : w + (m - 1) ≤ P.card := by omega
  obtain ⟨W, hWP, hWc, hWs⟩ := exists_sum_subset hEP hFP hEc hFc hEr hFr hw1 hw2
    (2 * u - ((∑ x ∈ cls v, x : ℕ) : ZMod m))
  have hWmem : ∀ x ∈ W, x ∈ Icc 1 n ∧ (x : ZMod m) ≠ u ∧ (x : ZMod m) ≠ v :=
    fun x hx => (hPmem x).mp (hWP hx)
  have hdisjUW : Disjoint (cls v) W := by
    rw [Finset.disjoint_left]
    intro x hxv hxW
    exact (hWmem x hxW).2.2 ((hcls_mem v x).mp hxv).2
  obtain ⟨U, hU⟩ : ∃ U, U = cls v ∪ W := ⟨_, rfl⟩
  have hUsub : U ⊆ Icc 1 n := by
    rw [hU]; exact union_subset (hclsIcc v) (fun x hx => (hWmem x hx).1)
  have hUc : U.card = l + 1 := by
    rw [hU, card_union_of_disjoint hdisjUW, hWc]; omega
  obtain ⟨V, hV⟩ : ∃ V, V = Icc 1 n \ U := ⟨_, rfl⟩
  have hVc : V.card = l + 1 := by
    rw [hV, card_sdiff_of_subset hUsub, hUc]; simp; omega
  have hUs : ((∑ x ∈ U, x : ℕ) : ZMod m) = 2 * u := by
    rw [hU, sum_union hdisjUW, Nat.cast_add, hWs]; ring
  have htot : ∑ x ∈ Icc 1 n, x = (l + 1) * (2 * l + 3) := by
    have : (∑ x ∈ Icc 1 n, x) * 2 = ((l + 1) * (2 * l + 3)) * 2 := by
      rw [sum_Icc_id, hn]; ring
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) this
  have hVs : ((∑ x ∈ V, x : ℕ) : ZMod m) = 2 * v := by
    have hs : ∑ x ∈ V, x + ∑ x ∈ U, x = ∑ x ∈ Icc 1 n, x := by
      rw [hV]; exact sum_sdiff hUsub
    have hc' : ((∑ x ∈ V, x : ℕ) : ZMod m) + ((∑ x ∈ U, x : ℕ) : ZMod m) = T := by
      rw [← Nat.cast_add, hs, htot, hT]
    rw [hUs] at hc'
    have : ((∑ x ∈ V, x : ℕ) : ZMod m) = T - 2 * u := by rw [← hc']; ring
    rw [this, ← huvT]; ring
  refine ⟨U, V, ?_, ?_, ?_, ?_⟩
  · rw [hV]; exact union_sdiff_of_subset hUsub
  · rw [hV]; exact Finset.disjoint_sdiff
  · rw [wsf_iff_of_card_eq_add_one hUc]
    intro y hy hmod
    have h1 : (2 * u : ZMod m) = 2 * (y : ZMod m) := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      rw [hUs] at this
      push_cast at this
      exact this
    have h2 : u = (y : ZMod m) := hu2.mul_right_injective h1
    rw [hU] at hy
    rcases mem_union.mp hy with hyv | hyW
    · exact huv (h2.trans ((hcls_mem v y).mp hyv).2)
    · exact (hWmem y hyW).2.1 h2.symm
  · rw [wsf_iff_of_card_eq_add_one hVc]
    intro y hy hmod
    have h1 : (2 * v : ZMod m) = 2 * (y : ZMod m) := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      rw [hVs] at this
      push_cast at this
      exact this
    have h2 : v = (y : ZMod m) := hu2.mul_right_injective h1
    rw [hV, mem_sdiff] at hy
    apply hy.2
    rw [hU]
    exact mem_union_left _ ((hcls_mem v y).mpr ⟨hy.1, h2.symm⟩)

end WSp2l
