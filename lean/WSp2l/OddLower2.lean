import Mathlib
import WSp2l.Basic
import WSp2l.OddUpper
import WSp2l.OddCount
import WSp2l.Swap2
import WSp2l.OddLower

/-!
# Odd modulus: lower bound for `ℓ ≥ m + 1`

For odd `m ≥ 5` and `ℓ ≥ m + 1`, `{1,…,2ℓ+2}` is splittable into two weakly `ℓ`-sum-free sets modulo
`m`.  This improves `feasible_odd` (which needed `ℓ ≥ m²`) by using the one-replacement swap lemma.
-/

open Finset

namespace WSp2l

variable {m l : ℕ}

theorem feasible_odd2 [NeZero m] (hodd : Odd m) (hm5 : 5 ≤ m) (hl : m + 1 ≤ l) :
    Feasible m l (2 * l + 2) := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * l + 2 := ⟨_, rfl⟩
  rw [← hn]
  obtain ⟨c, hc⟩ : ∃ c, c = n / m := ⟨_, rfl⟩
  have hmc : m * c ≤ n := by rw [hc]; exact Nat.mul_div_le _ _
  have hc2 : 2 ≤ c := by
    rw [hc, Nat.le_div_iff_mul_le hm]; omega
  have hcm : c + m ≤ l + 2 := by
    by_contra h
    push Not at h
    have h1 : m * (l + 3) ≤ m * (c + m) := Nat.mul_le_mul_left m (by omega)
    nlinarith [h1, hmc, hl, hm5]
  have hu2 := isUnit_two (m := m) hodd
  obtain ⟨T, hT⟩ : ∃ T : ZMod m, T = (((l + 1) * (2 * l + 3) : ℕ) : ZMod m) := ⟨_, rfl⟩
  obtain ⟨u, v, huv, huvT⟩ := exists_u_v hodd hm5 T
  let cls : ZMod m → Finset ℕ := fun a => (Icc 1 n).filter (fun x : ℕ => (x : ZMod m) = a)
  have hcls_up : ∀ a, (cls a).card ≤ c + 1 := fun a => by
    rw [hc]; exact card_residue_class_le n a
  have hcls_lo : ∀ a, c ≤ (cls a).card := fun a => by
    rw [hc]; exact card_residue_class_ge' n a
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
  -- the pool classes
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (ZMod m), Q = univ \ {u, v} := ⟨_, rfl⟩
  have hQmem : ∀ q, q ∈ Q ↔ q ≠ u ∧ q ≠ v := by
    intro q; rw [hQ]; simp
  have hQc : Q.card = m - 2 := by
    rw [hQ, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, card_pair huv]
  have hpair : ∀ d : ZMod m, d ≠ 0 → ∃ a ∈ Q, a + d ∈ Q := by
    intro d hd
    have hcard : ({u, v, u - d, v - d} : Finset (ZMod m)).card < (univ : Finset (ZMod m)).card := by
      have h4 := Finset.card_le_four (a := u) (b := v) (c := u - d) (d := v - d)
      rw [card_univ, ZMod.card]; omega
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [mem_insert, mem_singleton, not_or] at ha
    refine ⟨a, (hQmem a).mpr ⟨ha.1, ha.2.1⟩, (hQmem (a + d)).mpr ⟨?_, ?_⟩⟩
    · intro h; apply ha.2.2.1; rw [← h]; ring
    · intro h; apply ha.2.2.2; rw [← h]; ring
  have hP2 : ∀ q ∈ Q, 2 ≤ (P.filter (fun x : ℕ => (x : ZMod m) = q)).card := by
    intro q hq
    have hq' := (hQmem q).mp hq
    have hsub : cls q ⊆ P.filter (fun x : ℕ => (x : ZMod m) = q) := by
      intro x hx
      have hx' := (hcls_mem q x).mp hx
      rw [mem_filter, hPmem]
      exact ⟨⟨hx'.1, by rw [hx'.2]; exact hq'.1, by rw [hx'.2]; exact hq'.2⟩, hx'.2⟩
    have := card_le_card hsub
    have := hcls_lo q
    omega
  -- sizes
  have hCv := hcls_up v
  have hCu := hcls_up u
  obtain ⟨w, hw⟩ : ∃ w, w = l + 1 - (cls v).card := ⟨_, rfl⟩
  have hw1 : Q.card ≤ w := by omega
  have hw2 : w + Q.card ≤ P.card := by omega
  obtain ⟨W, hWP, hWc, hWs⟩ := exists_sum_subset2 hP2 hpair hw1 hw2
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
