import Mathlib
import WSp2l.Basic
import WSp2l.Parity
import WSp2l.Reduction
import WSp2l.PLTwo
import WSp2l.SixCls
import WSp2l.Support
import WSp2l.TwoModFour

/-!
# Half-systems for `m ≡ 2 (mod 4)`

For `m ≡ 2 (mod 4)` and `ℓ ≥ m(m+18)/8`:

* `half_system`: every splitting of `[1, 2ℓ+4]` into two weakly `ℓ`-sum-free sets consists of two sets
  with `ℓ+2` elements, each the union of the elements of `[1, 2ℓ+4]` in `m/2` residue classes
  (the two sets of classes being complementary);
* `feasible_iff_half`: hence `[1,2ℓ+4]` is splittable iff there is such a set `S` of classes
  satisfying the (explicit) congruence conditions of the class-level criterion.
-/

open Finset

namespace WSp2l

/-- For `m ≡ 2 (mod 4)` and `ℓ ≥ m(m+18)/8` a weakly `ℓ`-sum-free subset of `[1, 2ℓ+4]` has at most
`ℓ+2` elements. -/
lemma card_le_two_mod_four {m l : ℕ} (hm4 : m % 4 = 2) (hl : m * (m + 18) ≤ 8 * l) {X : Finset ℕ}
    (hX : X ⊆ Icc 1 (2 * l + 4)) (hW : WSF m l X) : X.card ≤ l + 2 := by
  by_contra hcon
  push Not at hcon
  have hPL := pl_two_mod_four (m := m) (l := l) hm4 hl
  have hK : 2 * (l / 2) ≤ l := by omega
  have hXI : X ⊆ Icc 1 (2 * l + 5) := hX.trans (Icc_subset_Icc le_rfl (by omega))
  have hodd := all_odd_of_big hPL hK hXI hW (by omega)
  have hsub : X ⊆ (Icc 1 (2 * (l + 2))).filter (fun x : ℕ => x % 2 = 1) := fun x hx =>
    mem_filter.mpr ⟨by have := hX hx; rw [show 2 * (l + 2) = 2 * l + 4 by ring]; exact this,
      hodd x hx⟩
  have := card_le_card hsub
  rw [card_odds] at this
  omega

/-- **Half-systems.**  Every splitting of `[1, 2ℓ+4]` into two weakly `ℓ`-sum-free sets modulo
`m ≡ 2 (mod 4)`, `ℓ ≥ m(m+18)/8`, is a half-system. -/
theorem half_system {m l : ℕ} (hm4 : m % 4 = 2) (hl : m * (m + 18) ≤ 8 * l) {A B : Finset ℕ}
    (hU : A ∪ B = Icc 1 (2 * l + 4)) (hD : Disjoint A B) (hA : WSF m l A) (hB : WSF m l B) :
    A.card = l + 2 ∧ B.card = l + 2 ∧ ∃ S : Finset ℕ, S ⊆ range m ∧ S.card = m / 2 ∧
      A = (Icc 1 (2 * l + 4)).filter (fun x => x % m ∈ S) ∧
      B = (Icc 1 (2 * l + 4)).filter (fun x => x % m ∉ S) := by
  classical
  obtain ⟨M, hmM, hModd⟩ : ∃ M, m = 2 * M ∧ M % 2 = 1 := ⟨m / 2, by omega, by omega⟩
  have hModd : Odd M := Nat.odd_iff.mpr hModd
  have hAI : A ⊆ Icc 1 (2 * l + 4) := hU ▸ subset_union_left
  have hBI : B ⊆ Icc 1 (2 * l + 4) := hU ▸ subset_union_right
  have hAc := card_le_two_mod_four hm4 hl hAI hA
  have hBc := card_le_two_mod_four hm4 hl hBI hB
  have hsum : A.card + B.card = 2 * l + 4 := by
    rw [← card_union_of_disjoint hD, hU]
    simp
  have hAc' : A.card = l + 2 := by omega
  have hBc' : B.card = l + 2 := by omega
  subst hmM
  refine ⟨hAc', hBc', ?_⟩
  have hsA := support_le hModd hAc' hA
  have hsB := support_le hModd hBc' hB
  have hMpos : 0 < M := by omega
  have h4M : 4 * M ≤ 2 * l + 4 := by nlinarith
  have himgU : A.image (fun x => x % (2 * M)) ∪ B.image (fun x => x % (2 * M)) = range (2 * M) := by
    ext r
    simp only [mem_union, mem_image, mem_range]
    constructor
    · rintro (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact Nat.mod_lt _ (by omega)
    · intro hr
      have hx : r + 2 * M ∈ A ∪ B := by
        rw [hU, mem_Icc]
        constructor <;> omega
      have hmod : (r + 2 * M) % (2 * M) = r := by
        rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt hr
      rcases mem_union.mp hx with h | h
      · exact Or.inl ⟨_, h, hmod⟩
      · exact Or.inr ⟨_, h, hmod⟩
  have hinter := Finset.card_union_add_card_inter (A.image (fun x => x % (2 * M)))
    (B.image (fun x => x % (2 * M)))
  rw [himgU, card_range] at hinter
  have hinter0 : (A.image (fun x => x % (2 * M)) ∩ B.image (fun x => x % (2 * M))).card = 0 := by
    omega
  have hdisj : Disjoint (A.image (fun x => x % (2 * M))) (B.image (fun x => x % (2 * M))) := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.card_eq_zero.mp hinter0
  refine ⟨A.image (fun x => x % (2 * M)), ?_, ?_, ?_, ?_⟩
  · rw [← himgU]; exact subset_union_left
  · omega
  · ext x
    simp only [mem_filter]
    constructor
    · intro hx
      exact ⟨hAI hx, mem_image_of_mem _ hx⟩
    · rintro ⟨hxI, hxS⟩
      have hx : x ∈ A ∪ B := by rw [hU]; exact hxI
      rcases mem_union.mp hx with h | h
      · exact h
      · exact absurd (mem_image_of_mem (fun x => x % (2 * M)) h)
          (Finset.disjoint_left.mp hdisj hxS)
  · ext x
    simp only [mem_filter]
    constructor
    · intro hx
      exact ⟨hBI hx, fun hxS => Finset.disjoint_left.mp hdisj hxS (mem_image_of_mem _ hx)⟩
    · rintro ⟨hxI, hxS⟩
      have hx : x ∈ A ∪ B := by rw [hU]; exact hxI
      rcases mem_union.mp hx with h | h
      · exact absurd (mem_image_of_mem (fun x => x % (2 * M)) h) hxS
      · exact h


lemma exists_of_cnt_pos {m a : ℕ} {A : Finset ℕ} (h : 1 ≤ cnt m A a) : ∃ x ∈ A, x % m = a := by
  unfold cnt at h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h
  exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

lemma two_le_cnt {m a : ℕ} {A : Finset ℕ} (ha : a < m) (h1 : a + m ∈ A) (h2 : a + 2 * m ∈ A) :
    2 ≤ cnt m A a := by
  classical
  unfold cnt
  have hm : 0 < m := by omega
  have e1 : (a + m) % m = a := by rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt ha
  have e2 : (a + 2 * m) % m = a := by
    rw [show a + 2 * m = a + m * 2 by ring, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt ha
  have hsub : ({a + m, a + 2 * m} : Finset ℕ) ⊆ A.filter (fun x => x % m = a) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨h1, e1⟩
    · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨h2, e2⟩
  have hne : a + m ≠ a + 2 * m := by omega
  have := card_le_card hsub
  rw [card_pair hne] at this
  exact this

/-- **Exact criterion for `[1, 2ℓ+4]` (`m ≡ 2 (mod 4)`, `ℓ ≥ m(m+18)/8`).**  `[1, 2ℓ+4]` splits into two
weakly `ℓ`-sum-free sets iff there are `m/2` residue classes `S` such that the elements of `[1,2ℓ+4]`
in the classes of `S` are `ℓ+2` in number, and the sum `σ` of these elements (resp. of the other
elements) is not `≡ 2a+b` for any two classes `a, b` of `S` (resp. of the complement), where `a = b`
is allowed. -/
theorem feasible_iff_half {m l : ℕ} (hm4 : m % 4 = 2) (hm6 : 6 ≤ m) (hl : m * (m + 18) ≤ 8 * l) :
    Feasible m l (2 * l + 4) ↔ ∃ S : Finset ℕ, S ⊆ range m ∧ S.card = m / 2 ∧
      ((Icc 1 (2 * l + 4)).filter (fun x => x % m ∈ S)).card = l + 2 ∧
      (∀ a ∈ S, ∀ b ∈ S,
        (∑ x ∈ (Icc 1 (2 * l + 4)).filter (fun x => x % m ∈ S), x) % m ≠ (2 * a + b) % m) ∧
      (∀ a ∈ range m, a ∉ S → ∀ b ∈ range m, b ∉ S →
        (∑ x ∈ (Icc 1 (2 * l + 4)).filter (fun x => x % m ∉ S), x) % m ≠ (2 * a + b) % m) := by
  classical
  have hmpos : 0 < m := by omega
  have h3m : 3 * m ≤ 2 * l + 4 := by nlinarith
  constructor
  · rintro ⟨A, B, hU, hD, hA, hB⟩
    obtain ⟨hAc, hBc, S, hSr, hSc, hAeq, hBeq⟩ := half_system hm4 hl hU hD hA hB
    refine ⟨S, hSr, hSc, hAeq ▸ hAc, ?_, ?_⟩
    · have hfree := (wsf_iff_free2P hmpos hAc).mp hA
      rw [hAeq] at hfree
      intro a ha b hb
      have haI : a < m := mem_range.mp (hSr ha)
      have hbI : b < m := mem_range.mp (hSr hb)
      have mem_a : ∀ c ∈ S, c + m ∈ (Icc 1 (2 * l + 4)).filter (fun x => x % m ∈ S) ∧
          c + 2 * m ∈ (Icc 1 (2 * l + 4)).filter (fun x => x % m ∈ S) := by
        intro c hc
        have hcI : c < m := mem_range.mp (hSr hc)
        have e1 : (c + m) % m = c := by rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt hcI
        have e2 : (c + 2 * m) % m = c := by
          rw [show c + 2 * m = c + m * 2 by ring, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt hcI
        refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by rw [e1]; exact hc⟩,
          mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by rw [e2]; exact hc⟩⟩
      by_cases hab : a = b
      · subst hab
        have h2 := two_le_cnt haI (mem_a a ha).1 (mem_a a ha).2
        have := hfree.2 a haI h2
        rw [show 2 * a + a = 3 * a by ring]
        exact this
      · have h1a := le_trans (by norm_num : 1 ≤ 2) (two_le_cnt haI (mem_a a ha).1 (mem_a a ha).2)
        have h1b := le_trans (by norm_num : 1 ≤ 2) (two_le_cnt hbI (mem_a b hb).1 (mem_a b hb).2)
        exact hfree.1 a haI b hbI hab h1a h1b
    · have hfree := (wsf_iff_free2P hmpos hBc).mp hB
      rw [hBeq] at hfree
      intro a ha haS b hb hbS
      have haI : a < m := mem_range.mp ha
      have hbI : b < m := mem_range.mp hb
      have mem_a : ∀ c ∈ range m, c ∉ S →
          c + m ∈ (Icc 1 (2 * l + 4)).filter (fun x => x % m ∉ S) ∧
          c + 2 * m ∈ (Icc 1 (2 * l + 4)).filter (fun x => x % m ∉ S) := by
        intro c hc hcS
        have hcI : c < m := mem_range.mp hc
        have e1 : (c + m) % m = c := by rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt hcI
        have e2 : (c + 2 * m) % m = c := by
          rw [show c + 2 * m = c + m * 2 by ring, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt hcI
        refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by rw [e1]; exact hcS⟩,
          mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by rw [e2]; exact hcS⟩⟩
      by_cases hab : a = b
      · subst hab
        have h2 := two_le_cnt haI (mem_a a ha haS).1 (mem_a a ha haS).2
        have := hfree.2 a haI h2
        rw [show 2 * a + a = 3 * a by ring]
        exact this
      · have h1a := le_trans (by norm_num : 1 ≤ 2) (two_le_cnt haI (mem_a a ha haS).1 (mem_a a ha haS).2)
        have h1b := le_trans (by norm_num : 1 ≤ 2) (two_le_cnt hbI (mem_a b hb hbS).1 (mem_a b hb hbS).2)
        exact hfree.1 a haI b hbI hab h1a h1b
  · rintro ⟨S, hSr, hSc, hAc, hfA, hfB⟩
    have hBc : ((Icc 1 (2 * l + 4)).filter (fun x => x % m ∉ S)).card = l + 2 := by
      have := Finset.card_filter_add_card_filter_not (s := Icc 1 (2 * l + 4))
        (fun x => x % m ∈ S)
      rw [hAc] at this
      simp only [Nat.card_Icc] at this
      omega
    refine ⟨(Icc 1 (2 * l + 4)).filter (fun x => x % m ∈ S),
      (Icc 1 (2 * l + 4)).filter (fun x => x % m ∉ S), ?_, ?_, ?_, ?_⟩
    · exact Finset.filter_union_filter_not_eq _ _
    · exact Finset.disjoint_filter_filter_not _ _ _
    · rw [wsf_iff_free2P hmpos hAc]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab h1a h1b
        obtain ⟨x, hx, hxa⟩ := exists_of_cnt_pos h1a
        obtain ⟨y, hy, hyb⟩ := exists_of_cnt_pos h1b
        have haS : a ∈ S := by rw [← hxa]; exact (mem_filter.mp hx).2
        have hbS : b ∈ S := by rw [← hyb]; exact (mem_filter.mp hy).2
        exact hfA a haS b hbS
      · intro a ha h2
        obtain ⟨x, hx, hxa⟩ := exists_of_cnt_pos (le_trans (by norm_num : 1 ≤ 2) h2)
        have haS : a ∈ S := by rw [← hxa]; exact (mem_filter.mp hx).2
        have := hfA a haS a haS
        rw [show 3 * a = 2 * a + a by ring]
        exact this
    · rw [wsf_iff_free2P hmpos hBc]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab h1a h1b
        obtain ⟨x, hx, hxa⟩ := exists_of_cnt_pos h1a
        obtain ⟨y, hy, hyb⟩ := exists_of_cnt_pos h1b
        have haS : a ∉ S := by rw [← hxa]; exact (mem_filter.mp hx).2
        have hbS : b ∉ S := by rw [← hyb]; exact (mem_filter.mp hy).2
        exact hfB a (mem_range.mpr ha) haS b (mem_range.mpr hb) hbS
      · intro a ha h2
        obtain ⟨x, hx, hxa⟩ := exists_of_cnt_pos (le_trans (by norm_num : 1 ≤ 2) h2)
        have haS : a ∉ S := by rw [← hxa]; exact (mem_filter.mp hx).2
        have := hfB a (mem_range.mpr ha) haS a (mem_range.mpr ha) haS
        rw [show 3 * a = 2 * a + a by ring]
        exact this

/-- For `m ≡ 2 (mod 4)`, `ℓ ≥ m(m+18)/8`: the value of `WS_m(2,ℓ)` is `2ℓ+4` iff `[1,2ℓ+4]` is splittable
(the value is at most `2ℓ+4` by `exists_isWS_two_mod_four`).  Together with `feasible_iff_half`
this gives the exact criterion for the top value. -/
theorem isWS_top_iff_feasible {m l : ℕ} (hm4 : m % 4 = 2) (hm6 : 6 ≤ m) (hl : m * (m + 18) ≤ 8 * l) :
    IsWS m l (2 * l + 4) ↔ Feasible m l (2 * l + 4) := by
  constructor
  · intro h
    exact h.1
  · intro h
    obtain ⟨n, hn, _, hn4, _⟩ := exists_isWS_two_mod_four hm4 hm6 hl
    have : 2 * l + 4 ≤ n := hn.2 h
    have hn' : n = 2 * l + 4 := by omega
    rw [hn'] at hn
    exact hn

end WSp2l
