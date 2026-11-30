import Mathlib
import WSp2l.Basic
import WSp2l.SixCls
import WSp2l.SixCheck
import WSp2l.SixBridge
import WSp2l.SixStruct
import WSp2l.SixNec

/-!
# Modulus 6: the exact value for `ℓ ≥ 36`

Infeasibility of `n = 2ℓ+k` (`k ∈ {3,4}`) outside the residues `Fk k (ℓ mod 18)`, and the
constructions for the residues inside `Fk k`.
-/

open Finset

namespace WSp2l

lemma cnt_union_disjoint (m : ℕ) {A B : Finset ℕ} (hD : Disjoint A B) (r : ℕ) :
    cnt m (A ∪ B) r = cnt m A r + cnt m B r := by
  unfold cnt
  rw [filter_union, card_union_of_disjoint (hD.mono (filter_subset _ _) (filter_subset _ _))]

lemma sum_cnt_six (A : Finset ℕ) (f : ℕ → ℕ) :
    ∑ r ∈ range 6, f r * cnt 6 A r
      = f 0 * cnt 6 A 0 + f 1 * cnt 6 A 1 + f 2 * cnt 6 A 2 + f 3 * cnt 6 A 3
        + f 4 * cnt 6 A 4 + f 5 * cnt 6 A 5 := by
  simp [Finset.sum_range_succ]

/-- The class counts of a colouring of `[1,n]`. -/
lemma colour_counts {l k : ℕ} {A B : Finset ℕ}
    (hU : A ∪ B = Icc 1 (2 * l + k)) (hD : Disjoint A B) :
    ∀ r < 6, cnt 6 A r + cnt 6 B r = 6 * (l / 18) + dd (l % 18) k r := by
  intro r hr
  rw [← cnt_union_disjoint 6 hD, hU, cnt_Icc_six _ _ hr]
  unfold dd
  split_ifs <;> omega

/-- **Infeasibility, set level**: if `A` has `ℓ+2` elements the residue `ℓ mod 18` is in `Fk k`. -/
theorem colour_core {l k : ℕ} (hl : 36 ≤ l) (hk : k = 3 ∨ k = 4) {A B : Finset ℕ}
    (hU : A ∪ B = Icc 1 (2 * l + k)) (hD : Disjoint A B) (hA : WSF 6 l A) (hB : WSF 6 l B)
    (hAc : A.card = l + 2) : Fk k (l % 18) := by
  have hcardU : (A ∪ B).card = 2 * l + k := by rw [hU]; simp
  have hcardAB : A.card + B.card = 2 * l + k := by
    rw [← card_union_of_disjoint hD]; exact hcardU
  have hBc : B.card = l + k - 2 := by omega
  have hab := colour_counts hU hD
  have hsum : cnt 6 A 0 + cnt 6 A 1 + cnt 6 A 2 + cnt 6 A 3 + cnt 6 A 4 + cnt 6 A 5
      = 18 * (l / 18) + l % 18 + 2 := by
    have := card_eq_sum_cnt (m := 6) (by norm_num) A
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    omega
  have hσ : ∀ X : Finset ℕ, (∑ x ∈ X, x) % 6 =
      (cnt 6 X 1 + 2 * cnt 6 X 2 + 3 * cnt 6 X 3 + 4 * cnt 6 X 4 + 5 * cnt 6 X 5) % 6 := by
    intro X
    rw [sum_mod_eq_cnt (by norm_num)]
    have := sum_cnt_six X (fun r => r)
    rw [this]
    congr 1
    simp
  refine six_necessary (j := l / 18) (by omega) (Nat.mod_lt _ (by norm_num)) hk
    (a := cnt 6 A) (b := cnt 6 B) (σA := ∑ x ∈ A, x) (σB := ∑ x ∈ B, x) hab hsum
    ((wsf_iff_free2P (by norm_num) hAc).mp hA) (hσ A) ?_ ?_ (hσ B)
  · intro h4
    subst h4
    exact (wsf_iff_free2P (by norm_num) (by omega)).mp hB
  · intro h3
    subst h3
    exact (wsf_iff_free1P (by norm_num) (by omega)).mp hB

/-- **Not feasible** outside `Fk k`. -/
theorem not_feasible_six {l k : ℕ} (hl : 36 ≤ l) (hk : k = 3 ∨ k = 4) (hF : ¬ Fk k (l % 18)) :
    ¬ Feasible 6 l (2 * l + k) := by
  rintro ⟨A, B, hU, hD, hA, hB⟩
  have hcardU : (A ∪ B).card = 2 * l + k := by rw [hU]; simp
  have hcardAB : A.card + B.card = 2 * l + k := by
    rw [← card_union_of_disjoint hD]; exact hcardU
  have hsubI : Icc 1 (2 * l + k) ⊆ Icc 1 (2 * l + 4) := Icc_subset_Icc le_rfl (by omega)
  have hAsub : A ⊆ Icc 1 (2 * l + 4) := (hU ▸ subset_union_left : A ⊆ Icc 1 (2 * l + k)).trans hsubI
  have hBsub : B ⊆ Icc 1 (2 * l + 4) := (hU ▸ subset_union_right : B ⊆ Icc 1 (2 * l + k)).trans hsubI
  have hAle := card_le_l2 hl hAsub hA
  have hBle := card_le_l2 hl hBsub hB
  by_cases hAc : A.card = l + 2
  · exact hF (colour_core hl hk hU hD hA hB hAc)
  · have hBc : B.card = l + 2 := by omega
    exact hF (colour_core hl hk (by rw [union_comm]; exact hU) hD.symm hB hA hBc)

/-- Class vectors versus the finite model (both directions). -/
lemma model_iff {j i k : ℕ} (hj : 2 ≤ j) {a b P e : ℕ → ℕ} {σA σB : ℕ}
    (hab : ∀ r < 6, a r + b r = 6 * j + dd i k r)
    (hpl : ∀ r < 6, (a r = 0 ∧ P r = 0 ∧ e r = 0) ∨
      (1 ≤ a r ∧ P r = 1 ∧ a r + e r = 6 * j + dd i k r ∧ e r ≤ 3))
    (hσA : σA % 6 = (a 1 + 2 * a 2 + 3 * a 3 + 4 * a 4 + 5 * a 5) % 6)
    (hσB : σB % 6 = (b 1 + 2 * b 2 + 3 * b 3 + 4 * b 4 + 5 * b 5) % 6) :
    valid i k P e ↔
      (free2P 6 a σA ∧ (k = 4 → free2P 6 b σB) ∧ (k = 3 → free1P 6 b σB)) := by
  have fA := fun r (hr : r < 6) => cls_flagsA (d := dd i k r) hj (hpl r hr)
  have fB := fun r (hr : r < 6) => cls_flagsB (d := dd i k r) (b := b r) hj (hab r hr) (hpl r hr)
  have hsA : σA % 6 = sig (mA i k P e) % 6 := by
    have r1 := (fA 1 (by norm_num)).2.2; have r2 := (fA 2 (by norm_num)).2.2
    have r3 := (fA 3 (by norm_num)).2.2; have r4 := (fA 4 (by norm_num)).2.2
    have r5 := (fA 5 (by norm_num)).2.2
    simp only [sig, mA]
    omega
  have hsB : σB % 6 = sig (mB i k P e) % 6 := by
    have r1 := (fB 1 (by norm_num)).2.2; have r2 := (fB 2 (by norm_num)).2.2
    have r3 := (fB 3 (by norm_num)).2.2; have r4 := (fB 4 (by norm_num)).2.2
    have r5 := (fB 5 (by norm_num)).2.2
    simp only [sig, mB]
    omega
  have eA : free2P 6 a σA ↔ free2P 6 (mA i k P e) (sig (mA i k P e)) :=
    free2P_congr (fun r hr => ⟨(fA r hr).1, (fA r hr).2.1⟩) hsA
  have eB4 : free2P 6 b σB ↔ free2P 6 (mB i k P e) (sig (mB i k P e)) :=
    free2P_congr (fun r hr => ⟨(fB r hr).1, (fB r hr).2.1⟩) hsB
  have eB3 : free1P 6 b σB ↔ free1P 6 (mB i k P e) (sig (mB i k P e)) :=
    free1P_congr (fun r hr => (fB r hr).1) hsB
  unfold valid
  rw [eA, eB4, eB3]

lemma cnt_Icc_eq {l k : ℕ} (r : ℕ) (hr : r < 6) :
    cnt 6 (Icc 1 (2 * l + k)) r = 6 * (l / 18) + dd (l % 18) k r := by
  rw [cnt_Icc_six _ _ hr]
  unfold dd
  split_ifs <;> omega

lemma cnt_filter_class (n r : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    cnt 6 ((Icc 1 n).filter (fun x => Q (x % 6))) r
      = if Q r then cnt 6 (Icc 1 n) r else 0 := by
  unfold cnt
  rw [filter_filter]
  split_ifs with h
  · congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, _, h2⟩; exact ⟨hx, h2⟩
    · rintro ⟨hx, h2⟩; exact ⟨hx, by rw [h2]; exact h, h2⟩
  · rw [card_eq_zero]
    ext x
    simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hx hQ h2
    exact h (h2 ▸ hQ)

lemma sum_mod_six (X : Finset ℕ) : (∑ x ∈ X, x) % 6 =
    (cnt 6 X 1 + 2 * cnt 6 X 2 + 3 * cnt 6 X 3 + 4 * cnt 6 X 4 + 5 * cnt 6 X 5) % 6 := by
  rw [sum_mod_eq_cnt (by norm_num)]
  have := sum_cnt_six X (fun r => r)
  rw [this]
  congr 1
  simp

/-- **Construction**: `{1,…,2ℓ+k}` is feasible for `ℓ mod 18 ∈ Fk k`. -/
theorem feasible_six {l k : ℕ} (hl : 36 ≤ l) (hk : k = 3 ∨ k = 4) (hF : Fk k (l % 18)) :
    Feasible 6 l (2 * l + k) := by
  classical
  have hi : l % 18 < 18 := Nat.mod_lt _ (by norm_num)
  obtain ⟨p0, hp0, p1, hp1, p2, hp2, p3, hp3, p4, hp4, p5, hp5, hs3, hsd, hvalid⟩ :=
    check_exists (l % 18) hi k (by omega) (by omega) hF
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ, P = pat6 p0 p1 p2 p3 p4 p5 := ⟨_, rfl⟩
  have hP01 : ∀ r, r < 6 → P r = 0 ∨ P r = 1 := by
    intro r hr
    subst hP
    interval_cases r <;> simp [pat6] <;> omega
  have hPv : P 0 = p0 ∧ P 1 = p1 ∧ P 2 = p2 ∧ P 3 = p3 ∧ P 4 = p4 ∧ P 5 = p5 := by
    subst hP; simp [pat6]
  have hE : ∀ r, pat6 0 0 0 0 0 0 r = 0 := by intro r; simp [pat6]
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = (Icc 1 (2 * l + k)).filter (fun x => P (x % 6) = 1) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset ℕ,
      B = (Icc 1 (2 * l + k)).filter (fun x => ¬ P (x % 6) = 1) := ⟨_, rfl⟩
  have hU : A ∪ B = Icc 1 (2 * l + k) := by rw [hA, hB]; exact filter_union_filter_not_eq _ _
  have hD : Disjoint A B := by rw [hA, hB]; exact disjoint_filter_filter_not _ _ _
  have hab := colour_counts hU hD
  have hcA : ∀ r < 6, cnt 6 A r = P r * (6 * (l / 18) + dd (l % 18) k r) := by
    intro r hr
    rw [hA, cnt_filter_class (n := 2 * l + k) (r := r) (Q := fun y => P y = 1),
      cnt_Icc_eq r hr]
    rcases hP01 r hr with h | h <;> simp [h]
  have hpl : ∀ r < 6, (cnt 6 A r = 0 ∧ P r = 0 ∧ pat6 0 0 0 0 0 0 r = 0) ∨
      (1 ≤ cnt 6 A r ∧ P r = 1 ∧ cnt 6 A r + pat6 0 0 0 0 0 0 r = 6 * (l / 18) + dd (l % 18) k r ∧
        pat6 0 0 0 0 0 0 r ≤ 3) := by
    intro r hr
    have h1 := hcA r hr
    rw [hE r]
    rcases hP01 r hr with h | h
    · left; rw [h] at h1; exact ⟨by omega, h, rfl⟩
    · right; rw [h] at h1; exact ⟨by omega, h, by omega, by omega⟩
  have hcard : A.card = l + 2 := by
    have := card_eq_sum_cnt (m := 6) (by norm_num) A
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    rw [this, hcA 0 (by norm_num), hcA 1 (by norm_num), hcA 2 (by norm_num), hcA 3 (by norm_num),
      hcA 4 (by norm_num), hcA 5 (by norm_num), hPv.1, hPv.2.1, hPv.2.2.1, hPv.2.2.2.1,
      hPv.2.2.2.2.1, hPv.2.2.2.2.2]
    simp only [dd_0, dd_1, dd_2, dd_3, dd_4, dd_5] at hsd ⊢
    have e : p0 * (6 * (l / 18) + (2 * (l % 18) + k) / 6)
        + p1 * (6 * (l / 18) + (2 * (l % 18) + k + 5) / 6)
        + p2 * (6 * (l / 18) + (2 * (l % 18) + k + 4) / 6)
        + p3 * (6 * (l / 18) + (2 * (l % 18) + k + 3) / 6)
        + p4 * (6 * (l / 18) + (2 * (l % 18) + k + 2) / 6)
        + p5 * (6 * (l / 18) + (2 * (l % 18) + k + 1) / 6)
        = 6 * (l / 18) * (p0 + p1 + p2 + p3 + p4 + p5)
          + (p0 * ((2 * (l % 18) + k) / 6) + p1 * ((2 * (l % 18) + k + 5) / 6)
            + p2 * ((2 * (l % 18) + k + 4) / 6) + p3 * ((2 * (l % 18) + k + 3) / 6)
            + p4 * ((2 * (l % 18) + k + 2) / 6) + p5 * ((2 * (l % 18) + k + 1) / 6)) := by ring
    rw [e, hs3, hsd]
    omega
  have hcardU : (A ∪ B).card = 2 * l + k := by rw [hU]; simp
  have hcardAB : A.card + B.card = 2 * l + k := by
    rw [← card_union_of_disjoint hD]; exact hcardU
  have hmodel := (model_iff (by omega : 2 ≤ l / 18) (a := cnt 6 A) (b := cnt 6 B)
    (P := pat6 p0 p1 p2 p3 p4 p5) (e := pat6 0 0 0 0 0 0) (σA := ∑ x ∈ A, x) (σB := ∑ x ∈ B, x)
    hab (by rw [← hP]; exact hpl) (sum_mod_six A) (sum_mod_six B)).mp hvalid
  refine ⟨A, B, hU, hD, ?_, ?_⟩
  · exact (wsf_iff_free2P (by norm_num) hcard).mpr hmodel.1
  · rcases hk with rfl | rfl
    · exact (wsf_iff_free1P (by norm_num) (by omega)).mpr (hmodel.2.2 rfl)
    · exact (wsf_iff_free2P (by norm_num) (by omega)).mpr (hmodel.2.1 rfl)

end WSp2l
