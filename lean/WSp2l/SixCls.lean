import Mathlib
import WSp2l.Basic

/-!
# Residue-class level description of weak sum-freeness

For `A ⊆ ℕ` let `cnt m A r` be the number of elements of `A` that are `≡ r (mod m)`.
Weak `ℓ`-sum-freeness of a set with `ℓ+2` (resp. `ℓ+1`) elements depends only on `cnt m A` and on
`∑ A mod m`:

* `wsf_iff_free2P` : `WSF m ℓ A ↔ free2P m (cnt m A) (∑ A)` when `|A| = ℓ+2`;
* `wsf_iff_free1P` : `WSF m ℓ A ↔ free1P m (cnt m A) (∑ A)` when `|A| = ℓ+1`.

Also: `∑ A ≡ ∑ r · cnt A r (mod m)`, and the class counts of `[1,n]` modulo `6`.
-/

open Finset

namespace WSp2l

variable {m l : ℕ}

/-- The number of elements of `A` in the residue class `r` modulo `m`. -/
def cnt (m : ℕ) (A : Finset ℕ) (r : ℕ) : ℕ := (A.filter (fun x => x % m = r)).card

lemma card_eq_sum_cnt (hm : 0 < m) (A : Finset ℕ) : A.card = ∑ r ∈ range m, cnt m A r := by
  unfold cnt
  exact card_eq_sum_card_fiberwise (f := fun x => x % m) (t := range m)
    (fun x _ => mem_range.mpr (Nat.mod_lt x hm))

lemma sum_mod_eq_cnt (hm : 0 < m) (A : Finset ℕ) :
    (∑ x ∈ A, x) % m = (∑ r ∈ range m, r * cnt m A r) % m := by
  have h1 : ∑ x ∈ A, x = ∑ r ∈ range m, ∑ x ∈ A.filter (fun x => x % m = r), x :=
    (sum_fiberwise_of_maps_to (g := fun x => x % m) (t := range m)
      (fun x _ => mem_range.mpr (Nat.mod_lt x hm)) (fun x => x)).symm
  rw [h1, Finset.sum_nat_mod, Finset.sum_nat_mod (s := range m) (f := fun r => r * cnt m A r)]
  congr 1
  refine sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_nat_mod]
  have : ∑ x ∈ A.filter (fun x => x % m = r), x % m = ∑ x ∈ A.filter (fun x => x % m = r), r :=
    sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
  rw [this, sum_const, smul_eq_mul, mul_comm]
  rfl

/-- Class-level criterion for `ℓ+2` elements. -/
def free2P (m : ℕ) (v : ℕ → ℕ) (σ : ℕ) : Prop :=
  (∀ a < m, ∀ b < m, a ≠ b → 1 ≤ v a → 1 ≤ v b → σ % m ≠ (2 * a + b) % m) ∧
  (∀ a < m, 2 ≤ v a → σ % m ≠ (3 * a) % m)

/-- Class-level criterion for `ℓ+1` elements. -/
def free1P (m : ℕ) (v : ℕ → ℕ) (σ : ℕ) : Prop :=
  ∀ a < m, 1 ≤ v a → σ % m ≠ (2 * a) % m

lemma mod_two_mul_add (m x y : ℕ) :
    (2 * (y % m) + x % m) ≡ 2 * y + x [MOD m] :=
  (((Nat.mod_modEq y m).mul_left 2).add (Nat.mod_modEq x m))

lemma wsf_iff_free2P (hm : 0 < m) {A : Finset ℕ} (hc : A.card = l + 2) :
    WSF m l A ↔ free2P m (cnt m A) (∑ x ∈ A, x) := by
  rw [wsf_iff_of_card_eq_add_two hc]
  constructor
  · intro h
    refine ⟨fun a ha b hb hab h1 h2 hσ => ?_, fun a ha h2 hσ => ?_⟩
    · obtain ⟨y, hy⟩ := card_pos.mp h1
      obtain ⟨x, hx⟩ := card_pos.mp h2
      obtain ⟨hyA, hya⟩ := mem_filter.mp hy
      obtain ⟨hxA, hxb⟩ := mem_filter.mp hx
      have hne : x ≠ y := by
        intro hxy; apply hab; rw [← hya, ← hxb, hxy]
      refine h x hxA y hyA hne ?_
      have := mod_two_mul_add m x y
      rw [hya, hxb] at this
      exact (show (∑ x ∈ A, x) ≡ 2 * a + b [MOD m] from hσ).trans this
    · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h2
      obtain ⟨hxA, hxa⟩ := mem_filter.mp hx
      obtain ⟨hyA, hya⟩ := mem_filter.mp hy
      refine h x hxA y hyA hxy ?_
      have := mod_two_mul_add m x y
      rw [hya, hxa] at this
      have e : 3 * a = 2 * a + a := by ring
      exact (show (∑ x ∈ A, x) ≡ 3 * a [MOD m] from hσ).trans (e ▸ this)
  · intro h x hx y hy hne hmod
    by_cases hab : y % m = x % m
    · have h2 : 2 ≤ cnt m A (y % m) := by
        unfold cnt
        have : 1 < (A.filter (fun z => z % m = y % m)).card :=
          one_lt_card.mpr ⟨x, mem_filter.mpr ⟨hx, hab.symm⟩, y, mem_filter.mpr ⟨hy, rfl⟩, hne⟩
        omega
      refine h.2 (y % m) (Nat.mod_lt _ hm) h2 ?_
      have := mod_two_mul_add m x y
      rw [← hab] at this
      have e : 3 * (y % m) = 2 * (y % m) + y % m := by ring
      rw [e]
      exact hmod.trans this.symm
    · have h1 : 1 ≤ cnt m A (y % m) :=
        card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, rfl⟩⟩
      have h2 : 1 ≤ cnt m A (x % m) :=
        card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
      refine h.1 (y % m) (Nat.mod_lt _ hm) (x % m) (Nat.mod_lt _ hm) hab h1 h2 ?_
      exact hmod.trans (mod_two_mul_add m x y).symm

lemma wsf_iff_free1P (hm : 0 < m) {A : Finset ℕ} (hc : A.card = l + 1) :
    WSF m l A ↔ free1P m (cnt m A) (∑ x ∈ A, x) := by
  rw [wsf_iff_of_card_eq_add_one hc]
  constructor
  · intro h a ha h1 hσ
    obtain ⟨y, hy⟩ := card_pos.mp h1
    obtain ⟨hyA, hya⟩ := mem_filter.mp hy
    refine h y hyA ?_
    have := ((Nat.mod_modEq y m).mul_left 2)
    rw [hya] at this
    exact (show (∑ x ∈ A, x) ≡ 2 * a [MOD m] from hσ).trans this
  · intro h y hy hmod
    refine h (y % m) (Nat.mod_lt _ hm) (card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, rfl⟩⟩) ?_
    exact hmod.trans ((Nat.mod_modEq y m).mul_left 2).symm

/-- Class counts of `[1,n]` modulo `6`. -/
lemma cnt_Icc_six (n r : ℕ) (hr : r < 6) :
    cnt 6 (Icc 1 n) r = (n + 6 - (if r = 0 then 6 else r)) / 6 := by
  induction n with
  | zero =>
    unfold cnt
    simp only [Icc_eq_empty_of_lt (by norm_num : 0 < 1), filter_empty, card_empty]
    split_ifs <;> omega
  | succ n ih =>
    unfold cnt at ih ⊢
    have hI : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hI, filter_insert]
    by_cases h : (n + 1) % 6 = r
    · simp only [h, ↓reduceIte]
      rw [card_insert_of_notMem (by simp), ih]
      split_ifs <;> omega
    · simp only [h, ↓reduceIte]
      rw [ih]
      split_ifs <;> omega

/-- A function on `ℕ` determined by its first six values. -/
def pat6 (t0 t1 t2 t3 t4 t5 : ℕ) (r : ℕ) : ℕ :=
  if r = 0 then t0 else if r = 1 then t1 else if r = 2 then t2 else if r = 3 then t3
  else if r = 4 then t4 else t5

set_option synthInstance.maxSize 4096

instance (v : ℕ → ℕ) (σ : ℕ) : Decidable (free2P 6 v σ) := by unfold free2P; infer_instance
instance (v : ℕ → ℕ) (σ : ℕ) : Decidable (free1P 6 v σ) := by unfold free1P; infer_instance

end WSp2l
