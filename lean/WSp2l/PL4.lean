import Mathlib
import WSp2l.Basic
import WSp2l.Parity
import WSp2l.Reduction

/-!
# The parity lemma for the modulus `4`

For `m = 4` and `ℓ ≥ 1`: a weakly `ℓ`-sum-free `T ⊆ [1,2ℓ+5]` with `ℓ+2` elements has at most one
element of the same parity as `∑ T`.
-/

open Finset

namespace WSp2l

variable {l : ℕ}

lemma card_class4_le (a N : ℕ) : ((Icc 1 N).filter (fun x : ℕ => x % 4 = a)).card ≤ N / 4 + 1 := by
  have hmaps : ∀ x ∈ (Icc 1 N).filter (fun x : ℕ => x % 4 = a), x / 4 ∈ range (N / 4 + 1) := by
    intro x hx
    have hxN : x ≤ N := (mem_Icc.mp (mem_filter.mp hx).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hxN))
  have hinj : Set.InjOn (fun x : ℕ => x / 4)
      ((Icc 1 N).filter (fun x : ℕ => x % 4 = a) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' := (mem_filter.mp (Finset.mem_coe.mp hy)).2
    simp only at hxy
    omega
  have := card_le_card_of_injOn (fun x : ℕ => x / 4) hmaps hinj
  simpa using this

/-- No residue class mod 4 contains all of `T` (when `|T| = ℓ+2` and `T ⊆ [1,2ℓ+5]`). -/
lemma not_single_class {T : Finset ℕ} (hl : 1 ≤ l) (hT : T ⊆ Icc 1 (2 * l + 5))
    (hc : T.card = l + 2) (a : ℕ) : ¬ ∀ x ∈ T, x % 4 = a := by
  intro h
  have hsub : T ⊆ (Icc 1 (2 * l + 5)).filter (fun x : ℕ => x % 4 = a) :=
    fun x hx => mem_filter.mpr ⟨hT hx, h x hx⟩
  have h1 := card_le_card hsub
  have h2 := card_class4_le a (2 * l + 5)
  omega

/-- **Parity lemma for `m = 4`.** -/
theorem pl4 (hl : 1 ≤ l) : PL 4 l 1 := by
  intro T hT hc hW
  have crit := (wsf_iff_of_card_eq_add_two hc).mp hW
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑ t ∈ T, t := ⟨_, rfl⟩
  have crit' : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → σ % 4 ≠ (2 * y + x) % 4 := by
    intro x hx y hy hxy h
    exact crit x hx y hy hxy (by rw [← hσ]; exact h)
  have single := not_single_class hl hT hc
  rw [← hσ]
  constructor
  · intro hσ2
    by_contra hE
    push Not at hE
    obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.mp hE
    have he1' := mem_filter.mp he1
    have he2' := mem_filter.mp he2
    have step1 : ∀ x ∈ T, x % 4 ≠ σ % 4 := by
      intro x hx
      by_cases hxe : x = e1
      · subst hxe
        have := crit' x hx e2 he2'.1 hne
        omega
      · have := crit' x hx e1 he1'.1 hxe
        omega
    by_cases hox : ∃ o ∈ T, o % 2 = 1
    · obtain ⟨o, ho, ho2⟩ := hox
      have hne' : e1 ≠ o := by intro h; have := he1'.2; omega
      have h1 := crit' e1 he1'.1 o ho hne'
      have h2 := step1 e1 he1'.1
      have := he1'.2
      omega
    · push Not at hox
      apply single ((σ + 2) % 4)
      intro x hx
      have h1 := step1 x hx
      have h2 := hox x hx
      omega
  · intro hσ2
    by_contra hO
    push Not at hO
    obtain ⟨o1, ho1, o2, ho2, hne⟩ := Finset.one_lt_card.mp hO
    have ho1' := mem_filter.mp ho1
    have ho2' := mem_filter.mp ho2
    have step1 : ∀ x ∈ T, x % 4 ≠ (σ + 2) % 4 := by
      intro x hx
      by_cases hxo : x = o1
      · subst hxo
        have := crit' x hx o2 ho2'.1 hne
        omega
      · have := crit' x hx o1 ho1'.1 hxo
        omega
    by_cases hex : ∃ e ∈ T, e % 2 = 0
    · obtain ⟨e, he, he2⟩ := hex
      have hne' : o1 ≠ e := by intro h; have := ho1'.2; omega
      have h1 := crit' o1 ho1'.1 e he hne'
      have h2 := step1 o1 ho1'.1
      have := ho1'.2
      omega
    · push Not at hex
      apply single (σ % 4)
      intro x hx
      have h1 := step1 x hx
      have h2 := hex x hx
      omega

end WSp2l
