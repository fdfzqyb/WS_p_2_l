import Mathlib
import WSp2l.Basic
import WSp2l.OddUpper
import WSp2l.OddCount
import WSp2l.OddLower

/-!
# Odd modulus: improved upper bound

For odd `m` and `4ℓ ≥ m(m+3)` the set `{1,…,2ℓ+3}` has no weakly `ℓ`-sum-free subset with `ℓ+2`
elements, hence `2ℓ+3` is not splittable.  (`OddUpper.lean` needed `ℓ ≥ m²`.)
-/

open Finset

namespace WSp2l

variable {m l : ℕ}

/-- The final arithmetic of the improved upper bound.  `k = ⌊N/m⌋`, `N = 2ℓ+3 = km + r`,
`s` is the number of present non-fixed classes, `f` the number of present fixed classes. -/
lemma odd_arith {m l k s f r : ℕ} (hm : m % 2 = 1) (hN : 2 * l + 3 = k * m + r)
    (hk : m + 3 ≤ 2 * k) (h2s : 2 * s + f ≤ m)
    (hT : l + 2 ≤ k * s + min s r + f) : False := by
  rcases Nat.lt_or_ge f 2 with hf | hf
  · have hs : 2 * s + 1 ≤ m := by omega
    have h1 : k * (2 * s + 1) ≤ k * m := Nat.mul_le_mul_left k hs
    have h1' : 2 * (k * s) + k ≤ k * m := by nlinarith [h1]
    have hmin1 : min s r ≤ s := min_le_left _ _
    have hmin2 : min s r ≤ r := min_le_right _ _
    omega
  · have hs : 2 * s + 3 ≤ m := by omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h1 : k' * (2 * s + 3) ≤ k' * m := Nat.mul_le_mul_left k' hs
    have h1' : 2 * (k' * s) + 3 * k' ≤ k' * m := by nlinarith [h1]
    have hmin1 : min s r ≤ s := min_le_left _ _
    have hT' : l + 2 ≤ k' * s + s + min s r + f := by nlinarith [hT]
    have hN' : 2 * l + 3 = k' * m + m + r := by nlinarith [hN]
    omega


/-- The total size of any family `S'` of residue classes inside `[1,N]`. -/
lemma sum_class_le [NeZero m] (N : ℕ) (S' : Finset (ZMod m)) :
    ∑ a ∈ S', ((Icc 1 N).filter (fun x : ℕ => (x : ZMod m) = a)).card ≤
      (N / m) * S'.card + min S'.card (N % m) := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨k, hk⟩ : ∃ k, k = N / m := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = N % m := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ZMod m → ℕ,
      c = fun a => ((Icc 1 N).filter (fun x : ℕ => (x : ZMod m) = a)).card := ⟨_, rfl⟩
  have hNeq : N = k * m + r := by rw [hk, hr, mul_comm]; exact (Nat.div_add_mod N m).symm
  have hup : ∀ a, c a ≤ k + 1 := fun a => by rw [hc, hk]; exact card_residue_class_le N a
  have hlo : ∀ a, k ≤ c a := fun a => by rw [hc, hk]; exact card_residue_class_ge' N a
  have hsum : ∑ a : ZMod m, c a = N := by rw [hc]; exact sum_card_classes N
  have hs : S'.card ≤ m := by
    calc S'.card ≤ (univ : Finset (ZMod m)).card := card_le_univ _
      _ = m := by rw [card_univ, ZMod.card]
  have h1 : ∑ a ∈ S', c a ≤ S'.card * (k + 1) := by
    calc ∑ a ∈ S', c a ≤ ∑ a ∈ S', (k + 1) := sum_le_sum (fun a _ => hup a)
      _ = S'.card * (k + 1) := by rw [sum_const, smul_eq_mul]
  obtain ⟨t, ht⟩ : ∃ t, m = t + S'.card := ⟨m - S'.card, by omega⟩
  have h4 : (univ \ S').card = t := by
    rw [card_sdiff_of_subset (subset_univ S'), card_univ, ZMod.card]; omega
  have h2 : (univ \ S').card * k ≤ ∑ a ∈ univ \ S', c a := by
    calc (univ \ S').card * k = ∑ a ∈ univ \ S', k := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ univ \ S', c a := sum_le_sum (fun a _ => hlo a)
  have h3 : ∑ a ∈ univ \ S', c a + ∑ a ∈ S', c a = N := by
    rw [sum_sdiff (subset_univ S')]; exact hsum
  rw [h4] at h2
  have hkm : k * m = k * t + k * S'.card := by
    calc k * m = k * (t + S'.card) := by rw [← ht]
      _ = k * t + k * S'.card := by ring
  have hle2 : ∑ a ∈ S', c a ≤ k * S'.card + r := by nlinarith [h2, h3, hNeq, hkm]
  have hle1 : ∑ a ∈ S', c a ≤ k * S'.card + S'.card := by nlinarith [h1]
  have hgoal : ∑ a ∈ S', c a ≤ k * S'.card + min S'.card r := by
    rcases le_total S'.card r with h | h
    · rw [min_eq_left h]; exact hle1
    · rw [min_eq_right h]; exact hle2
  have : ∑ a ∈ S', ((Icc 1 N).filter (fun x : ℕ => (x : ZMod m) = a)).card = ∑ a ∈ S', c a := by
    rw [hc]
  rw [this, ← hk, ← hr]
  exact hgoal


/-- **Improved upper bound.**  For odd `m` and `4ℓ ≥ m(m+3)`, a weakly `ℓ`-sum-free subset of
`[1,2ℓ+3]` has fewer than `ℓ+2` elements. -/
theorem no_big_class2 [NeZero m] (hodd : Odd m) (hl : m * (m + 3) ≤ 4 * l) {S : Finset ℕ}
    (hS : S ⊆ Icc 1 (2 * l + 3)) (hcard : l + 2 ≤ S.card) : ¬ WSF m l S := by
  classical
  intro hW
  obtain ⟨T, hTS, hTc⟩ := exists_subset_card_eq hcard
  have hWT := hW.mono hTS
  have hTN : T ⊆ Icc 1 (2 * l + 3) := hTS.trans hS
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmodd : m % 2 = 1 := Nat.odd_iff.mp hodd
  have hu2 := isUnit_two (m := m) hodd
  obtain ⟨σn, hσn⟩ : ∃ σn, σn = ∑ t ∈ T, t := ⟨_, rfl⟩
  have hcrit := (wsf_iff_of_card_eq_add_two hTc).mp hWT
  have hcritZ : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      (σn : ZMod m) ≠ 2 * (y : ZMod m) + (x : ZMod m) := by
    intro x hx y hy hxy h
    apply hcrit x hx y hy hxy
    rw [← hσn]
    exact (ZMod.natCast_eq_natCast_iff σn (2 * y + x) m).mp (by push_cast; exact h)
  obtain ⟨σ, hσ⟩ : ∃ σ : ZMod m, σ = (σn : ZMod m) := ⟨_, rfl⟩
  rw [← hσ] at hcritZ
  obtain ⟨μ, hμ⟩ : ∃ μ : ZMod m → ℕ,
      μ = fun a => (T.filter (fun x : ℕ => (x : ZMod m) = a)).card := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ZMod m → ℕ,
      c = fun a => ((Icc 1 (2 * l + 3)).filter (fun x : ℕ => (x : ZMod m) = a)).card := ⟨_, rfl⟩
  have hμc : ∀ a, μ a ≤ c a := fun a => by
    rw [hμ, hc]; exact card_le_card (filter_subset_filter _ hTN)
  -- a fixed class contains at most one element
  have hfix : ∀ a, 3 * a = σ → μ a ≤ 1 := by
    intro a ha
    by_contra h
    push Not at h
    rw [hμ] at h
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp h
    apply hcritZ x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
    rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2, ← ha]; ring
  -- present classes
  obtain ⟨S', hS'⟩ : ∃ S' : Finset (ZMod m), S' = univ.filter (fun a => 1 ≤ μ a ∧ 3 * a ≠ σ) :=
    ⟨_, rfl⟩
  obtain ⟨Fx, hFx⟩ : ∃ Fx : Finset (ZMod m), Fx = univ.filter (fun a => 1 ≤ μ a ∧ 3 * a = σ) :=
    ⟨_, rfl⟩
  have hTsum : T.card = ∑ a : ZMod m, μ a := by
    rw [hμ]
    exact card_eq_sum_card_fiberwise (f := fun x : ℕ => (x : ZMod m)) (t := univ)
      (fun _ _ => mem_univ _)
  have hTle : T.card ≤ ∑ a ∈ S', c a + Fx.card := by
    rw [hTsum]
    have h1 : ∀ a : ZMod m, μ a ≤ (if (1 ≤ μ a ∧ 3 * a ≠ σ) then c a else 0)
        + (if (1 ≤ μ a ∧ 3 * a = σ) then 1 else 0) := by
      intro a
      by_cases h0 : μ a = 0
      · rw [h0]; exact Nat.zero_le _
      · have h1a : 1 ≤ μ a := Nat.one_le_iff_ne_zero.mpr h0
        by_cases h3 : 3 * a = σ
        · rw [if_neg (fun h => h.2 h3), if_pos ⟨h1a, h3⟩]
          have := hfix a h3
          omega
        · rw [if_pos ⟨h1a, h3⟩, if_neg (fun h => h3 h.2)]
          have := hμc a
          omega
    calc ∑ a : ZMod m, μ a
        ≤ ∑ a : ZMod m, ((if (1 ≤ μ a ∧ 3 * a ≠ σ) then c a else 0)
          + (if (1 ≤ μ a ∧ 3 * a = σ) then 1 else 0)) := sum_le_sum (fun a _ => h1 a)
      _ = ∑ a ∈ S', c a + Fx.card := by
        rw [sum_add_distrib, hS', hFx, sum_filter, card_filter]
  -- class sizes
  have hsum := sum_class_le (m := m) (2 * l + 3) S'
  rw [show (∑ a ∈ S', ((Icc 1 (2 * l + 3)).filter (fun x : ℕ => (x : ZMod m) = a)).card)
      = ∑ a ∈ S', c a by rw [hc]] at hsum
  -- independence: 2 S' + ... fits in Z/m
  have hS'mem : ∀ a ∈ S', ∃ y ∈ T, (y : ZMod m) = a ∧ 3 * a ≠ σ := by
    intro a ha
    rw [hS', mem_filter] at ha
    have : 0 < (T.filter (fun x : ℕ => (x : ZMod m) = a)).card := by
      have h1 := ha.2.1; rw [hμ] at h1; exact h1
    obtain ⟨y, hy⟩ := card_pos.mp this
    exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2, ha.2.2⟩
  have hFxmem : ∀ a ∈ Fx, 3 * a = σ := by
    intro a ha; rw [hFx, mem_filter] at ha; exact ha.2.2
  have hinj2 : Function.Injective (fun a : ZMod m => 2 * a) := fun a b h => hu2.mul_right_injective h
  have hinjσ : Function.Injective (fun b : ZMod m => σ - b) := sub_right_injective
  have hX12 : Disjoint (S'.image (fun a : ZMod m => 2 * a)) (S'.image (fun b : ZMod m => σ - b)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz1
    obtain ⟨b, hb, hb2⟩ := mem_image.mp hz2
    obtain ⟨y, hy, hya, hna⟩ := hS'mem a ha
    obtain ⟨x, hx, hxb, _⟩ := hS'mem b hb
    by_cases hab : a = b
    · subst hab
      apply hna
      have h5 : σ - a = 2 * a := hb2
      have : σ = 3 * a := by linear_combination h5
      exact this.symm
    · have hxy : x ≠ y := by
        intro h; apply hab; rw [← hya, ← hxb, h]
      apply hcritZ x hx y hy hxy
      rw [hya, hxb]
      have h5 : σ - b = 2 * a := hb2
      linear_combination h5
  have hX13 : Disjoint (S'.image (fun a : ZMod m => 2 * a)) (Fx.image (fun a : ZMod m => 2 * a)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz1
    obtain ⟨f, hf, hf2⟩ := mem_image.mp hz2
    have haf : f = a := hinj2 hf2
    subst haf
    obtain ⟨y, hy, hya, hna⟩ := hS'mem f ha
    exact hna (hFxmem f hf)
  have hX23 : Disjoint (S'.image (fun b : ZMod m => σ - b)) (Fx.image (fun a : ZMod m => 2 * a)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz1
    obtain ⟨f, hf, hf2⟩ := mem_image.mp hz2
    have h3 := hFxmem f hf
    have haf : f = a := by
      have h5 : 2 * f = σ - a := hf2
      linear_combination h3 - h5
    subst haf
    obtain ⟨y, hy, hya, hna⟩ := hS'mem f ha
    exact hna h3
  have hcardU : (S'.image (fun a : ZMod m => 2 * a) ∪ S'.image (fun b : ZMod m => σ - b)
      ∪ Fx.image (fun a : ZMod m => 2 * a)).card = S'.card + S'.card + Fx.card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hX13, hX23⟩),
      card_union_of_disjoint hX12, card_image_of_injective _ hinj2,
      card_image_of_injective _ hinjσ, card_image_of_injective _ hinj2]
  have h2s : 2 * S'.card + Fx.card ≤ m := by
    have := card_le_univ (S'.image (fun a : ZMod m => 2 * a) ∪ S'.image (fun b : ZMod m => σ - b)
      ∪ Fx.image (fun a : ZMod m => 2 * a))
    rw [ZMod.card, hcardU] at this
    omega
  -- arithmetic
  obtain ⟨k, hk⟩ : ∃ k, k = (2 * l + 3) / m := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (2 * l + 3) % m := ⟨_, rfl⟩
  have hN : 2 * l + 3 = k * m + r := by
    have h := Nat.div_add_mod (2 * l + 3) m
    rw [hk, hr, Nat.mul_comm ((2 * l + 3) / m) m]; exact h.symm
  have hrm : r < m := by rw [hr]; exact Nat.mod_lt _ hm
  have hkbig : m + 3 ≤ 2 * k := by
    have h1 : m * (m + 3) < 2 * (2 * l + 3) := by nlinarith [hl]
    have h2 : 2 * l + 3 < m * (k + 1) := by nlinarith [hN, hrm]
    have h3 : m * (m + 3) < m * (2 * (k + 1)) := by nlinarith [h1, h2]
    have h4 : m + 3 < 2 * (k + 1) := lt_of_mul_lt_mul_left h3 (Nat.zero_le _)
    omega
  rw [← hk, ← hr] at hsum
  have hT2 : l + 2 ≤ k * S'.card + min S'.card r + Fx.card := by
    have := hTle
    omega
  exact odd_arith hmodd hN hkbig h2s hT2

end WSp2l
