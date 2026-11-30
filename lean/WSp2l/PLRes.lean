import Mathlib
import WSp2l.Basic
import WSp2l.Parity
import WSp2l.PLSat

/-!
# Residue-class helpers for the parity lemma (`4 ∣ m`)

* `tauR m σ r` is the unique residue `t < m` with `t + r ≡ σ (mod m)`;
* class-size bounds in `[1,N]`;
* fibres of the doubling map `y ↦ 2y mod m`.
-/

open Finset

namespace WSp2l

/-- The residue `t < m` with `t + r ≡ σ (mod m)`. -/
def tauR (m σ r : ℕ) : ℕ := (σ + (m - r % m)) % m

variable {m σ : ℕ}

lemma tauR_lt (hm : 0 < m) (σ r : ℕ) : tauR m σ r < m := Nat.mod_lt _ hm

lemma tauR_add (hm : 0 < m) (σ r : ℕ) : tauR m σ r + r ≡ σ [MOD m] := by
  have h1 : tauR m σ r ≡ σ + (m - r % m) [MOD m] := Nat.mod_modEq _ _
  have h2 : r ≡ r % m [MOD m] := (Nat.mod_modEq r m).symm
  have h3 := h1.add h2
  have h4 : σ + (m - r % m) + r % m = σ + m := by have := Nat.mod_lt r hm; omega
  rw [h4] at h3
  exact h3.trans (Nat.add_mod_right σ m)

lemma tauR_unique {r t : ℕ} (hm : 0 < m) (ht : t < m) (h : t + r ≡ σ [MOD m]) :
    t = tauR m σ r := by
  have h2 := tauR_add hm σ r
  have h3 : t ≡ tauR m σ r [MOD m] := Nat.ModEq.add_right_cancel' r (h.trans h2.symm)
  unfold Nat.ModEq at h3
  rwa [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (tauR_lt hm σ r)] at h3

lemma tauR_tauR {r : ℕ} (hm : 0 < m) (hr : r < m) : tauR m σ (tauR m σ r) = r :=
  (tauR_unique hm hr (by rw [add_comm]; exact tauR_add hm σ r)).symm

lemma tauR_mod (r : ℕ) : tauR m σ (r % m) = tauR m σ r := by
  unfold tauR; rw [Nat.mod_mod]

lemma tauR_inj {r r' : ℕ} (hm : 0 < m) (hr : r < m) (hr' : r' < m)
    (h : tauR m σ r = tauR m σ r') : r = r' := by
  calc r = tauR m σ (tauR m σ r) := (tauR_tauR hm hr).symm
    _ = tauR m σ (tauR m σ r') := by rw [h]
    _ = r' := tauR_tauR hm hr'

/-- The doubling map is compatible with reduction mod `m`. -/
lemma two_mul_mod (m y : ℕ) : 2 * (y % m) % m = 2 * y % m :=
  ((Nat.mod_modEq y m).mul_left 2)

/-- If `2y ≡ tauR σ x` then `2y + x ≡ σ`. -/
lemma blocked (hm : 0 < m) {T : Finset ℕ}
    (hcrit : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ (σ ≡ 2 * y + x [MOD m]))
    {x y : ℕ} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) (h : 2 * y % m = tauR m σ x) : False := by
  have h1 : 2 * y ≡ tauR m σ x [MOD m] := by
    unfold Nat.ModEq
    rw [h, Nat.mod_eq_of_lt (tauR_lt hm σ x)]
  have h3 : 2 * y + x ≡ σ [MOD m] := (h1.add_right x).trans (tauR_add hm σ x)
  exact hcrit x hx y hy hxy h3.symm

lemma tauR_even (h4 : 4 ∣ m) (hm : 0 < m) {r : ℕ} (hr : r % 2 = σ % 2) :
    tauR m σ r % 2 = 0 := by
  have h := Nat.ModEq.of_dvd h4 (tauR_add hm σ r)
  unfold Nat.ModEq at h
  omega

/-- A residue class modulo `m` has at most `N / m + 1` elements in `[1, N]`. -/
lemma card_cls_le (N a : ℕ) :
    ((Icc 1 N).filter (fun x : ℕ => x % m = a)).card ≤ N / m + 1 := by
  have hmaps : ∀ x ∈ (Icc 1 N).filter (fun x : ℕ => x % m = a), x / m ∈ range (N / m + 1) := by
    intro x hx
    have hxN : x ≤ N := (mem_Icc.mp (mem_filter.mp hx).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hxN))
  have hinj : Set.InjOn (fun x : ℕ => x / m)
      ((Icc 1 N).filter (fun x : ℕ => x % m = a) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' := (mem_filter.mp (Finset.mem_coe.mp hy)).2
    simp only at hxy
    have e1 := Nat.div_add_mod x m
    have e2 := Nat.div_add_mod y m
    rw [hxy] at e1
    omega
  have := card_le_card_of_injOn (fun x : ℕ => x / m) hmaps hinj
  simpa using this

/-- If `2y ≡ d (mod 2M)` then `y mod 2M ∈ {d/2, d/2 + M}`. -/
lemma half_fiber {M y d : ℕ} (h : 2 * y % (2 * M) = d) :
    y % (2 * M) = d / 2 ∨ y % (2 * M) = d / 2 + M := by
  rw [Nat.mul_mod_mul_left] at h
  have h1 : y % (M * 2) = y % M + M * (y / M % 2) := Nat.mod_mul
  rw [mul_comm M 2] at h1
  have h2 : y / M % 2 = 0 ∨ y / M % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rcases h2 with h2 | h2
  · left; rw [h1, h2]; omega
  · right; rw [h1, h2]; omega

/-- Fibre of the doubling map inside `[1,N]`. -/
lemma card_dfiber_le {M : ℕ} (N d : ℕ) :
    ((Icc 1 N).filter (fun y : ℕ => 2 * y % (2 * M) = d)).card ≤ 2 * (N / (2 * M) + 1) := by
  have hsub : (Icc 1 N).filter (fun y : ℕ => 2 * y % (2 * M) = d) ⊆
      (Icc 1 N).filter (fun y : ℕ => y % (2 * M) = d / 2) ∪
      (Icc 1 N).filter (fun y : ℕ => y % (2 * M) = d / 2 + M) := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
    rcases half_fiber hy2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hy1, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy1, h⟩)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ (N / (2 * M) + 1) + (N / (2 * M) + 1) :=
        Nat.add_le_add (card_cls_le N _) (card_cls_le N _)
    _ = _ := by ring

/-- Fibre of the doubling map on residues. -/
lemma card_dfiber_res_le {M : ℕ} (d : ℕ) :
    ((range (2 * M)).filter (fun r : ℕ => 2 * r % (2 * M) = d)).card ≤ 2 := by
  have hsub : (range (2 * M)).filter (fun r : ℕ => 2 * r % (2 * M) = d) ⊆ {d / 2, d / 2 + M} := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
    have hr1' := mem_range.mp hr1
    have := half_fiber hr2
    rw [Nat.mod_eq_of_lt hr1'] at this
    simpa using this
  exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))

/-- `4 s₀` residues contain exactly `s₀` in each class modulo `4`. -/
lemma card_mod4 (s0 k : ℕ) (hk : k < 4) :
    ((range (4 * s0)).filter (fun d : ℕ => d % 4 = k)).card = s0 := by
  have := card_residue_class (q := 4) (o := s0) (by norm_num) k
  rwa [Nat.mod_eq_of_lt hk] at this

end WSp2l
