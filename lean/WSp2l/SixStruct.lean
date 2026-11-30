import Mathlib
import WSp2l.Basic
import WSp2l.Parity
import WSp2l.Reduction
import WSp2l.PLTwo
import WSp2l.SixCls
import WSp2l.SixBridge

/-!
# Modulus 6: structure of weakly `ℓ`-sum-free sets with `ℓ+2` elements
-/

open Finset

namespace WSp2l

set_option synthInstance.maxSize 4096

/-- **Support lemma.**  A free class pattern with `ℓ+2` elements meets at most three classes mod 6. -/
lemma support_le_three_aux :
    ∀ t0 < 3, ∀ t1 < 3, ∀ t2 < 3, ∀ t3 < 3, ∀ t4 < 3, ∀ t5 < 3, ∀ σ < 6,
      free2P 6 (pat6 t0 t1 t2 t3 t4 t5) σ →
      (if 1 ≤ t0 then 1 else 0) + (if 1 ≤ t1 then 1 else 0) + (if 1 ≤ t2 then 1 else 0)
        + (if 1 ≤ t3 then 1 else 0) + (if 1 ≤ t4 then 1 else 0) + (if 1 ≤ t5 then 1 else 0) ≤ 3 := by
  decide

lemma ind_min_two (v p : ℕ) (h : (v = 0 ∧ p = 0) ∨ (1 ≤ v ∧ p = 1)) :
    (if 1 ≤ min v 2 then 1 else 0) = p := by
  split_ifs <;> omega

/-- **Support lemma, `p`-form.**  A free class pattern with `ℓ+2` elements meets at most three
classes mod 6.  (`p r` is the indicator of `v r ≥ 1`.) -/
lemma support_le_three {v : ℕ → ℕ} {σ : ℕ} (h : free2P 6 v σ) {p0 p1 p2 p3 p4 p5 : ℕ}
    (h0 : (v 0 = 0 ∧ p0 = 0) ∨ (1 ≤ v 0 ∧ p0 = 1)) (h1 : (v 1 = 0 ∧ p1 = 0) ∨ (1 ≤ v 1 ∧ p1 = 1))
    (h2 : (v 2 = 0 ∧ p2 = 0) ∨ (1 ≤ v 2 ∧ p2 = 1)) (h3 : (v 3 = 0 ∧ p3 = 0) ∨ (1 ≤ v 3 ∧ p3 = 1))
    (h4 : (v 4 = 0 ∧ p4 = 0) ∨ (1 ≤ v 4 ∧ p4 = 1)) (h5 : (v 5 = 0 ∧ p5 = 0) ∨ (1 ≤ v 5 ∧ p5 = 1)) :
    p0 + p1 + p2 + p3 + p4 + p5 ≤ 3 := by
  have hc : free2P 6 (pat6 (min (v 0) 2) (min (v 1) 2) (min (v 2) 2) (min (v 3) 2) (min (v 4) 2)
      (min (v 5) 2)) (σ % 6) := by
    refine (free2P_congr (v := v) (σ := σ) ?_ (Nat.mod_mod σ 6).symm).mp h
    intro r hr
    interval_cases r <;> simp [pat6]
  have := support_le_three_aux _ (by omega) _ (by omega) _ (by omega) _ (by omega) _ (by omega)
    _ (by omega) (σ % 6) (Nat.mod_lt _ (by norm_num)) hc
  rw [ind_min_two _ _ h0, ind_min_two _ _ h1, ind_min_two _ _ h2, ind_min_two _ _ h3,
    ind_min_two _ _ h4, ind_min_two _ _ h5] at this
  exact this

/-- In `[1,2ℓ+4]` a weakly `ℓ`-sum-free set (modulus `6`, `ℓ ≥ 36`) has at most `ℓ+2` elements. -/
lemma card_le_l2 {l : ℕ} (hl : 36 ≤ l) {X : Finset ℕ} (hX : X ⊆ Icc 1 (2 * l + 4))
    (hW : WSF 6 l X) : X.card ≤ l + 2 := by
  by_contra hcon
  push Not at hcon
  have hPL := pl_two_mod_four (m := 6) (l := l) (by norm_num) (by omega)
  have hK : 2 * (l / 2) ≤ l := by omega
  have hXI : X ⊆ Icc 1 (2 * l + 5) := hX.trans (Icc_subset_Icc le_rfl (by omega))
  have hodd := all_odd_of_big hPL hK hXI hW (by omega)
  have hsub : X ⊆ (Icc 1 (2 * (l + 2))).filter (fun x : ℕ => x % 2 = 1) := fun x hx =>
    mem_filter.mpr ⟨by have := hX hx; rw [show 2 * (l + 2) = 2 * l + 4 by ring]; exact this,
      hodd x hx⟩
  have := card_le_card hsub
  rw [card_odds] at this
  omega

end WSp2l
