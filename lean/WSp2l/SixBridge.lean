import Mathlib
import WSp2l.SixCls
import WSp2l.SixCheck

/-!
# Modulus 6: from real class counts to the finite model
-/

open Finset

namespace WSp2l

lemma pat6_eq (v : ℕ → ℕ) (r : ℕ) (hr : r < 6) :
    pat6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) r = v r := by
  interval_cases r <;> simp [pat6]

lemma free2P_congr {v w : ℕ → ℕ} {σ τ : ℕ}
    (hf : ∀ r < 6, (1 ≤ v r ↔ 1 ≤ w r) ∧ (2 ≤ v r ↔ 2 ≤ w r)) (hs : σ % 6 = τ % 6) :
    free2P 6 v σ ↔ free2P 6 w τ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha b hb hab h3 h4 => ?_, fun a ha h3 => ?_⟩
    · rw [← hs]; exact h1 a ha b hb hab ((hf a ha).1.mpr h3) ((hf b hb).1.mpr h4)
    · rw [← hs]; exact h2 a ha ((hf a ha).2.mpr h3)
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha b hb hab h3 h4 => ?_, fun a ha h3 => ?_⟩
    · rw [hs]; exact h1 a ha b hb hab ((hf a ha).1.mp h3) ((hf b hb).1.mp h4)
    · rw [hs]; exact h2 a ha ((hf a ha).2.mp h3)

lemma free1P_congr {v w : ℕ → ℕ} {σ τ : ℕ}
    (hf : ∀ r < 6, (1 ≤ v r ↔ 1 ≤ w r)) (hs : σ % 6 = τ % 6) :
    free1P 6 v σ ↔ free1P 6 w τ := by
  constructor
  · intro h a ha h3
    rw [← hs]; exact h a ha ((hf a ha).mpr h3)
  · intro h a ha h3
    rw [hs]; exact h a ha ((hf a ha).mp h3)

lemma class_state (a c : ℕ) (hac : a ≤ c) :
    ∃ p e : ℕ, (a = 0 ∧ p = 0 ∧ e = 0) ∨ (1 ≤ a ∧ p = 1 ∧ a + e = c) := by
  rcases Nat.eq_zero_or_pos a with h | h
  · exact ⟨0, 0, Or.inl ⟨h, rfl, rfl⟩⟩
  · exact ⟨1, c - a, Or.inr ⟨h, rfl, by omega⟩⟩

/-- `valid` only depends on `p`, `e` at the classes `0,…,5`. -/
lemma valid_congr {i k : ℕ} {p e p' e' : ℕ → ℕ} (hp : ∀ r < 6, p r = p' r)
    (he : ∀ r < 6, e r = e' r) : valid i k p e ↔ valid i k p' e' := by
  have hA : ∀ r < 6, mA i k p e r = mA i k p' e' r := fun r hr => by
    simp only [mA, hp r hr, he r hr]
  have hB : ∀ r < 6, mB i k p e r = mB i k p' e' r := fun r hr => by
    simp only [mB, hp r hr, he r hr]
  have hsA : sig (mA i k p e) = sig (mA i k p' e') := by
    simp only [sig, hA 1 (by norm_num), hA 2 (by norm_num), hA 3 (by norm_num),
      hA 4 (by norm_num), hA 5 (by norm_num)]
  have hsB : sig (mB i k p e) = sig (mB i k p' e') := by
    simp only [sig, hB 1 (by norm_num), hB 2 (by norm_num), hB 3 (by norm_num),
      hB 4 (by norm_num), hB 5 (by norm_num)]
  unfold valid
  rw [hsA, hsB]
  have f2A : free2P 6 (mA i k p e) (sig (mA i k p' e')) ↔ free2P 6 (mA i k p' e') (sig (mA i k p' e')) :=
    free2P_congr (fun r hr => by rw [hA r hr]; exact ⟨Iff.rfl, Iff.rfl⟩) rfl
  have f2B : free2P 6 (mB i k p e) (sig (mB i k p' e')) ↔ free2P 6 (mB i k p' e') (sig (mB i k p' e')) :=
    free2P_congr (fun r hr => by rw [hB r hr]; exact ⟨Iff.rfl, Iff.rfl⟩) rfl
  have f1B : free1P 6 (mB i k p e) (sig (mB i k p' e')) ↔ free1P 6 (mB i k p' e') (sig (mB i k p' e')) :=
    free1P_congr (fun r hr => by rw [hB r hr]) rfl
  rw [f2A, f2B, f1B]

end WSp2l
