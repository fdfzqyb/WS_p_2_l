import Mathlib
import WSp2l.SixCls
import WSp2l.SixCheck
import WSp2l.SixBridge
import WSp2l.SixStruct

/-!
# Modulus 6: necessity (infeasibility) at the level of class vectors
-/

open Finset

namespace WSp2l

lemma dd_0 (i k : ℕ) : dd i k 0 = (2 * i + k) / 6 := by
  have : 2 * i + k + 6 - 6 = 2 * i + k := by omega
  simp [dd, this]
lemma dd_1 (i k : ℕ) : dd i k 1 = (2 * i + k + 5) / 6 := by
  have : 2 * i + k + 6 - 1 = 2 * i + k + 5 := by omega
  simp [dd, this]
lemma dd_2 (i k : ℕ) : dd i k 2 = (2 * i + k + 4) / 6 := by
  have : 2 * i + k + 6 - 2 = 2 * i + k + 4 := by omega
  simp [dd, this]
lemma dd_3 (i k : ℕ) : dd i k 3 = (2 * i + k + 3) / 6 := by
  have : 2 * i + k + 6 - 3 = 2 * i + k + 3 := by omega
  simp [dd, this]
lemma dd_4 (i k : ℕ) : dd i k 4 = (2 * i + k + 2) / 6 := by
  have : 2 * i + k + 6 - 4 = 2 * i + k + 2 := by omega
  simp [dd, this]
lemma dd_5 (i k : ℕ) : dd i k 5 = (2 * i + k + 1) / 6 := by
  have : 2 * i + k + 6 - 5 = 2 * i + k + 1 := by omega
  simp [dd, this]

/-- The class of `A`: flags and residues agree with the model `j = 2`. -/
lemma cls_flagsA {j d a p e : ℕ} (hj : 2 ≤ j)
    (h : (a = 0 ∧ p = 0 ∧ e = 0) ∨ (1 ≤ a ∧ p = 1 ∧ a + e = 6 * j + d ∧ e ≤ 3)) :
    (1 ≤ a ↔ 1 ≤ p * (12 + d - e)) ∧ (2 ≤ a ↔ 2 ≤ p * (12 + d - e)) ∧
      a % 6 = (p * (12 + d - e)) % 6 := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · subst h1 h2 h3; simp
  · subst h2; simp only [one_mul]; omega

/-- The class of `B = [1,n] ∖ A`. -/
lemma cls_flagsB {j d a b p e : ℕ} (hj : 2 ≤ j) (hab : a + b = 6 * j + d)
    (h : (a = 0 ∧ p = 0 ∧ e = 0) ∨ (1 ≤ a ∧ p = 1 ∧ a + e = 6 * j + d ∧ e ≤ 3)) :
    (1 ≤ b ↔ 1 ≤ (if p = 1 then e else 12 + d)) ∧ (2 ≤ b ↔ 2 ≤ (if p = 1 then e else 12 + d)) ∧
      b % 6 = (if p = 1 then e else 12 + d) % 6 := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · subst h1 h2 h3; simp only [zero_ne_one, ite_false]; omega
  · subst h2; simp only [ite_true]; omega

set_option maxHeartbeats 4000000 in
/-- The arithmetic of the capacity argument (`J = 6 j`): with at most three used classes and
`∑ a = ℓ+2`, exactly three classes are used, each is missing at most three elements, and the sizes
add up. -/
lemma six_arith {J i k : ℕ} (hJ : 12 ≤ J) (hi : i < 18) (hk : k = 3 ∨ k = 4)
    {a0 a1 a2 a3 a4 a5 p0 p1 p2 p3 p4 p5 e0 e1 e2 e3 e4 e5 : ℕ}
    (s0 : (a0 = 0 ∧ p0 = 0 ∧ e0 = 0) ∨ (1 ≤ a0 ∧ p0 = 1 ∧ a0 + e0 = J + dd i k 0))
    (s1 : (a1 = 0 ∧ p1 = 0 ∧ e1 = 0) ∨ (1 ≤ a1 ∧ p1 = 1 ∧ a1 + e1 = J + dd i k 1))
    (s2 : (a2 = 0 ∧ p2 = 0 ∧ e2 = 0) ∨ (1 ≤ a2 ∧ p2 = 1 ∧ a2 + e2 = J + dd i k 2))
    (s3 : (a3 = 0 ∧ p3 = 0 ∧ e3 = 0) ∨ (1 ≤ a3 ∧ p3 = 1 ∧ a3 + e3 = J + dd i k 3))
    (s4 : (a4 = 0 ∧ p4 = 0 ∧ e4 = 0) ∨ (1 ≤ a4 ∧ p4 = 1 ∧ a4 + e4 = J + dd i k 4))
    (s5 : (a5 = 0 ∧ p5 = 0 ∧ e5 = 0) ∨ (1 ≤ a5 ∧ p5 = 1 ∧ a5 + e5 = J + dd i k 5))
    (hsum : a0 + a1 + a2 + a3 + a4 + a5 = 3 * J + i + 2)
    (hsupp : p0 + p1 + p2 + p3 + p4 + p5 ≤ 3) :
    p0 + p1 + p2 + p3 + p4 + p5 = 3 ∧
    e0 < 3 * p0 + 1 ∧ e1 < 3 * p1 + 1 ∧ e2 < 3 * p2 + 1 ∧ e3 < 3 * p3 + 1 ∧ e4 < 3 * p4 + 1 ∧
      e5 < 3 * p5 + 1 ∧
    p0 * dd i k 0 + p1 * dd i k 1 + p2 * dd i k 2 + p3 * dd i k 3 + p4 * dd i k 4
      + p5 * dd i k 5 = i + 2 + (e0 + e1 + e2 + e3 + e4 + e5) := by
  simp only [dd_0, dd_1, dd_2, dd_3, dd_4, dd_5] at *
  rcases hk with rfl | rfl <;> interval_cases i <;>
  rcases s0 with ⟨h0, rfl, rfl⟩ | ⟨h0, rfl, c0⟩ <;> rcases s1 with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, c1⟩ <;>
  rcases s2 with ⟨h2, rfl, rfl⟩ | ⟨h2, rfl, c2⟩ <;> rcases s3 with ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, c3⟩ <;>
  rcases s4 with ⟨h4, rfl, rfl⟩ | ⟨h4, rfl, c4⟩ <;> rcases s5 with ⟨h5, rfl, rfl⟩ | ⟨h5, rfl, c5⟩ <;>
  simp only [zero_mul, one_mul, true_and] <;> omega

lemma state_ext {a p e c : ℕ} (s : (a = 0 ∧ p = 0 ∧ e = 0) ∨ (1 ≤ a ∧ p = 1 ∧ a + e = c))
    (he : e < 3 * p + 1) :
    (a = 0 ∧ p = 0 ∧ e = 0) ∨ (1 ≤ a ∧ p = 1 ∧ a + e = c ∧ e ≤ 3) := by
  rcases s with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h1, h2, h3, by omega⟩

lemma state_weak {a p e c : ℕ} (s : (a = 0 ∧ p = 0 ∧ e = 0) ∨ (1 ≤ a ∧ p = 1 ∧ a + e = c)) :
    (a = 0 ∧ p = 0) ∨ (1 ≤ a ∧ p = 1) := by
  rcases s with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

/-- **Necessity, vector level.**  If `A`, `B = [1,n] ∖ A` have the class counts `a`, `b`, `A` has
`ℓ+2` elements and both are free, then `i = ℓ mod 18` lies in `Fk k`. -/
theorem six_necessary {j i k : ℕ} (hj : 2 ≤ j) (hi : i < 18) (hk : k = 3 ∨ k = 4)
    {a b : ℕ → ℕ} {σA σB : ℕ}
    (hab : ∀ r < 6, a r + b r = 6 * j + dd i k r)
    (hsum : a 0 + a 1 + a 2 + a 3 + a 4 + a 5 = 18 * j + i + 2)
    (hA : free2P 6 a σA) (hσA : σA % 6 = (a 1 + 2 * a 2 + 3 * a 3 + 4 * a 4 + 5 * a 5) % 6)
    (hB4 : k = 4 → free2P 6 b σB) (hB3 : k = 3 → free1P 6 b σB)
    (hσB : σB % 6 = (b 1 + 2 * b 2 + 3 * b 3 + 4 * b 4 + 5 * b 5) % 6) : Fk k i := by
  have hk5 : k < 5 := by omega
  have hk3 : 3 ≤ k := by omega
  have le0 : a 0 ≤ 6 * j + dd i k 0 := by have := hab 0 (by norm_num); omega
  have le1 : a 1 ≤ 6 * j + dd i k 1 := by have := hab 1 (by norm_num); omega
  have le2 : a 2 ≤ 6 * j + dd i k 2 := by have := hab 2 (by norm_num); omega
  have le3 : a 3 ≤ 6 * j + dd i k 3 := by have := hab 3 (by norm_num); omega
  have le4 : a 4 ≤ 6 * j + dd i k 4 := by have := hab 4 (by norm_num); omega
  have le5 : a 5 ≤ 6 * j + dd i k 5 := by have := hab 5 (by norm_num); omega
  obtain ⟨p0, e0, s0⟩ := class_state _ _ le0
  obtain ⟨p1, e1, s1⟩ := class_state _ _ le1
  obtain ⟨p2, e2, s2⟩ := class_state _ _ le2
  obtain ⟨p3, e3, s3⟩ := class_state _ _ le3
  obtain ⟨p4, e4, s4⟩ := class_state _ _ le4
  obtain ⟨p5, e5, s5⟩ := class_state _ _ le5
  have hsupp : p0 + p1 + p2 + p3 + p4 + p5 ≤ 3 :=
    support_le_three hA (state_weak s0) (state_weak s1) (state_weak s2) (state_weak s3)
      (state_weak s4) (state_weak s5)
  obtain ⟨hp3, he0, he1, he2, he3, he4, he5, hsd⟩ :=
    six_arith (J := 6 * j) (by omega) hi hk s0 s1 s2 s3 s4 s5 (by omega) hsupp
  have hpl : ∀ r < 6, (a r = 0 ∧ pat6 p0 p1 p2 p3 p4 p5 r = 0 ∧ pat6 e0 e1 e2 e3 e4 e5 r = 0) ∨
      (1 ≤ a r ∧ pat6 p0 p1 p2 p3 p4 p5 r = 1 ∧
        a r + pat6 e0 e1 e2 e3 e4 e5 r = 6 * j + dd i k r ∧ pat6 e0 e1 e2 e3 e4 e5 r ≤ 3) := by
    intro r hr
    interval_cases r
    · exact state_ext s0 he0
    · exact state_ext s1 he1
    · exact state_ext s2 he2
    · exact state_ext s3 he3
    · exact state_ext s4 he4
    · exact state_ext s5 he5
  have hvalid : valid i k (pat6 p0 p1 p2 p3 p4 p5) (pat6 e0 e1 e2 e3 e4 e5) := by
    have fA := fun r (hr : r < 6) => cls_flagsA (d := dd i k r) hj (hpl r hr)
    have fB := fun r (hr : r < 6) => cls_flagsB (d := dd i k r) (b := b r) hj (hab r hr) (hpl r hr)
    refine ⟨?_, fun h4 => ?_, fun h3 => ?_⟩
    · refine (free2P_congr (v := a) (σ := σA) (fun r hr => ⟨(fA r hr).1, (fA r hr).2.1⟩) ?_).mp hA
      have r1 := (fA 1 (by norm_num)).2.2; have r2 := (fA 2 (by norm_num)).2.2
      have r3 := (fA 3 (by norm_num)).2.2; have r4 := (fA 4 (by norm_num)).2.2
      have r5 := (fA 5 (by norm_num)).2.2
      simp only [sig, mA]
      omega
    · refine (free2P_congr (v := b) (σ := σB) (fun r hr => ⟨(fB r hr).1, (fB r hr).2.1⟩) ?_).mp
        (hB4 h4)
      have r1 := (fB 1 (by norm_num)).2.2; have r2 := (fB 2 (by norm_num)).2.2
      have r3 := (fB 3 (by norm_num)).2.2; have r4 := (fB 4 (by norm_num)).2.2
      have r5 := (fB 5 (by norm_num)).2.2
      simp only [sig, mB]
      omega
    · refine (free1P_congr (v := b) (σ := σB) (fun r hr => (fB r hr).1) ?_).mp (hB3 h3)
      have r1 := (fB 1 (by norm_num)).2.2; have r2 := (fB 2 (by norm_num)).2.2
      have r3 := (fB 3 (by norm_num)).2.2; have r4 := (fB 4 (by norm_num)).2.2
      have r5 := (fB 5 (by norm_num)).2.2
      simp only [sig, mB]
      omega
  exact check_main i hi k hk5 hk3 p0 (by omega) p1 (by omega) p2 (by omega) p3 (by omega)
    p4 (by omega) p5 (by omega) hp3 e0 he0 e1 he1 e2 he2 e3 he3 e4 he4 e5 he5 hsd hvalid

end WSp2l
