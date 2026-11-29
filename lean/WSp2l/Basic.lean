import Mathlib

/-!
# Two-colour modular weak Schur numbers: definitions and basic facts

`WSF m l S` says that the finite set `S ⊆ ℕ` is *weakly `l`-sum-free modulo `m`*: there are no
`l` pairwise distinct elements `x₁, …, x_l ∈ S` and a further element `y ∈ S` distinct from all of
them with `x₁ + ⋯ + x_l ≡ y (mod m)`.  We encode the `l` elements as a `Finset` `X ⊆ S` of
cardinality `l` and `y ∈ S \ X`.

`Feasible m l n` says that `{1, …, n}` splits into two such sets (two colours).
`WS m l n` is the statement that `n` is the largest feasible `n`.
-/

open Finset

namespace WSp2l

/-- `S` is weakly `l`-sum-free modulo `m`. -/
def WSF (m l : ℕ) (S : Finset ℕ) : Prop :=
  ∀ X ⊆ S, X.card = l → ∀ y ∈ S, y ∉ X → ¬ (∑ x ∈ X, x ≡ y [MOD m])

/-- `{1,…,n}` can be split into two weakly `l`-sum-free sets modulo `m`. -/
def Feasible (m l n : ℕ) : Prop :=
  ∃ A B : Finset ℕ, A ∪ B = Icc 1 n ∧ Disjoint A B ∧ WSF m l A ∧ WSF m l B

/-- `n` is the two-colour modular weak Schur number `WS_m(2,l)`. -/
def IsWS (m l n : ℕ) : Prop := IsGreatest {k | Feasible m l k} n

variable {m l : ℕ}

/-- Weak sum-freeness passes to subsets. -/
lemma WSF.mono {S T : Finset ℕ} (h : WSF m l T) (hST : S ⊆ T) : WSF m l S :=
  fun X hX hc y hy hyX => h X (hX.trans hST) hc y (hST hy) hyX

/-- Feasibility is downward closed in `n`. -/
lemma Feasible.mono {n n' : ℕ} (h : Feasible m l n) (hn : n' ≤ n) : Feasible m l n' := by
  obtain ⟨A, B, hU, hD, hA, hB⟩ := h
  refine ⟨A ∩ Icc 1 n', B ∩ Icc 1 n', ?_, ?_, ?_, ?_⟩
  · rw [← union_inter_distrib_right, hU]
    exact inter_eq_right.mpr (Icc_subset_Icc le_rfl hn)
  · exact (hD.mono inter_subset_left inter_subset_left)
  · exact hA.mono inter_subset_left
  · exact hB.mono inter_subset_left

/-- If `n` is infeasible then so is every larger number. -/
lemma not_feasible_of_le {n n' : ℕ} (h : ¬ Feasible m l n) (hn : n ≤ n') : ¬ Feasible m l n' :=
  fun h' => h (h'.mono hn)

/-- Criterion for sets with `l+2` elements: `T` is weakly `l`-sum-free modulo `m` iff for all
distinct `x y ∈ T`, `∑ T ≢ 2y + x (mod m)`. -/
lemma wsf_iff_of_card_eq_add_two {T : Finset ℕ} (hT : T.card = l + 2) :
    WSF m l T ↔ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ (∑ t ∈ T, t ≡ 2 * y + x [MOD m]) := by
  classical
  constructor
  · intro h x hx y hy hxy hmod
    have hsub : ({x, y} : Finset ℕ) ⊆ T := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hx
      · rw [mem_singleton.mp hz]; exact hy
    have hcard2 : ({x, y} : Finset ℕ).card = 2 := card_pair hxy
    have hXc : (T \ {x, y}).card = l := by
      rw [card_sdiff_of_subset hsub, hT, hcard2]; omega
    have hsum : ∑ t ∈ T \ {x, y}, t + ∑ t ∈ ({x, y} : Finset ℕ), t = ∑ t ∈ T, t :=
      sum_sdiff hsub
    rw [sum_pair hxy] at hsum
    refine h (T \ {x, y}) sdiff_subset hXc y hy ?_ ?_
    · simp
    · have h1 : ∑ t ∈ T \ {x, y}, t + (x + y) ≡ y + (x + y) [MOD m] := by
        have : ∑ t ∈ T \ {x, y}, t + (x + y) = ∑ t ∈ T, t := by rw [← hsum]
        rw [this]
        have e : y + (x + y) = 2 * y + x := by ring
        rw [e]; exact hmod
      exact Nat.ModEq.add_right_cancel' (x + y) h1
  · intro h X hX hXc y hy hyX hmod
    have hcard : (T \ X).card = 2 := by
      rw [card_sdiff_of_subset hX, hT, hXc]; omega
    obtain ⟨a, b, hab, hTX⟩ := card_eq_two.mp hcard
    have hya : y ∈ T \ X := mem_sdiff.mpr ⟨hy, hyX⟩
    rw [hTX] at hya
    have hsum : ∑ t ∈ X, t + ∑ t ∈ T \ X, t = ∑ t ∈ T, t := by
      rw [add_comm]; exact sum_sdiff hX
    rw [hTX, sum_pair hab] at hsum
    rcases mem_insert.mp hya with rfl | hyb
    · -- y = a, other element b
      have hbT : b ∈ T := (mem_sdiff.mp (hTX ▸ (mem_insert_of_mem (mem_singleton_self b)) :
          b ∈ T \ X)).1
      apply h b hbT y hy (Ne.symm hab)
      have : ∑ t ∈ T, t = ∑ t ∈ X, t + (y + b) := hsum.symm
      rw [this]
      have e : 2 * y + b = y + (y + b) := by ring
      rw [e]
      exact Nat.ModEq.add_right _ hmod
    · have hyb' := mem_singleton.mp hyb
      subst hyb'
      have haT : a ∈ T := (mem_sdiff.mp (hTX ▸ (mem_insert_self a {y}) : a ∈ T \ X)).1
      apply h a haT y hy hab
      have : ∑ t ∈ T, t = ∑ t ∈ X, t + (a + y) := hsum.symm
      rw [this]
      have e : 2 * y + a = y + (a + y) := by ring
      rw [e]
      exact Nat.ModEq.add_right _ hmod

/-- Criterion for sets with `l+1` elements. -/
lemma wsf_iff_of_card_eq_add_one {U : Finset ℕ} (hU : U.card = l + 1) :
    WSF m l U ↔ ∀ y ∈ U, ¬ (∑ t ∈ U, t ≡ 2 * y [MOD m]) := by
  classical
  constructor
  · intro h y hy hmod
    have hsub : ({y} : Finset ℕ) ⊆ U := by simpa using hy
    have hXc : (U \ {y}).card = l := by
      rw [card_sdiff_of_subset hsub, hU]; simp
    have hsum : ∑ t ∈ U \ {y}, t + ∑ t ∈ ({y} : Finset ℕ), t = ∑ t ∈ U, t := sum_sdiff hsub
    rw [sum_singleton] at hsum
    refine h (U \ {y}) sdiff_subset hXc y hy (by simp) ?_
    have h1 : ∑ t ∈ U \ {y}, t + y ≡ y + y [MOD m] := by
      rw [hsum]; have e : y + y = 2 * y := by ring
      rw [e]; exact hmod
    exact Nat.ModEq.add_right_cancel' y h1
  · intro h X hX hXc y hy hyX hmod
    have hsub : X ∪ {y} ⊆ U := union_subset hX (by simpa using hy)
    have hcardU : (X ∪ {y}).card = l + 1 := by
      rw [card_union_of_disjoint (by simpa using hyX)]; simp [hXc]
    have heq : X ∪ {y} = U := eq_of_subset_of_card_le hsub (by rw [hcardU, hU])
    have hsum : ∑ t ∈ U, t = ∑ t ∈ X, t + y := by
      rw [← heq, sum_union (by simpa using hyX), sum_singleton]
    apply h y hy
    rw [hsum]
    have e : 2 * y = y + y := by ring
    rw [e]
    exact Nat.ModEq.add_right _ hmod

end WSp2l
