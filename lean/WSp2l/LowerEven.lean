import Mathlib
import WSp2l.Basic
import WSp2l.OddUpper
import WSp2l.Swap
import WSp2l.OddLower

/-!
# Even modulus: lower bound `WS_m(2,ℓ) ≥ 2ℓ+2`

For `m = 2M` with `M ≥ 3` and `ℓ ≥ m²`, `{1,…,2ℓ+2}` splits into two weakly `ℓ`-sum-free sets
modulo `m`, each with `ℓ+1` elements.

Construction.  Let `P` be the set of `x ∈ [1,2ℓ+2]` that are **not** multiples of `M`.  By the swapping
lemma there is `V ⊆ P` with `|V| = ℓ+1` and `∑ V ≡ ℓ mod 2 (mod m)`; put `U = [1,2ℓ+2] ∖ V`.
* `∑ U` is odd, because `∑ U + ∑ V = (ℓ+1)(2ℓ+3) ≡ ℓ+1 (mod 2)`; since `m` is even, `∑ U ≢ 2y`.
* If `ℓ` is odd, `∑ V` is odd and again `∑ V ≢ 2y`; if `ℓ` is even, `∑ V ≡ 0`, and `2y ≡ 0 (mod 2M)`
  forces `M ∣ y`, which is impossible for `y ∈ V ⊆ P`.
-/

open Finset

namespace WSp2l

variable {m l : ℕ}

lemma icc_eq_ioc (n : ℕ) : Icc 1 n = Ioc 0 n := by
  ext x; simp only [mem_Icc, mem_Ioc]; omega

lemma card_not_dvd (n M : ℕ) : ((Icc 1 n).filter (fun x : ℕ => ¬ M ∣ x)).card = n - n / M := by
  have h := card_filter_add_card_filter_not (s := Icc 1 n) (fun x : ℕ => M ∣ x)
  rw [icc_eq_ioc] at h ⊢
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h
  simp only [Nat.card_Ioc, Nat.sub_zero] at h
  omega

/-- A number congruent to `k` modulo `m = 2M` (`0 < k < M`) is not a multiple of `M`. -/
lemma not_dvd_of_cast_eq {M x k : ℕ} (hmM : m = 2 * M) (hk1 : 0 < k) (hkM : k < M)
    (h : (x : ZMod m) = (k : ZMod m)) : ¬ M ∣ x := by
  intro hdvd
  have h1 : x ≡ k [MOD m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  have h2 : x ≡ k [MOD M] := Nat.ModEq.of_dvd ⟨2, by rw [hmM]; ring⟩ h1
  unfold Nat.ModEq at h2
  rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.mod_eq_of_lt hkM] at h2
  omega

theorem feasible_even [NeZero m] {M : ℕ} (hmM : m = 2 * M) (hM3 : 3 ≤ M) (hl : m ^ 2 ≤ l) :
    Feasible m l (2 * l + 2) := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm6 : 6 ≤ m := by omega
  have h2m : 2 ∣ m := ⟨M, hmM⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * l + 2 := ⟨_, rfl⟩
  rw [← hn]
  obtain ⟨P, hP⟩ : ∃ P, P = (Icc 1 n).filter (fun x : ℕ => ¬ M ∣ x) := ⟨_, rfl⟩
  have hPmem : ∀ x, x ∈ P ↔ x ∈ Icc 1 n ∧ ¬ M ∣ x := fun x => by rw [hP, mem_filter]
  let cls : ZMod m → Finset ℕ := fun a => (Icc 1 n).filter (fun x : ℕ => (x : ZMod m) = a)
  have hcls_lo : ∀ a, n / m - 1 ≤ (cls a).card := fun a => card_residue_class_ge n a
  have hcls_mem : ∀ a x, x ∈ cls a ↔ x ∈ Icc 1 n ∧ (x : ZMod m) = a := fun a x => mem_filter
  have hnm : m ≤ n / m := by
    rw [Nat.le_div_iff_mul_le hm]; nlinarith
  obtain ⟨E, hEsub, hEc⟩ := exists_subset_card_eq (s := cls 1) (n := m - 1)
    (by have := hcls_lo 1; omega)
  obtain ⟨F, hFsub, hFc⟩ := exists_subset_card_eq (s := cls (1 + 1)) (n := m - 1)
    (by have := hcls_lo (1 + 1); omega)
  have hEr : ∀ x ∈ E, (x : ZMod m) = 1 := fun x hx => ((hcls_mem 1 x).mp (hEsub hx)).2
  have hFr : ∀ x ∈ F, (x : ZMod m) = 1 + 1 := fun x hx => ((hcls_mem (1 + 1) x).mp (hFsub hx)).2
  have hEP : E ⊆ P := by
    intro x hx
    rw [hPmem]
    refine ⟨((hcls_mem 1 x).mp (hEsub hx)).1, ?_⟩
    refine not_dvd_of_cast_eq (k := 1) hmM (by norm_num) (by omega) ?_
    rw [hEr x hx]; simp
  have hFP : F ⊆ P := by
    intro x hx
    rw [hPmem]
    refine ⟨((hcls_mem (1 + 1) x).mp (hFsub hx)).1, ?_⟩
    refine not_dvd_of_cast_eq (k := 2) hmM (by norm_num) (by omega) ?_
    rw [hFr x hx]; norm_num
  -- size of the pool
  have hPcard : P.card = n - n / M := by rw [hP]; exact card_not_dvd n M
  have hnM : n / M ≤ n / 3 := Nat.div_le_div_left hM3 (by norm_num)
  have hl6 : 6 * m ≤ l := by nlinarith
  have hPc : l + 1 + (m - 1) ≤ P.card := by
    rw [hPcard]; omega
  obtain ⟨V, hVP, hVc, hVs⟩ := exists_sum_subset hEP hFP hEc hFc hEr hFr (w := l + 1)
    (by omega) hPc (((l % 2 : ℕ) : ZMod m))
  have hVmem : ∀ x ∈ V, x ∈ Icc 1 n ∧ ¬ M ∣ x := fun x hx => (hPmem x).mp (hVP hx)
  have hVsub : V ⊆ Icc 1 n := fun x hx => (hVmem x hx).1
  obtain ⟨U, hU⟩ : ∃ U, U = Icc 1 n \ V := ⟨_, rfl⟩
  have hUc : U.card = l + 1 := by
    rw [hU, card_sdiff_of_subset hVsub, hVc]; simp; omega
  have htot : ∑ x ∈ Icc 1 n, x = (l + 1) * (2 * l + 3) := by
    have : (∑ x ∈ Icc 1 n, x) * 2 = ((l + 1) * (2 * l + 3)) * 2 := by
      rw [sum_Icc_id, hn]; ring
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) this
  have hsplit : ∑ x ∈ U, x + ∑ x ∈ V, x = (l + 1) * (2 * l + 3) := by
    rw [← htot, hU]; exact sum_sdiff hVsub
  have hVmod : ∑ x ∈ V, x ≡ l % 2 [MOD m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hVs
  have hV2 : (∑ x ∈ V, x) % 2 = l % 2 := by
    have := Nat.ModEq.of_dvd h2m hVmod
    unfold Nat.ModEq at this
    omega
  have hprod : (l + 1) * (2 * l + 3) = 2 * (l * l) + 5 * l + 3 := by ring
  have hU2 : (∑ x ∈ U, x) % 2 = 1 := by omega
  refine ⟨U, V, ?_, ?_, ?_, ?_⟩
  · rw [hU]; exact sdiff_union_of_subset hVsub
  · rw [hU]; exact Finset.sdiff_disjoint
  · rw [wsf_iff_of_card_eq_add_one hUc]
    intro y hy hmod
    have := Nat.ModEq.of_dvd h2m hmod
    unfold Nat.ModEq at this
    omega
  · rw [wsf_iff_of_card_eq_add_one hVc]
    intro y hy hmod
    rcases Nat.mod_two_eq_zero_or_one l with hl2 | hl2
    · -- `ℓ` even: `∑ V ≡ 0`, so `2y ≡ 0 (mod 2M)`, i.e. `M ∣ y`
      have h0 : ∑ x ∈ V, x ≡ 0 [MOD m] := by rw [hl2] at hVmod; simpa using hVmod
      have h1 : 2 * y ≡ 0 [MOD m] := hmod.symm.trans h0
      have h2 : m ∣ 2 * y := (Nat.modEq_zero_iff_dvd).mp h1
      rw [hmM] at h2
      exact (hVmem y hy).2 (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2)
    · -- `ℓ` odd: `∑ V` is odd
      have := Nat.ModEq.of_dvd h2m hmod
      unfold Nat.ModEq at this
      omega

end WSp2l
