import Mathlib
import WSp2l.Basic
import WSp2l.Parity
import WSp2l.PLSat
import WSp2l.PLRes
import WSp2l.PLCount
import WSp2l.PLTwoSupp

/-!
# The parity lemma for `m ≡ 2 (mod 4)`

For `m = 2M` with `M` **odd**, the doubling map `r ↦ 2r mod m` is *injective* on residues of a given
parity (it is 2-to-1 when `M` is even).  This makes the parity lemma far easier than for `4 ∣ m`:

* `P` (residues of the elements of `X`) injects into the `M` even residues, so `|P| ≤ M`;
* the unblocked classes `P_ok` inject into the even residues *outside* `W`, so `|P_ok| ≤ M - |W|`,
  and `|P_ok| ≤ |P| = |W|`; hence `2 |P_ok| ≤ M`, i.e. `2 |P_ok| ≤ M - 1` since `M` is odd;
* `|X| ≤ |W| + c |P_ok| ≤ M + c (M-1)/2 ≤ ℓ/2` for `ℓ ≥ m²`.

`pl_two_mod_four : m % 4 = 2 → m (m+6) ≤ 4ℓ → PL m ℓ (ℓ / 2)` (see `PLTwoSupp.lean`; the older
`pl_two_mod_four_sq` needs `m ^ 2 ≤ ℓ`).
-/

open Finset

namespace WSp2l

variable {m σ M : ℕ} {T : Finset ℕ}

lemma plW_even2 (h2 : 2 ∣ m) (hm : 0 < m) {w : ℕ} (h : w ∈ plW m σ T) : w % 2 = 0 := by
  obtain ⟨r, hr, rfl⟩ := mem_plW.mp h
  have hrp := plP_par h2 hr
  have h' := Nat.ModEq.of_dvd h2 (tauR_add hm σ r)
  unfold Nat.ModEq at h'
  omega

/-- For odd `M`, doubling is injective on residues mod `2M` of a given parity. -/
lemma two_mul_mod_inj {r r' : ℕ} (hmM : m = 2 * M) (hModd : M % 2 = 1) (hr : r < m) (hr' : r' < m)
    (hpar : r % 2 = r' % 2) (h : 2 * r % m = 2 * r' % m) : r = r' := by
  subst hmM
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h
  have h1 : r % M = r' % M := by omega
  have h2 : r ≡ r' [MOD 2] := hpar
  have hcop : Nat.Coprime M 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hModd
  have h3 : r ≡ r' [MOD M * 2] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
  unfold Nat.ModEq at h3
  rw [mul_comm M 2] at h3
  rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h3

lemma card_evens_lt (hmM : m = 2 * M) :
    ((range m).filter (fun d : ℕ => d % 2 = 0)).card = M := by
  have := card_residue_class (q := 2) (o := M) (by norm_num) 0
  subst hmM
  simpa using this

/-- The counting core of the parity lemma for `m ≡ 2 (mod 4)`. -/
theorem pl_two_core {l : ℕ} (hmM : m = 2 * M) (hModd : M % 2 = 1) (hl : m ^ 2 ≤ l)
    (hT : T ⊆ Icc 1 (2 * l + 5)) (hcrit : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ (σ ≡ 2 * y + x [MOD m])) :
    (plX σ T).card ≤ l / 2 := by
  have hm0 : 0 < m := by omega
  have h2 : 2 ∣ m := ⟨M, hmM⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = (2 * l + 5) / m + 1 := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p, p = (plW m σ T).card := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = (plPok m σ T).card := ⟨_, rfl⟩
  have hEv := card_evens_lt (m := m) hmM
  -- `X` is covered by the blocked part and the `X`-part of the unblocked elements
  have hX : (plX σ T).card ≤ p + c * q := by
    have h1 := card_T1_le hm0 hcrit
    have h2' := card_T2_le (m := m) (σ := σ) hT
    have hX' := card_X_le (m := m) (σ := σ) (T := T)
    rw [← hcdef, ← hqdef] at h2'
    rw [← hpdef] at h1
    omega
  -- `P` injects into the even residues
  have hPM : (plP m σ T).card ≤ M := by
    rw [← hEv]
    refine card_le_card_of_injOn (fun r => 2 * r % m) ?_ ?_
    · intro r hr
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm0), ?_⟩
      rw [Nat.mod_mod_of_dvd _ h2]; omega
    · intro r hr r' hr' h
      exact two_mul_mod_inj hmM hModd (plP_lt hm0 hr) (plP_lt hm0 hr')
        ((plP_par h2 hr).trans (plP_par h2 hr').symm) h
  have hpP : p = (plP m σ T).card := by rw [hpdef, card_plW hm0]
  -- `P_ok` injects into the even residues outside `W`
  have hWsub : plW m σ T ⊆ (range m).filter (fun d : ℕ => d % 2 = 0) := fun w hw =>
    mem_filter.mpr ⟨mem_range.mpr (plW_lt hm0 hw), plW_even2 h2 hm0 hw⟩
  have hqM : q ≤ M - p := by
    have hcard : q ≤ (((range m).filter (fun d : ℕ => d % 2 = 0)) \ plW m σ T).card := by
      rw [hqdef]
      refine card_le_card_of_injOn (fun r => 2 * r % m) ?_ ?_
      · intro r hr
        obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm0), ?_⟩, hr2⟩
        rw [Nat.mod_mod_of_dvd _ h2]; omega
      · intro r hr r' hr' h
        exact two_mul_mod_inj hmM hModd (plP_lt hm0 (mem_filter.mp hr).1)
          (plP_lt hm0 (mem_filter.mp hr').1)
          ((plP_par h2 (mem_filter.mp hr).1).trans (plP_par h2 (mem_filter.mp hr').1).symm) h
    rw [card_sdiff_of_subset hWsub, hEv, ← hpdef] at hcard
    exact hcard
  have hqp : q ≤ p := by
    have := card_Pok_le_W (σ := σ) (T := T) hm0
    rw [← hqdef, ← hpdef] at this
    exact this
  have h2q : 2 * q + 1 ≤ M := by omega
  -- constants
  have hcm : c * m = 2 * (c * M) := by rw [hmM]; ring
  have hK1 : c * m ≤ 2 * l + 5 + m := by
    have := Nat.div_mul_le_self (2 * l + 5) m
    rw [hcdef, add_mul, one_mul]; omega
  have hK3 : 2 * l + 5 < c * m := by
    have := Nat.lt_mul_div_succ (2 * l + 5) hm0
    rw [hcdef, mul_comm ((2 * l + 5) / m + 1) m]; exact this
  have hcM : c * M ≤ l + M + 2 := by omega
  have hlM : 4 * M ^ 2 ≤ l := by
    have e : m ^ 2 = 4 * M ^ 2 := by rw [hmM]; ring
    omega
  have hc : 3 * M + 2 ≤ c := by
    by_contra hcon
    push Not at hcon
    have h1 : c * M ≤ (3 * M + 1) * M := Nat.mul_le_mul_right M (by omega)
    have h1' : (3 * M + 1) * M = 3 * M ^ 2 + M := by ring
    have hM1 : 1 ≤ M := by omega
    have hMM : M ≤ M ^ 2 := by nlinarith
    omega
  have h3 : c * (2 * q + 1) ≤ c * M := Nat.mul_le_mul_left c h2q
  have h3' : c * (2 * q + 1) = 2 * (c * q) + c := by ring
  have hpM' : p ≤ M := by omega
  omega

/-- The parity lemma for `m ≡ 2 (mod 4)` in the range `ℓ ≥ m²` (older, lossier counting proof). -/
theorem pl_two_mod_four_sq {m l : ℕ} (hm4 : m % 4 = 2) (hl : m ^ 2 ≤ l) : PL m l (l / 2) := by
  intro T hT hc hW
  obtain ⟨M, hmM, hModd⟩ : ∃ M, m = 2 * M ∧ M % 2 = 1 := ⟨m / 2, by omega, by omega⟩
  have hcrit := (wsf_iff_of_card_eq_add_two hc).mp hW
  have core := pl_two_core (σ := ∑ t ∈ T, t) hmM hModd hl hT hcrit
  constructor
  · intro h
    have : T.filter (fun x => x % 2 = 0) = plX (∑ t ∈ T, t) T := by
      unfold plX; rw [h]
    rw [this]; exact core
  · intro h
    have : T.filter (fun x => x % 2 = 1) = plX (∑ t ∈ T, t) T := by
      unfold plX; rw [h]
    rw [this]; exact core

/-- **The parity lemma for `m ≡ 2 (mod 4)`, `ℓ ≥ m(m+18)/8`.**  Proved from the support argument
with exact class sizes (`pl_two_supp`); it supersedes `pl_two_mod_four_sq`. -/
theorem pl_two_mod_four {m l : ℕ} (hm4 : m % 4 = 2) (hl : m * (m + 18) ≤ 8 * l) :
    PL m l (l / 2) := by
  intro T hT hc hW
  obtain ⟨M, hmM, hModd⟩ : ∃ M, m = 2 * M ∧ M % 2 = 1 := ⟨m / 2, by omega, by omega⟩
  subst hmM
  have hOdd : Odd M := Nat.odd_iff.mpr hModd
  have hq : M + 9 ≤ 2 * ((2 * l + 5) / (2 * M)) := by
    by_contra hcon
    push Not at hcon
    have h2q : 2 * ((2 * l + 5) / (2 * M)) ≤ M + 7 := by omega
    have hlt := Nat.lt_mul_div_succ (2 * l + 5) (show 0 < 2 * M by omega)
    have e : M * (2 * ((2 * l + 5) / (2 * M))) ≤ M * (M + 7) := Nat.mul_le_mul_left M h2q
    nlinarith
  have core := pl_two_supp hOdd hT hc hW hq
  constructor
  · intro h
    have : T.filter (fun x => x % 2 = 0) = T.filter (fun x => x % 2 = (∑ t ∈ T, t) % 2) := by
      rw [h]
    rw [this]; exact core
  · intro h
    have : T.filter (fun x => x % 2 = 1) = T.filter (fun x => x % 2 = (∑ t ∈ T, t) % 2) := by
      rw [h]
    rw [this]; exact core

end WSp2l
