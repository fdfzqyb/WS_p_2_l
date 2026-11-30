import Mathlib
import WSp2l.Basic
import WSp2l.Parity
import WSp2l.PLSat
import WSp2l.PLRes
import WSp2l.PLArith

/-!
# Counting for the parity lemma (`4 ∣ m`)

Fix `m` with `4 ∣ m`, a set `T ⊆ [1,N]` and `σ = ∑ T`.  We use (notation of `notes/WS_p_2_l.md`):

* `X`  = elements of `T` with the parity of `σ`;
* `P`  = residues mod `m` of the elements of `X`;
* `W`  = `tauR P` (the *blocked* doubled classes: `2y ≡ σ - x`), each carries ≤ 1 element of `T`;
* `Ev_X`, `Ev_Y` = residues `d < m` with `d ≡ 2σ`, resp. `d ≢ 2σ (mod 4)` (the doubled classes of
  elements of `X`, resp. of `T ∖ X`);
* `W_A = W ∩ Ev_X`, `W_B = W ∖ Ev_X`; `P_ok` = classes of `P` whose double is not blocked.
-/

open Finset

namespace WSp2l

section defs
variable (m σ : ℕ) (T : Finset ℕ)

/-- Elements of `T` with the parity of `σ`. -/
def plX : Finset ℕ := T.filter (fun x => x % 2 = σ % 2)
/-- Residues mod `m` of the elements of `X`. -/
def plP : Finset ℕ := (plX σ T).image (fun x => x % m)
/-- The blocked doubled classes. -/
def plW : Finset ℕ := (plP m σ T).image (tauR m σ)
/-- Doubled classes of elements of `X`. -/
def plEvX : Finset ℕ := (range m).filter (fun d => d % 4 = 2 * (σ % 2))
/-- Doubled classes of elements of `T ∖ X`. -/
def plEvY : Finset ℕ := (range m).filter (fun d => d % 4 = 2 * (1 - σ % 2))
/-- Blocked classes of the `X`-type. -/
def plWA : Finset ℕ := (plW m σ T).filter (fun d => d % 4 = 2 * (σ % 2))
/-- Blocked classes of the other type. -/
def plWB : Finset ℕ := (plW m σ T).filter (fun d => ¬ d % 4 = 2 * (σ % 2))
/-- Classes of `P` whose double is not blocked. -/
def plPok : Finset ℕ := (plP m σ T).filter (fun r => 2 * r % m ∉ plW m σ T)

end defs

variable {m σ M : ℕ} {T : Finset ℕ}

lemma mem_plP {r : ℕ} : r ∈ plP m σ T ↔ ∃ x ∈ T, x % 2 = σ % 2 ∧ x % m = r := by
  simp only [plP, plX, mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, hx2⟩, rfl⟩; exact ⟨x, hx, hx2, rfl⟩
  · rintro ⟨x, hx, hx2, rfl⟩; exact ⟨x, ⟨hx, hx2⟩, rfl⟩

lemma mem_plW {w : ℕ} : w ∈ plW m σ T ↔ ∃ r ∈ plP m σ T, tauR m σ r = w := by
  simp only [plW, mem_image]

lemma plP_lt (hm : 0 < m) {r : ℕ} (h : r ∈ plP m σ T) : r < m := by
  obtain ⟨x, -, -, rfl⟩ := mem_plP.mp h
  exact Nat.mod_lt _ hm

lemma plP_par (h2 : 2 ∣ m) {r : ℕ} (h : r ∈ plP m σ T) : r % 2 = σ % 2 := by
  obtain ⟨x, -, hx, rfl⟩ := mem_plP.mp h
  rw [Nat.mod_mod_of_dvd _ h2]; exact hx

lemma plW_lt (hm : 0 < m) {w : ℕ} (h : w ∈ plW m σ T) : w < m := by
  obtain ⟨r, -, rfl⟩ := mem_plW.mp h
  exact tauR_lt hm σ r

lemma plW_even (h4 : 4 ∣ m) (hm : 0 < m) {w : ℕ} (h : w ∈ plW m σ T) : w % 2 = 0 := by
  obtain ⟨r, hr, rfl⟩ := mem_plW.mp h
  exact tauR_even h4 hm (plP_par (dvd_trans (by norm_num) h4) hr)

lemma card_plW (hm : 0 < m) : (plW m σ T).card = (plP m σ T).card := by
  unfold plW
  exact card_image_of_injOn
    (fun r hr r' hr' h => tauR_inj hm (plP_lt hm hr) (plP_lt hm hr') h)

lemma plWA_sub (hm : 0 < m) : plWA m σ T ⊆ plEvX m σ := by
  intro w hw
  obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_range.mpr (plW_lt hm hw1), hw2⟩

lemma plWB_sub (h4 : 4 ∣ m) (hm : 0 < m) : plWB m σ T ⊆ plEvY m σ := by
  intro w hw
  obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
  have := plW_even h4 hm hw1
  refine mem_filter.mpr ⟨mem_range.mpr (plW_lt hm hw1), ?_⟩
  omega

lemma card_plWAB : (plWA m σ T).card + (plWB m σ T).card = (plW m σ T).card :=
  card_filter_add_card_filter_not _

lemma card_plEvX {s0 : ℕ} (hm : m = 4 * s0) : (plEvX m σ).card = s0 := by
  unfold plEvX; subst hm; exact card_mod4 s0 _ (by omega)

lemma card_plEvY {s0 : ℕ} (hm : m = 4 * s0) : (plEvY m σ).card = s0 := by
  unfold plEvY; subst hm; exact card_mod4 s0 _ (by omega)

/-- Each blocked class carries at most one element of `T`. -/
lemma card_T1_le (hm : 0 < m)
    (hcrit : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ (σ ≡ 2 * y + x [MOD m])) :
    (T.filter (fun y => 2 * y % m ∈ plW m σ T)).card ≤ (plW m σ T).card := by
  have key := card_le_mul_card_image_of_maps_to
    (s := T.filter (fun y => 2 * y % m ∈ plW m σ T)) (t := plW m σ T)
    (f := fun y => 2 * y % m) (fun y hy => (mem_filter.mp hy).2) 1 ?_
  · simpa using key
  · intro w hw
    obtain ⟨r, hr, hrw⟩ := mem_plW.mp hw
    obtain ⟨x, hxT, -, hxr⟩ := mem_plP.mp hr
    rw [card_le_one]
    have hall : ∀ y ∈ T.filter (fun y => 2 * y % m ∈ plW m σ T),
        (fun y => 2 * y % m) y = w → y = x := by
      intro y hy hyw
      by_contra hne
      refine blocked hm hcrit hxT (mem_filter.mp hy).1 (Ne.symm hne) ?_
      have hyw' : 2 * y % m = w := hyw
      rw [hyw', ← hrw, ← hxr, tauR_mod]
    intro y1 h1 y2 h2
    have e1 := hall y1 (mem_filter.mp h1).1 (mem_filter.mp h1).2
    have e2 := hall y2 (mem_filter.mp h2).1 (mem_filter.mp h2).2
    rw [e1, e2]

/-- The `X`-part of the unblocked elements lies in few classes mod `m`. -/
lemma card_T2_le {N : ℕ} (hT : T ⊆ Icc 1 N) :
    ((T.filter (fun y => 2 * y % m ∉ plW m σ T)).filter (fun y => y % 2 = σ % 2)).card
      ≤ (N / m + 1) * (plPok m σ T).card := by
  refine card_le_mul_card_image_of_maps_to (f := fun y => y % m) ?_ _ ?_
  · intro y hy
    obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
    obtain ⟨hy3, hy4⟩ := mem_filter.mp hy1
    refine mem_filter.mpr ⟨mem_plP.mpr ⟨y, hy3, hy2, rfl⟩, ?_⟩
    rw [two_mul_mod]; exact hy4
  · intro r hr
    refine (card_le_card ?_).trans (card_cls_le N r)
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hT (mem_filter.mp (mem_filter.mp hy1).1).1, hy2⟩

/-- The other unblocked elements lie in few doubled classes. -/
lemma card_T3_le (h4 : 4 ∣ m) (hM : m = 2 * M) (hM0 : 0 < M) {N : ℕ} (hT : T ⊆ Icc 1 N) :
    ((T.filter (fun y => 2 * y % m ∉ plW m σ T)).filter (fun y => ¬ y % 2 = σ % 2)).card
      ≤ (2 * (N / m + 1)) * (plEvY m σ \ plWB m σ T).card := by
  have hm : 0 < m := by omega
  refine card_le_mul_card_image_of_maps_to (f := fun y => 2 * y % m) ?_ _ ?_
  · intro y hy
    obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
    obtain ⟨hy3, hy4⟩ := mem_filter.mp hy1
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), ?_⟩,
      fun hB => hy4 (mem_filter.mp hB).1⟩
    rw [Nat.mod_mod_of_dvd _ h4]
    omega
  · intro d hd
    refine (card_le_card (t := (Icc 1 N).filter (fun y : ℕ => 2 * y % (2 * M) = d)) ?_).trans ?_
    · intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hT (mem_filter.mp (mem_filter.mp hy1).1).1, ?_⟩
      rw [← hM]; exact hy2
    · rw [hM]; exact card_dfiber_le N d

/-- The unblocked classes of `P` lie in few doubled classes. -/
lemma card_Pok_le (h4 : 4 ∣ m) (hM : m = 2 * M) (hM0 : 0 < M) :
    (plPok m σ T).card ≤ 2 * (plEvX m σ \ plWA m σ T).card := by
  have hm : 0 < m := by omega
  refine card_le_mul_card_image_of_maps_to (f := fun r => 2 * r % m) ?_ _ ?_
  · intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
    have hrp := plP_par (dvd_trans (by norm_num) h4) hr1
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), ?_⟩,
      fun hA => hr2 (mem_filter.mp hA).1⟩
    rw [Nat.mod_mod_of_dvd _ h4]
    omega
  · intro d hd
    refine (card_le_card (t := (range (2 * M)).filter (fun r : ℕ => 2 * r % (2 * M) = d)) ?_).trans ?_
    · intro r hr
      obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
      have hrl := plP_lt hm (mem_filter.mp hr1).1
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      rw [← hM]; exact hr2
    · exact card_dfiber_res_le d

lemma card_Pok_le_W (hm : 0 < m) : (plPok m σ T).card ≤ (plW m σ T).card := by
  rw [card_plW hm]
  exact card_le_card (filter_subset _ _)

/-- Splitting `T` into the blocked part and the two unblocked parts. -/
lemma card_split_T :
    T.card = (T.filter (fun y => 2 * y % m ∈ plW m σ T)).card
      + ((T.filter (fun y => 2 * y % m ∉ plW m σ T)).filter (fun y => y % 2 = σ % 2)).card
      + ((T.filter (fun y => 2 * y % m ∉ plW m σ T)).filter
          (fun y => ¬ y % 2 = σ % 2)).card := by
  have h1 := card_filter_add_card_filter_not (s := T) (fun y => 2 * y % m ∈ plW m σ T)
  have h2 := card_filter_add_card_filter_not
    (s := T.filter (fun y => 2 * y % m ∉ plW m σ T)) (fun y => y % 2 = σ % 2)
  omega

/-- `X` is covered by the blocked part and the `X`-part of the unblocked elements. -/
lemma card_X_le :
    (plX σ T).card ≤ (T.filter (fun y => 2 * y % m ∈ plW m σ T)).card
      + ((T.filter (fun y => 2 * y % m ∉ plW m σ T)).filter (fun y => y % 2 = σ % 2)).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨hxT, hxp⟩ := mem_filter.mp hx
  by_cases hW : 2 * x % m ∈ plW m σ T
  · exact mem_union_left _ (mem_filter.mpr ⟨hxT, hW⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hxT, hW⟩, hxp⟩)

end WSp2l
