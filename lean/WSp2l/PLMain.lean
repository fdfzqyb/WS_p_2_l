import Mathlib
import WSp2l.PLFourSupp
import WSp2l.Basic
import WSp2l.Parity
import WSp2l.PLSat
import WSp2l.PLRes
import WSp2l.PLArith
import WSp2l.PLCount

/-!
# The parity lemma for `4 ∣ m`, `ℓ ≥ m²`

`pl_four_dvd_sq : 4 ∣ m → 0 < m → m ^ 2 ≤ ℓ → PL m ℓ (ℓ / 2)` (older proof); the version with the
range `m (m+16) ≤ 8 ℓ` is `pl_four_dvd` below, proved from `pl_four_supp`.

This is Lemma C of `notes/WS_p_2_l.md`.  The proof has two parts:

* a counting argument (`pl_core`) showing that either `|X| ≤ ℓ/2` or the situation is *saturated*
  (`|P_ok| = s₀ = m/4`);
* in the saturated situation the set `P` of residues would satisfy `r ∈ P ↔ ρ r ∉ P` for
  `ρ r = σ - 2 r`, which `no_alternating_set` (in `PLSat.lean`) shows to be impossible.
-/

open Finset

namespace WSp2l

variable {m σ : ℕ} {T : Finset ℕ}

lemma half_fiber' {M y d : ℕ} (hM : m = 2 * M) (h : 2 * y % m = d) :
    y % m = d / 2 ∨ y % m = d / 2 + M := by
  subst hM; exact half_fiber h

lemma card_le_two_mul_image {M : ℕ} (hM : m = 2 * M) {A : Finset ℕ}
    (hA : A ⊆ range m) : A.card ≤ 2 * (A.image (fun r => 2 * r % m)).card := by
  refine card_le_mul_card_image (f := fun r => 2 * r % m) A 2 ?_
  intro d _
  refine (card_le_card (t := (range m).filter (fun r : ℕ => 2 * r % m = d)) ?_).trans ?_
  · intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hA hr1, hr2⟩
  · subst hM; exact card_dfiber_res_le d

/-- The saturated situation is impossible. -/
lemma pl_saturated_false {s0 : ℕ} (hm : m = 4 * s0) (hs0 : 0 < s0)
    (hq : (plPok m σ T).card = s0) (ha : 2 * (plWA m σ T).card = s0)
    (hp : (plW m σ T).card = s0) : False := by
  have hm0 : 0 < m := by omega
  have h4 : 4 ∣ m := ⟨s0, hm⟩
  have h2 : 2 ∣ m := ⟨2 * s0, by omega⟩
  have hM : m = 2 * (2 * s0) := by omega
  have hM0 : 0 < 2 * s0 := by omega
  -- `P_ok = P`
  have hPcard : (plP m σ T).card = s0 := by rw [← card_plW hm0]; exact hp
  have hPok : plPok m σ T = plP m σ T := by
    have hsub : plPok m σ T ⊆ plP m σ T := filter_subset _ _
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hPunb : ∀ r ∈ plP m σ T, 2 * r % m ∉ plW m σ T := by
    intro r hr
    have : r ∈ plPok m σ T := by rw [hPok]; exact hr
    exact (mem_filter.mp this).2
  -- `D(P) = Ev_X ∖ W_A`
  obtain ⟨DP, hDP⟩ : ∃ DP : Finset ℕ, DP = (plP m σ T).image (fun r => 2 * r % m) := ⟨_, rfl⟩
  have hEvXpar : ∀ r, r % 2 = σ % 2 → 2 * r % m ∈ plEvX m σ := by
    intro r hr
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm0), ?_⟩
    rw [Nat.mod_mod_of_dvd _ h4]; omega
  have hDPsub : DP ⊆ plEvX m σ \ plWA m σ T := by
    intro d hd
    rw [hDP] at hd
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hd
    exact mem_sdiff.mpr ⟨hEvXpar r (plP_par h2 hr), fun hA => hPunb r hr (mem_filter.mp hA).1⟩
  have hcardEvXWA : (plEvX m σ \ plWA m σ T).card = s0 - (plWA m σ T).card := by
    rw [card_sdiff_of_subset (plWA_sub hm0), card_plEvX hm]
  have hPDP : (plP m σ T).card ≤ 2 * DP.card := by
    rw [hDP]
    exact card_le_two_mul_image hM (fun r hr => mem_range.mpr (plP_lt hm0 hr))
  have hDPeq : DP = plEvX m σ \ plWA m σ T := by
    apply Finset.eq_of_subset_of_card_le hDPsub
    rw [hcardEvXWA]
    omega
  have hDPcard : DP.card = s0 - (plWA m σ T).card := by rw [hDPeq, hcardEvXWA]
  -- `P` is closed under `r ↦ r + m/2`
  have hclosed : ∀ r ∈ plP m σ T, (r + 2 * s0) % m ∈ plP m σ T := by
    intro r hr
    by_contra hr'
    have hr'lt : (r + 2 * s0) % m < m := Nat.mod_lt _ hm0
    have hDr' : 2 * ((r + 2 * s0) % m) % m = 2 * r % m := by
      rw [two_mul_mod]
      have : 2 * (r + 2 * s0) = 2 * r + m := by omega
      rw [this, Nat.add_mod_right]
    have hPins : (insert ((r + 2 * s0) % m) (plP m σ T)).card = s0 + 1 := by
      rw [card_insert_of_notMem hr', hPcard]
    have himg : (insert ((r + 2 * s0) % m) (plP m σ T)).image (fun r => 2 * r % m) = DP := by
      rw [image_insert, hDr', hDP]
      exact Finset.insert_eq_of_mem (mem_image_of_mem _ hr)
    have hsub : insert ((r + 2 * s0) % m) (plP m σ T) ⊆ range m := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_range.mpr hr'lt
      · exact mem_range.mpr (plP_lt hm0 hz)
    have := card_le_two_mul_image hM hsub
    rw [himg, hPins] at this
    omega
  -- the alternation
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℕ, ρ = fun r => tauR m σ (2 * r % m) := ⟨_, rfl⟩
  have hρlt : ∀ r, ρ r < m := fun r => by rw [hρ]; exact tauR_lt hm0 σ _
  have hρspec : ∀ r, ρ r + 2 * r ≡ σ [MOD m] := by
    intro r
    have h1 := tauR_add hm0 σ (2 * r % m)
    have h2' : 2 * r % m ≡ 2 * r [MOD m] := Nat.mod_modEq _ _
    rw [hρ]
    exact (Nat.ModEq.add_left _ h2'.symm).trans h1
  refine no_alternating_set hm0 h2 ρ hρlt hρspec (plP m σ T) ?_
  intro r hrm hrpar
  have hd := hEvXpar r hrpar
  have hdlt : 2 * r % m < m := Nat.mod_lt _ hm0
  have hdmod : 2 * r % m % 4 = 2 * (σ % 2) := (mem_filter.mp hd).2
  constructor
  · intro hrP hρP
    have hdDP : 2 * r % m ∈ DP := by rw [hDP]; exact mem_image_of_mem _ hrP
    have hdnotA : 2 * r % m ∉ plWA m σ T := (mem_sdiff.mp (hDPsub hdDP)).2
    have hρd : ρ r = tauR m σ (2 * r % m) := by rw [hρ]
    rw [hρd] at hρP
    have hdW : 2 * r % m ∈ plW m σ T :=
      mem_plW.mpr ⟨_, hρP, tauR_tauR hm0 hdlt⟩
    exact hdnotA (mem_filter.mpr ⟨hdW, hdmod⟩)
  · intro hρP
    by_contra hrP
    have hdnotDP : 2 * r % m ∉ DP := by
      intro hdDP
      rw [hDP] at hdDP
      obtain ⟨r'', hr''P, hr''d⟩ := mem_image.mp hdDP
      have hr''lt := plP_lt hm0 hr''P
      have hcl := hclosed r'' hr''P
      have e1 := half_fiber' hM hr''d
      have e2 := half_fiber' hM (y := r) rfl
      rw [Nat.mod_eq_of_lt hr''lt] at e1
      rw [Nat.mod_eq_of_lt hrm] at e2
      have hdlt' : 2 * r % m / 2 < 2 * s0 := by omega
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
      · exact hrP (by rw [e2, ← e1]; exact hr''P)
      · -- `r'' = d/2`, `r = d/2 + 2 s0`
        apply hrP
        have : (r'' + 2 * s0) % m = r := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [← this]; exact hcl
      · -- `r'' = d/2 + 2 s0`, `r = d/2`
        apply hrP
        have : (r'' + 2 * s0) % m = r := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [← this]; exact hcl
      · exact hrP (by rw [e2, ← e1]; exact hr''P)
    have hdA : 2 * r % m ∈ plWA m σ T := by
      by_contra hnA
      exact hdnotDP (by rw [hDPeq]; exact mem_sdiff.mpr ⟨hd, hnA⟩)
    obtain ⟨r₁, hr₁P, hr₁⟩ := mem_plW.mp (mem_filter.mp hdA).1
    apply hρP
    have hρd : ρ r = tauR m σ (2 * r % m) := by rw [hρ]
    rw [hρd, ← hr₁, tauR_tauR hm0 (plP_lt hm0 hr₁P)]
    exact hr₁P

/-- The counting core of the parity lemma. -/
theorem pl_core {s0 l : ℕ} (hs0 : 0 < s0) (hl : 16 * s0 ^ 2 ≤ l) (hm : m = 4 * s0)
    (hT : T ⊆ Icc 1 (2 * l + 5)) (hc : T.card = l + 2)
    (hcrit : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ (σ ≡ 2 * y + x [MOD m])) :
    (plX σ T).card ≤ l / 2 := by
  have hm0 : 0 < m := by omega
  have h4 : 4 ∣ m := ⟨s0, hm⟩
  have hM : m = 2 * (2 * s0) := by omega
  have hM0 : 0 < 2 * s0 := by omega
  obtain ⟨c, hcdef⟩ : ∃ c, c = (2 * l + 5) / m + 1 := ⟨_, rfl⟩
  have hK1 : c * (4 * s0) ≤ 2 * l + 5 + 4 * s0 := by
    have := Nat.div_mul_le_self (2 * l + 5) m
    rw [hcdef, ← hm]; nlinarith
  have hK3 : 2 * l + 5 < c * (4 * s0) := by
    have := Nat.lt_mul_div_succ (2 * l + 5) hm0
    rw [hcdef, ← hm]; nlinarith
  obtain ⟨p, hpdef⟩ : ∃ p, p = (plW m σ T).card := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a, a = (plWA m σ T).card := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = (plWB m σ T).card := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = (plPok m σ T).card := ⟨_, rfl⟩
  have hpab : p = a + b := by rw [hpdef, hadef, hbdef]; exact card_plWAB.symm
  have ha : a ≤ s0 := by
    rw [hadef, ← card_plEvX (σ := σ) hm]; exact card_le_card (plWA_sub hm0)
  have hb : b ≤ s0 := by
    rw [hbdef, ← card_plEvY (σ := σ) hm]; exact card_le_card (plWB_sub h4 hm0)
  -- (1)
  have E1 : l + 2 ≤ p + c * q + 2 * c * (s0 - b) := by
    have hsplit := card_split_T (m := m) (σ := σ) (T := T)
    have h1 := card_T1_le hm0 hcrit
    have h2 := card_T2_le (m := m) (σ := σ) hT
    have h3 := card_T3_le (σ := σ) h4 hM hM0 hT
    have hEY : (plEvY m σ \ plWB m σ T).card = s0 - b := by
      rw [card_sdiff_of_subset (plWB_sub h4 hm0), card_plEvY hm, hbdef]
    rw [hEY] at h3
    rw [← hcdef, ← hqdef] at h2
    rw [← hcdef] at h3
    rw [← hpdef] at h1
    omega
  -- (2)
  have E2 : q + 2 * a ≤ 2 * s0 := by
    have h := card_Pok_le (σ := σ) (T := T) h4 hM hM0
    rw [card_sdiff_of_subset (plWA_sub hm0), card_plEvX hm] at h
    rw [← hqdef, ← hadef] at h
    omega
  -- (3)
  have E3 : q ≤ a + b := by
    have := card_Pok_le_W (σ := σ) (T := T) hm0
    rw [← hqdef, ← hpdef] at this
    omega
  have h2b := arith_two_b_le_q hK1 hl hK3 hb hpab ha E1
  have hqs : q ≤ s0 := by omega
  by_cases hsat : q + 1 ≤ s0
  · -- unsaturated
    have hu := arith_unsat hs0 hK1 hl hK3 hb hpab ha hsat
    have hX : (plX σ T).card ≤ p + c * q := by
      have h1 := card_T1_le hm0 hcrit
      have h2 := card_T2_le (m := m) (σ := σ) hT
      have hX' := card_X_le (m := m) (σ := σ) (T := T)
      rw [← hcdef, ← hqdef] at h2
      rw [← hpdef] at h1
      omega
    omega
  · -- saturated
    have hqeq : q = s0 := by omega
    obtain ⟨h2a, -, hps⟩ := arith_sat hpab hqeq h2b E2 E3
    exact (pl_saturated_false hm hs0 (by rw [← hqdef]; exact hqeq)
      (by rw [← hadef]; exact h2a) (by rw [← hpdef]; exact hps)).elim

/-- **The parity lemma.**  For `4 ∣ m` and `ℓ ≥ m²`: a weakly `ℓ`-sum-free `T ⊆ [1,2ℓ+5]` with
`ℓ+2` elements has at most `ℓ/2` elements of the parity of its sum. -/
theorem pl_four_dvd_sq {m l : ℕ} (hdvd : 4 ∣ m) (hm : 0 < m) (hl : m ^ 2 ≤ l) :
    PL m l (l / 2) := by
  intro T hT hc hW
  obtain ⟨s0, hs0def⟩ := hdvd
  have hs0 : 0 < s0 := by omega
  have hl' : 16 * s0 ^ 2 ≤ l := by rw [hs0def] at hl; nlinarith
  have hcrit := (wsf_iff_of_card_eq_add_two hc).mp hW
  have core := pl_core (σ := ∑ t ∈ T, t) hs0 hl' hs0def hT hc hcrit
  constructor
  · intro h
    have : T.filter (fun x => x % 2 = 0) = plX (∑ t ∈ T, t) T := by
      unfold plX; rw [h]
    rw [this]; exact core
  · intro h
    have : T.filter (fun x => x % 2 = 1) = plX (∑ t ∈ T, t) T := by
      unfold plX; rw [h]
    rw [this]; exact core

/-- **The parity lemma for `4 ∣ m`, `ℓ ≥ m(m+16)/8`.**  Proved from the support argument with exact
class sizes (`pl_four_supp`); it supersedes `pl_four_dvd_sq`. -/
theorem pl_four_dvd {m l : ℕ} (hdvd : 4 ∣ m) (hm : 0 < m) (hl : m * (m + 16) ≤ 8 * l) :
    PL m l (l / 2) := by
  intro T hT hc hW
  obtain ⟨s0, hs0def⟩ := hdvd
  have hs0 : 0 < s0 := by omega
  obtain ⟨M, hMdef⟩ : ∃ M, M = 2 * s0 := ⟨_, rfl⟩
  have hmM : m = 2 * M := by omega
  subst hmM
  have hMe : M % 2 = 0 := by omega
  have hq : M + 8 ≤ 2 * ((2 * l + 5) / (2 * M)) := by
    by_contra hcon
    push Not at hcon
    have h2q : 2 * ((2 * l + 5) / (2 * M)) ≤ M + 6 := by omega
    have hlt := Nat.lt_mul_div_succ (2 * l + 5) (show 0 < 2 * M by omega)
    have e : M * (2 * ((2 * l + 5) / (2 * M))) ≤ M * (M + 6) := Nat.mul_le_mul_left M h2q
    nlinarith
  have core := pl_four_supp hMe (by omega) hT hc hW hq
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
