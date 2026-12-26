# Two-colour modular weak Schur numbers `WS_m(2,ℓ)`

Author: Gerard Ni.  The proofs, programs, Lean files and paper text were produced with AI assistance (Claude Code); see the section "Use of AI tools" in `paper/main.tex`.

Computations, hand proofs and a Lean 4 formalization for the largest `n` such that `{1,…,n}` can be
split into **two** sets, each *weakly ℓ-sum-free modulo m* (no pairwise distinct `x₁,…,x_ℓ,y` in the
set with `x₁+⋯+x_ℓ ≡ y (mod m)`).  Notation follows Chappelon–Revuelta–Sanz, *Modular Schur numbers*
(arXiv:1306.5635).  Credit: the identity behind Lemma `wsf_iff_of_card_eq_add_one` (size `ℓ+1`
sets) is the general-`m` form of [CRS, Lemmas 4.2/5.2]; the class-counting (projection) method is
[CRS, Props. 3.1/3.2]; for `m=4` the odd/even splitting and the total-sum parity argument for
`ℓ ≡ 2 (mod 4)` correspond to [CRS, Claims 4.6/4.5], and `WS_4(2,ℓ) ≥ WS_2(2,ℓ)` with the `m=2` values of
[CRS, Thm 1.3].  The `ℓ+2`-element criterion (`wsf_iff_of_card_eq_add_two`) and everything built on it
are ours.  Relation to D'Orville–Sim–Wong–Ho (Ramanujan J. 67 (2025), Art. 84): see Caveats below.

## Results

| Modulus | Statement | Hand proof | Lean |
|---|---|---|---|
| odd `m ≥ 5`, `4ℓ ≥ m(m+3)` | `WS_m(2,ℓ) = 2ℓ+2` | `notes/WS_p_2_l.md`, `paper/` | **complete** (`isWS_odd2`; the lower bound `2ℓ+2 ≤ WS_m(2,ℓ)` already holds for `ℓ ≥ m+1`, `feasible_odd2`; the earlier `ℓ ≥ m²` version `isWS_odd` is kept) |
| `m = 4`, `ℓ ≥ 2` | `2ℓ+4` (ℓ odd), `2ℓ+3` (ℓ ≡ 0 mod 4), `2ℓ+1` (ℓ ≡ 2 mod 4) | yes | **complete** (`isWS_four_odd`, `isWS_four_zero`, `isWS_four_two`) |
| `4 ∣ m`, `m ≥ 8`, `8ℓ ≥ m(m+16)` | `2ℓ+4` (ℓ odd), `2ℓ+3` (ℓ even) | yes, including the parity lemma | **complete** (`isWS_four_dvd`; the parity lemma is `pl_four_dvd`, proved from `pl_four_supp` in `PLFourSupp.lean`; the older `ℓ ≥ m²` proof is kept as `pl_four_dvd_sq`) |
| `m ≡ 2 (mod 4)`, `m ≥ 6`, `8ℓ ≥ m(m+18)` | `2ℓ+2 ≤ WS ≤ 2ℓ+4` (`≤ 2ℓ+3` for even `ℓ`); the exact value is given by the finite criteria in the next rows (no closed formula) | yes, for the bounds | **complete for the bounds** (`exists_isWS_two_mod_four`) |
| `m ≡ 2 (mod 4)`, `m ≥ 6`, `8ℓ ≥ m(m+18)`: **support lemma and exact criterion for `2ℓ+4`** | every free set with `ℓ+2` elements meets at most `m/2` residue classes; every splitting of `[2ℓ+4]` is a half-system (two complementary unions of `m/2` classes); `WS_m(2,ℓ) = 2ℓ+4` iff such a half-system satisfies explicit congruence conditions, hence the set of such `ℓ` is periodic with period `m²/2` | yes (`notes/WS_p_2_l.md`, `paper/` Section 7.1) | **complete** (`support_le`, `support_le_cls`, `support_big` in `Support.lean`; `half_system`, `feasible_iff_half`, `isWS_top_iff_feasible` in `HalfSystem.lean`); the periodicity remark is not formalized.  The value `2ℓ+2` vs `2ℓ+3` is settled by the next row |
| `m ≡ 2 (mod 4)`, `m ≥ 6`, `8ℓ ≥ m(m+18)`: **exact value** | `WS_m(2,ℓ)` is `2ℓ+4`, `2ℓ+3` or `2ℓ+2` according to two explicit finite criteria on `m/2`-subsets of `Z/m` (half-system criterion for `[2ℓ+4]`; "union of `m/2` classes with `≤ M−1` elements moved" criterion for `[2ℓ+3]`); hence `WS_m(2,ℓ) − 2ℓ` is periodic in `ℓ` with period `m²/2`. Counts per period (values `2ℓ+2/2ℓ+3/2ℓ+4`): `m=6`: 11/5/2, `10`: 12/27/11, `14`: 7/70/21, `18`: 4/124/34, `22`: 2/206/34, `26`: 2/280/56 (`data/WS_m2mod4_value_counts.txt`) | yes (`notes/WS_p_2_l.md`, `paper/` Section 7.1) | **complete** for the criteria (`feasible_iff_half`, `feasible_three_iff` in `HalfSystem.lean`/`ThreeCrit.lean`; `isWS_two_mod_four_cases`); the periodicity is not formalized. Programs: `scripts/ws_fc4.cpp` (value 4), `scripts/ws_def3.cpp` (value ≥ 3) |
| `m = 6`, `ℓ ≥ 36` | `2ℓ + f(ℓ mod 18)`, `f = 4` (`ℓ ≡ 1,5`), `3` (`ℓ ≡ 0,9,10,12,15`), `2` otherwise | sketch in the notes; the finite checks are computer-verified | **complete** (`isWS_six`; the support step now uses the general `support_le_cls`, the finite model is checked by `decide`, no `native_decide`). Numerically also true for `2 ≤ ℓ < 36`, not proved |
| `m ≡ 6 (mod 12)`, `8ℓ ≥ m(m+18)`, `ℓ ≥ 36` | `2ℓ+4` for `ℓ ≡ 1, 5 (mod 18)`; `2ℓ+3` for `ℓ ≡ 0, 10, 12 (mod 18)` (other residues: only the bounds above) | yes (`WS_m ≥ WS_6` since `6 ∣ m`, plus the `m ≡ 2 (mod 4)` bounds) | **complete** (`isWS_six_dvd`) |
| `k ≥ 3` colours | — | none | none |

**On the ranges of `ℓ`.**  For odd `m` the range was tightened from `ℓ ≥ m²` to `4ℓ ≥ m(m+3)`.  Computations (`data/odd_threshold_free_set.txt`) indicate that the upper-bound argument really needs only `ℓ` of order `m` (largest failing `ℓ` is `65` for `m = 23`), so the proved range is not sharp; improving it to a linear bound would need new ideas.  For `4 ∣ m` the range `ℓ ≥ m²` was not improved (observed: the formula holds from `ℓ = 7` for `m = 24`).  **Update:** for `m ≡ 2 (mod 4)` the range was lowered in two steps, from `ℓ ≥ m²` to `4ℓ ≥ m(m+6)` and then to `8ℓ ≥ m(m+18)` (about `m²/8`; e.g. `ℓ ≥ 35, 56, 81, 110` for `m = 10, 14, 18, 22`, instead of `100, 196, 324, 484`): the parity lemma is derived from the support lemma (`PLTwoSupp.lean`, `pl_two_supp`, needs `2⌊(2ℓ+5)/m⌋ ≥ M+9`) using the exact class sizes (`ClassCount.lean`, `cnt_Icc_exact`: the class of `r` has `⌊n/m⌋ + [1 ≤ r ≤ n mod m]` elements in `[1,n]`), the `2ℓ+3` criterion needs about `2q ≥ M+3` (`ThreeCrit.lean`), and the lower bound uses the one-replacement swap lemma (`feasible_even`, needs `ℓ ≥ 3m`).  The exact criteria agree with the solver data for all computed `ℓ ≥ 2, 8, 9, 5` (`m = 6, 10, 14, 18`; `scripts/criteria_vs_data.py`), so the true range is again of order `m`.  For odd `m` the constant in `4ℓ ≥ m(m+3)` **cannot be halved** for the statement that is proved: explicit free sets with `ℓ+2` elements in `[2ℓ+3]` exist for `(m,ℓ) = (5,5), (7,11), (13,27), (17,44)`, all with `8ℓ ≥ m(m+3)` (`data/odd_free_witnesses.txt`, verified from the definition by `scripts/odd_witness.py`; the exact and relaxed class-level models are in `scripts/odd_models.py`), and `WS_5(2,5) = 14 ≠ 12`.  The ratio `Θ(m)/(m(m+3)/4)` is at most `0.63`, so for this proposition any improvement is below a factor `1.6`.  Using the second colour class does not help either: the exact splitting threshold `Θ_split(m)` (largest `ℓ` with `[2ℓ+3]` splittable; `data/odd_split_threshold.txt`, verified splittings in `data/odd_split_witnesses.txt`) equals `Θ(m)` for `m = 5, 13, 19, 21` (e.g. `[57]` splits for `m = 13, ℓ = 27`, so `WS_13(2,27) ≥ 57` although `8ℓ ≥ m(m+3)`), and is smaller (never below `0.55·Θ`) otherwise; the scan encodes parts of at most `ℓ+5` elements, so these `Θ_split` are rigorous lower bounds, exact unless a splitting has a part with `≥ ℓ+6` elements.  For `4 ∣ m` the range was lowered from `ℓ ≥ m²` to `8ℓ ≥ m(m+16)` (about `m²/8`; e.g. `ℓ ≥ 24, 42, 64, 120` for `m = 8, 12, 16, 24`) by a new proof of the parity lemma (`PLFourSupp.lean`): the images of `ρ(b) = σ − 2b` of the non-fixed classes of the parity of `σ` and of the other classes are disjoint subsets of `E ∖ P_E` (fibres of size ≤ 2), capacity with exact class sizes gives `a + o ≥ M` when `2q ≥ M+8`, and the extremal case `f = 0`, `2a = M` produces an alternating set (`no_alternating_set`).

Everything in `lean/` compiles with no `sorry` and depends only on `propext`, `Classical.choice`,
`Quot.sound`; no hypothesis is assumed.  (Earlier versions of `isWS_four_dvd` took the parity lemma
as a hypothesis; that version survives as `isWS_four_dvd_of_PL`.)

The Lean proof of the parity lemma follows the hand proof (Lemma C in the notes) for steps 0–4, but
handles the saturated case (step 5) by a different, more formalization-friendly argument: see
`PLSat.lean` and the remark in `notes/WS_p_2_l.md`.

## Caveats (please read)

* **Relation to the literature (D'Orville–Sim–Wong–Ho, Ramanujan J. 67 (2025), Art. 84, read in full).**
  That paper proves `kℓ ≤ WS_m(k,ℓ) ≤ kℓm−1` (Prop. 2.2, Thm 7.3), determines `WS_m(1,ℓ)` for `ℓ ≥ m`
  (Thms 3.4, 5.3, 5.5) and gives, for **`k ≥ 6m`** and `ℓ ≥ m(k+1)−1`, an upper bound (Thm 7.5) that is
  attained for prime `m`, `ℓ ≢ 1 (mod m)` (Thm 7.8).  Every exact value for `k` colours there needs
  `k ≥ 6m`, so, apart from `m ≤ 3` (from CRS13) and the trivial case `ℓ = 1` (`WS_m(k,1) = km`, Thm 2.3), it contains no exact value for `k = 2`; its general bounds for
  `k = 2` are `2ℓ ≤ WS ≤ 2ℓm−1`, far from `2ℓ+O(1)`.  The `k = 2` theorems in this repository are therefore
  not covered by it.  Overlaps in method: the size-`ℓ+1` criterion also appears there as Lemma 3.2
  (`k = 1`, even moduli), and the invertibility of 2 modulo an odd modulus is used in its Lemma 5.4 (`k = 1`).
  A later paper on `WS_m(2,ℓ)` could still exist; search again before any submission.
* The results have not been peer reviewed.
* The Lean statements are only as good as the definitions in `lean/WSp2l/Basic.lean`.  As a sanity check,
  the formal formulas for `m = 4` agree with the brute-force table in `data/` for `ℓ = 2..70`, and the
  formula for `m = 5` agrees with it for `ℓ = 25..40` (the formal range `ℓ ≥ m²`).

## Layout

* `paper/` — LaTeX draft of a paper (`main.tex`, compiled `main.pdf`); a draft for the authors, with a list of open items at the end.
* `notes/WS_p_2_l.md` — the full hand proofs (written in Chinese) and the computational evidence.
* `lean/` — Lean 4 (v4.36.0) + Mathlib (v4.36.0) project.  Build with `cd lean && lake exe cache get && lake build`.
  Main files: `Basic.lean` (definitions, criteria), `OddUpper.lean`, `OddLower.lean`, `Swap.lean`,
  `OddMain.lean` (odd moduli, range `ℓ ≥ m²`); `OddCount.lean`, `OddUpper2.lean`, `Swap2.lean`, `OddLower2.lean`, `OddMain2.lean` (odd moduli, improved range); `Parity.lean`, `Reduction.lean` (parity-lemma reductions);
  `PL4.lean`, `M4Constr.lean`, `M4Upper.lean`, `M4Main.lean` (modulus 4);
  `PLSat.lean`, `PLRes.lean`, `PLArith.lean`, `PLCount.lean`, `PLMain.lean` (the parity lemma for
  `4 ∣ m`, `pl_four_dvd`); `FourDvd.lean` (`4 ∣ m`, `m ≥ 8`);
  `PLTwo.lean` (parity lemma for `m ≡ 2 (mod 4)`, `pl_two_mod_four`), `LowerEven.lean` (lower bound for even `m ≥ 6`),
  `TwoModFour.lean` (`m ≡ 2 (mod 4)` bounds);
  `SixCls.lean`, `SixCheck.lean`, `SixBridge.lean`, `SixStruct.lean`, `SixNec.lean`, `SixMain.lean`, `SixFinal.lean` (`m = 6`, `isWS_six`); `SixDvd.lean` (`m ≡ 6 (mod 12)`, `isWS_six_dvd`); `Support.lean`, `HalfSystem.lean`, `ThreeCrit.lean` (support lemma, half-systems and the exact criteria for `m ≡ 2 (mod 4)`).
* `scripts/` — brute-force solvers (`ws2f.cpp`, `wsk.cpp` for general `k`), exhaustive checks of the
  lemmas, the CP-SAT experiment on the parity lemma (`pl_cp.py`), and for `m ≡ 2 (mod 4)` a class-level
  CP-SAT solver (`ws_cls.py`) plus a full-class half-system search (`ws_fc.cpp`, `ws_fc4.cpp`).
* `data/` — tables of `WS_m(2,ℓ)`: brute force (`WS_m_2_l_table.txt`), and for `m ≡ 2 (mod 4)` the stable-regime
  tables from the class-level solver (`WS_m_2_l_table_m2mod4.txt`, `WS4_residues_m2mod4.txt`).

## Conventions in the Lean statements

Lean's `ℕ` contains `0` and `m`, `l` are arbitrary naturals; the paper uses `m, ℓ ≥ 1` and positive integers. This is harmless: `Feasible m l n` splits `Icc 1 n`, so `0` is never coloured; every headline theorem has explicit hypotheses (`m = 4`, or `m ≥ 5` odd, or `m ≥ 8` with `4 ∣ m`, or `m ≥ 6` with `m ≡ 2 mod 4`, together with `ℓ ≥ 2` or an inequality such as `m(m+3) ≤ 4ℓ`) that exclude the degenerate values `m = 0` (where `[MOD 0]` is equality) and `ℓ = 0`; and `IsWS m l n` takes the greatest element of `{k | Feasible m l k}`, which contains `k = 0` but whose greatest element is at least `2ℓ+1`.  The definitions are `WSF`, `Feasible`, `IsWS` in `lean/WSp2l/Basic.lean`; the author checked these three definitions against the paper, but the formal proofs have not been reviewed by a human (they are verified by the Lean kernel only).

## Citation

See `CITATION.cff` (GitHub's "Cite this repository" button) and `.zenodo.json` (metadata for the Zenodo archive).  Archived on Zenodo: the latest version v1.1 is [10.5281/zenodo.25662706](https://doi.org/10.5281/zenodo.25662706) (tag `v1.1`, commit `d0589c7`); version v1.0 is [10.5281/zenodo.25662341](https://doi.org/10.5281/zenodo.25662341) (tag `v1.0`, commit `6d72f4a`); the DOI for all versions (it always resolves to the latest) is [10.5281/zenodo.25662340](https://doi.org/10.5281/zenodo.25662340).

Changes: v1.1 adds the Zenodo DOI to the paper (introduction and Section 9); the mathematics and the Lean files are unchanged from v1.0.

## License

Copyright 2026 Gerard Ni.

- Code (`lean/`, `scripts/`) is licensed under the Apache License 2.0 (`LICENSE`).
- The paper (`paper/`), the notes (`notes/`), the data (`data/`) and this README are licensed under Creative Commons Attribution 4.0 International (`LICENSE-CC-BY-4.0.txt`).

The Zenodo record of the whole repository lists Apache-2.0 (a record can carry only one licence); if the paper PDF is deposited on its own, choose CC BY 4.0 there.
