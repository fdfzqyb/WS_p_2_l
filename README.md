# Two-colour modular weak Schur numbers `WS_m(2,ℓ)`

Computations, hand proofs and a Lean 4 formalization for the largest `n` such that `{1,…,n}` can be
split into **two** sets, each *weakly ℓ-sum-free modulo m* (no pairwise distinct `x₁,…,x_ℓ,y` in the
set with `x₁+⋯+x_ℓ ≡ y (mod m)`).  Notation follows Chappelon–Revuelta–Sanz, *Modular Schur numbers*
(arXiv:1306.5635).

## Results

| Modulus | Statement | Hand proof | Lean |
|---|---|---|---|
| odd `m ≥ 5`, `ℓ ≥ m²` | `WS_m(2,ℓ) = 2ℓ+2` | `notes/WS_p_2_l.md` | **complete** (`isWS_odd`) |
| `m = 4`, `ℓ ≥ 2` | `2ℓ+4` (ℓ odd), `2ℓ+3` (ℓ ≡ 0 mod 4), `2ℓ+1` (ℓ ≡ 2 mod 4) | yes | **complete** (`isWS_four_odd`, `isWS_four_zero`, `isWS_four_two`) |
| `4 ∣ m`, `m ≥ 8`, `ℓ ≥ m²` | `2ℓ+4` (ℓ odd), `2ℓ+3` (ℓ even) | yes, including the parity lemma | **conditional**: `isWS_four_dvd` assumes the parity lemma `PL m ℓ (ℓ/2)`; **the parity lemma is not formalized** |
| `m ≡ 2 (mod 4)`, `k ≥ 3` colours | — | none (computational data only) | none |

Everything in `lean/` compiles with no `sorry` and depends only on `propext`, `Classical.choice`,
`Quot.sound`.  The one thing that is *assumed*, not proved, in Lean is the hypothesis `hPL` of
`isWS_four_dvd`.

## Caveats (please read)

* **Novelty is not established.**  The closest published work I could identify is D'Orville–Sim–Wong–Ho,
  *Modular generalisations of weak Schur numbers*, Ramanujan J. 67 (2025), Art. 84.  I could only read
  its abstract (paywalled).  A second-hand account says it gives exact values for prime `m`, `ℓ ≢ 1 (mod m)`
  and `ℓ`, `k` large, and general bounds `kl ≤ WS_m(k,l) ≤ klm−1`.  Whether the prime-modulus case
  `k = 2` below overlaps with it is **unverified**; the full text should be checked before any claim of
  novelty.
* The results have not been peer reviewed.
* The Lean statements are only as good as the definitions in `lean/WSp2l/Basic.lean`.  As a sanity check,
  the formal formulas for `m = 4` agree with the brute-force table in `data/` for `ℓ = 2..70`, and the
  formula for `m = 5` agrees with it for `ℓ = 25..40` (the formal range `ℓ ≥ m²`).

## Layout

* `notes/WS_p_2_l.md` — the full hand proofs (written in Chinese) and the computational evidence.
* `lean/` — Lean 4 (v4.36.0) + Mathlib (v4.36.0) project.  Build with `cd lean && lake exe cache get && lake build`.
  Main files: `Basic.lean` (definitions, criteria), `OddUpper.lean`, `OddLower.lean`, `Swap.lean`,
  `OddMain.lean` (odd moduli); `Parity.lean`, `Reduction.lean` (parity-lemma reductions);
  `PL4.lean`, `M4Constr.lean`, `M4Upper.lean`, `M4Main.lean` (modulus 4); `FourDvd.lean` (conditional `4 ∣ m`).
* `scripts/` — brute-force solvers (`ws2f.cpp`, `wsk.cpp` for general `k`), exhaustive checks of the
  lemmas, and the CP-SAT experiment on the parity lemma (`pl_cp.py`).
* `data/` — tables of `WS_m(2,ℓ)` computed by brute force.
