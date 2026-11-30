import Mathlib
import WSp2l.SixCls

/-!
# Modulus 6: the finite check

For `ℓ = 18 j + i` (`j ≥ 2`) and `n = 2ℓ+k` the class `r` of `[1,n]` has `6 j + dd i k r` elements.
Free class patterns only depend on presence flags and on residues mod 6, so we may work with the
*model* `j = 2` (`12 + dd i k r` elements per class).

A colouring is described by `p r ∈ {0,1}` (class `r` is used by the big colour `A`) and the
deficit `e r` (number of elements of class `r` that are *not* in `A`).
-/

open Finset

namespace WSp2l

set_option synthInstance.maxSize 200000
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- `c_r = 6 j + dd i k r` when `n = 36 j + 2 i + k`. -/
def dd (i k r : ℕ) : ℕ := (2 * i + k + 6 - (if r = 0 then 6 else r)) / 6

/-- `∑ r · v r` (the class `0` contributes nothing). -/
def sig (v : ℕ → ℕ) : ℕ := v 1 + 2 * v 2 + 3 * v 3 + 4 * v 4 + 5 * v 5

def mA (i k : ℕ) (p e : ℕ → ℕ) (r : ℕ) : ℕ := p r * (12 + dd i k r - e r)
def mB (i k : ℕ) (p e : ℕ → ℕ) (r : ℕ) : ℕ := if p r = 1 then e r else 12 + dd i k r

def valid (i k : ℕ) (p e : ℕ → ℕ) : Prop :=
  free2P 6 (mA i k p e) (sig (mA i k p e)) ∧
  (k = 4 → free2P 6 (mB i k p e) (sig (mB i k p e))) ∧
  (k = 3 → free1P 6 (mB i k p e) (sig (mB i k p e)))

instance (i k : ℕ) (p e : ℕ → ℕ) : Decidable (valid i k p e) := by unfold valid; infer_instance

/-- The residues `ℓ mod 18` for which `n = 2ℓ+k` is feasible (`k = 3`: value `≥ 3`; `k = 4`: value `4`). -/
def Fk (k i : ℕ) : Prop :=
  (k = 4 ∧ (i = 1 ∨ i = 5)) ∨ (k = 3 ∧ (i = 0 ∨ i = 1 ∨ i = 5 ∨ i = 9 ∨ i = 10 ∨ i = 12 ∨ i = 15))

instance (k i : ℕ) : Decidable (Fk k i) := by unfold Fk; infer_instance

/-- The inner (deficit) part of the finite check. -/
def chkE (i k p0 p1 p2 p3 p4 p5 : ℕ) : Prop :=
  ∀ e0 < 3 * p0 + 1, ∀ e1 < 3 * p1 + 1, ∀ e2 < 3 * p2 + 1, ∀ e3 < 3 * p3 + 1,
  ∀ e4 < 3 * p4 + 1, ∀ e5 < 3 * p5 + 1,
  p0 * dd i k 0 + p1 * dd i k 1 + p2 * dd i k 2 + p3 * dd i k 3 + p4 * dd i k 4
    + p5 * dd i k 5 = i + 2 + (e0 + e1 + e2 + e3 + e4 + e5) →
  valid i k (pat6 p0 p1 p2 p3 p4 p5) (pat6 e0 e1 e2 e3 e4 e5) → Fk k i

instance (i k p0 p1 p2 p3 p4 p5 : ℕ) : Decidable (chkE i k p0 p1 p2 p3 p4 p5) := by
  unfold chkE; infer_instance

lemma check_main : ∀ i < 18, ∀ k < 5, 3 ≤ k →
    ∀ p0 < 2, ∀ p1 < 2, ∀ p2 < 2, ∀ p3 < 2, ∀ p4 < 2, ∀ p5 < 2,
    p0 + p1 + p2 + p3 + p4 + p5 = 3 → chkE i k p0 p1 p2 p3 p4 p5 := by
  decide +kernel

/-- Witnesses for the feasible residues: full-class colourings (no deficit). -/
lemma check_exists : ∀ i < 18, ∀ k < 5, 3 ≤ k → Fk k i →
    ∃ p0 < 2, ∃ p1 < 2, ∃ p2 < 2, ∃ p3 < 2, ∃ p4 < 2, ∃ p5 < 2,
    p0 + p1 + p2 + p3 + p4 + p5 = 3 ∧
    p0 * dd i k 0 + p1 * dd i k 1 + p2 * dd i k 2 + p3 * dd i k 3 + p4 * dd i k 4
      + p5 * dd i k 5 = i + 2 ∧
    valid i k (pat6 p0 p1 p2 p3 p4 p5) (pat6 0 0 0 0 0 0) := by
  decide +kernel

end WSp2l
