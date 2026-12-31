import Mathlib.Tactic

/-!
# T-10730: R1018 Step 2 — G6-quotient m=2 index-calculus work conservation

Formal statement of `ECDLP.R1018.H2`.

Model: over the `(r - 1)/6` non-identity `G_6`-orbits of a prime-order
`j = 0` CM curve `E_b / F_p : y^2 = x^3 + b`, let

* `F` be the number of non-identity `G_6`-orbits in the factor base (`6F` points),
* `W_rel` be the per-relation search work,
* `W_collect` be the relation-collection work (`W_collect ≥ F * W_rel`),
* `W_la` be the linear-algebra work (`W_la ≥ F`),
* `W_tot` be the total work (`W_tot ≥ W_collect + W_la`),
* `r` be the prime group order (`r > 3`).

The covering bound is `6 * F^2 * W_rel ≥ r - 1`.  We prove the three
index-calculus work-conservation floors

* (a) `6 * F * W_collect ≥ r - 1`,
* (b) `6 * W_collect * W_la ≥ r - 1`,
* (c) `6 * W_tot^2 ≥ 4 * (r - 1)`.

Thus single-instance total work for `m = 2` `G_6`-quotient index calculus is
`Omega(sqrt r)`; factor-base balancing cannot beat the calibrated
`sqrt(6)` order-6 Pollard-rho baseline.
-/

namespace ECDLP.R1018

/-- Integer AM-GM: `(a + b)^2 ≥ 4 * a * b`. -/
theorem amgm_nat (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h : (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
  nlinarith

/-- AM-GM in the `24 * a * b ≤ 6 * (a + b)^2` normalization used below. -/
theorem amgm24 (a b : ℕ) : 24 * a * b ≤ 6 * (a + b) ^ 2 := by
  have h := amgm_nat a b
  nlinarith

/-- **H2 (main).** The three index-calculus conservation floors follow from
the covering bound `6 * F^2 * W_rel ≥ r - 1`, `W_collect ≥ F * W_rel`,
`W_la ≥ F`, and `W_tot ≥ W_collect + W_la`. -/
theorem H2 {r F W_rel W_collect W_la W_tot : ℕ}
    (hr : 1 ≤ r)
    (hF : 0 < F)
    (hWrel : 0 < W_rel)
    (hCollect : F * W_rel ≤ W_collect)
    (hLa : F ≤ W_la)
    (hW : W_collect + W_la ≤ W_tot)
    (hc : 6 * F ^ 2 * W_rel ≥ r - 1) :
    6 * F * W_collect ≥ r - 1 ∧
    6 * W_collect * W_la ≥ r - 1 ∧
    6 * W_tot ^ 2 ≥ 4 * (r - 1) := by
  -- (a) replace W_rel by W_collect / F via the collection bound.
  have ha1 : F * W_rel ≤ W_collect := hCollect
  have ha2 : 6 * F * (F * W_rel) ≤ 6 * F * W_collect := by
    exact Nat.mul_le_mul_left (6 * F) hCollect
  have ha3 : 6 * F * (F * W_rel) = 6 * F ^ 2 * W_rel := by ring
  have ha4 : r - 1 ≤ 6 * F ^ 2 * W_rel := by linarith
  have ha5 : r - 1 ≤ 6 * F * W_collect := by
    calc
      r - 1 ≤ 6 * F ^ 2 * W_rel := ha4
      _ = 6 * F * (F * W_rel) := by ring
      _ ≤ 6 * F * W_collect := ha2
  have ha : 6 * F * W_collect ≥ r - 1 := by linarith

  -- (b) replace F by W_la via the linear-algebra bound, then use part (a).
  have hb1 : F ≤ W_la := hLa
  have hb2 : 6 * F * W_collect ≤ 6 * W_collect * W_la := by
    calc
      6 * F * W_collect = 6 * W_collect * F := by ring
      _ ≤ 6 * W_collect * W_la := Nat.mul_le_mul_left (6 * W_collect) hLa
  have hb3 : r - 1 ≤ 6 * F * W_collect := by linarith
  have hb4 : r - 1 ≤ 6 * W_collect * W_la := by
    calc
      r - 1 ≤ 6 * F * W_collect := hb3
      _ ≤ 6 * W_collect * W_la := hb2
  have hb : 6 * W_collect * W_la ≥ r - 1 := by linarith

  -- (c) W_tot ≥ W_collect + W_la and AM-GM give 6 * W_tot^2 ≥ 24 * W_collect * W_la ≥ 4 * (r - 1).
  have hc1 : (W_collect + W_la) ^ 2 ≤ W_tot ^ 2 := by nlinarith
  have hc2 : 6 * (W_collect + W_la) ^ 2 ≤ 6 * W_tot ^ 2 :=
    Nat.mul_le_mul_left 6 hc1
  have hc3 : 24 * W_collect * W_la ≤ 6 * (W_collect + W_la) ^ 2 := amgm24 W_collect W_la
  have hc4 : 4 * (r - 1) ≤ 4 * (6 * W_collect * W_la) :=
    Nat.mul_le_mul_left 4 hb
  have hc5 : 4 * (r - 1) ≤ 24 * W_collect * W_la := by
    nlinarith
  have hc6 : 4 * (r - 1) ≤ 6 * W_tot ^ 2 := by
    calc
      4 * (r - 1) ≤ 24 * W_collect * W_la := hc5
      _ ≤ 6 * (W_collect + W_la) ^ 2 := hc3
      _ ≤ 6 * W_tot ^ 2 := hc2
  have hc : 6 * W_tot ^ 2 ≥ 4 * (r - 1) := by linarith

  exact ⟨ha, hb, hc⟩

/-- Same statement for the task's prime-order hypothesis `r > 3`. -/
theorem H2_of_prime_order {r F W_rel W_collect W_la W_tot : ℕ}
    (hr : 3 < r)
    (hF : 0 < F)
    (hWrel : 0 < W_rel)
    (hCollect : F * W_rel ≤ W_collect)
    (hLa : F ≤ W_la)
    (hW : W_collect + W_la ≤ W_tot)
    (hc : 6 * F ^ 2 * W_rel ≥ r - 1) :
    6 * F * W_collect ≥ r - 1 ∧
    6 * W_collect * W_la ≥ r - 1 ∧
    6 * W_tot ^ 2 ≥ 4 * (r - 1) :=
  H2 (by omega) hF hWrel hCollect hLa hW hc

/-- The same three floors as a single `main` theorem. -/
theorem main {r F W_rel W_collect W_la W_tot : ℕ}
    (hr : 1 ≤ r) (hF : 0 < F) (hWrel : 0 < W_rel)
    (hCollect : F * W_rel ≤ W_collect) (hLa : F ≤ W_la)
    (hW : W_collect + W_la ≤ W_tot) (hc : 6 * F ^ 2 * W_rel ≥ r - 1) :
    (6 * F * W_collect ≥ r - 1) ∧
    (6 * W_collect * W_la ≥ r - 1) ∧
    (6 * W_tot ^ 2 ≥ 4 * (r - 1)) :=
  H2 hr hF hWrel hCollect hLa hW hc

end ECDLP.R1018
