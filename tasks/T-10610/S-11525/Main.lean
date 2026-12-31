import Mathlib

/-!
# `ECDLP.R1113.H2`: Multi-sample HNP lattice uniqueness-vs-work conservation

This file proves `ECDLP.R1113.H2` with zero `sorry` and only standard
axioms.

Model the multi-sample Hidden Number Problem (Boneh-Venkatesan /
Howgrave-Graham-Smart) with natural numbers `d` (number of leaked
samples), `ell` (bits leaked per sample), `b` (bit-length of the
group order), `T_svp` (lattice-reduction work of a single SVP
instance) and `W_lat` (total lattice-reduction work). The input
assumptions are the information-theoretic uniqueness floor
`d * ell >= b` and `W_lat >= d * T_svp`; the claimed conservation
is `W_lat * ell >= b * T_svp`.
-/

namespace ECDLP.R1113

/-- `ECDLP.R1113.H2`: multi-sample HNP lattice uniqueness-vs-work
conservation: from `d * ell >= b` and `W_lat >= d * T_svp` we get
`W_lat * ell >= b * T_svp`. -/
theorem H2 (d ell b T_svp W_lat : ℕ)
    (hUniq : d * ell ≥ b)
    (hWork : W_lat ≥ d * T_svp) :
    W_lat * ell ≥ b * T_svp := by
  have hb : b ≤ d * ell := hUniq
  have hdt : d * T_svp ≤ W_lat := hWork
  have h1 : b * T_svp ≤ (d * T_svp) * ell := by
    calc
      b * T_svp = T_svp * b := by ring
      _ ≤ T_svp * (d * ell) := Nat.mul_le_mul_left T_svp hb
      _ = (d * T_svp) * ell := by ring
  have h2 : (d * T_svp) * ell ≤ W_lat * ell := by
    calc
      (d * T_svp) * ell = ell * (d * T_svp) := by ring
      _ ≤ ell * W_lat := Nat.mul_le_mul_left ell hdt
      _ = W_lat * ell := by ring
  exact Nat.le_trans h1 h2

/-- Alias of `H2` matching the reduction branch core label. -/
theorem H2_core (d ell b T_svp W_lat : ℕ)
    (hUniq : d * ell ≥ b)
    (hWork : W_lat ≥ d * T_svp) :
    W_lat * ell ≥ b * T_svp :=
  H2 d ell b T_svp W_lat hUniq hWork

/-- Vacuity corollary: the uniqueness floor `d * ell >= b` with
`b >= 1` forces `ell >= 1`. -/
theorem H2_zero (d b ell : ℕ) (hb : b ≥ 1) (h : d * ell ≥ b) : ell ≥ 1 := by
  by_contra hnot
  have hlt : ell < 1 := Nat.lt_of_not_ge hnot
  have hEll0 : ell = 0 := by omega
  subst ell
  have hb0 : b ≤ 0 := by
    have h0 : b ≤ d * 0 := h
    have h00 : d * 0 = 0 := by ring
    simpa [h00] using h0
  omega

/-- Vacuity corollary: at `ell = 0` the uniqueness floor is
unsatisfiable when `b >= 1`. -/
theorem H2_unsat (d b : ℕ) (hb : b ≥ 1) : ¬ (d * 0 ≥ b) := by
  intro h
  have h0 : b ≤ d * 0 := h
  have h00 : d * 0 = 0 := by ring
  have hb0 : b ≤ 0 := by simpa [h00] using h0
  omega

/-- Alias matching the reduction branch main label. -/
theorem main (d ell b T_svp W_lat : ℕ)
    (hUniq : d * ell ≥ b)
    (hWork : W_lat ≥ d * T_svp) :
    W_lat * ell ≥ b * T_svp :=
  H2 d ell b T_svp W_lat hUniq hWork

/-- Root-level compatibility alias for `ECDLP.R1113.H2`. -/
theorem ECDLP_R1113_H2 (d ell b T_svp W_lat : ℕ)
    (hUniq : d * ell ≥ b)
    (hWork : W_lat ≥ d * T_svp) :
    W_lat * ell ≥ b * T_svp :=
  H2 d ell b T_svp W_lat hUniq hWork

end ECDLP.R1113
