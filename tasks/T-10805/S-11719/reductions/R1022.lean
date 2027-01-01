import Mathlib

namespace ECDLP.R1022

/-- Cleared-denominator x-coordinate numerator for affine chord addition on
`y^2 = x^3 + b` (`a = 0`). -/
def N_x3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2

/-- Cleared-denominator x-coordinate denominator `(x2 - x1)^2`. -/
def D_x3 {R : Type*} [CommRing R] (x1 x2 : R) : R :=
  (x2 - x1) ^ 2

/-- Cleared-denominator y-coordinate numerator for affine chord addition on
`y^2 = x^3 + b` (`a = 0`), with common denominator `(x2 - x1)^3`. -/
def N_y3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (y2 - y1) * (x1 * (x2 - x1) ^ 2 - N_x3 x1 y1 x2 y2) - y1 * (x2 - x1) ^ 3

/-- Cleared-denominator y-coordinate denominator `(x2 - x1)^3`. -/
def D_y3 {R : Type*} [CommRing R] (x1 x2 : R) : R :=
  (x2 - x1) ^ 3

private lemma sq_le_sq_of_le {a b : Nat} (h : a <= b) : a ^ 2 <= b ^ 2 := by
  have hh : a * a <= b * b := Nat.mul_le_mul h h
  simpa [pow_two] using hh

/-- H1: exact `a = 0` affine chord-addition `phi`-equivariance
(`phi(x, y) = (beta * x, y)` with `beta^2 + beta + 1 = 0`). -/
theorem H1 {R : Type*} [CommRing R] (beta x1 y1 x2 y2 : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    N_x3 (beta * x1) y1 (beta * x2) y2 = N_x3 x1 y1 x2 y2 ∧
    D_x3 (beta * x1) (beta * x2) = beta ^ 2 * D_x3 x1 x2 ∧
    N_y3 (beta * x1) y1 (beta * x2) y2 = N_y3 x1 y1 x2 y2 ∧
    D_y3 (beta * x1) (beta * x2) = D_y3 x1 x2 := by
  have h3 : beta ^ 3 = 1 := by
    linear_combination (beta - 1) * hbeta
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [N_x3]
    ring_nf
    simp [h3]
  · simp only [D_x3]
    ring
  · simp only [N_y3, N_x3]
    ring_nf
    simp [h3]
  · simp only [D_y3]
    have hsq : (beta * x2 - beta * x1) = beta * (x2 - x1) := by ring
    rw [hsq]
    ring_nf
    simp [h3]

/-- H2: `G_6`-quotient batch multi-target ECDLP work conservation.
With `M >= 1` targets, aggregate batch work `W_batch`, per-target work
`W_per`, `W_batch <= M * W_per`, and birthday floor
`M * (r - 1) <= 6 * c * W_batch^2`, both the single-target floor and the
per-target total-work floor hold. -/
theorem H2 (r M c W_batch W_per : Nat)
    (hM : 1 <= M) (hc : 1 <= c)
    (hper : W_batch <= M * W_per)
    (hbatch : M * (r - 1) <= 6 * c * W_batch ^ 2) :
    (r - 1 <= 6 * c * W_batch ^ 2) ∧
    (r - 1 <= 6 * c * M * W_per ^ 2) := by
  constructor
  · have h1 : r - 1 <= M * (r - 1) := by
      calc r - 1 = 1 * (r - 1) := by rw [one_mul]
        _ <= M * (r - 1) := Nat.mul_le_mul_right (r - 1) hM
    exact le_trans h1 hbatch
  · have hMpos : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM
    have hsq : W_batch ^ 2 <= (M * W_per) ^ 2 := sq_le_sq_of_le hper
    have hmul1 : 6 * c * W_batch ^ 2 <= 6 * c * (M * W_per) ^ 2 :=
      Nat.mul_le_mul_left (6 * c) hsq
    have hchain : M * (r - 1) <= 6 * c * (M * W_per) ^ 2 := le_trans hbatch hmul1
    have heq : 6 * c * (M * W_per) ^ 2 = M * (6 * c * M * W_per ^ 2) := by ring
    rw [heq] at hchain
    exact Nat.le_of_mul_le_mul_left hchain hMpos

/-- H3: pseudo-Mersenne sparse-reduction arithmetic-work conservation.
If each `G_6`-quotient group step costs `A_step >= 1` field operations,
each sparse reduction modulo `p = 2^k - c` costs `B_PM >= 1` arithmetic
operations, total arithmetic work satisfies
`W_arith >= B_PM * A_step * W_grp`, and `r - 1 <= 6 * c * W_grp^2`,
then `(B_PM * A_step)^2 * (r - 1) <= 6 * c * W_arith^2` and in
particular `r - 1 <= 6 * c * W_arith^2`. -/
theorem H3 (r c A_step B_PM W_grp W_arith : Nat)
    (hA : 1 <= A_step) (hB : 1 <= B_PM) (hc : 1 <= c)
    (hgrp : r - 1 <= 6 * c * W_grp ^ 2)
    (harith : B_PM * A_step * W_grp <= W_arith) :
    ((B_PM * A_step) ^ 2 * (r - 1) <= 6 * c * W_arith ^ 2) ∧
    (r - 1 <= 6 * c * W_arith ^ 2) := by
  have hBA : 1 <= B_PM * A_step := by
    calc 1 = 1 * 1 := by ring
      _ <= B_PM * A_step := Nat.mul_le_mul hB hA
  have hW1 : W_grp <= W_arith := by
    calc W_grp = 1 * W_grp := by rw [one_mul]
      _ <= (B_PM * A_step) * W_grp := Nat.mul_le_mul_right W_grp hBA
      _ <= W_arith := harith
  have hsqW : W_grp ^ 2 <= W_arith ^ 2 := sq_le_sq_of_le hW1
  have hmono : 6 * c * W_grp ^ 2 <= 6 * c * W_arith ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hsqW
  have hsecond : r - 1 <= 6 * c * W_arith ^ 2 := le_trans hgrp hmono
  have hsqA : (B_PM * A_step * W_grp) ^ 2 <= W_arith ^ 2 :=
    sq_le_sq_of_le harith
  have hL : (B_PM * A_step * W_grp) ^ 2 = (B_PM * A_step) ^ 2 * W_grp ^ 2 := by
    ring
  rw [hL] at hsqA
  have hmul : (B_PM * A_step) ^ 2 * (r - 1) <=
      (B_PM * A_step) ^ 2 * (6 * c * W_grp ^ 2) :=
    Nat.mul_le_mul_left ((B_PM * A_step) ^ 2) hgrp
  have hrearr : (B_PM * A_step) ^ 2 * (6 * c * W_grp ^ 2) =
      6 * c * ((B_PM * A_step) ^ 2 * W_grp ^ 2) := by ring
  rw [hrearr] at hmul
  have hfinal : (B_PM * A_step) ^ 2 * (r - 1) <= 6 * c * W_arith ^ 2 :=
    le_trans hmul (Nat.mul_le_mul_left (6 * c) hsqA)
  exact ⟨hfinal, hsecond⟩

/-- Real square-root corollary: `W_arith >= sqrt((r - 1) / (6 c))`, the
`Omega(sqrt(r/(6c)))` barrier. -/
theorem H3_real (r c W_arith : Nat) (hr : 1 <= r) (hc : 1 <= c)
    (h : (r : ℝ) - 1 <= 6 * (c : ℝ) * (W_arith : ℝ) ^ 2) :
    Real.sqrt (((r : ℝ) - 1) / (6 * (c : ℝ))) <= (W_arith : ℝ) := by
  have hrR : (1 : ℝ) <= (r : ℝ) := by exact_mod_cast hr
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hden : (0 : ℝ) < 6 * (c : ℝ) := by positivity
  have hWsq : ((r : ℝ) - 1) / (6 * (c : ℝ)) <= (W_arith : ℝ) ^ 2 := by
    rw [div_le_iff₀ hden]
    linarith
  have hsqrt := Real.sqrt_le_sqrt hWsq
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (Nat.cast_nonneg W_arith)] at hsqrt
  exact hsqrt

/-- Full reduction `H1 -> H2 -> H3 -> main_goal`. -/
theorem main {R : Type*} [CommRing R] (beta x1 y1 x2 y2 : R)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (r c M A_step B_PM W_grp W_batch W_per W_arith : Nat)
    (hM : 1 <= M) (hA : 1 <= A_step) (hB : 1 <= B_PM) (hc : 1 <= c)
    (hper : W_batch <= M * W_per)
    (hbatch : M * (r - 1) <= 6 * c * W_batch ^ 2)
    (hgrp : r - 1 <= 6 * c * W_grp ^ 2)
    (harith : B_PM * A_step * W_grp <= W_arith) :
    (N_x3 (beta * x1) y1 (beta * x2) y2 = N_x3 x1 y1 x2 y2 ∧
     D_x3 (beta * x1) (beta * x2) = beta ^ 2 * D_x3 x1 x2 ∧
     N_y3 (beta * x1) y1 (beta * x2) y2 = N_y3 x1 y1 x2 y2 ∧
     D_y3 (beta * x1) (beta * x2) = D_y3 x1 x2) ∧
    (r - 1 <= 6 * c * W_arith ^ 2) ∧
    ((B_PM * A_step) ^ 2 * (r - 1) <= 6 * c * W_arith ^ 2) ∧
    (r - 1 <= 6 * c * W_batch ^ 2) ∧
    (r - 1 <= 6 * c * M * W_per ^ 2) := by
  have h1 := H1 beta x1 y1 x2 y2 hbeta
  have h2 := H2 r M c W_batch W_per hM hc hper hbatch
  have h3 := H3 r c A_step B_PM W_grp W_arith hA hB hc hgrp harith
  exact ⟨h1, h3.2, h3.1, h2.1, h2.2⟩

/-- Explicit verified reduction statement for R1022. -/
theorem R1022_verified {R : Type*} [CommRing R] (beta x1 y1 x2 y2 : R)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (r c M A_step B_PM W_grp W_batch W_per W_arith : Nat)
    (hM : 1 <= M) (hA : 1 <= A_step) (hB : 1 <= B_PM) (hc : 1 <= c)
    (hper : W_batch <= M * W_per)
    (hbatch : M * (r - 1) <= 6 * c * W_batch ^ 2)
    (hgrp : r - 1 <= 6 * c * W_grp ^ 2)
    (harith : B_PM * A_step * W_grp <= W_arith) :
    (N_x3 (beta * x1) y1 (beta * x2) y2 = N_x3 x1 y1 x2 y2 ∧
     D_x3 (beta * x1) (beta * x2) = beta ^ 2 * D_x3 x1 x2 ∧
     N_y3 (beta * x1) y1 (beta * x2) y2 = N_y3 x1 y1 x2 y2 ∧
     D_y3 (beta * x1) (beta * x2) = D_y3 x1 x2) ∧
    (r - 1 <= 6 * c * W_arith ^ 2) ∧
    ((B_PM * A_step) ^ 2 * (r - 1) <= 6 * c * W_arith ^ 2) ∧
    (r - 1 <= 6 * c * W_batch ^ 2) ∧
    (r - 1 <= 6 * c * M * W_per ^ 2) :=
  main beta x1 y1 x2 y2 hbeta r c M A_step B_PM W_grp W_batch W_per W_arith
    hM hA hB hc hper hbatch hgrp harith

end ECDLP.R1022
