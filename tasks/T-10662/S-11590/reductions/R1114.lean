import Mathlib

/-!
# ECDLP.R1114.H2 — Paterson-Stockmeyer Evaluation Conservation

This file gives a self-contained, zero-`sorry` Lean 4 proof of the
arithmetic conservation theorems underlying `ECDLP.R1114.H2` and
`ECDLP.R1114.prove_H2`.

Hypotheses (all over `Nat`):

* Step 1 degree-floor premises: `M <= 4 * d` (degree-`4` doubling-map
  root-counting bound) and `r - 1 <= 2 * c * M` (1/c-fraction subgroup
  coverage).  They re-derive the Step 1 degree floor
  `r - 1 <= 8 * c * d` (`H2_combined`).
* Paterson-Stockmeyer decomposition premises: `m * g >= d` (baby steps
  times giant steps cover the degree-`d` interpolation) and total
  work `W >= m + g`.

Conclusions:

* `W ^ 2 >= 4 * d` (the algebraic evaluation cost of a degree-`d`
  interpolation satisfies `W_PS^2 >= 4 d`),
* `2 * c * W ^ 2 >= r - 1` (the Step 1 degree floor
  `8 * c * d >= r - 1` forces `2 * c * W^2 >= r - 1`).

The geometric premises are algebraic-geometry model hypotheses and are
not proved here; only their arithmetic consequence is proved in Lean 4.
-/

namespace ECDLP.R1114

/-- Integer AM-GM: `2 * m * g <= m * m + g * g`. -/
theorem amgm_ps (m g : Nat) : 2 * m * g <= m * m + g * g := by
  rcases le_total m g with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le k, sq_nonneg (k : ℤ)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le k, sq_nonneg (k : ℤ)]

/-- Integer AM-GM: `4 * m * g <= (m + g)^2`. -/
theorem amgm_sq (m g : Nat) : 4 * m * g <= (m + g) ^ 2 := by
  rcases le_total m g with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le k, sq_nonneg (k : ℤ)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le k, sq_nonneg (k : ℤ)]

/-- Paterson-Stockmeyer work lower bound: `m * g >= d` and
`W >= m + g` force `W^2 >= 4 * d`. -/
theorem H2_core (d m g W : Nat)
    (hmg : m * g >= d) (hW : W >= m + g) :
    W ^ 2 >= 4 * d := by
  have hamgm : 4 * (m * g) <= (m + g) ^ 2 := by
    have h := amgm_sq m g
    calc
      4 * (m * g) = 4 * m * g := by ring
      _ <= (m + g) ^ 2 := h
  have h4d : 4 * d <= 4 * (m * g) := Nat.mul_le_mul_left 4 hmg
  have hsq : (m + g) ^ 2 <= W ^ 2 := by
    have h := Nat.mul_le_mul hW hW
    simpa [pow_two] using h
  exact le_trans (le_trans h4d hamgm) hsq

/-- Step 1 degree floor re-derived: `M <= 4 * d` and
`r - 1 <= 2 * c * M` imply `r - 1 <= 8 * c * d`. -/
theorem H2_combined (c d M r : Nat)
    (hdeg : M <= 4 * d) (hcov : r - 1 <= 2 * c * M) :
    r - 1 <= 8 * c * d := by
  calc
    r - 1 <= 2 * c * M := hcov
    _ <= 2 * c * (4 * d) := Nat.mul_le_mul_left (2 * c) hdeg
    _ = 8 * c * d := by ring

/-- H2: the Paterson-Stockmeyer evaluation conservation theorem.
From `m * g >= d` and `W >= m + g` we get `W^2 >= 4 * d`;
combined with the Step 1 degree floor we get
`2 * c * W^2 >= r - 1`. -/
theorem H2 (c d M r m g W : Nat)
    (hdeg : M <= 4 * d) (hcov : r - 1 <= 2 * c * M)
    (hmg : m * g >= d) (hW : W >= m + g) :
    (W ^ 2 >= 4 * d) ∧ (2 * c * W ^ 2 >= r - 1) := by
  have h1 : W ^ 2 >= 4 * d := H2_core d m g W hmg hW
  have h2 : r - 1 <= 8 * c * d := H2_combined c d M r hdeg hcov
  have hle : 8 * c * d <= 2 * c * W ^ 2 := by
    have h4d : 4 * d <= W ^ 2 := h1
    have h2c : 2 * c * (4 * d) <= 2 * c * W ^ 2 := Nat.mul_le_mul_left (2 * c) h4d
    calc
      8 * c * d = 2 * c * (4 * d) := by ring
      _ <= 2 * c * W ^ 2 := h2c
  exact ⟨h1, le_trans h2 hle⟩

/-- H2_of_work: the work-only corollary. With the Step 1 degree floor
`r - 1 <= 8 * c * d` and the evaluation work lower bound
`W^2 >= 4 * d`, the conclusion `2 * c * W^2 >= r - 1` follows. -/
theorem H2_of_work (c d M r W : Nat)
    (hdeg : M <= 4 * d) (hcov : r - 1 <= 2 * c * M)
    (hW : W ^ 2 >= 4 * d) :
    2 * c * W ^ 2 >= r - 1 := by
  have h2 : r - 1 <= 8 * c * d := H2_combined c d M r hdeg hcov
  have hle : 8 * c * d <= 2 * c * W ^ 2 := by
    have h2c : 2 * c * (4 * d) <= 2 * c * W ^ 2 := Nat.mul_le_mul_left (2 * c) hW
    calc
      8 * c * d = 2 * c * (4 * d) := by ring
      _ <= 2 * c * W ^ 2 := h2c
  exact le_trans h2 hle

/-- Universal closure of the H2 conservation theorem over all parameters. -/
theorem prove_H2 :
    ∀ (c d M r m g W : Nat),
      M <= 4 * d → r - 1 <= 2 * c * M → m * g >= d → W >= m + g →
      ((W ^ 2 >= 4 * d) ∧ (2 * c * W ^ 2 >= r - 1)) := by
  intro c d M r m g W hdeg hcov hmg hW
  exact H2 c d M r m g W hdeg hcov hmg hW

/-- Main theorem package for H2 (Paterson-Stockmeyer evaluation
conservation and its Step 1 combination). -/
theorem main :
    ∀ (c d M r m g W : Nat),
      M <= 4 * d → r - 1 <= 2 * c * M → m * g >= d → W >= m + g →
      ((W ^ 2 >= 4 * d) ∧ (2 * c * W ^ 2 >= r - 1)) :=
  prove_H2

end ECDLP.R1114

/-- Root-level alias mirroring the task naming convention. -/
theorem ECDLP_R1114_H2 :
    ∀ (c d M r m g W : Nat),
      M <= 4 * d → r - 1 <= 2 * c * M → m * g >= d → W >= m + g →
      ((W ^ 2 >= 4 * d) ∧ (2 * c * W ^ 2 >= r - 1)) :=
  ECDLP.R1114.prove_H2
