import Mathlib

/-!
# `ECDLP.R1125.H1`: Semaev 2-Decomposition Factor-Base Conservation

Zero-`sorry`, zero-custom-axiom Lean 4 proof of the first step of reduction
R1125.  In Semaev's 2-decomposition (`f_3`) index calculus over a prime-field
elliptic curve with a prime-order subgroup of order `r`, let `F ≥ 1` be the
factor-base size, let `T_rel` be the relation-trial bound with
`r ≤ T_rel * F^2`, let `W_rel` be relation-collection work with
`F * T_rel ≤ W_rel`, let `W_LA` be linear-algebra work with `F^2 ≤ W_LA`, and
let `W_tot` be total work with `W_rel + W_LA ≤ W_tot`.  The file proves

```
27 * r^2 ≤ 4 * W_tot^3  ∧  r ≤ W_tot^2,
```

using the exact cubic AM-GM identity

```
4 * (a + b)^3 - 27 * a^2 * b = (a - 2*b)^2 * (4*a + b) ≥ 0.
```

All arithmetic is over `ℕ`; the only imported module is `Mathlib`.
-/

namespace ECDLP
namespace R1125

/-- Cubic AM-GM for natural numbers: `27 * a^2 * b ≤ 4 * (a + b)^3`.
Proved over the integers from the exact non-negative factorisation
`(a - 2b)^2 * (4a + b)`; `a, b ≥ 0` gives `4a + b ≥ 0`. -/
theorem cubic_amgm (a b : ℕ) :
    27 * a ^ 2 * b ≤ 4 * (a + b) ^ 3 := by
  have h : (27 : ℤ) * (a : ℤ) ^ 2 * (b : ℤ) ≤
      4 * ((a : ℤ) + (b : ℤ)) ^ 3 := by
    have hid : 4 * ((a : ℤ) + (b : ℤ)) ^ 3 - 27 * (a : ℤ) ^ 2 * (b : ℤ)
        = ((a : ℤ) - 2 * (b : ℤ)) ^ 2 * (4 * (a : ℤ) + (b : ℤ)) := by
      ring
    have hlin : (0 : ℤ) ≤ 4 * (a : ℤ) + (b : ℤ) := by
      positivity
    have hprod : 0 ≤ ((a : ℤ) - 2 * (b : ℤ)) ^ 2 * (4 * (a : ℤ) + (b : ℤ)) := by
      exact mul_nonneg (sq_nonneg _) hlin
    have hnonneg : 0 ≤ 4 * ((a : ℤ) + (b : ℤ)) ^ 3
        - 27 * (a : ℤ) ^ 2 * (b : ℤ) := by
      rw [hid]
      exact hprod
    linarith
  exact_mod_cast h

/-- The first reduction R1125 step: Semaev 2-decomposition factor-base
conservation.  From the trial bound `r ≤ T_rel * F^2`, the work bounds
`F * T_rel ≤ W_rel`, `F^2 ≤ W_LA`, and the total-work bound
`W_rel + W_LA ≤ W_tot` (with `F ≥ 1`), derive the cubic AM-GM floor
`27 * r^2 ≤ 4 * W_tot^3` and the square-root floor `r ≤ W_tot^2`. -/
theorem H1 (F T_rel W_rel W_LA W_tot r : ℕ)
    (hF : 1 ≤ F)
    (hTrial : r ≤ T_rel * F ^ 2)
    (hRel : F * T_rel ≤ W_rel)
    (hLA : F ^ 2 ≤ W_LA)
    (hTot : W_rel + W_LA ≤ W_tot) :
    27 * r ^ 2 ≤ 4 * W_tot ^ 3 ∧ r ≤ W_tot ^ 2 := by
  -- Intermediate total: P = F * T_rel + F^2 = F * (T_rel + F).
  let P : ℕ := F * T_rel + F ^ 2
  have hP_eq : P = F * (T_rel + F) := by
    dsimp [P]
    ring
  have hP_le_W : P ≤ W_tot := by
    have h1 : F * T_rel + F ^ 2 ≤ W_rel + W_LA :=
      Nat.add_le_add hRel hLA
    exact le_trans h1 hTot
  have hFpos : 0 < F := lt_of_lt_of_le zero_lt_one hF
  have hF2pos : 0 < F ^ 2 := by positivity
  have hF2_le_P : F ^ 2 ≤ P := by
    dsimp [P]
    omega
  have hP_pos : 0 < P := lt_of_lt_of_le hF2pos hF2_le_P
  -- The trial quantity is dominated by P^2.
  have hr_le_P2 : r ≤ P ^ 2 := by
    have h1 : T_rel * F ^ 2 ≤ F ^ 2 * (T_rel + F) ^ 2 := by
      have h2 : T_rel ≤ (T_rel + F) ^ 2 := by
        nlinarith [Nat.zero_le (T_rel + F)]
      calc
        T_rel * F ^ 2 = F ^ 2 * T_rel := by ring
        _ ≤ F ^ 2 * (T_rel + F) ^ 2 := Nat.mul_le_mul_left (F ^ 2) h2
    have h2 : F ^ 2 * (T_rel + F) ^ 2 = P ^ 2 := by
      rw [hP_eq]
      ring
    exact le_trans hTrial (le_trans h1 (le_of_eq h2))
  -- Cubic AM-GM after scaling by F^3.
  have hcubic : 27 * T_rel ^ 2 * F ^ 4 ≤ 4 * P ^ 3 := by
    have ham := cubic_amgm T_rel F
    have hmul := Nat.mul_le_mul_right (F ^ 3) ham
    calc
      27 * T_rel ^ 2 * F ^ 4
          = 27 * T_rel ^ 2 * F * F ^ 3 := by ring
      _ ≤ 4 * (T_rel + F) ^ 3 * F ^ 3 := hmul
      _ = 4 * (F * (T_rel + F)) ^ 3 := by ring
      _ = 4 * P ^ 3 := by rw [← hP_eq]
  have h27 : 27 * r ^ 2 ≤ 27 * T_rel ^ 2 * F ^ 4 := by
    have h1 : r ^ 2 ≤ (T_rel * F ^ 2) ^ 2 := Nat.pow_le_pow_left hTrial 2
    calc
      27 * r ^ 2 ≤ 27 * (T_rel * F ^ 2) ^ 2 := Nat.mul_le_mul_left 27 h1
      _ = 27 * T_rel ^ 2 * F ^ 4 := by ring
  have h4P : 4 * P ^ 3 ≤ 4 * W_tot ^ 3 :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hP_le_W 3)
  have hfinal : 27 * r ^ 2 ≤ 4 * W_tot ^ 3 :=
    le_trans (le_trans h27 hcubic) h4P
  -- The square-root floor follows from P ≤ W_tot and W_tot ≥ 1.
  have hr_sq : r ≤ W_tot ^ 2 :=
    le_trans hr_le_P2 (Nat.pow_le_pow_left hP_le_W 2)
  exact ⟨hfinal, hr_sq⟩

/-- Root alias: the full R1125 Step 1 statement. -/
theorem main (F T_rel W_rel W_LA W_tot r : ℕ)
    (hF : 1 ≤ F)
    (hTrial : r ≤ T_rel * F ^ 2)
    (hRel : F * T_rel ≤ W_rel)
    (hLA : F ^ 2 ≤ W_LA)
    (hTot : W_rel + W_LA ≤ W_tot) :
    27 * r ^ 2 ≤ 4 * W_tot ^ 3 ∧ r ≤ W_tot ^ 2 :=
  H1 F T_rel W_rel W_LA W_tot r hF hTrial hRel hLA hTot

end R1125
end ECDLP
