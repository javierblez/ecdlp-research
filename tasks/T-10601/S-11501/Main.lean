import Mathlib

/-!
# ECDLP.R1112.H3: JKST probability-floor collapse

This file proves `ECDLP.R1112.H3` with zero `sorry` and only standard axioms.

For natural numbers `K, r, Tlift, Wxedni, u, Hmax, Trel, Wbal`:

1. If `K^2 >= r`, `Tlift >= 1`, and `Wxedni = K * Tlift`, then
   `Wxedni^2 >= r`.
2. If `K * (u * Hmax) >= r`, `Trel >= u * Hmax`, and
   `Wbal = K + Trel`, then AM-GM gives `Wbal^2 >= 4 * r`.

The first clause is the JKST low-rank probability-floor collapse: `K`
independent lifting trials with a floor `K^2 >= r` force squared work at least
`r`.  The second clause is the balanced trial-plus-relation-search collapse:
AM-GM on `K + Trel`, combined with the height-dimension floor
`K * (u * Hmax) >= r`, forces squared balanced work at least `4 * r`.

No elliptic-curve rank assumption is needed here: these are the abstract
arithmetic conservation consequences of the stated floors.
-/

namespace ECDLP.R1112

/-- `ECDLP.R1112.H3`: JKST probability-floor collapse.

Clause (1): `K^2 >= r`, `Tlift >= 1`, `Wxedni = K * Tlift` imply
`Wxedni^2 >= r`.
Clause (2): `K * (u * Hmax) >= r`, `Trel >= u * Hmax`,
`Wbal = K + Trel` imply `Wbal^2 >= 4 * r` by AM-GM. -/
theorem H3 (K r Tlift Wxedni u Hmax Trel Wbal : ℕ)
    (hFloor : K ^ 2 ≥ r)
    (hLift : Tlift ≥ 1)
    (hWx : Wxedni = K * Tlift)
    (hHeightFloor : K * (u * Hmax) ≥ r)
    (hRel : Trel ≥ u * Hmax)
    (hWbal : Wbal = K + Trel) :
    Wxedni ^ 2 ≥ r ∧ Wbal ^ 2 ≥ 4 * r := by
  constructor
  · -- Clause (1): square the lifting floor and use `Tlift >= 1`.
    have hT2 : 1 ≤ Tlift * Tlift := by
      have h1 : 1 * 1 ≤ Tlift * Tlift := Nat.mul_le_mul hLift hLift
      simpa using h1
    have hWxSq : Wxedni * Wxedni = (K * K) * (Tlift * Tlift) := by
      rw [hWx]
      ring
    have hKK : K * K ≤ Wxedni * Wxedni := by
      rw [hWxSq]
      have h := Nat.mul_le_mul_left (K * K) hT2
      simpa using h
    have hFloor' : r ≤ K * K := by
      simpa [pow_two] using hFloor
    have hsq : r ≤ Wxedni * Wxedni := le_trans hFloor' hKK
    simpa [pow_two] using hsq
  · -- Clause (2): AM-GM plus the height-dimension floor.
    have hamgm : 4 * (K * Trel) ≤ (K + Trel) * (K + Trel) := by
      nlinarith [sq_nonneg (K - Trel : ℤ)]
    have hKrel : K * Trel ≥ r := by
      have h1 : K * (u * Hmax) ≤ K * Trel := Nat.mul_le_mul_left K hRel
      exact le_trans hHeightFloor h1
    have h4 : 4 * r ≤ 4 * (K * Trel) := Nat.mul_le_mul_left 4 hKrel
    have hchain : 4 * r ≤ (K + Trel) * (K + Trel) := le_trans h4 hamgm
    simpa [hWbal, pow_two] using hchain

/-- Main theorem alias matching `ECDLP.R1112.main` in `reductions/R1112.lean`. -/
theorem main (K r Tlift Wxedni u Hmax Trel Wbal : ℕ)
    (hFloor : K ^ 2 ≥ r)
    (hLift : Tlift ≥ 1)
    (hWx : Wxedni = K * Tlift)
    (hHeightFloor : K * (u * Hmax) ≥ r)
    (hRel : Trel ≥ u * Hmax)
    (hWbal : Wbal = K + Trel) :
    Wxedni ^ 2 ≥ r ∧ Wbal ^ 2 ≥ 4 * r :=
  H3 K r Tlift Wxedni u Hmax Trel Wbal
    hFloor hLift hWx hHeightFloor hRel hWbal

end ECDLP.R1112

/-- Root-level compatibility alias for `ECDLP.R1112.H3`. -/
theorem ECDLP_R1112_H3 (K r Tlift Wxedni u Hmax Trel Wbal : ℕ)
    (hFloor : K ^ 2 ≥ r)
    (hLift : Tlift ≥ 1)
    (hWx : Wxedni = K * Tlift)
    (hHeightFloor : K * (u * Hmax) ≥ r)
    (hRel : Trel ≥ u * Hmax)
    (hWbal : Wbal = K + Trel) :
    Wxedni ^ 2 ≥ r ∧ Wbal ^ 2 ≥ 4 * r :=
  ECDLP.R1112.H3 K r Tlift Wxedni u Hmax Trel Wbal
    hFloor hLift hWx hHeightFloor hRel hWbal
