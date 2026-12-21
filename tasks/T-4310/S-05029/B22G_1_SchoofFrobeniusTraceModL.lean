import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring

namespace B22G_1

/-- Schoof's Point-Counting Algorithm Trace-Mod-`l` Uniqueness & `E[l]` Stability Theorem in ANY
    `AddCommGroup G` with Frobenius endomorphism `π : G →+ G`:
    1. `E[l]` stability: `l • P = 0 → l • π(P) = 0 ∧ l • π^[2](P) = 0`.
    2. Trace-mod-`l` uniqueness: if `π(P)` has exact order `l` (`∀ k : ℤ, k • π(P) = 0 → l ∣ k`) and
       `π^[2](P) + p • P = t1 • π(P) = t2 • π(P)`, then `l ∣ (t1 - t2)`! -/
theorem schoof_trace_mod_l_uniqueness {G : Type*} [AddCommGroup G] (π : G →+ G) (P : G)
    (l p t1 t2 : ℤ)
    (hlP : l • P = 0)
    (hord : ∀ k : ℤ, k • π P = 0 → l ∣ k)
    (h1 : π^[2] P + p • P = t1 • π P)
    (h2 : π^[2] P + p • P = t2 • π P) :
    (l • π P = 0 ∧ l • π^[2] P = 0) ∧ (l ∣ (t1 - t2)) := by
  have hπ1 : l • π P = 0 := by rw [← map_zsmul, hlP, map_zero]
  have hπ2 : l • π^[2] P = 0 := by
    change l • π (π P) = 0
    rw [← map_zsmul, hπ1, map_zero]
  refine ⟨⟨hπ1, hπ2⟩, ?_⟩
  apply hord (t1 - t2)
  rw [sub_zsmul, ← h1, ← h2, add_neg_cancel]

/-- Explicit `l = 2` Schoof Parity Criterion over ANY `Field F` (`2 ≠ 0`):
    a point `(x0, y0)` on `y^2 = x^3 + a*x + b` is a 2-torsion point (`(x0, -y0) = (x0, y0)`)
    if and only if `y0 = 0`, which holds if and only if `x0^3 + a*x0 + b = 0`! -/
theorem schoof_l2_torsion_criterion {F : Type*} [Field F] (a b x0 y0 : F)
    (h2 : (2 : F) ≠ 0) (hpt : y0 ^ 2 = x0 ^ 3 + a * x0 + b) :
    ((x0, -y0) = (x0, y0) ↔ y0 = 0) ∧ (y0 = 0 ↔ x0 ^ 3 + a * x0 + b = 0) := by
  constructor
  · constructor
    · intro h
      have hy : -y0 = y0 := congrArg Prod.snd h
      have h2y : (2 : F) * y0 = 0 := by
        calc (2 : F) * y0 = y0 + y0 := by ring
          _ = y0 + -y0 := by rw [hy]
          _ = 0 := add_neg_cancel y0
      exact (mul_eq_zero.mp h2y).resolve_left h2
    · intro hy; rw [hy, neg_zero]
  · constructor
    · intro hy; rw [← hpt, hy]; ring
    · intro hcubic
      have hsq : y0 ^ 2 = 0 := by rw [hpt, hcubic]
      exact sq_eq_zero_iff.mp hsq

end B22G_1
