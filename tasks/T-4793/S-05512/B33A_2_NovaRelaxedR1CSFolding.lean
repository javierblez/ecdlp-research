import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B33A_2

/-- Nova (Kothapalli-Setty-Tzialla CRYPTO 2022) Relaxed-R1CS IVC Folding Completeness &
    3-Transcript Vandermonde Extraction Soundness Theorem over ANY `Field F`. -/
theorem nova_relaxed_r1cs_folding_and_extraction {F : Type*} [Field F] {ι : Type*}
    (a1 b1 c1 e1 a2 b2 c2 e2 : ι → F) (u1 u2 r : F)
    (h1 : ∀ j, a1 j * b1 j = u1 * c1 j + e1 j)
    (h2 : ∀ j, a2 j * b2 j = u2 * c2 j + e2 j) :
    let T : ι → F := fun j => a1 j * b2 j + a2 j * b1 j - u1 * c2 j - u2 * c1 j
    let a' : ι → F := fun j => a1 j + r * a2 j
    let b' : ι → F := fun j => b1 j + r * b2 j
    let c' : ι → F := fun j => c1 j + r * c2 j
    let u' : F := u1 + r * u2
    let e' : ι → F := fun j => e1 j + r * T j + r ^ 2 * e2 j
    (∀ j, a' j * b' j = u' * c' j + e' j) ∧
    (∀ (x0 x1 x2 r1 r2 r3 : F), r1 ≠ r2 → r2 ≠ r3 → r1 ≠ r3 →
      x0 + r1 * x1 + r1 ^ 2 * x2 = 0 →
      x0 + r2 * x1 + r2 ^ 2 * x2 = 0 →
      x0 + r3 * x1 + r3 ^ 2 * x2 = 0 →
      x0 = 0 ∧ x1 = 0 ∧ x2 = 0) := by
  dsimp only
  constructor
  · intro j
    calc (a1 j + r * a2 j) * (b1 j + r * b2 j)
        = (a1 j * b1 j) + r * (a1 j * b2 j + a2 j * b1 j) + r ^ 2 * (a2 j * b2 j) := by ring
      _ = (u1 * c1 j + e1 j) + r * (a1 j * b2 j + a2 j * b1 j) + r ^ 2 * (u2 * c2 j + e2 j) := by
            rw [h1 j, h2 j]
      _ = (u1 + r * u2) * (c1 j + r * c2 j) +
          (e1 j + r * (a1 j * b2 j + a2 j * b1 j - u1 * c2 j - u2 * c1 j) + r ^ 2 * e2 j) := by ring
  · intro x0 x1 x2 r1 r2 r3 h12 h23 h13 hp1 hp2 hp3
    have hd12 : r1 - r2 ≠ 0 := sub_ne_zero.mpr h12
    have hd23 : r2 - r3 ≠ 0 := sub_ne_zero.mpr h23
    have hd13 : r1 - r3 ≠ 0 := sub_ne_zero.mpr h13
    have eq12 : x1 + (r1 + r2) * x2 = 0 := by
      have hsub : (r1 - r2) * (x1 + (r1 + r2) * x2) = 0 := by
        calc (r1 - r2) * (x1 + (r1 + r2) * x2)
            = (x0 + r1 * x1 + r1 ^ 2 * x2) - (x0 + r2 * x1 + r2 ^ 2 * x2) := by ring
          _ = 0 - 0 := by rw [hp1, hp2]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hsub).resolve_left hd12
    have eq23 : x1 + (r2 + r3) * x2 = 0 := by
      have hsub : (r2 - r3) * (x1 + (r2 + r3) * x2) = 0 := by
        calc (r2 - r3) * (x1 + (r2 + r3) * x2)
            = (x0 + r2 * x1 + r2 ^ 2 * x2) - (x0 + r3 * x1 + r3 ^ 2 * x2) := by ring
          _ = 0 - 0 := by rw [hp2, hp3]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hsub).resolve_left hd23
    have hx2 : x2 = 0 := by
      have hsub : (r1 - r3) * x2 = 0 := by
        calc (r1 - r3) * x2 = (x1 + (r1 + r2) * x2) - (x1 + (r2 + r3) * x2) := by ring
          _ = 0 - 0 := by rw [eq12, eq23]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hsub).resolve_left hd13
    have hx1 : x1 = 0 := by
      calc x1 = (x1 + (r1 + r2) * x2) - (r1 + r2) * x2 := by ring
        _ = 0 - (r1 + r2) * 0 := by rw [eq12, hx2]
        _ = 0 := by ring
    have hx0 : x0 = 0 := by
      calc x0 = (x0 + r1 * x1 + r1 ^ 2 * x2) - r1 * x1 - r1 ^ 2 * x2 := by ring
        _ = 0 - r1 * 0 - r1 ^ 2 * 0 := by rw [hp1, hx1, hx2]
        _ = 0 := by ring
    exact ⟨hx0, hx1, hx2⟩

end B33A_2
