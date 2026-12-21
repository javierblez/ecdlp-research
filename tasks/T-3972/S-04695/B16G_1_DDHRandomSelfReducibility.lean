import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B16G_1

/-- A triple `(A, B, C)` is a Decisional Diffie-Hellman (DDH) tuple with respect to base `P`
    if there exist scalars `a, b : F` with `A = a • P`, `B = b • P`, `C = (a * b) • P`. -/
def IsDDH {F G : Type*} [Field F] [AddCommGroup G] [Module F G] (P A B C : G) : Prop :=
  ∃ a b : F, A = a • P ∧ B = b • P ∧ C = (a * b) • P

/-- Stadler (1996) / Naor-Reingold DDH random self-reducibility over ANY field `F` and `F`-module `G`:
    for any `u, w ≠ 0` and any `v : F`, the rerandomization
    `(A, B, C) ↦ (u • A + v • P, w • B, (u * w) • C + (v * w) • B)`
    preserves DDH tuples if and only if the input is a DDH tuple (worst-case to average-case DDH reduction). -/
theorem ddh_random_self_reducibility {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P A B C : G) (u v w : F) (hu : u ≠ 0) (hw : w ≠ 0) :
    IsDDH (F := F) P (u • A + v • P) (w • B) ((u * w) • C + (v * w) • B) ↔ IsDDH (F := F) P A B C := by
  constructor
  · rintro ⟨a', b', hA', hB', hC'⟩
    refine ⟨u⁻¹ * (a' - v), w⁻¹ * b', ?_, ?_, ?_⟩
    · have h1 : u • A = (a' - v) • P := by
        rw [sub_smul, ← hA']; abel
      calc A = (u⁻¹ * u) • A := by rw [inv_mul_cancel₀ hu, one_smul]
        _ = u⁻¹ • (u • A) := by rw [mul_smul]
        _ = u⁻¹ • ((a' - v) • P) := by rw [h1]
        _ = (u⁻¹ * (a' - v)) • P := by rw [smul_smul]
    · calc B = (w⁻¹ * w) • B := by rw [inv_mul_cancel₀ hw, one_smul]
        _ = w⁻¹ • (w • B) := by rw [mul_smul]
        _ = w⁻¹ • (b' • P) := by rw [hB']
        _ = (w⁻¹ * b') • P := by rw [smul_smul]
    · have huw : u * w ≠ 0 := mul_ne_zero hu hw
      have hvwB : (v * w) • B = (v * b') • P := by
        calc (v * w) • B = v • (w • B) := by rw [mul_smul]
          _ = v • (b' • P) := by rw [hB']
          _ = (v * b') • P := by rw [smul_smul]
      have h2 : (u * w) • C = ((a' - v) * b') • P := by
        have hsub : (u * w) • C = (a' * b') • P - (v * b') • P := by
          rw [← hvwB, ← hC']; abel
        rw [hsub, ← sub_smul]
        congr 1; ring
      calc C = ((u * w)⁻¹ * (u * w)) • C := by rw [inv_mul_cancel₀ huw, one_smul]
        _ = (u * w)⁻¹ • ((u * w) • C) := by rw [mul_smul]
        _ = (u * w)⁻¹ • (((a' - v) * b') • P) := by rw [h2]
        _ = ((u * w)⁻¹ * ((a' - v) * b')) • P := by rw [smul_smul]
        _ = (u⁻¹ * (a' - v) * (w⁻¹ * b')) • P := by
            congr 1
            rw [mul_inv]
            ring
  · rintro ⟨a, b, hA, hB, hC⟩
    refine ⟨u * a + v, w * b, ?_, ?_, ?_⟩
    · rw [hA, smul_smul, add_smul]
    · rw [hB, smul_smul]
    · rw [hC, hB, smul_smul, smul_smul, ← add_smul]
      congr 1; ring

end B16G_1
