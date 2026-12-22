import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B48E_2

def montToTed {F : Type*} [Field F] (u v : F) : F × F :=
  (u / v, (u - 1) / (u + 1))

def tedToMont {F : Type*} [Field F] (x y : F) : F × F :=
  ((1 + y) / (1 - y), (1 + y) / (x * (1 - y)))

/-- Explicit Birational Isomorphism Between Montgomery `B*v^2 = u^3 + A*u^2 + u` and Twisted Edwards
    `a*x^2 + y^2 = 1 + d*x^2*y^2` (`a = (A+2)/B`, `d = (A-2)/B`) over ANY `Field F` (`2 ≠ 0`). -/
theorem montgomery_twisted_edwards_birational_iso {F : Type*} [Field F]
    (A B : F) (h2 : (2 : F) ≠ 0) (hB : B ≠ 0) :
    let a := (A + 2) / B
    let d := (A - 2) / B
    (a - d = 4 / B ∧ 2 * (a + d) / (a - d) = A ∧ 4 / (a - d) = B) ∧
    (∀ u v : F, B * v ^ 2 = u ^ 3 + A * u ^ 2 + u → v ≠ 0 → u ≠ 0 → u + 1 ≠ 0 →
      let (x, y) := montToTed u v
      a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2 ∧
      1 - y ≠ 0 ∧ x ≠ 0 ∧ tedToMont x y = (u, v)) ∧
    (∀ x y : F, a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2 → x ≠ 0 → 1 - y ≠ 0 → 1 + y ≠ 0 →
      let (u, v) := tedToMont x y
      B * v ^ 2 = u ^ 3 + A * u ^ 2 + u ∧
      v ≠ 0 ∧ u + 1 ≠ 0 ∧ montToTed u v = (x, y)) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by field_simp [hB]; ring, ?_, ?_⟩
    · have had : (A + 2) / B - (A - 2) / B = 4 / B := by field_simp [hB]; ring
      rw [had]; field_simp [hB, h4]; ring
    · have had : (A + 2) / B - (A - 2) / B = 4 / B := by field_simp [hB]; ring
      rw [had]; field_simp [hB, h4]
  · intro u v hon hv hu hu1
    unfold montToTed; dsimp only
    have h1my : 1 - (u - 1) / (u + 1) = 2 / (u + 1) := by field_simp [hu1]; ring
    have h1my_ne : 1 - (u - 1) / (u + 1) ≠ 0 := by rw [h1my]; exact div_ne_zero h2 hu1
    have h1py : 1 + (u - 1) / (u + 1) = 2 * u / (u + 1) := by field_simp [hu1]; ring
    have hx_ne : u / v ≠ 0 := div_ne_zero hu hv
    refine ⟨?_, h1my_ne, hx_ne, ?_⟩
    · field_simp [hB, hv, hu1]
      have hsub : B * v ^ 2 = u ^ 3 + A * u ^ 2 + u := hon
      calc (A + 2) * u ^ 2 * (u + 1) ^ 2 + B * v ^ 2 * (u - 1) ^ 2
          = (A + 2) * u ^ 2 * (u + 1) ^ 2 + (u ^ 3 + A * u ^ 2 + u) * (u - 1) ^ 2 := by rw [hsub]
        _ = (u ^ 3 + A * u ^ 2 + u) * (u + 1) ^ 2 + u ^ 2 * (u - 1) ^ 2 * (A - 2) := by ring
        _ = B * v ^ 2 * (u + 1) ^ 2 + u ^ 2 * (u - 1) ^ 2 * (A - 2) := by rw [← hsub]
    · unfold tedToMont
      rw [h1py, h1my]
      apply Prod.ext
      · field_simp [h2, hu1]
      · field_simp [h2, hu, hv, hu1]
  · intro x y hon hx h1my h1py
    unfold tedToMont; dsimp only
    have hv_ne : (1 + y) / (x * (1 - y)) ≠ 0 := div_ne_zero h1py (mul_ne_zero hx h1my)
    have hu1 : (1 + y) / (1 - y) + 1 = 2 / (1 - y) := by field_simp [h1my]; ring
    have hu1_ne : (1 + y) / (1 - y) + 1 ≠ 0 := by rw [hu1]; exact div_ne_zero h2 h1my
    have hu_sub : (1 + y) / (1 - y) - 1 = 2 * y / (1 - y) := by field_simp [h1my]; ring
    have hcurve_B : (A + 2) * x ^ 2 + B * y ^ 2 = B + (A - 2) * x ^ 2 * y ^ 2 := by
      have hmul := congrArg (· * B) hon
      have h1 : ((A + 2) / B * x ^ 2 + y ^ 2) * B = (A + 2) * x ^ 2 + B * y ^ 2 := by field_simp [hB]
      have h2' : (1 + (A - 2) / B * x ^ 2 * y ^ 2) * B = B + (A - 2) * x ^ 2 * y ^ 2 := by field_simp [hB]
      rw [h1, h2'] at hmul; exact hmul
    have hBy : B * (1 - y ^ 2) = (A + 2) * x ^ 2 - (A - 2) * x ^ 2 * y ^ 2 := by
      calc B * (1 - y ^ 2) = (B + (A - 2) * x ^ 2 * y ^ 2) - (A - 2) * x ^ 2 * y ^ 2 - B * y ^ 2 := by ring
        _ = ((A + 2) * x ^ 2 + B * y ^ 2) - (A - 2) * x ^ 2 * y ^ 2 - B * y ^ 2 := by rw [← hcurve_B]
        _ = (A + 2) * x ^ 2 - (A - 2) * x ^ 2 * y ^ 2 := by ring
    refine ⟨?_, hv_ne, hu1_ne, ?_⟩
    · have hlhs : B * ((1 + y) / (x * (1 - y))) ^ 2 =
          (B * (1 + y) ^ 2 * (1 - y)) / (x ^ 2 * (1 - y) ^ 3) := by
        field_simp [hx, h1my]
      have hrhs : ((1 + y) / (1 - y)) ^ 3 + A * ((1 + y) / (1 - y)) ^ 2 + (1 + y) / (1 - y) =
          (((1 + y) ^ 3 + A * (1 + y) ^ 2 * (1 - y) + (1 + y) * (1 - y) ^ 2) * x ^ 2) / (x ^ 2 * (1 - y) ^ 3) := by
        field_simp [hx, h1my]
      rw [hlhs, hrhs]; congr 1
      calc B * (1 + y) ^ 2 * (1 - y)
          = (1 + y) * (B * (1 - y ^ 2)) := by ring
        _ = (1 + y) * ((A + 2) * x ^ 2 - (A - 2) * x ^ 2 * y ^ 2) := by rw [hBy]
        _ = ((1 + y) ^ 3 + A * (1 + y) ^ 2 * (1 - y) + (1 + y) * (1 - y) ^ 2) * x ^ 2 := by ring
    · unfold montToTed
      rw [hu_sub, hu1]
      apply Prod.ext
      · field_simp [hx, h1my, h1py]
      · field_simp [h2, h1my]

end B48E_2
