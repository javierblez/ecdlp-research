import Mathlib.Tactic

/-!
# T-8291 companion: Rubin-Silverberg T_2 Cayley rational bijection with G_{Phi_6}(F_{p^12})

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R397J0`.

Proves `ECDLP.R397J0.H1`:
1. `(c^2 + v)^2 - v * (2 * c)^2 = (c^2 - v)^2` (establishing unitary norm `1`
   for `(c + w) / (c - w) = ((c^2 + v) + 2*c*w) / (c^2 - v)` in `K[w]/(w^2 - v)`).
2. Whenever `a^2 - v * b^2 = 1`, both `(a + 1)^2 + v * b^2 = 2 * a * (a + 1)`
   and `(a + 1)^2 - v * b^2 = 2 * (a + 1)` hold (proving `c = (a + 1) / b` is
   the exact rational inverse).

Companion field-level theorems certify the exact rational norm-1 property,
both round-trip inverse identities (`decompress (compress (a, b)) = (a, b)`
and `compress (decompress c) = c`), and the torus Cayley multiplication law.
-/

namespace ECDLP.R397J0

/-- **T-8291 target theorem `ECDLP.R397J0.H1`**: polynomial core of the
Rubin-Silverberg `T_2` Cayley rational bijection over any commutative ring `R`. -/
theorem H1 {R : Type*} [CommRing R] (v c a b : R)
    (hnorm : a ^ 2 - v * b ^ 2 = 1) :
    (c ^ 2 + v) ^ 2 - v * (2 * c) ^ 2 = (c ^ 2 - v) ^ 2 ∧
    (a + 1) ^ 2 + v * b ^ 2 = 2 * a * (a + 1) ∧
    (a + 1) ^ 2 - v * b ^ 2 = 2 * (a + 1) := by
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination -hnorm
  · linear_combination hnorm

/-- Field-level unitary norm certification: for `c^2 - v ≠ 0`, the Cayley image
`((c^2 + v)/(c^2 - v), (2*c)/(c^2 - v))` satisfies `a^2 - v*b^2 = 1`. -/
theorem cayley_unitary_norm {F : Type*} [Field F] (v c : F)
    (hden : c ^ 2 - v ≠ 0) :
    ((c ^ 2 + v) / (c ^ 2 - v)) ^ 2 - v * ((2 * c) / (c ^ 2 - v)) ^ 2 = 1 := by
  field_simp [hden]
  ring

/-- Field-level round-trip `decompress (compress (a, b)) = (a, b)` for any
unitary element `(a, b)` with `a^2 - v*b^2 = 1`, `b ≠ 0`, `a + 1 ≠ 0`, `2 ≠ 0`. -/
theorem cayley_decompress_compress {F : Type*} [Field F] (v a b : F)
    (hnorm : a ^ 2 - v * b ^ 2 = 1)
    (hb : b ≠ 0)
    (ha1 : a + 1 ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    let c : F := (a + 1) / b
    c ^ 2 - v ≠ 0 ∧
    (c ^ 2 + v) / (c ^ 2 - v) = a ∧
    (2 * c) / (c ^ 2 - v) = b := by
  intro c
  have h1 := (H1 v c a b hnorm).2.1
  have h2_id := (H1 v c a b hnorm).2.2
  have hden_eq : c ^ 2 - v = (2 * (a + 1)) / b ^ 2 := by
    dsimp only [c]
    field_simp [hb]
    linear_combination h2_id
  have hnum_eq : c ^ 2 + v = (2 * a * (a + 1)) / b ^ 2 := by
    dsimp only [c]
    field_simp [hb]
    linear_combination h1
  have hden_ne : c ^ 2 - v ≠ 0 := by
    rw [hden_eq]
    exact div_ne_zero (mul_ne_zero h2 ha1) (pow_ne_zero 2 hb)
  refine ⟨hden_ne, ?_, ?_⟩
  · rw [hnum_eq, hden_eq]
    field_simp [hb, ha1, h2]
  · rw [hden_eq]
    dsimp only [c]
    field_simp [hb, ha1, h2]

/-- Field-level round-trip `compress (decompress c) = c` for `c ≠ 0`,
`c^2 - v ≠ 0`, and `2 ≠ 0`. -/
theorem cayley_compress_decompress {F : Type*} [Field F] (v c : F)
    (hc : c ≠ 0)
    (hden : c ^ 2 - v ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    let a : F := (c ^ 2 + v) / (c ^ 2 - v)
    let b : F := (2 * c) / (c ^ 2 - v)
    b ≠ 0 ∧ (a + 1) / b = c := by
  intro a b
  have hb_ne : b ≠ 0 := div_ne_zero (mul_ne_zero h2 hc) hden
  refine ⟨hb_ne, ?_⟩
  dsimp only [a, b]
  field_simp [hc, hden, h2]
  ring

/-- Polynomial numerator/denominator identity for the `T_2` Cayley group law:
`(c1 + w)/(c1 - w) * (c2 + w)/(c2 - w) = (c3 + w)/(c3 - w)` with
`c3 = (c1*c2 + v)/(c1 + c2)` corresponds to
`((c1^2+v)*(c2^2+v) + v*(2*c1)*(2*c2), (c1^2+v)*(2*c2) + (2*c1)*(c2^2+v))`
matching `((c1*c2+v)^2 + v*(c1+c2)^2, 2*(c1*c2+v)*(c1+c2))`. -/
theorem cayley_group_law_poly {R : Type*} [CommRing R] (v c1 c2 : R) :
    (c1 ^ 2 + v) * (c2 ^ 2 + v) + v * (2 * c1) * (2 * c2) =
      (c1 * c2 + v) ^ 2 + v * (c1 + c2) ^ 2 ∧
    (c1 ^ 2 + v) * (2 * c2) + (2 * c1) * (c2 ^ 2 + v) =
      2 * (c1 * c2 + v) * (c1 + c2) ∧
    (c1 ^ 2 - v) * (c2 ^ 2 - v) =
      (c1 * c2 + v) ^ 2 - v * (c1 + c2) ^ 2 := by
  refine ⟨by ring, by ring, by ring⟩

end ECDLP.R397J0
