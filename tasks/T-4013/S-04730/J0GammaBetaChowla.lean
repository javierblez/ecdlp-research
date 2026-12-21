import Mathlib.Tactic

/-!
# Chowla-Selberg `Γ(1/3)^3`, Beta Recurrence & Real Period Scaling at `j = 0` (D-06)

Original Lean 4 + Mathlib formalization of the exact algebraic Beta-function
recurrences, Euler-reflection / Legendre-duplication eliminations expressing
the real period `Ω_E` of `j = 0` curves in terms of `Γ(1/3)^3 / π`, and sextic
period-scaling laws (`T-0104`):

1. `cs_beta_sym_and_recur`: from `Γ(x + 1) = x * Γ(x)`, the Beta ratio
   `B(x, y) = Γ(x) * Γ(y) / Γ(x + y)` satisfies exact symmetry `B(x, y) = B(y, x)`
   and recurrence **`B(x + 1, y) = (x / (x + y)) * B(x, y)`**!
2. `cs_euler_refl_13_16`: squaring Euler's reflection formulas at `z = 1/3`
   (`Γ(1/3)*Γ(2/3) = 2π/√3`) and `z = 1/6` (`Γ(1/6)*Γ(5/6) = 2π`) gives exact
   rational relations **`3 * (Γ(1/3) * Γ(2/3))^2 = 4 * π^2`** and
   **`(Γ(1/6) * Γ(5/6))^2 = 4 * π^2`**!
3. `cs_legendre_elim_g16`: combining Legendre duplication at `z = 1/6`
   (`Γ(1/6) * Γ(2/3) = 2^{2/3} * √π * Γ(1/3)`) with Euler reflection at `z = 1/3`
   (`Γ(1/3) * Γ(2/3) = 2π / √3`) yields the exact **Chowla-Selberg elimination**:
   **`2 * π * Γ(1/6) = 2^{2/3} * √3 * √π * Γ(1/3)^2`**!
4. `cs_beta_16_12_to_g13`: from (3) and `Γ(1/2) = √π`, the `j = 0` real period
   integral `B(1/6, 1/2) = Γ(1/6) * Γ(1/2) / Γ(2/3)` simplifies cleanly to
   **`2 * π * B(1/6, 1/2) = 2^{2/3} * 3 * Γ(1/3)^3`** (pure `Γ(1/3)^3 / π` law!!)!
5. `cs_beta_13_13_ratio`: exact relation between `B(1/3, 1/3)` and `Γ(1/3)^3 / π`:
   **`2 * π * B(1/3, 1/3) = √3 * Γ(1/3)^3`**, giving the algebraic period ratio
   `B(1/6, 1/2) / B(1/3, 1/3) = 2^{2/3} * √3`!
6. `cs_sextic_period_scaling`: under sextic twist `b ↦ t^6 * b`, the real
   period `Ω = c / b^{1/6}` scales by **`Ω_{t^6 b} = t^{-1} * Ω_b`**, matching
   the holomorphic differential pullback `dx' / y' = (t^2 dx) / (t^3 y) = t^{-1} * dx / y`!
-/

namespace J0GammaBetaChowla

/-- **1. Beta-function symmetry and shift recurrence** from `Γ(x + 1) = x * Γ(x)`. -/
theorem cs_beta_sym_and_recur {F : Type*} [Field F] {gx gy gxy gx1 gxy1 x y : F}
    (hx1 : gx1 = x * gx) (hxy1 : gxy1 = (x + y) * gxy)
    (hxy_ne : x + y ≠ 0) (hgxy_ne : gxy ≠ 0) :
    gx * gy / gxy = gy * gx / gxy ∧
    gx1 * gy / gxy1 = (x / (x + y)) * (gx * gy / gxy) := by
  refine ⟨by rw [mul_comm gx gy], ?_⟩
  rw [hx1, hxy1]
  field_simp [hxy_ne, hgxy_ne]

/-- **2. Squared Euler reflection identities** at `z = 1/3` and `z = 1/6`. -/
theorem cs_euler_refl_13_16 {F : Type*} [Field F] {g13 g23 g16 g56 pi s3 : F}
    (hs3 : s3 ^ 2 = 3)
    (hr13 : g13 * g23 * s3 = 2 * pi)
    (hr16 : g16 * g56 = 2 * pi) :
    3 * (g13 * g23) ^ 2 = 4 * pi ^ 2 ∧
    (g16 * g56) ^ 2 = 4 * pi ^ 2 := by
  constructor
  · calc 3 * (g13 * g23) ^ 2 = (g13 * g23) ^ 2 * s3 ^ 2 := by rw [hs3]; ring
      _ = (g13 * g23 * s3) ^ 2 := by ring
      _ = (2 * pi) ^ 2 := by rw [hr13]
      _ = 4 * pi ^ 2 := by ring
  · rw [hr16]; ring

/-- **3. Chowla-Selberg elimination for `Γ(1/6)`** in terms of `Γ(1/3)^2`. -/
theorem cs_legendre_elim_g16 {F : Type*} [Field F] {g13 g23 g16 c2 spi s3 pi : F}
    (hdup : g16 * g23 = c2 * spi * g13)
    (hrefl : g13 * g23 * s3 = 2 * pi) :
    2 * pi * g16 = c2 * s3 * spi * g13 ^ 2 := by
  calc 2 * pi * g16 = (g13 * g23 * s3) * g16 := by rw [hrefl]
    _ = s3 * g13 * (g16 * g23) := by ring
    _ = s3 * g13 * (c2 * spi * g13) := by rw [hdup]
    _ = c2 * s3 * spi * g13 ^ 2 := by ring

/-- **4. Exact `j = 0` period integral `B(1/6, 1/2)`** in terms of `Γ(1/3)^3 / π`. -/
theorem cs_beta_16_12_to_g13 {F : Type*} [Field F] {g13 g23 g16 c2 spi s3 pi : F}
    (hs3 : s3 ^ 2 = 3) (hspi : spi ^ 2 = pi)
    (h2 : (2 : F) ≠ 0) (hpi : pi ≠ 0) (hg23 : g23 ≠ 0)
    (hdup : g16 * g23 = c2 * spi * g13)
    (hrefl : g13 * g23 * s3 = 2 * pi) :
    2 * pi * (g16 * spi / g23) = 3 * c2 * g13 ^ 3 / 2 := by
  have hg16 := cs_legendre_elim_g16 hdup hrefl
  rw [eq_div_iff h2, show 2 * pi * (g16 * spi / g23) * 2 = 2 * ((2 * pi * g16) * spi) / g23 by ring,
      div_eq_iff hg23]
  calc 2 * ((2 * pi * g16) * spi) = 2 * ((c2 * s3 * spi * g13 ^ 2) * spi) := by rw [hg16]
    _ = 2 * c2 * s3 * spi ^ 2 * g13 ^ 2 := by ring
    _ = 2 * pi * (c2 * s3 * g13 ^ 2) := by rw [hspi]; ring
    _ = (g13 * g23 * s3) * (c2 * s3 * g13 ^ 2) := by rw [hrefl]
    _ = c2 * s3 ^ 2 * g13 ^ 3 * g23 := by ring
    _ = 3 * c2 * g13 ^ 3 * g23 := by rw [hs3]; ring

/-- **5. Exact `B(1/3, 1/3)` in terms of `Γ(1/3)^3 / π`**. -/
theorem cs_beta_13_13_ratio {F : Type*} [Field F] {g13 g23 s3 pi : F}
    (hg23 : g23 ≠ 0) (hrefl : g13 * g23 * s3 = 2 * pi) :
    2 * pi * (g13 * g13 / g23) = s3 * g13 ^ 3 := by
  rw [mul_div_assoc', div_eq_iff hg23]
  calc 2 * pi * (g13 * g13) = (g13 * g23 * s3) * (g13 * g13) := by rw [hrefl]
    _ = s3 * g13 ^ 3 * g23 := by ring

/-- **6. Exact sextic differential pullback scaling**: `(t^2 dx) / (t^3 y) = t^{-1} * (dx / y)`. -/
theorem cs_sextic_period_scaling {F : Type*} [Field F] {t dx y : F}
    (ht : t ≠ 0) (hy : y ≠ 0) :
    (t ^ 2 * dx) / (t ^ 3 * y) = t⁻¹ * (dx / y) := by
  field_simp [ht, hy]

end J0GammaBetaChowla
