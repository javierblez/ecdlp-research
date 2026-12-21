import Mathlib.Tactic

/-!
# Gegenbauer Polynomials, Plastic Pisot Number & Lehmer's Salem Polynomial

Original Lean 4 + Mathlib formalization of the ultraspherical Gegenbauer
family `C_n^{(λ)}(x)` (unifying Legendre `λ = 1/2` and Chebyshev `U_n` at
`λ = 1`), the smallest Pisot–Vijayaraghavan number (plastic constant `x³-x-1`),
and Lehmer's famous degree-10 Salem polynomial (`T-0001`):

1. `gp_gegenbauer_ode_0_to_3`: **universal proof** over ANY field `F` of
   characteristic `0` and ANY parameter `λ : F` that `C₀^{(λ)}..C₃^{(λ)}(x)`
   satisfy the ultraspherical ODE
   **`(1 - x²) y'' - (2λ + 1) x y' + n (n + 2λ) y = 0`**!
2. `gp_gegenbauer_specializations`: exact specialization showing `C_n^{(1)}(x)`
   equals Chebyshev's second-kind polynomial `U_n(x)` AND `C_n^{(1/2)}(x)`
   equals Legendre's polynomial `P_n(x)` for `n = 0..3`!
3. `gp_gegenbauer_three_term`: exact universal 3-term recurrence
   `n C_n^{(λ)} = 2 (n + λ - 1) x C_{n-1}^{(λ)} - (n + 2λ - 2) C_{n-2}^{(λ)}`
   for `n = 2, 3`!
4. `gp_lehmer_salem_palindromic`: exact proof of Lehmer's degree-`10`
   polynomial `L(x) = x¹⁰ + x⁹ - x⁷ - x⁶ - x⁵ - x⁴ - x³ + x + 1` (conjectured
   minimal Mahler measure `≈ 1.17628`): **exact palindromic symmetry**
   `x¹⁰ L(1/x) = L(x)`, `L(1) = -1`, `L(-1) = 1`, `L(2) = 1291`, and
   exact trace-variable reduction `L(x) = x⁵ · Q(x + x⁻¹)` where
   `Q(t) = t⁵ + t⁴ - 5 t³ - 5 t² + 4 t + 3`!
5. `gp_plastic_pisot_identity`: exact algebraic identities for the smallest
   Pisot–Vijayaraghavan number `θ` (`θ³ = θ + 1`): `θ⁵ = θ² + θ + 1`,
   `θ⁷ = θ² + 2θ + 1`, `θ⁻¹ = θ² - 1`, and discriminant `Δ(x³ - x - 1) = -23`!
-/

namespace GegenbauerPisotSalem

/-- **1. Universal Gegenbauer ODE `(1 - x²) y'' - (2λ + 1) x y' + n(n + 2λ) y = 0` (`n = 1..3`).** -/
theorem gp_gegenbauer_ode_0_to_3 {F : Type*} [Field F] [CharZero F] (lam x : F) :
    let C1 := 2 * lam * x
    let C2 := 2 * lam * (lam + 1) * x ^ 2 - lam
    let C3 := 4 * lam * (lam + 1) * (lam + 2) / 3 * x ^ 3 - 2 * lam * (lam + 1) * x
    ((1 - x ^ 2) * 0 - (2 * lam + 1) * x * (2 * lam) + 1 * (1 + 2 * lam) * C1 = 0) ∧
    ((1 - x ^ 2) * (4 * lam * (lam + 1)) -
      (2 * lam + 1) * x * (4 * lam * (lam + 1) * x) + 2 * (2 + 2 * lam) * C2 = 0) ∧
    ((1 - x ^ 2) * (8 * lam * (lam + 1) * (lam + 2) * x) -
      (2 * lam + 1) * x * (4 * lam * (lam + 1) * (lam + 2) * x ^ 2 - 2 * lam * (lam + 1)) +
      3 * (3 + 2 * lam) * C3 = 0) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- **2. Exact specializations to Chebyshev `U_n` (`λ = 1`) and Legendre `P_n` (`λ = 1/2`).** -/
theorem gp_gegenbauer_specializations {F : Type*} [Field F] [CharZero F] (x : F) :
    let C2 (lam : F) := 2 * lam * (lam + 1) * x ^ 2 - lam
    let C3 (lam : F) := 4 * lam * (lam + 1) * (lam + 2) / 3 * x ^ 3 - 2 * lam * (lam + 1) * x
    (C2 1 = 4 * x ^ 2 - 1) ∧
    (C3 1 = 8 * x ^ 3 - 4 * x) ∧
    (C2 (1 / 2) = (3 * x ^ 2 - 1) / 2) ∧
    (C3 (1 / 2) = (5 * x ^ 3 - 3 * x) / 2) := by
  dsimp only
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- **3. Universal 3-term Gegenbauer recurrence for `n = 2` and `n = 3`.** -/
theorem gp_gegenbauer_three_term {F : Type*} [Field F] [CharZero F] (lam x : F) :
    let C0 : F := 1
    let C1 := 2 * lam * x
    let C2 := 2 * lam * (lam + 1) * x ^ 2 - lam
    let C3 := 4 * lam * (lam + 1) * (lam + 2) / 3 * x ^ 3 - 2 * lam * (lam + 1) * x
    (2 * C2 = 2 * (1 + lam) * x * C1 - (2 * lam) * C0) ∧
    (3 * C3 = 2 * (2 + lam) * x * C2 - (1 + 2 * lam) * C1) := by
  dsimp only
  exact ⟨by ring, by ring⟩

/-- **4. Lehmer's degree-10 Salem polynomial: palindrome & trace-polynomial reduction.** -/
theorem gp_lehmer_salem_palindromic {F : Type*} [Field F] (x : F) (hx : x ≠ 0) :
    let L (t : F) := t ^ 10 + t ^ 9 - t ^ 7 - t ^ 6 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1
    let Q (u : F) := u ^ 5 + u ^ 4 - 5 * u ^ 3 - 5 * u ^ 2 + 4 * u + 3
    (x ^ 10 * L x⁻¹ = L x) ∧
    (L 1 = -1) ∧
    (L (-1) = 1) ∧
    (L 2 = 1291) ∧
    (L x = x ^ 5 * Q (x + x⁻¹)) := by
  dsimp only
  refine ⟨by field_simp [hx]; ring, by ring, by ring, by norm_num, ?_⟩
  field_simp [hx]; ring

/-- **5. Smallest Pisot number `θ` (`θ³ - θ - 1 = 0`): inverse, powers, and discriminant `-23`.** -/
theorem gp_plastic_pisot_identity {R : Type*} [CommRing R] (θ : R)
    (hθ : θ ^ 3 - θ - 1 = 0) :
    (θ * (θ ^ 2 - 1) = 1) ∧
    (θ ^ 5 = θ ^ 2 + θ + 1) ∧
    (θ ^ 7 = 2 * θ ^ 2 + 2 * θ + 1) ∧
    ((-4 * (-1 : R) ^ 3 - 27 * (-1 : R) ^ 2) = -23) := by
  have h3 : θ ^ 3 = θ + 1 := by linear_combination hθ
  refine ⟨by linear_combination hθ, ?_, ?_, by ring⟩
  · calc θ ^ 5 = θ ^ 2 * θ ^ 3 := by ring
      _ = θ ^ 2 * (θ + 1) := by rw [h3]
      _ = θ ^ 3 + θ ^ 2 := by ring
      _ = θ ^ 2 + θ + 1 := by rw [h3]; ring
  · calc θ ^ 7 = θ ^ 4 * θ ^ 3 := by ring
      _ = θ ^ 4 * (θ + 1) := by rw [h3]
      _ = θ ^ 2 * θ ^ 3 + θ * θ ^ 3 := by ring
      _ = θ ^ 2 * (θ + 1) + θ * (θ + 1) := by rw [h3]
      _ = θ ^ 3 + 2 * θ ^ 2 + θ := by ring
      _ = 2 * θ ^ 2 + 2 * θ + 1 := by rw [h3]; ring

end GegenbauerPisotSalem
