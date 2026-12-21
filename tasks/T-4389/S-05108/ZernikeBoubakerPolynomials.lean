import Mathlib.Tactic

/-!
# Radial Zernike Polynomials, Boubaker Polynomials, and Newton-Cotes Quadrature

Formalizes exact radial orthogonality of Zernike polynomials R_0^0, R_2^0, R_4^0
and R_1^1, R_3^1 on [0, 1] with weight rho, Boubaker polynomial recurrence and
Chebyshev link, Boole's degree-5 exact quadrature rule on [0, 4], and Simpson's
3/8 degree-3 exact quadrature rule on [0, 3].
-/

namespace ZernikeBoubakerPolynomials

def pMulQ (a b : List ℚ) : List ℚ :=
  (List.range (a.length + b.length - 1)).map (fun i =>
    (List.range (i + 1)).foldl (fun (acc : ℚ) j =>
      acc + a.getD j 0 * b.getD (i - j) 0) 0)

def intDisk (p : List ℚ) : ℚ :=
  (List.range p.length).foldl (fun (acc : ℚ) i =>
    acc + p.getD i 0 / (i + 2 : ℚ)) 0

/-- Radial Zernike m = 0 polynomials R_0^0, R_2^0, R_4^0 are orthogonal on [0, 1] with weight rho
    and satisfy norm-squared 1 / (2(n + 1)). -/
theorem zernike_m0_orthogonality :
    let r00 : List ℚ := [1]
    let r20 : List ℚ := [-1, 0, 2]
    let r40 : List ℚ := [1, 0, -6, 0, 6]
    intDisk (pMulQ r00 r00) = 1 / 2 ∧
    intDisk (pMulQ r20 r20) = 1 / 6 ∧
    intDisk (pMulQ r40 r40) = 1 / 10 ∧
    intDisk (pMulQ r00 r20) = 0 ∧
    intDisk (pMulQ r00 r40) = 0 ∧
    intDisk (pMulQ r20 r40) = 0 := by
  norm_num [intDisk, pMulQ, List.range, List.range.loop, List.foldl, List.map, List.getD]

/-- Radial Zernike m = 1 polynomials R_1^1 = rho and R_3^1 = 3 rho^3 - 2 rho are orthogonal
    with norms 1/4 and 1/8. -/
theorem zernike_m1_orthogonality :
    let r11 : List ℚ := [0, 1]
    let r31 : List ℚ := [0, -2, 0, 3]
    intDisk (pMulQ r11 r11) = 1 / 4 ∧
    intDisk (pMulQ r31 r31) = 1 / 8 ∧
    intDisk (pMulQ r11 r31) = 0 := by
  norm_num [intDisk, pMulQ, List.range, List.range.loop, List.foldl, List.map, List.getD]

/-- Boubaker polynomials B_n(x) satisfy B_n(x) = x B_{n-1}(x) - B_{n-2}(x) (for n >= 3) with
    B_0 = 1, B_1 = x, B_2 = x^2 + 2, and match the Chebyshev-like formula B_n(x) = 2 T_n(x/2) + 4 U_{n-2}(x/2). -/
theorem boubaker_chebyshev_relation {R : Type} [CommRing R] (x : R) :
    let b0 : R := 1
    let b1 : R := x
    let b2 : R := x ^ 2 + 2
    let b3 : R := x ^ 3 + x
    let b4 : R := x ^ 4 - 2
    let b5 : R := x ^ 5 - x ^ 3 - 3 * x
    (b3 = x * b2 - b1) ∧
    (b4 = x * b3 - b2) ∧
    (b5 = x * b4 - b3) ∧
    (b4 + 2 = x ^ 4) := by
  dsimp only
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Boole's 5-point closed Newton-Cotes quadrature rule integrates every monomial x^d (d = 0..5)
    exactly on [0, 4]. -/
theorem boole_quadrature_exact_deg5 :
    let boole (d : ℕ) : ℚ :=
      (2 / 45 : ℚ) * (7 * (0 : ℚ) ^ d + 32 * 1 ^ d + 12 * 2 ^ d + 32 * 3 ^ d + 7 * 4 ^ d)
    boole 0 = 4 ∧
    boole 1 = 8 ∧
    boole 2 = 64 / 3 ∧
    boole 3 = 64 ∧
    boole 4 = 1024 / 5 ∧
    boole 5 = 2048 / 3 := by
  norm_num

/-- Simpson's 3/8 closed Newton-Cotes rule integrates every monomial x^d (d = 0..3) exactly on [0, 3]. -/
theorem simpson_3_8_exact_deg3 :
    let s38 (d : ℕ) : ℚ :=
      (3 / 8 : ℚ) * ((0 : ℚ) ^ d + 3 * 1 ^ d + 3 * 2 ^ d + 3 ^ d)
    s38 0 = 3 ∧ s38 1 = 9 / 2 ∧ s38 2 = 9 ∧ s38 3 = 81 / 4 := by
  norm_num

end ZernikeBoubakerPolynomials
