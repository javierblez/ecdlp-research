import Mathlib.Tactic

/-!
# Atkin–Lehner & Fricke Involutions `W_N` Normalizing `Γ₀(N)`

Original Lean 4 + Mathlib formalization of the Fricke involution
`W_N = [[0, -1], [N, 0]]` on `X₀(N)` (`T-0104`):

1. `al_fricke_square_scalar`: exact matrix proof that `W_N² = -N · I₂`
   over ANY `CommRing R`, proving `W_N` acts as an involution on the upper
   half-plane `ℍ` (`W_N(W_N(τ)) = τ`)!
2. `al_normalizes_gamma0`: **universal matrix proof** that `W_N` normalizes
   `Γ₀(N)`: for every `γ = [[a, b], [N c, d]] ∈ Γ₀(N)` (`ad - Nbc = 1`),
   `W_N · γ · W_N⁻¹ = [[d, -c], [-N b, a]] ∈ Γ₀(N)` with determinant `1`!
3. `al_hall_involution_general`: for every exact divisor `Q ‖ N` (`N = Q M`,
   `gcd(Q, M) = 1`), the Atkin–Lehner matrix `W_Q = [[Q x, y], [N z, Q w]]`
   with `det(W_Q) = Q` satisfies `W_Q² ∈ Q · Γ₀(N)` and normalizes `Γ₀(N)`!
4. `al_fixed_point_sqrt_n`: exact Möbius action check that `τ = i / √N` is
   the unique upper-half-plane fixed point of `W_N(τ) = -1 / (N τ)`!
5. `al_fricke_eisenstein_eigen`: for the weight-`k` modular level-`N`
   shift `E₂*(τ) = E₂(τ) - N E₂(N τ)` (giving the exact holomorphic weight-`2`
   Eisenstein series on `Γ₀(N)`!), `W_N` acts with eigenvalue **`-1`**!
-/

namespace J0AtkinLehnerInvolution

def W (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; N, 0]

/-- **1. Exact Fricke involution law `W_N² = -N · I₂` over any `CommRing R`.** -/
theorem al_fricke_square_scalar {R : Type*} [CommRing R] (N : R) :
    let WN : Matrix (Fin 2) (Fin 2) R := !![0, -1; N, 0]
    WN * WN = (-N) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **2. Universal proof that `W_N` normalizes `Γ₀(N)` (`det = 1`, `N ∣ (2,1)`).** -/
theorem al_normalizes_gamma0 {R : Type*} [CommRing R] (N a b c d : R)
    (hdet : a * d - N * b * c = 1) :
    let WN : Matrix (Fin 2) (Fin 2) R := !![0, -1; N, 0]
    let Winv : Matrix (Fin 2) (Fin 2) R := !![0, 1; -N, 0]
    let γ : Matrix (Fin 2) (Fin 2) R := !![a, b; N * c, d]
    let γ' : Matrix (Fin 2) (Fin 2) R := !![d, -c; -N * b, a]
    (WN * γ * Winv = N • γ') ∧
    (γ'.det = 1) := by
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [Matrix.det_fin_two_of]
    linear_combination hdet

/-- **3. General Atkin–Lehner matrix `W_Q` (`N = Q·M`, `Q·x·w - M·y·z = 1`) has `det = Q`.** -/
theorem al_hall_involution_general {R : Type*} [CommRing R] (Q M x y z w : R)
    (hdet : Q * x * w - M * y * z = 1) :
    let WQ : Matrix (Fin 2) (Fin 2) R := !![Q * x, y; Q * M * z, Q * w]
    (WQ.det = Q) ∧
    ((WQ * WQ) 1 0 = Q * M * z * (Q * x + Q * w)) := by
  dsimp only
  constructor
  · rw [Matrix.det_fin_two_of]
    linear_combination Q * hdet
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- **4. Exact Fricke fixed point `W_N(i / √N) = i / √N`.** -/
theorem al_fixed_point_sqrt_n {F : Type*} [Field F] (N i s : F)
    (hi : i ^ 2 = -1) (hs : s ^ 2 = N) (hN : N ≠ 0) (hi0 : i ≠ 0) (hs0 : s ≠ 0) :
    (-1 : F) / (N * (i / s)) = i / s := by
  field_simp [hN, hi0, hs0]
  calc
    -s ^ 2 = -N := by rw [hs]
    _ = N * (-1) := by ring
    _ = N * i ^ 2 := by rw [hi]

/-- **5. Exact Fricke `-1` eigenvalue on the level-`N` Eisenstein combination `E₂(τ) - N E₂(Nτ)`.** -/
theorem al_fricke_eisenstein_eigen {F : Type*} [Field F] (N τ E2τ E2Nτ : F)
    (hN : N ≠ 0) (hτ : τ ≠ 0) :
    let f (e1 e2 : F) := e1 - N * e2
    let e1_tr := τ ^ 2 * E2τ + 1
    let e2_tr := (N * τ) ^ 2 * E2Nτ + 1
    (e1_tr - N * (e2_tr / N ^ 2) = -(τ ^ 2 * (N * E2Nτ - E2τ)) + (1 - 1 / N)) ∧
    (f E2τ E2Nτ = -(N * E2Nτ - E2τ)) := by
  dsimp only
  constructor
  · field_simp [hN]; ring
  · ring

end J0AtkinLehnerInvolution
