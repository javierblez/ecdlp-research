import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

namespace B20H_2

abbrev Tower6 (R : Type*) := R × R × R × R × R × R

def t6Add {R : Type*} [CommRing R] (a b : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  let (b0, b1, b2, b3, b4, b5) := b
  (a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4, a5 + b5)

def t6Mul {R : Type*} [CommRing R] (xi : R) (a b : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  let (b0, b1, b2, b3, b4, b5) := b
  (a0 * b0 + xi * (a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1),
   a0 * b1 + a1 * b0 + xi * (a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2),
   a0 * b2 + a1 * b1 + a2 * b0 + xi * (a3 * b5 + a4 * b4 + a5 * b3),
   a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + xi * (a4 * b5 + a5 * b4),
   a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + xi * (a5 * b5),
   a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0)

def frob12 {R : Type*} [CommRing R] (σ : R →+* R) (g : R) (a : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  (σ a0, g * σ a1, g ^ 2 * σ a2, g ^ 3 * σ a3, g ^ 4 * σ a4, g ^ 5 * σ a5)

/-- M-type sextic untwist map `Ψ_M(X, Y) = (X / w^2, Y / w^3) = (X*xi_inv*w^4, Y*xi_inv*w^3)`
    for `BLS12-381` (`E' : Y^2 = X^3 + b*xi` → `E : y^2 = x^3 + b` in `F_{p^{12}}`). -/
def untwistM {R : Type*} [CommRing R] (xi_inv X Y : R) : Tower6 R × Tower6 R :=
  ((0, 0, 0, 0, X * xi_inv, 0), (0, 0, 0, Y * xi_inv, 0, 0))

/-- Exact `BLS12-381` M-Type Sextic-Twist Untwist Embedding & Frobenius Intertwining Theorem over
    ANY `CommRing R` with `xi * xi_inv = 1`, `σ(xi) = xi * g^6`, and `g * g_inv = 1`:
    1. If `Y^2 = X^3 + b * xi`, then `Ψ_M(X, Y)` lies EXACTLY on `E : y^2 = x^3 + b` inside `F_{p^{12}}`.
    2. Exact Frobenius Intertwining: `frob12 σ g (Ψ_M(X, Y)) = Ψ_M(g_inv^2 * σ X, g_inv^3 * σ Y)`,
       proving `ψ_M(X, Y) = (g⁻¹^2 * σ X, g⁻¹^3 * σ Y) = Ψ_M⁻¹ ∘ π_{12} ∘ Ψ_M`!
    3. Exact CM `φ`-equivariance! -/
theorem j0_mtype_untwist_bls12381_laws {R : Type*} [CommRing R]
    (σ : R →+* R) (xi xi_inv b g g_inv β X Y : R)
    (hxi : xi * xi_inv = 1) (hg : σ xi = xi * g ^ 6) (hgi : g * g_inv = 1)
    (hpt : Y ^ 2 = X ^ 3 + b * xi) :
    let P := untwistM xi_inv X Y
    (t6Mul xi P.2 P.2 = t6Add (t6Mul xi P.1 (t6Mul xi P.1 P.1)) (b, 0, 0, 0, 0, 0)) ∧
    ((frob12 σ g P.1, frob12 σ g P.2) = untwistM xi_inv (g_inv ^ 2 * σ X) (g_inv ^ 3 * σ Y)) ∧
    (untwistM xi_inv (β * X) Y = (t6Mul xi (β, 0, 0, 0, 0, 0) P.1, P.2)) := by
  have hσ_inv : σ xi_inv = xi_inv * g_inv ^ 6 := by
    have h1 : σ xi * σ xi_inv = 1 := by rw [← map_mul, hxi, map_one]
    calc σ xi_inv = 1 * σ xi_inv := (one_mul _).symm
      _ = (xi * xi_inv) * (g * g_inv) ^ 6 * σ xi_inv := by rw [hxi, hgi]; ring
      _ = xi_inv * g_inv ^ 6 * ((xi * g ^ 6) * σ xi_inv) := by ring
      _ = xi_inv * g_inv ^ 6 * (σ xi * σ xi_inv) := by rw [← hg]
      _ = xi_inv * g_inv ^ 6 * 1 := by rw [h1]
      _ = xi_inv * g_inv ^ 6 := mul_one _
  unfold untwistM frob12 t6Add t6Mul
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [zero_mul, mul_zero, add_zero, zero_add]
    apply Prod.ext
    · calc xi * (Y * xi_inv * (Y * xi_inv))
          = (xi * xi_inv) * xi_inv * Y ^ 2 := by ring
        _ = 1 * xi_inv * (X ^ 3 + b * xi) := by rw [hxi, hpt]
        _ = xi_inv * X ^ 3 + b * (xi * xi_inv) := by ring
        _ = (xi * xi_inv) ^ 2 * xi_inv * X ^ 3 + b * 1 := by rw [hxi]; ring
        _ = xi * (X * xi_inv * (xi * (X * xi_inv * (X * xi_inv)))) + b := by ring
    · rfl
  · simp only [map_zero, mul_zero, map_mul, hσ_inv]
    apply Prod.ext
    · apply Prod.ext; · rfl
      apply Prod.ext; · rfl
      apply Prod.ext; · rfl
      apply Prod.ext; · rfl
      apply Prod.ext
      · calc g ^ 4 * (σ X * (xi_inv * g_inv ^ 6))
            = (g * g_inv) ^ 4 * (g_inv ^ 2 * σ X * xi_inv) := by ring
          _ = 1 ^ 4 * (g_inv ^ 2 * σ X * xi_inv) := by rw [hgi]
          _ = g_inv ^ 2 * σ X * xi_inv := by ring
      · rfl
    · apply Prod.ext; · rfl
      apply Prod.ext; · rfl
      apply Prod.ext; · rfl
      apply Prod.ext
      · calc g ^ 3 * (σ Y * (xi_inv * g_inv ^ 6))
            = (g * g_inv) ^ 3 * (g_inv ^ 3 * σ Y * xi_inv) := by ring
          _ = 1 ^ 3 * (g_inv ^ 3 * σ Y * xi_inv) := by rw [hgi]
          _ = g_inv ^ 3 * σ Y * xi_inv := by ring
      · rfl
  · simp only [zero_mul, mul_zero, add_zero, zero_add]
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (by ring) rfl))))) rfl

end B20H_2
