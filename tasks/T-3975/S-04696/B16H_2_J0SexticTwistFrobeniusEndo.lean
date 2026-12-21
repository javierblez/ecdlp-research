import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

namespace B16H_2

/-- Twisted Frobenius map `ψ(x, y) = (c_x * σ(x), c_y * σ(y))` on a `j = 0` sextic twist
    `E' : y^2 = x^3 + B'` over any `CommRing R` with Frobenius ring endomorphism `σ : R →+* R`. -/
def twistFrob {R : Type*} [CommRing R] (σ : R →+* R) (cx cy : R) (P : R × R) : R × R :=
  (cx * σ P.1, cy * σ P.2)

/-- `j = 0` CM endomorphism `φ(x, y) = (β * x, y)`. -/
def cmPhi {R : Type*} [CommRing R] (β : R) (P : R × R) : R × R :=
  (β * P.1, P.2)

/-- Curve preservation, negation equivariance, iteration law, and exact CM commutation of the
    `j = 0` sextic-twist Frobenius endomorphism `ψ` over ANY `CommRing R` and ring hom `σ : R →+* R`:
    1. Whenever `c_x^3 = c_y^2` and `c_y^2 * σ(B') = B'` (satisfied by `c_x = ξ^((1-p)/3), c_y = ξ^((1-p)/2)`
       for D-type `B' = b*ξ` and `c_x = ξ^((p-1)/3), c_y = ξ^((p-1)/2)` for M-type `B' = b/ξ`),
       `ψ` preserves `y^2 = x^3 + B'` identically.
    2. `ψ(x, -y) = -(ψ(x, y))` and `ψ(ψ(x, y)) = (c_x*σ(c_x)*σ(σ(x)), c_y*σ(c_y)*σ(σ(y)))`.
    3. Whenever `σ(β) = β` (i.e. `p ≡ 1 mod 3`, so `β ∈ F_p`), `ψ ∘ φ = φ ∘ ψ` identically! -/
theorem j0_sextic_twist_frob_laws {R : Type*} [CommRing R] (σ : R →+* R)
    (B' cx cy β x y : R)
    (hpt : y ^ 2 = x ^ 3 + B')
    (hc32 : cx ^ 3 = cy ^ 2)
    (hB : cy ^ 2 * σ B' = B')
    (hβ : σ β = β) :
    let Q := twistFrob σ cx cy (x, y)
    (Q.2 ^ 2 = Q.1 ^ 3 + B') ∧
    (twistFrob σ cx cy (x, -y) = (Q.1, -Q.2)) ∧
    (twistFrob σ cx cy Q = (cx * σ cx * σ (σ x), cy * σ cy * σ (σ y))) ∧
    (twistFrob σ cx cy (cmPhi β (x, y)) = cmPhi β Q) := by
  unfold twistFrob cmPhi
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hσ : (σ y) ^ 2 = (σ x) ^ 3 + σ B' := by
      have := congrArg σ hpt
      simpa only [map_pow, map_add] using this
    calc (cy * σ y) ^ 2
        = cy ^ 2 * (σ y) ^ 2 := by ring
      _ = cy ^ 2 * ((σ x) ^ 3 + σ B') := by rw [hσ]
      _ = cy ^ 2 * (σ x) ^ 3 + cy ^ 2 * σ B' := by ring
      _ = cy ^ 2 * (σ x) ^ 3 + B' := by rw [hB]
      _ = cx ^ 3 * (σ x) ^ 3 + B' := by rw [← hc32]
      _ = (cx * σ x) ^ 3 + B' := by ring
  · exact Prod.ext rfl (by rw [map_neg]; ring)
  · exact Prod.ext (by dsimp only; rw [map_mul]; ring) (by dsimp only; rw [map_mul]; ring)
  · exact Prod.ext (by rw [map_mul, hβ]; ring) rfl

end B16H_2
