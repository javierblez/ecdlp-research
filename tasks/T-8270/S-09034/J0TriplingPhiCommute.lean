import Mathlib.Tactic

/-!
# T-8270: CM φ-Commutativity of j = 0 Tripling Modulo β³ - 1

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R395J0`:
1. `H2` — over `ℤ`, whenever `p ∣ (β ^ 3 - 1)`, proves simultaneously:
   - `p ∣ (N3 b ((β * x) ^ 3) - N3 b (x ^ 3))`
   - `p ∣ (β * D3 b (β * x) - D3 b x)`
   establishing `x([3] φ(P)) ≡ β * x([3] P) (mod p)`.
2. `H2_comm_ring` — exact commutative-ring version under `β ^ 3 = 1`.
3. `tripling_phi_commute_field` — exact field-level rational equivariance
   `N3 b ((β * x) ^ 3) / D3 b (β * x) = β * (N3 b (x ^ 3) / D3 b x)`.
4. `tripling_phi_sq_commute_field` — exact field-level equivariance for `φ²` (`β² * x`).
-/

namespace ECDLP.R395J0

/-- Tripling numerator polynomial `N_3(b, u) = u^3 - 96*b*u^2 + 48*b^2*u + 64*b^3`. -/
def N3 {R : Type*} [CommRing R] (b u : R) : R :=
  u ^ 3 - 96 * b * u ^ 2 + 48 * b ^ 2 * u + 64 * b ^ 3

/-- Tripling denominator `D_3(b, x) = 9*x^2*(x^3 + 4*b)^2`. -/
def D3 {R : Type*} [CommRing R] (b x : R) : R :=
  9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2

/-- **T-8270 target theorem `ECDLP.R395J0.H2`**: CM `φ`-commutativity of the
tripling numerator and denominator modulo `β^3 - 1`. -/
theorem H2 (p beta b x : ℤ) (hbeta : p ∣ (beta ^ 3 - 1)) :
    p ∣ (N3 b ((beta * x) ^ 3) - N3 b (x ^ 3)) ∧
    p ∣ (beta * D3 b (beta * x) - D3 b x) := by
  rcases hbeta with ⟨q, hq⟩
  dsimp only [N3, D3]
  constructor
  · refine ⟨q * (x ^ 9 * (beta ^ 6 + beta ^ 3 + 1) -
        96 * b * x ^ 6 * (beta ^ 3 + 1) + 48 * b ^ 2 * x ^ 3), ?_⟩
    linear_combination (x ^ 9 * (beta ^ 6 + beta ^ 3 + 1) -
        96 * b * x ^ 6 * (beta ^ 3 + 1) + 48 * b ^ 2 * x ^ 3) * hq
  · refine ⟨q * (9 * x ^ 2 * (x ^ 6 * (beta ^ 6 + beta ^ 3 + 1) +
        8 * b * x ^ 3 * (beta ^ 3 + 1) + 16 * b ^ 2)), ?_⟩
    linear_combination (9 * x ^ 2 * (x ^ 6 * (beta ^ 6 + beta ^ 3 + 1) +
        8 * b * x ^ 3 * (beta ^ 3 + 1) + 16 * b ^ 2)) * hq

/-- Commutative-ring exact equality version when `β^3 = 1`. -/
theorem H2_comm_ring {R : Type*} [CommRing R] (beta b x : R)
    (hbeta : beta ^ 3 = 1) :
    N3 b ((beta * x) ^ 3) = N3 b (x ^ 3) ∧
    beta * D3 b (beta * x) = D3 b x := by
  dsimp only [N3, D3]
  have h1 : (beta * x) ^ 3 = x ^ 3 := by
    calc
      (beta * x) ^ 3 = beta ^ 3 * x ^ 3 := by ring
      _ = x ^ 3 := by rw [hbeta, one_mul]
  constructor
  · rw [h1]
  · rw [h1]
    calc
      beta * (9 * (beta * x) ^ 2 * (x ^ 3 + 4 * b) ^ 2)
          = 9 * beta ^ 3 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2 := by ring
      _ = 9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2 := by rw [hbeta]; ring

/-- Exact field-level equivariance of the rational tripling map under `φ(x, y) = (β*x, y)`:
`x([3] φ(P)) = β * x([3] P)`. -/
theorem tripling_phi_commute_field {F : Type*} [Field F] (beta b x : F)
    (hbeta : beta ^ 3 = 1) :
    N3 b ((beta * x) ^ 3) / D3 b (beta * x) = beta * (N3 b (x ^ 3) / D3 b x) := by
  have hb0 : beta ≠ 0 := by
    intro h0
    rw [h0] at hbeta
    norm_num at hbeta
  obtain ⟨hN, hDen⟩ := H2_comm_ring beta b x hbeta
  rw [hN, ← hDen, mul_div_assoc', mul_div_mul_left _ _ hb0]

/-- Exact field-level equivariance of the rational tripling map under `φ²(x, y) = (β²*x, y)`:
`x([3] φ²(P)) = β² * x([3] P)`. -/
theorem tripling_phi_sq_commute_field {F : Type*} [Field F] (beta b x : F)
    (hbeta : beta ^ 3 = 1) :
    N3 b ((beta ^ 2 * x) ^ 3) / D3 b (beta ^ 2 * x) =
      beta ^ 2 * (N3 b (x ^ 3) / D3 b x) := by
  have hb2 : (beta ^ 2) ^ 3 = 1 := by
    calc
      (beta ^ 2) ^ 3 = (beta ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hbeta]; ring
  exact tripling_phi_commute_field (beta ^ 2) b x hb2

end ECDLP.R395J0
