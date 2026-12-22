import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

namespace B36D_2

/-- El Housni-Guillevic (2020) `BW6` (`k = 6, j = 0`, `BW6-761`) cyclotomic Horner addition chain
    in ANY multiplicative `CommGroup G` with Frobenius `π`. -/
def ehgBW6 {G : Type*} [CommGroup G] (π : G →* G) (u a b r : ℤ) (f : G) : G :=
  let fQ := ((((f ^ u * f ^ (-4 : ℤ)) ^ u * f ^ (7 : ℤ)) ^ u * f ^ (-6 : ℤ)) ^ u) * f ^ (3 : ℤ)
  let fW1 := (((((f ^ u * f ^ (-3 : ℤ)) ^ u * f ^ (3 : ℤ)) ^ u) ^ u * f ^ (-1 : ℤ)) ^ u) * f
  let fK4 := fQ ^ (4 : ℤ) * (fW1 * f ^ (2 : ℤ)) ^ (2 * (a + b)) * (f ^ r) ^ (a ^ 2 + 3 * b ^ 2)
  let W1 := u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 1
  π fK4 * fK4 ^ W1 * fQ ^ (12 : ℤ)

/-- El Housni-Guillevic (2020) Universal `BW6` Hard-Part Final-Exponentiation Addition Chain &
    Order-`r` Target Group `μ_r` Landing Theorem directly in ANY `CommGroup G`. -/
theorem bw6_el_housni_guillevic_final_exp_chain {G : Type*} [CommGroup G]
    (π : G →* G) (u a b p r : ℤ) (f : G)
    (hr : 3 * r = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u)
    (hp : 4 * (p - (u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 2)) =
      (4 * (u ^ 4 - 4 * u ^ 3 + 7 * u ^ 2 - 6 * u + 3) +
       2 * (a + b) * (u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 3) +
       (a ^ 2 + 3 * b ^ 2) * r) * r)
    (hπ : ∀ x : G, π x = x ^ p) :
    let W := u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 2
    let Q := u ^ 4 - 4 * u ^ 3 + 7 * u ^ 2 - 6 * u + 3
    let K4 := 4 * Q + 2 * (a + b) * (W + 1) + (a ^ 2 + 3 * b ^ 2) * r
    (ehgBW6 π u a b r f = f ^ (K4 * p + K4 * (W - 1) + 12 * Q)) ∧
    (f ^ (p ^ 2 - p + 1) = 1 → (ehgBW6 π u a b r f) ^ r = 1) := by
  intro W Q K4
  have heval : ehgBW6 π u a b r f = f ^ (K4 * p + K4 * (W - 1) + 12 * Q) := by
    unfold ehgBW6; dsimp only
    rw [hπ]
    have hfQ : ((((f ^ u * f ^ (-4 : ℤ)) ^ u * f ^ (7 : ℤ)) ^ u * f ^ (-6 : ℤ)) ^ u) * f ^ (3 : ℤ) = f ^ Q := by
      rw [← zpow_add, ← zpow_mul, ← zpow_add, ← zpow_mul, ← zpow_add, ← zpow_mul, ← zpow_add]
      congr 1; dsimp only [Q]; ring
    have hfW1 : (((((f ^ u * f ^ (-3 : ℤ)) ^ u * f ^ (3 : ℤ)) ^ u) ^ u * f ^ (-1 : ℤ)) ^ u) * f =
        f ^ (W - 1) := by
      have hf1 : f = f ^ (1 : ℤ) := (zpow_one f).symm
      conv_lhs => rhs; rw [hf1]
      simp only [← zpow_mul, ← zpow_add]
      congr 1; dsimp only [W]; ring
    rw [hfQ, hfW1]
    have hfK4 : (f ^ Q) ^ (4 : ℤ) * (f ^ (W - 1) * f ^ (2 : ℤ)) ^ (2 * (a + b)) *
        (f ^ r) ^ (a ^ 2 + 3 * b ^ 2) = f ^ K4 := by
      rw [← zpow_mul, ← zpow_add, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
      congr 1; dsimp only [K4, W, Q]; ring
    rw [hfK4, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
    congr 1; dsimp only [W]; ring
  refine ⟨heval, ?_⟩
  intro hf
  rw [heval, ← zpow_mul]
  have hWQ : W ^ 2 - W + 1 = Q * (3 * r) := by rw [hr]; dsimp only [W, Q]; ring
  have h4p : 4 * (p - W) = K4 * r := by rw [hp]; dsimp only [W, Q, K4]; ring
  have hexp : (K4 * p + K4 * (W - 1) + 12 * Q) * r = (p ^ 2 - p + 1) * 4 := by
    calc (K4 * p + K4 * (W - 1) + 12 * Q) * r
        = (K4 * r) * (p + W - 1) + 4 * (Q * (3 * r)) := by ring
      _ = (4 * (p - W)) * (p + W - 1) + 4 * (W ^ 2 - W + 1) := by rw [← h4p, ← hWQ]
      _ = (p ^ 2 - p + 1) * 4 := by ring
  rw [hexp, zpow_mul, hf, one_zpow]

end B36D_2
