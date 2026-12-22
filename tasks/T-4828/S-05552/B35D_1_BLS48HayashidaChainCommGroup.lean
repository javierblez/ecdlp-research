import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

namespace B35D_1

def piPow {G : Type*} [CommGroup G] (π : G →* G) : ℕ → G → G
  | 0, x => x
  | k + 1, x => π (piPow π k x)

/-- Hayashida-Hayasaka-Teruya (2020) `BLS48` (`k = 48, j = 0`) hard-part cyclotomic final-exp
    addition chain in ANY multiplicative `CommGroup G` with Frobenius `π`. -/
def hayashidaBLS48 {G : Type*} [CommGroup G] (π : G →* G) (u : ℤ) (f : G) : G :=
  let f1 := (f ^ (u - 1)) ^ (u - 1)
  let f2 := piPow π 1 f1 * f1 ^ u
  let f3 := piPow π 2 f2 * f2 ^ (u ^ 2)
  let f4 := piPow π 4 f3 * f3 ^ (u ^ 4)
  let f5 := piPow π 8 f4 * f4 ^ (u ^ 8) * f4⁻¹
  f5 * f ^ (3 : ℤ)

private lemma piPow_eq {G : Type*} [CommGroup G] (π : G →* G) (p : ℤ)
    (hπ : ∀ x : G, π x = x ^ p) : ∀ (k : ℕ) (x : G), piPow π k x = x ^ (p ^ k) := by
  intro k
  induction k with
  | zero => intro x; simp [piPow]
  | succ j ih =>
    intro x
    unfold piPow
    rw [ih, hπ, ← zpow_mul]
    congr 1; ring

/-- Hayashida (2020) Universal `BLS48` Hard-Part Final-Exponentiation Addition Chain & Order-`r`
    Target Group `μ_r` Landing Theorem directly in ANY `CommGroup G`. -/
theorem bls48_hayashida_addition_chain_comm_group {G : Type*} [CommGroup G]
    (π : G →* G) (u p : ℤ) (f : G)
    (hp : 3 * p = (u - 1) ^ 2 * (u ^ 16 - u ^ 8 + 1) + 3 * u)
    (hπ : ∀ x : G, π x = x ^ p) :
    (hayashidaBLS48 π u f =
      f ^ ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4) * (p ^ 8 + u ^ 8 - 1) + 3)) ∧
    (f ^ (p ^ 16 - p ^ 8 + 1) = 1 → (hayashidaBLS48 π u f) ^ (u ^ 16 - u ^ 8 + 1) = 1) := by
  have heval : hayashidaBLS48 π u f =
      f ^ ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4) * (p ^ 8 + u ^ 8 - 1) + 3) := by
    unfold hayashidaBLS48; dsimp only
    rw [piPow_eq π p hπ 8, piPow_eq π p hπ 4, piPow_eq π p hπ 2, piPow_eq π p hπ 1]
    have h1 : (f ^ (u - 1)) ^ (u - 1) = f ^ ((u - 1) ^ 2) := by rw [← zpow_mul]; congr 1; ring
    rw [h1]
    set E1 := (u - 1) ^ 2
    have h2 : (f ^ E1) ^ (p ^ 1) * (f ^ E1) ^ u = f ^ (E1 * (p + u)) := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add]; congr 1; ring
    rw [h2]
    set E2 := E1 * (p + u)
    have h3 : (f ^ E2) ^ (p ^ 2) * (f ^ E2) ^ (u ^ 2) = f ^ (E2 * (p ^ 2 + u ^ 2)) := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add]; congr 1; ring
    rw [h3]
    set E3 := E2 * (p ^ 2 + u ^ 2)
    have h4 : (f ^ E3) ^ (p ^ 4) * (f ^ E3) ^ (u ^ 4) = f ^ (E3 * (p ^ 4 + u ^ 4)) := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add]; congr 1; ring
    rw [h4]
    set E4 := E3 * (p ^ 4 + u ^ 4)
    have h5 : (f ^ E4) ^ (p ^ 8) * (f ^ E4) ^ (u ^ 8) * (f ^ E4)⁻¹ = f ^ (E4 * (p ^ 8 + u ^ 8 - 1)) := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_neg, ← zpow_add]; congr 1; ring
    rw [h5, ← zpow_add]
  refine ⟨heval, ?_⟩
  intro hf
  rw [heval, ← zpow_mul]
  have h3pu : 3 * (p - u) = (u - 1) ^ 2 * (u ^ 16 - u ^ 8 + 1) := by
    calc 3 * (p - u) = 3 * p - 3 * u := by ring
      _ = (u - 1) ^ 2 * (u ^ 16 - u ^ 8 + 1) + 3 * u - 3 * u := by rw [hp]
      _ = (u - 1) ^ 2 * (u ^ 16 - u ^ 8 + 1) := by ring
  have hexp : ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4) * (p ^ 8 + u ^ 8 - 1) + 3) *
      (u ^ 16 - u ^ 8 + 1) = (p ^ 16 - p ^ 8 + 1) * 3 := by
    calc ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4) * (p ^ 8 + u ^ 8 - 1) + 3) *
          (u ^ 16 - u ^ 8 + 1)
        = ((u - 1) ^ 2 * (u ^ 16 - u ^ 8 + 1)) *
            ((p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4) * (p ^ 8 + u ^ 8 - 1)) +
          3 * (u ^ 16 - u ^ 8 + 1) := by ring
      _ = (3 * (p - u)) *
            ((p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4) * (p ^ 8 + u ^ 8 - 1)) +
          3 * (u ^ 16 - u ^ 8 + 1) := by rw [h3pu]
      _ = (p ^ 16 - p ^ 8 + 1) * 3 := by ring
  rw [hexp, zpow_mul, hf, one_zpow]

end B35D_1
