import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B33H_2

/-- Production `BLS12` Hayashida-Hayasaka-Teruya (2020) cyclotomic final-exp addition chain. -/
def hayashidaBLS12 {G : Type*} [CommGroup G] (π : G →* G) (u : ℤ) (f : G) : G :=
  let t1 := f ^ u * f⁻¹
  let t2 := t1 ^ u * t1⁻¹
  let t3 := t2 ^ u * π t2
  let t4 := (t3 ^ u) ^ u * π (π t3) * t3⁻¹
  t4 * f ^ (3 : ℤ)

/-- Production `BLS24` Hayashida-Hayasaka-Teruya (2020) cyclotomic final-exp addition chain. -/
def hayashidaBLS24 {G : Type*} [CommGroup G] (π : G →* G) (u : ℤ) (f : G) : G :=
  let t1 := f ^ u * f⁻¹
  let t2 := t1 ^ u * t1⁻¹
  let t3 := t2 ^ u * π t2
  let t4 := (t3 ^ u) ^ u * π (π t3)
  let t5 := (((t4 ^ u) ^ u) ^ u) ^ u * π (π (π (π t4))) * t4⁻¹
  t5 * f ^ (3 : ℤ)

private lemma zpow_step_sub {G : Type*} [CommGroup G] (f : G) (a u : ℤ) :
    (f ^ a) ^ u * (f ^ a)⁻¹ = f ^ (a * (u - 1)) := by
  rw [← zpow_mul, ← zpow_neg, ← zpow_add]; congr 1; ring

private lemma zpow_step_frob {G : Type*} [CommGroup G] (π : G →* G) (p : ℤ)
    (hπ : ∀ x : G, π x = x ^ p) (f : G) (a u : ℤ) :
    (f ^ a) ^ u * π (f ^ a) = f ^ (a * (u + p)) := by
  rw [hπ, ← zpow_mul, ← zpow_mul, ← zpow_add]; congr 1; ring

/-- Hayashida-Hayasaka-Teruya (2020) `BLS12` & `BLS24` Cyclotomic Final-Exponentiation Addition-Chain
    Evaluation & Target-Group `μ_r` Landing Theorem over ANY `CommGroup G`. -/
theorem hayashida_bls12_bls24_addition_chains {G : Type*} [CommGroup G]
    (π : G →* G) (p u : ℤ) (hπ : ∀ x : G, π x = x ^ p) (f : G) :
    (hayashidaBLS12 π u f = f ^ ((u - 1) ^ 2 * (u + p) * (u ^ 2 + p ^ 2 - 1) + 3)) ∧
    (∀ r12 : ℤ, r12 = u ^ 4 - u ^ 2 + 1 → 3 * p = (u - 1) ^ 2 * r12 + 3 * u →
      f ^ (p ^ 4 - p ^ 2 + 1) = 1 → (hayashidaBLS12 π u f) ^ r12 = 1) ∧
    (hayashidaBLS24 π u f = f ^ ((u - 1) ^ 2 * (u + p) * (u ^ 2 + p ^ 2) * (u ^ 4 + p ^ 4 - 1) + 3)) ∧
    (∀ r24 : ℤ, r24 = u ^ 8 - u ^ 4 + 1 → 3 * p = (u - 1) ^ 2 * r24 + 3 * u →
      f ^ (p ^ 8 - p ^ 4 + 1) = 1 → (hayashidaBLS24 π u f) ^ r24 = 1) := by
  have hπ2 : ∀ x : G, π (π x) = x ^ (p ^ 2) := fun x => by
    rw [hπ, hπ, ← zpow_mul]; congr 1; ring
  have hπ4 : ∀ x : G, π (π (π (π x))) = x ^ (p ^ 4) := fun x => by
    rw [hπ2, hπ2, ← zpow_mul]; congr 1; ring
  have h12 : hayashidaBLS12 π u f = f ^ ((u - 1) ^ 2 * (u + p) * (u ^ 2 + p ^ 2 - 1) + 3) := by
    unfold hayashidaBLS12; dsimp only
    have ht1 : f ^ u * f⁻¹ = f ^ (u - 1) := by
      have : f ^ u * f⁻¹ = f ^ u * f ^ (-1 : ℤ) := by rw [zpow_neg_one]
      rw [this, ← zpow_add]; rfl
    rw [ht1, zpow_step_sub, zpow_step_frob π p hπ, hπ2]
    rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_neg, ← zpow_add, ← zpow_add, ← zpow_add]
    congr 1; ring
  have h24 : hayashidaBLS24 π u f =
      f ^ ((u - 1) ^ 2 * (u + p) * (u ^ 2 + p ^ 2) * (u ^ 4 + p ^ 4 - 1) + 3) := by
    unfold hayashidaBLS24; dsimp only
    have ht1 : f ^ u * f⁻¹ = f ^ (u - 1) := by
      have : f ^ u * f⁻¹ = f ^ u * f ^ (-1 : ℤ) := by rw [zpow_neg_one]
      rw [this, ← zpow_add]; rfl
    rw [ht1, zpow_step_sub, zpow_step_frob π p hπ, hπ2]
    have ht4 : ((f ^ ((u - 1) * (u - 1) * (u + p))) ^ u) ^ u *
        (f ^ ((u - 1) * (u - 1) * (u + p))) ^ p ^ 2 =
        f ^ ((u - 1) ^ 2 * (u + p) * (u ^ 2 + p ^ 2)) := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add]; congr 1; ring
    rw [ht4, hπ4]
    rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_neg,
        ← zpow_add, ← zpow_add, ← zpow_add]
    congr 1; ring
  refine ⟨h12, ?_, h24, ?_⟩
  · intro r12 hr12 hp12 hf
    rw [h12, ← zpow_mul]
    have hexp : ((u - 1) ^ 2 * (u + p) * (u ^ 2 + p ^ 2 - 1) + 3) * r12 =
        3 * (p ^ 4 - p ^ 2 + 1) := by
      have h3 : 3 * (p - u) = (u - 1) ^ 2 * r12 := by linarith
      calc ((u - 1) ^ 2 * (u + p) * (u ^ 2 + p ^ 2 - 1) + 3) * r12
          = ((u - 1) ^ 2 * r12) * (u + p) * (u ^ 2 + p ^ 2 - 1) + 3 * r12 := by ring
        _ = (3 * (p - u)) * (u + p) * (u ^ 2 + p ^ 2 - 1) + 3 * (u ^ 4 - u ^ 2 + 1) := by rw [← h3, hr12]
        _ = 3 * (p ^ 4 - p ^ 2 + 1) := by ring
    rw [hexp, mul_comm, zpow_mul, hf, one_zpow]
  · intro r24 hr24 hp24 hf
    rw [h24, ← zpow_mul]
    have hexp : ((u - 1) ^ 2 * (u + p) * (u ^ 2 + p ^ 2) * (u ^ 4 + p ^ 4 - 1) + 3) * r24 =
        3 * (p ^ 8 - p ^ 4 + 1) := by
      have h3 : 3 * (p - u) = (u - 1) ^ 2 * r24 := by linarith
      calc ((u - 1) ^ 2 * (u + p) * (u ^ 2 + p ^ 2) * (u ^ 4 + p ^ 4 - 1) + 3) * r24
          = ((u - 1) ^ 2 * r24) * (u + p) * (u ^ 2 + p ^ 2) * (u ^ 4 + p ^ 4 - 1) + 3 * r24 := by ring
        _ = (3 * (p - u)) * (u + p) * (u ^ 2 + p ^ 2) * (u ^ 4 + p ^ 4 - 1) + 3 * (u ^ 8 - u ^ 4 + 1) := by
              rw [← h3, hr24]
        _ = 3 * (p ^ 8 - p ^ 4 + 1) := by ring
    rw [hexp, mul_comm, zpow_mul, hf, one_zpow]

end B33H_2
