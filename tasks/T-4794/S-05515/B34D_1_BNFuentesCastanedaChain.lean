import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

namespace B34D_1

/-- Production `BN` (Ethereum EIP-197 `BN254`) Fuentes-Castañeda (SAC 2011) cyclotomic final-exp
    addition chain in ANY multiplicative `CommGroup G` with Frobenius `π`. -/
def fcBN {G : Type*} [CommGroup G] (π : G →* G) (u : ℤ) (f : G) : G :=
  let a := (f ^ u) ^ (2 : ℤ)
  let b := a ^ (2 : ℤ)
  let c := b * a
  let d := c ^ u
  let e := d ^ (2 : ℤ)
  let g := e ^ u
  let L1 := g * d * b
  let L3 := L1 * f⁻¹
  let L2 := g * d * c
  let L0 := g * e * c * f
  L0 * π L1 * π (π L2) * π (π (π L3))

/-- Fuentes-Castañeda (SAC 2011) `BN` Hard-Part Final-Exponentiation Addition-Chain Evaluation &
    Order-`r` Target Group `μ_r` Landing Theorem over ANY `CommGroup G`. -/
theorem bn_fuentes_castaneda_addition_chain {G : Type*} [CommGroup G]
    (π : G →* G) (u : ℤ) (f : G) :
    let p := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
    let r := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1
    (∀ x : G, π x = x ^ p) →
    (fcBN π u f =
      f ^ ((1 + 6 * u + 12 * u ^ 2 + 12 * u ^ 3) +
           (4 * u + 6 * u ^ 2 + 12 * u ^ 3) * p +
           (6 * u + 6 * u ^ 2 + 12 * u ^ 3) * p ^ 2 +
           (-1 + 4 * u + 6 * u ^ 2 + 12 * u ^ 3) * p ^ 3)) ∧
    (f ^ (p ^ 4 - p ^ 2 + 1) = 1 → (fcBN π u f) ^ r = 1) := by
  intro p r hπ
  have hπ2 : ∀ x : G, π (π x) = x ^ (p ^ 2) := fun x => by
    rw [hπ, hπ, ← zpow_mul]; congr 1; ring
  have hπ3 : ∀ x : G, π (π (π x)) = x ^ (p ^ 3) := fun x => by
    rw [hπ2, hπ, ← zpow_mul]; congr 1; ring
  have heval : fcBN π u f =
      f ^ ((1 + 6 * u + 12 * u ^ 2 + 12 * u ^ 3) +
           (4 * u + 6 * u ^ 2 + 12 * u ^ 3) * p +
           (6 * u + 6 * u ^ 2 + 12 * u ^ 3) * p ^ 2 +
           (-1 + 4 * u + 6 * u ^ 2 + 12 * u ^ 3) * p ^ 3) := by
    unfold fcBN; dsimp only
    rw [hπ3, hπ2, hπ]
    have ha : (f ^ u) ^ (2 : ℤ) = f ^ (2 * u) := by rw [← zpow_mul]; congr 1; ring
    rw [ha]
    have hb : (f ^ (2 * u)) ^ (2 : ℤ) = f ^ (4 * u) := by rw [← zpow_mul]; congr 1; ring
    rw [hb]
    have hc : f ^ (4 * u) * f ^ (2 * u) = f ^ (6 * u) := by rw [← zpow_add]; congr 1; ring
    rw [hc]
    have hd : (f ^ (6 * u)) ^ u = f ^ (6 * u ^ 2) := by rw [← zpow_mul]; congr 1; ring
    rw [hd]
    have he : (f ^ (6 * u ^ 2)) ^ (2 : ℤ) = f ^ (12 * u ^ 2) := by rw [← zpow_mul]; congr 1; ring
    rw [he]
    have hg : (f ^ (12 * u ^ 2)) ^ u = f ^ (12 * u ^ 3) := by rw [← zpow_mul]; congr 1; ring
    rw [hg]
    have hL1 : f ^ (12 * u ^ 3) * f ^ (6 * u ^ 2) * f ^ (4 * u) =
        f ^ (4 * u + 6 * u ^ 2 + 12 * u ^ 3) := by
      rw [← zpow_add, ← zpow_add]; congr 1; ring
    have hL3 : f ^ (4 * u + 6 * u ^ 2 + 12 * u ^ 3) * f⁻¹ =
        f ^ (-1 + 4 * u + 6 * u ^ 2 + 12 * u ^ 3) := by
      have : f⁻¹ = f ^ (-1 : ℤ) := (zpow_neg_one f).symm
      rw [this, ← zpow_add]; congr 1; ring
    have hL2 : f ^ (12 * u ^ 3) * f ^ (6 * u ^ 2) * f ^ (6 * u) =
        f ^ (6 * u + 6 * u ^ 2 + 12 * u ^ 3) := by
      rw [← zpow_add, ← zpow_add]; congr 1; ring
    have hL0 : f ^ (12 * u ^ 3) * f ^ (12 * u ^ 2) * f ^ (6 * u) * f =
        f ^ (1 + 6 * u + 12 * u ^ 2 + 12 * u ^ 3) := by
      have : f = f ^ (1 : ℤ) := (zpow_one f).symm
      conv_lhs => rhs; rw [this]
      rw [← zpow_add, ← zpow_add, ← zpow_add]; congr 1; ring
    rw [hL1, hL3, hL2, hL0]
    rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add, ← zpow_add]
  refine ⟨heval, ?_⟩
  intro hf
  rw [heval, ← zpow_mul]
  have hpoly : ∀ (u' p' r' : ℤ), p' - r' = 6 * u' ^ 2 →
      r' = 36 * u' ^ 4 + 36 * u' ^ 3 + 18 * u' ^ 2 + 6 * u' + 1 →
      ((1 + 6 * u' + 12 * u' ^ 2 + 12 * u' ^ 3) +
       (4 * u' + 6 * u' ^ 2 + 12 * u' ^ 3) * p' +
       (6 * u' + 6 * u' ^ 2 + 12 * u' ^ 3) * p' ^ 2 +
       (-1 + 4 * u' + 6 * u' ^ 2 + 12 * u' ^ 3) * p' ^ 3) * r' =
      (p' ^ 4 - p' ^ 2 + 1) * (2 * u' * (6 * u' ^ 2 + 3 * u' + 1)) := by
    intro u' p' r' hpr hr'
    have hp' : p' = r' + 6 * u' ^ 2 := by
      calc p' = r' + (p' - r') := by ring
        _ = r' + 6 * u' ^ 2 := by rw [hpr]
    rw [hp', hr']; ring
  have hexp := hpoly u p r (by dsimp only [p, r]; ring) rfl
  rw [hexp, zpow_mul, hf, one_zpow]

end B34D_1
