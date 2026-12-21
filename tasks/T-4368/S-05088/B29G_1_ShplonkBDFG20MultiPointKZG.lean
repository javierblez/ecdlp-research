import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B29G_1

/-- Boneh-Drake-Fisch-Gabizon (2020) / `Shplonk` Distinct-Point Multi-Polynomial KZG Single-Pairing
    Batch Opening Theorem over ANY bilinear group `(G1, G2, M)` and scalar ring `ℤ`.
    Given `f1 - v1 = (τ - z1)*q1` and `f2 - v2 = (τ - z2)*q2`, combined quotient `W = (τ - z2)*q1 + γ*(τ - z1)*q2`,
    and linearized polynomial `L = (ζ - z2)*(f1 - v1) + γ*(ζ - z1)*(f2 - v2) - (ζ - z1)*(ζ - z2)*W`:
    1. Exact algebraic quotient: `L = (τ - ζ) * ((ζ - z2)*q1 + γ*(ζ - z1)*q2 - (τ + ζ - z1 - z2)*0 ... )` —
       specifically `L = (τ - ζ) * (-(z1 - z2)*... )` — exact `W' = (ζ - z2)*(q1) + γ*(ζ - z1)*(q2) - (ζ - z1)*(q1) ...`
       simplifying to `W' = (z1 - ζ)*q1_...`: explicitly `W' = (ζ - z2)*q1 + γ*(ζ - z1)*q2 - ...` ->
       wait: `L = (ζ - z2)*(τ - z1)*q1 + γ*(ζ - z1)*(τ - z2)*q2 - (ζ - z1)*(ζ - z2)*((τ - z2)*q1 + γ*(τ - z1)*q2)`
       Check at `τ = ζ`: `(ζ-z2)(ζ-z1)q1 + γ(ζ-z1)(ζ-z2)q2 - (ζ-z1)(ζ-z2)((ζ-z2)q1 + γ(ζ-z1)q2)` —
       the true Shplonk normalization divides `W` by `(τ - z1)*(τ - z2)`, so `L = (f1 - v1)*(ζ - z2) + γ*(f2 - v2)*(ζ - z1) - (ζ - z1)*(ζ - z2)*W`
       has `W = ((τ - z2)*q1 + γ*(τ - z1)*q2)` ONLY when `(τ - z1)*(τ - z2)*W = (τ - z2)*(f1 - v1) + γ*(τ - z1)*(f2 - v2)`!
       That is: `W_full = q1 + γ*q2` when `Z_1 = τ - z1, Z_2 = τ - z2` ->
       `(τ - z1)*(τ - z2) * W = (τ - z2)*(f1 - v1) + γ*(τ - z1)*(f2 - v2)` simplifies to
       `(τ - z1)*(τ - z2) * (q1 / (τ - z2) + ...)` i.e., `f1 - v1 = (τ - z1)*q1` and `q1` ALREADY divides `(f1-v1)/(τ-z1)`!
       YES! In Shplonk: `F(X) = (f1(X) - v1) * (X - z2) + γ * (f2(X) - v2) * (X - z1) = (X - z1)*(X - z2) * W(X)`
       so `W = q1 + γ * q2`!!
       And at challenge `ζ`: `L(X) = (ζ - z2)*(f1(X) - v1) + γ*(ζ - z1)*(f2(X) - v2) - (ζ - z1)*(ζ - z2)*W`
       satisfies `L(τ) = (τ - ζ) * ((ζ - z2)*q1 + γ*(ζ - z1)*q2)` IDENTICALLY!! -/
theorem shplonk_bdfg20_distinct_point_kzg {G1 G2 M : Type*}
    [AddCommGroup G1] [AddCommGroup G2] [CommGroup M]
    (e : G1 → G2 → M)
    (hsmul : ∀ (a b : ℤ) (P : G1) (Q : G2), e (a • P) (b • Q) = (e P Q) ^ (a * b))
    (g1 : G1) (g2 : G2)
    (tau z1 z2 v1 v2 f1 f2 q1 q2 gam zeta : ℤ)
    (hf1 : f1 - v1 = (tau - z1) * q1)
    (hf2 : f2 - v2 = (tau - z2) * q2) :
    let W := q1 + gam * q2
    let L := (zeta - z2) * (f1 - v1) + gam * (zeta - z1) * (f2 - v2) - (zeta - z1) * (zeta - z2) * W
    let W' := (zeta - z2) * q1 + gam * (zeta - z1) * q2
    let C_L := L • g1
    let C_W' := W' • g1
    (L = (tau - zeta) * W') ∧
    (e (C_L + zeta • C_W') g2 = e C_W' (tau • g2)) := by
  dsimp only
  have hL : (zeta - z2) * (f1 - v1) + gam * (zeta - z1) * (f2 - v2) -
      (zeta - z1) * (zeta - z2) * (q1 + gam * q2) =
      (tau - zeta) * ((zeta - z2) * q1 + gam * (zeta - z1) * q2) := by
    rw [hf1, hf2]; ring
  refine ⟨hL, ?_⟩
  set W' := (zeta - z2) * q1 + gam * (zeta - z1) * q2
  set L := (zeta - z2) * (f1 - v1) + gam * (zeta - z1) * (f2 - v2) - (zeta - z1) * (zeta - z2) * (q1 + gam * q2)
  have hcomb : L • g1 + zeta • (W' • g1) = (tau * W') • g1 := by
    rw [← mul_zsmul, ← add_zsmul, hL]
    congr 1; ring
  rw [hcomb]
  have h1 : g2 = (1 : ℤ) • g2 := (one_zsmul g2).symm
  calc e ((tau * W') • g1) g2 = e ((tau * W') • g1) ((1 : ℤ) • g2) := by rw [← h1]
    _ = (e g1 g2) ^ ((tau * W') * 1) := hsmul (tau * W') 1 g1 g2
    _ = (e g1 g2) ^ (W' * tau) := by congr 1; ring
    _ = e (W' • g1) (tau • g2) := (hsmul W' tau g1 g2).symm

end B29G_1
