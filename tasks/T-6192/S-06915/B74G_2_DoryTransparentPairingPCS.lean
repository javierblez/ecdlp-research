import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring

namespace B74G_2

open Finset

def ipPair {G1 G2 GT : Type*} [CommGroup GT] (e : G1 → G2 → GT)
    (m : ℕ) (v1 : ℕ → G1) (v2 : ℕ → G2) : GT :=
  ∏ i ∈ Finset.range m, e (v1 i) (v2 i)

private theorem powGT_prod {F GT : Type*} [CommGroup GT]
    (powGT : F → GT → GT)
    (hpow_one_gt : ∀ c : F, powGT c 1 = 1)
    (hpow_mul_g : ∀ (c : F) (g1 g2 : GT), powGT c (g1 * g2) = powGT c g1 * powGT c g2)
    (m : ℕ) (c : F) (f : ℕ → GT) :
    powGT c (∏ i ∈ Finset.range m, f i) = ∏ i ∈ Finset.range m, powGT c (f i) := by
  induction m with
  | zero => simp [hpow_one_gt]
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, hpow_mul_g, ih]

/-- `Dory` (Jonathan Lee, TCC 2021) Transparent Bilinear Inner-Product Pairing Commitment:
    Arbitrary-`m` Halving Folding Identity, CRS Commitment Folding & 3-Challenge Laurent Vandermonde Soundness. -/
theorem dory_transparent_pairing_pcs
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (powGT : F → GT → GT)
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q * e P2 Q)
    (he_addR : ∀ (P : G1) (Q1 Q2 : G2), e P (Q1 + Q2) = e P Q1 * e P Q2)
    (hpow_one_f : ∀ g : GT, powGT 1 g = g)
    (hpow_one_gt : ∀ c : F, powGT c 1 = 1)
    (hpow_mul_g : ∀ (c : F) (g1 g2 : GT), powGT c (g1 * g2) = powGT c g1 * powGT c g2)
    (hpow_comp : ∀ (a b : F) (g : GT), powGT a (powGT b g) = powGT (a * b) g)
    (hpow_eL : ∀ (c : F) (P : G1) (Q : G2), e (smul1 c P) Q = powGT c (e P Q))
    (hpow_eR : ∀ (c : F) (P : G1) (Q : G2), e P (smul2 c Q) = powGT c (e P Q)) :
    (∀ (m : ℕ) (v1 : ℕ → G1) (v2 : ℕ → G2) (β β_inv : F), β * β_inv = 1 →
      let v1' := fun i => smul1 β (v1 i) + v1 (m + i)
      let v2' := fun i => smul2 β_inv (v2 i) + v2 (m + i)
      ipPair e m v1' v2' =
        ipPair e (2 * m) v1 v2 *
        powGT β (ipPair e m v1 (fun i => v2 (m + i))) *
        powGT β_inv (ipPair e m (fun i => v1 (m + i)) v2)) ∧
    (∀ (m : ℕ) (v1 Γ1 : ℕ → G1) (v2 Γ2 : ℕ → G2) (β β_inv : F),
      ipPair e m (fun i => smul1 β (v1 i) + v1 (m + i)) Γ2 =
        powGT β (ipPair e m v1 Γ2) * ipPair e m (fun i => v1 (m + i)) Γ2 ∧
      ipPair e m Γ1 (fun i => smul2 β_inv (v2 i) + v2 (m + i)) =
        powGT β_inv (ipPair e m Γ1 v2) * ipPair e m Γ1 (fun i => v2 (m + i))) ∧
    (∀ (b1 b2 b3 bi1 bi2 bi3 d0 d1 d2 : F),
      b1 * bi1 = 1 → b2 * bi2 = 1 → b3 * bi3 = 1 →
      d0 + d1 * b1 + d2 * bi1 = 0 →
      d0 + d1 * b2 + d2 * bi2 = 0 →
      d0 + d1 * b3 + d2 * bi3 = 0 →
      (b1 - b2) * (b2 - b3) * (b3 - b1) * d1 = 0 ∧
      (b1 - b2) * (b2 - b3) * (b3 - b1) * d2 = 0 ∧
      (b1 - b2) * (b2 - b3) * (b3 - b1) * d0 = 0) := by
  have hfold : ∀ (m : ℕ) (v1 : ℕ → G1) (v2 : ℕ → G2) (β β_inv : F), β * β_inv = 1 →
      let v1' := fun i => smul1 β (v1 i) + v1 (m + i)
      let v2' := fun i => smul2 β_inv (v2 i) + v2 (m + i)
      ipPair e m v1' v2' =
        ipPair e (2 * m) v1 v2 *
        powGT β (ipPair e m v1 (fun i => v2 (m + i))) *
        powGT β_inv (ipPair e m (fun i => v1 (m + i)) v2) := by
    intro m v1 v2 β β_inv hinv v1' v2'
    unfold ipPair
    have h2m : 2 * m = m + m := by omega
    rw [h2m, Finset.prod_range_add, powGT_prod powGT hpow_one_gt hpow_mul_g,
        powGT_prod powGT hpow_one_gt hpow_mul_g]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [v1', v2']
    rw [he_addL, he_addR, he_addR, hpow_eL, hpow_eR, hpow_comp, hinv, hpow_one_f, hpow_eL, hpow_eR]
    ac_rfl
  have hcrs : ∀ (m : ℕ) (v1 Γ1 : ℕ → G1) (v2 Γ2 : ℕ → G2) (β β_inv : F),
      ipPair e m (fun i => smul1 β (v1 i) + v1 (m + i)) Γ2 =
        powGT β (ipPair e m v1 Γ2) * ipPair e m (fun i => v1 (m + i)) Γ2 ∧
      ipPair e m Γ1 (fun i => smul2 β_inv (v2 i) + v2 (m + i)) =
        powGT β_inv (ipPair e m Γ1 v2) * ipPair e m Γ1 (fun i => v2 (m + i)) := by
    intro m v1 Γ1 v2 Γ2 β β_inv
    constructor
    · unfold ipPair
      rw [powGT_prod powGT hpow_one_gt hpow_mul_g, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [he_addL, hpow_eL]
    · unfold ipPair
      rw [powGT_prod powGT hpow_one_gt hpow_mul_g, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [he_addR, hpow_eR]
  have hvand : ∀ (b1 b2 b3 bi1 bi2 bi3 d0 d1 d2 : F),
      b1 * bi1 = 1 → b2 * bi2 = 1 → b3 * bi3 = 1 →
      d0 + d1 * b1 + d2 * bi1 = 0 →
      d0 + d1 * b2 + d2 * bi2 = 0 →
      d0 + d1 * b3 + d2 * bi3 = 0 →
      (b1 - b2) * (b2 - b3) * (b3 - b1) * d1 = 0 ∧
      (b1 - b2) * (b2 - b3) * (b3 - b1) * d2 = 0 ∧
      (b1 - b2) * (b2 - b3) * (b3 - b1) * d0 = 0 := by
    intro b1 b2 b3 bi1 bi2 bi3 d0 d1 d2 hbi1 hbi2 hbi3 e1 e2 e3
    have q1 : b1 * d0 + b1 ^ 2 * d1 + d2 = 0 := by
      calc b1 * d0 + b1 ^ 2 * d1 + d2 = b1 * (d0 + d1 * b1 + d2 * bi1) - d2 * (b1 * bi1 - 1) := by ring
        _ = 0 := by rw [e1, hbi1]; ring
    have q2 : b2 * d0 + b2 ^ 2 * d1 + d2 = 0 := by
      calc b2 * d0 + b2 ^ 2 * d1 + d2 = b2 * (d0 + d1 * b2 + d2 * bi2) - d2 * (b2 * bi2 - 1) := by ring
        _ = 0 := by rw [e2, hbi2]; ring
    have q3 : b3 * d0 + b3 ^ 2 * d1 + d2 = 0 := by
      calc b3 * d0 + b3 ^ 2 * d1 + d2 = b3 * (d0 + d1 * b3 + d2 * bi3) - d2 * (b3 * bi3 - 1) := by ring
        _ = 0 := by rw [e3, hbi3]; ring
    refine ⟨?_, ?_, ?_⟩
    · calc (b1 - b2) * (b2 - b3) * (b3 - b1) * d1
          = -((b2 - b3) * (b1 * d0 + b1 ^ 2 * d1 + d2) +
              (b3 - b1) * (b2 * d0 + b2 ^ 2 * d1 + d2) +
              (b1 - b2) * (b3 * d0 + b3 ^ 2 * d1 + d2)) := by ring
        _ = 0 := by rw [q1, q2, q3]; ring
    · calc (b1 - b2) * (b2 - b3) * (b3 - b1) * d2
          = -(b2 * b3 * (b2 - b3) * (b1 * d0 + b1 ^ 2 * d1 + d2) +
              b3 * b1 * (b3 - b1) * (b2 * d0 + b2 ^ 2 * d1 + d2) +
              b1 * b2 * (b1 - b2) * (b3 * d0 + b3 ^ 2 * d1 + d2)) := by ring
        _ = 0 := by rw [q1, q2, q3]; ring
    · calc (b1 - b2) * (b2 - b3) * (b3 - b1) * d0
          = (b2 ^ 2 - b3 ^ 2) * (b1 * d0 + b1 ^ 2 * d1 + d2) +
            (b3 ^ 2 - b1 ^ 2) * (b2 * d0 + b2 ^ 2 * d1 + d2) +
            (b1 ^ 2 - b2 ^ 2) * (b3 * d0 + b3 ^ 2 * d1 + d2) := by ring
        _ = 0 := by rw [q1, q2, q3]; ring
  exact ⟨hfold, hcrs, hvand⟩

end B74G_2
