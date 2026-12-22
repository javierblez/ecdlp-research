import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

namespace B44E_2

/-- Groth16 (EUROCRYPT 2016) Single-Verification-Equation Completeness, QAP Divisibility &
    Zero-Knowledge Proof Re-Randomization over ANY Bilinear Pairing `e : G1 → G2 → GT`. -/
theorem groth16_completeness_and_zk_rerandomization
    {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT) (G10 : G1) (G20 : G2)
    (hbil : ∀ (a b : ℤ), e (a • G10) (b • G20) = (e G10 G20) ^ (a * b))
    (α β γ δ A_pub A_wit B_pub B_wit C_pub C_wit h Z l_pub c_wit r s r' s' : ℤ)
    (hqap : (A_pub + A_wit) * (B_pub + B_wit) - (C_pub + C_wit) = h * Z)
    (hlpub : γ * l_pub = β * A_pub + α * B_pub + C_pub)
    (hcwit : δ * c_wit = β * A_wit + α * B_wit + C_wit + h * Z) :
    let A := A_pub + A_wit
    let B := B_pub + B_wit
    let πA_s := α + A + r * δ
    let πB_s := β + B + s * δ
    let πC_s := c_wit + s * (α + A) + r * (β + B) + r * s * δ
    let πA'_s := πA_s + r' * δ
    let πB'_s := πB_s + s' * δ
    let πC'_s := πC_s + s' * πA_s + r' * πB_s + r' * s' * δ
    (e (πA_s • G10) (πB_s • G20) =
      e (α • G10) (β • G20) * e (l_pub • G10) (γ • G20) * e (πC_s • G10) (δ • G20)) ∧
    (e (πA'_s • G10) (πB'_s • G20) =
      e (α • G10) (β • G20) * e (l_pub • G10) (γ • G20) * e (πC'_s • G10) (δ • G20)) := by
  dsimp only
  have hid1 : (α + (A_pub + A_wit) + r * δ) * (β + (B_pub + B_wit) + s * δ) =
      α * β + l_pub * γ +
      (c_wit + s * (α + (A_pub + A_wit)) + r * (β + (B_pub + B_wit)) + r * s * δ) * δ := by
    calc (α + (A_pub + A_wit) + r * δ) * (β + (B_pub + B_wit) + s * δ)
        = α * β + (β * A_pub + α * B_pub + C_pub) +
          (β * A_wit + α * B_wit + C_wit + ((A_pub + A_wit) * (B_pub + B_wit) - (C_pub + C_wit))) +
          (s * (α + (A_pub + A_wit)) + r * (β + (B_pub + B_wit)) + r * s * δ) * δ := by ring
      _ = α * β + γ * l_pub + δ * c_wit +
          (s * (α + (A_pub + A_wit)) + r * (β + (B_pub + B_wit)) + r * s * δ) * δ := by
          rw [hqap, ← hlpub, ← hcwit]
      _ = α * β + l_pub * γ +
          (c_wit + s * (α + (A_pub + A_wit)) + r * (β + (B_pub + B_wit)) + r * s * δ) * δ := by ring
  have hid2 : (α + (A_pub + A_wit) + r * δ + r' * δ) * (β + (B_pub + B_wit) + s * δ + s' * δ) =
      α * β + l_pub * γ +
      ((c_wit + s * (α + (A_pub + A_wit)) + r * (β + (B_pub + B_wit)) + r * s * δ) +
       s' * (α + (A_pub + A_wit) + r * δ) +
       r' * (β + (B_pub + B_wit) + s * δ) + r' * s' * δ) * δ := by
    calc (α + (A_pub + A_wit) + r * δ + r' * δ) * (β + (B_pub + B_wit) + s * δ + s' * δ)
        = (α + (A_pub + A_wit) + r * δ) * (β + (B_pub + B_wit) + s * δ) +
          (s' * (α + (A_pub + A_wit) + r * δ) + r' * (β + (B_pub + B_wit) + s * δ) + r' * s' * δ) * δ := by ring
      _ = α * β + l_pub * γ +
          (c_wit + s * (α + (A_pub + A_wit)) + r * (β + (B_pub + B_wit)) + r * s * δ) * δ +
          (s' * (α + (A_pub + A_wit) + r * δ) + r' * (β + (B_pub + B_wit) + s * δ) + r' * s' * δ) * δ := by rw [hid1]
      _ = α * β + l_pub * γ +
          ((c_wit + s * (α + (A_pub + A_wit)) + r * (β + (B_pub + B_wit)) + r * s * δ) +
           s' * (α + (A_pub + A_wit) + r * δ) +
           r' * (β + (B_pub + B_wit) + s * δ) + r' * s' * δ) * δ := by ring
  constructor
  · rw [hbil, hbil, hbil, hbil, ← zpow_add, ← zpow_add, hid1]
  · rw [hbil, hbil, hbil, hbil, ← zpow_add, ← zpow_add, hid2]

end B44E_2
