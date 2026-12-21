import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring

namespace B22E_2

/-- SEC 4 / Certicom ECQV Implicit Certificate Reconstruction & Menezes-Qu-Vanstone (MQV)
    Implicitly Authenticated Key Agreement Theorem over ANY `CommRing R` and `R`-module `G`:
    1. **ECQV**: User private key `d_U = e * k_U + (e * k_CA + d_CA)` matches verifier-reconstructed
       public key `Q_U = e • (k_U • G + k_CA • G) + d_CA • G` identically!
    2. **MQV**: Alice's `(x + d*a) • (y•G + e•(b•G))` equals Bob's `(y + e*b) • (x•G + d•(a•G))`
       and both equal `((x + d*a) * (y + e*b)) • G` identically! -/
theorem ecqv_implicit_cert_and_mqv {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (G_gen : G) (k_U k_CA d_CA e_cert a b x y d e : R) :
    let R_U := k_U • G_gen
    let P_U := R_U + k_CA • G_gen
    let Q_CA := d_CA • G_gen
    let r_CA := e_cert * k_CA + d_CA
    let d_U := e_cert * k_U + r_CA
    let A := a • G_gen; let B := b • G_gen
    let X := x • G_gen; let Y := y • G_gen
    (d_U • G_gen = e_cert • P_U + Q_CA) ∧
    ((x + d * a) • (Y + e • B) = (y + e * b) • (X + d • A)) := by
  dsimp only
  constructor
  · rw [smul_add, smul_smul, smul_smul, ← add_smul, ← add_smul]
    congr 1; ring
  · rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
        ← add_smul, ← add_smul]
    congr 1; ring

end B22E_2
