import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Abel

namespace B18E_1

open Finset

/-- Exact BLS rogue-key attack (Boneh-Gentry-Lynn-Shacham / Ristenpart-Yilek):
    for ANY victim public keys `pk : ι → G2` over `S : Finset ι`, registering
    `pk_adv = x_adv • G - ∑ i ∈ S, pk i` lets an adversary forge the naive same-message aggregate
    signature `σ_forge = x_adv • H_m` satisfying `e σ_forge G = e H_m (pk_adv + ∑ i ∈ S, pk i)`
    WITHOUT knowing any victim's secret key! -/
theorem bls_rogue_key_forgery {ι R G1 G2 GT : Type*} [CommRing R]
    [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    [Module R G1] [Module R G2] [Module R GT]
    (e : G1 →+ G2 →+ GT)
    (heL : ∀ (c : R) (P : G1) (Q : G2), e (c • P) Q = c • e P Q)
    (heR : ∀ (c : R) (P : G1) (Q : G2), e P (c • Q) = c • e P Q)
    (S : Finset ι) (G : G2) (H_m : G1) (pk : ι → G2) (x_adv : R) :
    let pk_adv := x_adv • G - ∑ i ∈ S, pk i
    let σ_forge := x_adv • H_m
    e σ_forge G = e H_m (pk_adv + ∑ i ∈ S, pk i) := by
  dsimp only
  have hcancel : x_adv • G - (∑ i ∈ S, pk i) + ∑ i ∈ S, pk i = x_adv • G := by abel
  rw [hcancel, heL, heR]

/-- Distinct-message BLS aggregate signature verification over ANY `Finset ι`:
    if every signer `i ∈ S` signs message hash `H i` via `σ i = sk i • H i` under public key
    `pk i = sk i • G`, then the single aggregated signature `σ_agg = ∑ i ∈ S, σ i` verifies via
    `e σ_agg G = ∑ i ∈ S, e (H i) (pk i)`. -/
theorem bls_distinct_message_aggregation {ι R G1 G2 GT : Type*} [CommRing R]
    [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    [Module R G1] [Module R G2] [Module R GT]
    (e : G1 →+ G2 →+ GT)
    (heL : ∀ (c : R) (P : G1) (Q : G2), e (c • P) Q = c • e P Q)
    (heR : ∀ (c : R) (P : G1) (Q : G2), e P (c • Q) = c • e P Q)
    (S : Finset ι) (G : G2) (H : ι → G1) (sk : ι → R) :
    e (∑ i ∈ S, sk i • H i) G = ∑ i ∈ S, e (H i) (sk i • G) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [sum_insert ha, map_add, AddMonoidHom.add_apply, ih, sum_insert ha, heL, heR]

end B18E_1
