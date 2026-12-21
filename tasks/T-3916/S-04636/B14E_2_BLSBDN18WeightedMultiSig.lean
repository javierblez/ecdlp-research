import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs

namespace B14E_2

open Finset

structure BilinearPairing (G1 G2 M : Type*) [AddCommGroup G1] [AddCommGroup G2] [CommGroup M] where
  pair : G1 → G2 → M
  zsmul_left : ∀ (a : ℤ) (P : G1) (Q : G2), pair (a • P) Q = pair P Q ^ a
  zsmul_right : ∀ (b : ℤ) (P : G1) (Q : G2), pair P (b • Q) = pair P Q ^ b

private theorem sum_zsmul_left {α G : Type*} [AddCommGroup G] (S : Finset α) (c : α → ℤ) (P : G) :
    (∑ i ∈ S, c i) • P = ∑ i ∈ S, c i • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_zsmul, ih]

/-- Boneh-Drijvers-Neven (ASIACRYPT 2018) rogue-key-immune weighted BLS multi-signature
    verification over arbitrary `Finset I`: combining `sig_agg = ∑ a_i • sig_i` and
    `pk_agg = ∑ a_i • pk_i` satisfies `e(sig_agg, P2) = e(H, pk_agg)` in a single pairing check. -/
theorem bls_bdn18_weighted_multisig_verify {ι G1 G2 M : Type*}
    [AddCommGroup G1] [AddCommGroup G2] [CommGroup M]
    (e : BilinearPairing G1 G2 M) (I : Finset ι)
    (H : G1) (P2 : G2) (sig : ι → G1) (pk : ι → G2) (sk a : ι → ℤ)
    (hsig : ∀ i ∈ I, sig i = sk i • H)
    (hpk : ∀ i ∈ I, pk i = sk i • P2) :
    e.pair (∑ i ∈ I, a i • sig i) P2 = e.pair H (∑ i ∈ I, a i • pk i) := by
  have h1 : ∑ i ∈ I, a i • sig i = (∑ i ∈ I, a i * sk i) • H := by
    rw [sum_zsmul_left]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hsig i hi, mul_zsmul]
  have h2 : ∑ i ∈ I, a i • pk i = (∑ i ∈ I, a i * sk i) • P2 := by
    rw [sum_zsmul_left]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hpk i hi, mul_zsmul]
  rw [h1, h2, e.zsmul_left, e.zsmul_right]

end B14E_2
