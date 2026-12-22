import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B39E_2

open Finset

def egEnc {G : Type*} [AddCommGroup G] (G0 pk : G) (m r : ℤ) : G × G :=
  (r • G0, m • G0 + r • pk)

def egDec {G : Type*} [AddCommGroup G] (sk : ℤ) (ct : G × G) : G :=
  ct.2 - sk • ct.1

def egReRand {G : Type*} [AddCommGroup G] (G0 pk : G) (ct : G × G) (r' : ℤ) : G × G :=
  (ct.1 + r' • G0, ct.2 + r' • pk)

private lemma sum_zsmul_eq {ι G : Type*} [AddCommGroup G] (s : Finset ι) (c : ι → ℤ) (P : G) :
    (∑ i ∈ s, c i • P) = (∑ i ∈ s, c i) • P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ih, add_zsmul]

/-- Re-Randomizable Exponential ElGamal Mixnet Decryption Invariance, Arbitrary-`Finset`
    Homomorphic Additive-Vote Tallying & Re-Randomization DLEQ Proof Theorem. -/
theorem elgamal_mixnet_rerand_tally_and_dleq {ι G : Type*} [AddCommGroup G]
    (G0 : G) (sk : ℤ) :
    let pk := sk • G0
    (∀ (m r : ℤ), egDec sk (egEnc G0 pk m r) = m • G0) ∧
    (∀ (ct : G × G) (r' : ℤ), egDec sk (egReRand G0 pk ct r') = egDec sk ct) ∧
    (∀ (s : Finset ι) (m r : ι → ℤ),
      egDec sk (∑ i ∈ s, (egEnc G0 pk (m i) (r i)).1, ∑ i ∈ s, (egEnc G0 pk (m i) (r i)).2) =
      (∑ i ∈ s, m i) • G0) ∧
    (∀ (ct : G × G) (r' t c : ℤ),
      let ct' := egReRand G0 pk ct r'
      let s := t + c * r'
      s • G0 = t • G0 + c • (ct'.1 - ct.1) ∧ s • pk = t • pk + c • (ct'.2 - ct.2)) ∧
    (∀ (ct ct' : G × G) (T1 T2 : G) (c1 s1 c2 s2 : ℤ),
      s1 • G0 = T1 + c1 • (ct'.1 - ct.1) → s1 • pk = T2 + c1 • (ct'.2 - ct.2) →
      s2 • G0 = T1 + c2 • (ct'.1 - ct.1) → s2 • pk = T2 + c2 • (ct'.2 - ct.2) →
      (c1 - c2) • (egDec sk ct' - egDec sk ct) = 0) := by
  dsimp only
  set pk := sk • G0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m r
    unfold egDec egEnc; dsimp only [pk]
    rw [← mul_zsmul, ← mul_zsmul, mul_comm r sk]; abel
  · intro ct r'
    unfold egDec egReRand; dsimp only [pk]
    rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, mul_comm r' sk]; abel
  · intro s m r
    unfold egDec egEnc; dsimp only [pk]
    rw [sum_add_distrib, sum_zsmul_eq, sum_zsmul_eq, sum_zsmul_eq,
        ← mul_zsmul, ← mul_zsmul, mul_comm (∑ i ∈ s, r i) sk]
    abel
  · intro ct r' t c
    unfold egReRand; dsimp only
    have h1 : ct.1 + r' • G0 - ct.1 = r' • G0 := by abel
    have h2 : ct.2 + r' • pk - ct.2 = r' • pk := by abel
    rw [h1, h2]
    constructor
    · rw [add_zsmul, mul_zsmul]
    · rw [add_zsmul, mul_zsmul]
  · intro ct ct' T1 T2 c1 s1 c2 s2 h1a h1b h2a h2b
    have hd1 : (c1 - c2) • (ct'.1 - ct.1) = (s1 - s2) • G0 := by
      rw [sub_zsmul, sub_zsmul, h1a, h2a]; abel
    have hd2 : (c1 - c2) • (ct'.2 - ct.2) = (s1 - s2) • pk := by
      rw [sub_zsmul, sub_zsmul, h1b, h2b]; abel
    unfold egDec
    have hrew : (ct'.2 - sk • ct'.1) - (ct.2 - sk • ct.1) = (ct'.2 - ct.2) - sk • (ct'.1 - ct.1) := by
      rw [zsmul_sub]; abel
    have hstep : (c1 - c2) • (sk • (ct'.1 - ct.1)) = sk • ((c1 - c2) • (ct'.1 - ct.1)) := by
      rw [← mul_zsmul, ← mul_zsmul, mul_comm]
    rw [hrew, zsmul_sub, hd2, hstep, hd1]
    dsimp only [pk]
    rw [← mul_zsmul, ← mul_zsmul, mul_comm (s1 - s2) sk, sub_self]

end B39E_2
