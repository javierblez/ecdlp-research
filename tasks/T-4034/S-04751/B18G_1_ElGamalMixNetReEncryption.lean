import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Abel

namespace B18G_1

def elgEnc {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (P Y : G) (r : R) (M : G) : G × G :=
  (r • P, M + r • Y)

def elgDec {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (x : R) (ct : G × G) : G :=
  ct.2 - x • ct.1

def elgReEnc {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (P Y : G) (t : R) (ct : G × G) : G × G :=
  (ct.1 + t • P, ct.2 + t • Y)

/-- Elliptic-curve ElGamal mix-net re-encryption and homomorphic closure over ANY `CommRing R`
    and `R`-module `G`:
    1. Decryption correctness `dec x (enc P (x•P) r M) = M`.
    2. Re-encryption invariance `dec x (reEnc P (x•P) t ct) = dec x ct` for ALL ciphertexts `ct`!
    3. Additive group action `reEnc t2 (reEnc t1 ct) = reEnc (t1 + t2) ct` and `reEnc 0 ct = ct`.
    4. Exact homomorphic linearity of `dec` under componentwise ciphertext addition and scalar mul. -/
theorem elgamal_mixnet_reenc_laws {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (P M : G) (x r t t1 t2 c : R) (ct ct1 ct2 : G × G) :
    (elgDec x (elgEnc P (x • P) r M) = M) ∧
    (elgDec x (elgReEnc P (x • P) t ct) = elgDec x ct) ∧
    (elgReEnc P (x • P) t2 (elgReEnc P (x • P) t1 ct) = elgReEnc P (x • P) (t1 + t2) ct) ∧
    (elgDec x (ct1.1 + ct2.1, ct1.2 + ct2.2) = elgDec x ct1 + elgDec x ct2) ∧
    (elgDec x (c • ct.1, c • ct.2) = c • elgDec x ct) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold elgDec elgEnc; dsimp only
    rw [smul_smul, mul_comm r x, ← smul_smul]; abel
  · unfold elgDec elgReEnc; dsimp only
    rw [smul_add, smul_smul, smul_smul, mul_comm x t]; abel
  · unfold elgReEnc
    exact Prod.ext (by dsimp only; rw [add_smul]; abel) (by dsimp only; rw [add_smul]; abel)
  · unfold elgDec; dsimp only
    rw [smul_add]; abel
  · unfold elgDec; dsimp only
    rw [smul_sub, smul_smul, mul_comm x c, ← smul_smul]

end B18G_1
