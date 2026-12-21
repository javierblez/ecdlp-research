import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B05C_2

/-- Blind Schnorr unblinding correctness over any `AddCommGroup G`:
    with `R' = R + α•P + β•Q`, `e = e' + β`, `s = k + e*d`, `s' = s + α`,
    the unblinded signature `(R', e', s')` satisfies `s'•P = R' + e'•Q`. -/
theorem blind_schnorr_unblind_valid {G : Type*} [AddCommGroup G]
    (P Q R : G) (d k e' alpha beta : ℤ)
    (hQ : Q = d • P) (hR : R = k • P) :
    ((k + (e' + beta) * d) + alpha) • P = (R + alpha • P + beta • Q) + e' • Q := by
  rw [hQ, hR, add_zsmul, add_zsmul, add_mul, add_zsmul, ← mul_zsmul, ← mul_zsmul]
  abel

/-- Information-theoretic unlinkability bijection for blind Schnorr: given ANY valid signer
    transcript `s•P = R + e•Q` and ANY valid published signature `s'•P = R' + e'•Q`,
    the unique blinding scalars `α = s' - s`, `β = e - e'` satisfy
    `R' = R + α•P + β•Q`, `e = e' + β`, and `s' = s + α`. -/
theorem blind_schnorr_unlinkability {G : Type*} [AddCommGroup G]
    (P Q R R' : G) (e s e' s' : ℤ)
    (hsig : s • P = R + e • Q)
    (hpub : s' • P = R' + e' • Q) :
    let alpha := s' - s
    let beta := e - e'
    R' = R + alpha • P + beta • Q ∧ e = e' + beta ∧ s' = s + alpha := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_zsmul, sub_zsmul]
    have h1 : R = s • P - e • Q := by
      have := congrArg (· - e • Q) hsig
      have hr : R + e • Q - e • Q = R := by abel
      rw [hr] at this
      exact this.symm
    have h2 : R' = s' • P - e' • Q := by
      have := congrArg (· - e' • Q) hpub
      have hr : R' + e' • Q - e' • Q = R' := by abel
      rw [hr] at this
      exact this.symm
    rw [h1, h2]
    abel
  · omega
  · omega

end B05C_2
