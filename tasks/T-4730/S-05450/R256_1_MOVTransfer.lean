import Mathlib.Tactic

namespace ECDLP.R256

/-- MOV / Frey-Ruck bilinear pairing transfer of ECDLP to finite-field DLP:
    given a left-linear pairing `e : G -> G -> M` into a multiplicative CommGroup M,
    if `Q = k • P` then `e Q R = (e P R) ^ k`. -/
theorem mov_pairing_transfer {G : Type*} [AddCommGroup G] {M : Type*} [CommGroup M]
    (e : G → G → M) (P Q R : G) (k : ℤ)
    (hbil : ∀ (m : ℤ) (X Y : G), e (m • X) Y = (e X Y) ^ m)
    (hQ : Q = k • P) :
    e Q R = (e P R) ^ k := by
  rw [hQ, hbil]

end ECDLP.R256
