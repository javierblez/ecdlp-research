import Mathlib.Algebra.Group.Defs

/-!
# R121.2: MOV / Frey-Ruck Bilinear Pairing ECDLP-to-FFDLP Transfer
For any additive-to-multiplicative bilinear map `e : G -> G -> M` satisfying
`e 0 S = 1` and `e (A + B) S = e A S * e B S`, we have `e (d • P) S = (e P S) ^ d` for all `d : ℕ`.
-/

theorem mov_pairing_dlog_transfer
    {G M : Type*} [AddCommGroup G] [CommMonoid M]
    (e : G → G → M) (P S : G)
    (h0 : e 0 S = 1)
    (hadd : ∀ A B : G, e (A + B) S = e A S * e B S)
    (d : ℕ) :
    e (d • P) S = (e P S) ^ d := by
  induction d with
  | zero => simp [h0]
  | succ n ih =>
    rw [succ_nsmul, hadd, ih, pow_succ]
