import Mathlib.Tactic

/-!
MOV transfer of several discrete logarithms through a pairing that is linear
in the first argument.
-/

/-- Each target `n • P` transfers to the same exponent in the pairing value. -/
theorem mov_multi_target {ι G M : Type*} [AddCommGroup G] [CommGroup M]
    (e : G → G → M)
    (he_zsmul_left : ∀ (n : ℤ) P R, e (n • P) R = e P R ^ n)
    (P R : G) (n : ι → ℤ) (Q : ι → G)
    (hQ : ∀ i, Q i = n i • P) :
    ∀ i, e (Q i) R = e P R ^ n i := by
  intro i
  rw [hQ i, he_zsmul_left]
