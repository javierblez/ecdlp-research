import Mathlib

namespace T0001_R119_3

/-- CRT modulus-product uniqueness for Pohlig-Hellman recombination:
if `Nat.Coprime m1 m2` and `x ≡ y [MOD m1]` and `x ≡ y [MOD m2]`,
then `x ≡ y [MOD (m1 * m2)]`. -/
theorem crt_mod_mul_unique (m1 m2 x y : ℕ) (hcop : Nat.Coprime m1 m2)
    (h1 : x ≡ y [MOD m1]) (h2 : x ≡ y [MOD m2]) :
    x ≡ y [MOD (m1 * m2)] :=
  (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩

end T0001_R119_3
