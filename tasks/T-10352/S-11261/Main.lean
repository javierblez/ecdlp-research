import Mathlib

/-!
# Mod-p^3 formal-group linearization and bijective lift mask

This file formalizes the algebraic core of the mod-`p^3` formal-group
linearization used for the non-anomalous lift-mask obstruction.

We work over `R = ZMod (p^3)` for a prime `p > 3` (the hypotheses on the
short Weierstrass coefficients are recorded in `ShortWeierstrassModP3`).
The formal parameter is `t`; the formal group law is truncated to total
degree 3, so it has the shape `F(X,Y) = X + Y + H(X,Y)` where every
monomial of `H` has total degree at least 3. On the subgroup `E_1 = pR`,
all these monomials vanish in `ZMod (p^3)`. Consequently `F` becomes plain
addition on `E_1`, and multiplication by any integer `r`, in particular by
the prime order `r != p`, acts by scalar multiplication on `E_1`.

For lifts `T` whose formal parameter lies in `pR`, the quotient
`t(T)/p` lives in `ZMod (p^2)`. If `q(T) = t(T)/p` is a bijection from the
lifts to `ZMod (p^2)`, then for any constant `c` the shifted mask
`T |-> c + r * q(T) (mod p^2)` is a bijection whenever `gcd(r,p)=1`.
-/

namespace ECDLP.PadicLift3

/-! ## Short Weierstrass curves and degree >= 3 formal-group terms -/

/-- A short Weierstrass curve `y^2 = x^3 + a*x + b` over `ZMod (p^3)` with
unit discriminant, hence nonsingular over the local ring `ZMod (p^3)`. -/
structure ShortWeierstrassModP3 (p : ℕ) where
  a : ZMod (p ^ 3)
  b : ZMod (p ^ 3)
  discriminant_unit : IsUnit (4 * a ^ 3 + 27 * b ^ 2)

/-- A finite sum of monomials `c_i * X^(e_i) * Y^(f_i)` all of total
degree at least 3.  This models the `H` in `F(X,Y) = X + Y + H(X,Y)`. -/
structure Degree3PlusPoly (p : ℕ) where
  idx : Type
  fintypeIdx : Fintype idx
  coeff : idx → ZMod (p ^ 3)
  expX : idx → ℕ
  expY : idx → ℕ
  degree_ge_three : ∀ i : idx, 3 ≤ expX i + expY i

/-- Evaluation of the degree-at-least-three part `H(X,Y)`. -/
def Degree3PlusPoly.eval {p : ℕ} (H : Degree3PlusPoly p)
    (X Y : ZMod (p ^ 3)) : ZMod (p ^ 3) :=
  letI := H.fintypeIdx
  ∑ i : H.idx, H.coeff i * X ^ (H.expX i) * Y ^ (H.expY i)

/-- A truncated formal group law `F(X,Y) = X + Y + H(X,Y)` over
`ZMod (p^3)`, where every monomial of `H` has total degree at least 3. -/
structure FormalGroupModP3 (p : ℕ) where
  H : Degree3PlusPoly p

/-- The formal group law `F(X,Y)`. -/
def FormalGroupModP3.law {p : ℕ} (G : FormalGroupModP3 p)
    (X Y : ZMod (p ^ 3)) : ZMod (p ^ 3) :=
  X + Y + G.H.eval X Y

/-! ## Vanishing of degree >= 3 monomials on `pR` -/

/-- **Named theorem 1 (monomial vanishing).**  Any monomial of total degree
at least 3 in elements of `pR` vanishes in `ZMod (p^3)`. -/
theorem degree_ge_three_monomial_vanish (p : ℕ) (u v : ZMod (p ^ 3))
    (a b : ℕ) (hab : 3 ≤ a + b) :
    ((p : ZMod (p ^ 3)) * u) ^ a * ((p : ZMod (p ^ 3)) * v) ^ b = 0 := by
  have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [show (p : ZMod (p ^ 3)) ^ 3 = ((p ^ 3 : ℕ) : ZMod (p ^ 3)) by
      push_cast
      ring]
    exact ZMod.natCast_self (p ^ 3)
  have hpow : (p : ZMod (p ^ 3)) ^ (a + b) = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    rw [hd, pow_add, hp3, zero_mul]
  calc
    ((p : ZMod (p ^ 3)) * u) ^ a * ((p : ZMod (p ^ 3)) * v) ^ b
        = (p : ZMod (p ^ 3)) ^ (a + b) * (u ^ a * v ^ b) := by
          rw [mul_pow, mul_pow, pow_add]
          ring
    _ = 0 := by rw [hpow, zero_mul]

/-- The whole degree >= 3 polynomial `H` vanishes on `pR x pR`. -/
theorem H_vanish_on_pR (p : ℕ) (H : Degree3PlusPoly p)
    (u v : ZMod (p ^ 3)) :
    H.eval ((p : ZMod (p ^ 3)) * u) ((p : ZMod (p ^ 3)) * v) = 0 := by
  unfold Degree3PlusPoly.eval
  letI := H.fintypeIdx
  apply Finset.sum_eq_zero
  intro i _
  have hzero := degree_ge_three_monomial_vanish p u v
    (H.expX i) (H.expY i) (H.degree_ge_three i)
  calc
    H.coeff i * ((p : ZMod (p ^ 3)) * u) ^ H.expX i *
        ((p : ZMod (p ^ 3)) * v) ^ H.expY i
        = H.coeff i *
          (((p : ZMod (p ^ 3)) * u) ^ H.expX i *
            ((p : ZMod (p ^ 3)) * v) ^ H.expY i) := by ring
    _ = 0 := by rw [hzero, mul_zero]

/-! ## Additivity and linearization on `E_1 = pR` -/

/-- **Named theorem 2 (additivity of `t` on `E_1`).**  On `pR`, the
truncated formal group law reduces to ordinary addition. -/
theorem additivity_E1 (p : ℕ) (G : FormalGroupModP3 p)
    (u v : ZMod (p ^ 3)) :
    G.law ((p : ZMod (p ^ 3)) * u) ((p : ZMod (p ^ 3)) * v)
      = (p : ZMod (p ^ 3)) * (u + v) := by
  unfold FormalGroupModP3.law
  rw [H_vanish_on_pR p G.H u v]
  ring

/-- Multiplication by a natural number in the formal group, defined by
repeated application of the formal group law. -/
def FormalGroupModP3.mulBy {p : ℕ} (G : FormalGroupModP3 p) :
    ℕ → ZMod (p ^ 3) → ZMod (p ^ 3)
  | 0, _ => 0
  | n + 1, X => G.law (G.mulBy n X) X

/-- On `pR`, repeated formal-group addition is just scalar multiplication:
`[n](p u) = p (n u)`. -/
theorem mulBy_on_E1 (p : ℕ) (G : FormalGroupModP3 p) (n : ℕ)
    (u : ZMod (p ^ 3)) :
    G.mulBy n ((p : ZMod (p ^ 3)) * u)
      = (p : ZMod (p ^ 3)) * ((n : ZMod (p ^ 3)) * u) := by
  induction n with
  | zero => simp [FormalGroupModP3.mulBy]
  | succ n ih =>
      rw [FormalGroupModP3.mulBy, ih]
      rw [additivity_E1 p G]
      push_cast
      ring

/-- **Named theorem 3 (linearization of multiplication by `r`).**  For the
prime order `r` of a short Weierstrass curve with `r != p`, multiplication
by `r` on `E_1 = pR` is linear in the formal parameter modulo `p^3`. -/
theorem linearization_E1 (p r : ℕ) (hp : Nat.Prime p) (hp3 : 3 < p)
    (hr : Nat.Prime r) (hrne : r ≠ p) (G : FormalGroupModP3 p)
    (u : ZMod (p ^ 3)) :
    G.mulBy r ((p : ZMod (p ^ 3)) * u)
      = (r : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) * u) := by
  -- The inequalities `hp3` and primality hypotheses record the elliptic-curve
  -- setting; the algebraic identity itself holds for every `r` and `p`.
  have _ := hp
  have _ := hp3
  have _ := hr
  have _ := hrne
  rw [mulBy_on_E1 p G r u]
  ring

/-! ## Bijectivity of the affine lift mask -/

/-- An affine map `x |-> c + r*x` over a commutative ring is bijective
whenever `r` is a unit. -/
theorem affine_bijective_of_isUnit {R : Type*} [CommRing R] {c r : R}
    (hr : IsUnit r) :
    Function.Bijective (fun x : R => c + r * x) := by
  obtain ⟨u, rfl⟩ := hr
  constructor
  · intro x y hxy
    have h2 : (u : R) * x = (u : R) * y := add_left_cancel hxy
    have h3 := congrArg (fun z : R => (↑u⁻¹ : R) * z) h2
    simpa [mul_assoc, Units.inv_mul] using h3
  · intro y
    refine ⟨(↑u⁻¹ : R) * (y - c), ?_⟩
    calc
      c + (u : R) * ((↑u⁻¹ : R) * (y - c))
          = c + ((u : R) * (↑u⁻¹ : R)) * (y - c) := by ring
      _ = c + 1 * (y - c) := by rw [Units.mul_inv]
      _ = y := by ring

/-- **Named theorem 4 (bijectivity of the affine lift mask).**  Suppose
`q : L -> ZMod (p^2)` is a bijection (for example `q(T) = t(T)/p` for the
`p^2` lifts `T`).  If `r` is prime and `r != p`, then for every constant
`c` the shifted mask `T |-> c + r*q(T)` is a bijection onto
`ZMod (p^2)`. -/
theorem affine_lift_mask_bijective
    {L : Type*} (p r : ℕ) (hp : Nat.Prime p) (hp3 : 3 < p)
    (hr : Nat.Prime r) (hrne : r ≠ p)
    (c : ZMod (p ^ 2)) (q : L → ZMod (p ^ 2))
    (hq : Function.Bijective q) :
    Function.Bijective (fun T : L => c + (r : ZMod (p ^ 2)) * q T) := by
  have hcop : Nat.Coprime r p := (Nat.coprime_primes hr hp).mpr hrne
  have hunit : IsUnit (r : ZMod (p ^ 2)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hcop.pow_right 2
  have haff : Function.Bijective
      (fun x : ZMod (p ^ 2) => c + (r : ZMod (p ^ 2)) * x) :=
    affine_bijective_of_isUnit hunit
  constructor
  · intro T1 T2 h
    exact hq.injective (haff.injective h)
  · intro y
    obtain ⟨x, hx⟩ := haff.surjective y
    obtain ⟨T, hT⟩ := hq.surjective x
    refine ⟨T, ?_⟩
    change c + (r : ZMod (p ^ 2)) * q T = y
    rw [hT]
    exact hx

/-- Explicit non-genericity/structural remark: the vanishing argument works
for every prime `p`, including the small prime `p = 5`. -/
theorem degree_ge_three_monomial_vanish_p5 (u v : ZMod (5 ^ 3))
    (a b : ℕ) (hab : 3 ≤ a + b) :
    ((5 : ZMod (5 ^ 3)) * u) ^ a * ((5 : ZMod (5 ^ 3)) * v) ^ b = 0 :=
  degree_ge_three_monomial_vanish 5 u v a b hab

/-- Concrete finite instance at `p = 5`, `r = 3`, `c = 1`: the affine mask
is a bijection of `ZMod (5^2)`. -/
theorem concrete_p5_lift_mask_bijective :
    Function.Bijective
      (fun x : ZMod (5 ^ 2) =>
        (1 : ZMod (5 ^ 2)) + (3 : ZMod (5 ^ 2)) * x) := by
  exact affine_lift_mask_bijective (L := ZMod (5 ^ 2)) 5 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    1 id Function.bijective_id

/-- Concrete shift-formula values at `p = 5`, `r = 3`, `c = 1`:
`0 |-> 1`, `1 |-> 4`, `2 |-> 7` modulo `25`. -/
theorem concrete_p5_shift_values :
    (1 : ZMod (5 ^ 2)) + (3 : ZMod (5 ^ 2)) * (0 : ZMod (5 ^ 2)) = 1 ∧
    (1 : ZMod (5 ^ 2)) + (3 : ZMod (5 ^ 2)) * (1 : ZMod (5 ^ 2)) = 4 ∧
    (1 : ZMod (5 ^ 2)) + (3 : ZMod (5 ^ 2)) * (2 : ZMod (5 ^ 2)) = 7 := by
  norm_num

end ECDLP.PadicLift3
