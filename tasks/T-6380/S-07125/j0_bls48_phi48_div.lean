import Mathlib.Tactic

/-!
BLS48 cyclotomic divisibility.
The subgroup order is r(z) = z^16 - z^8 + 1.
The field characteristic satisfies 3 p(z) = (z - 1)^2 r(z) + 3 z.
When 3^16 is a unit, r(z) divides Phi_48(p(z)) = p^16 - p^8 + 1.
-/

/-- BLS48 subgroup-order polynomial `r(z)`. -/
def bls48R {R : Type*} [CommRing R] (z : R) : R :=
  z ^ 16 - z ^ 8 + 1

/-- Cleared BLS48 characteristic numerator `3 p(z)`. -/
def bls48S {R : Type*} [CommRing R] (z : R) : R :=
  (z - 1) ^ 2 * bls48R z + 3 * z

/-- Cofactor witnessing that powers of `s` and of `t` differ by a multiple of `r`,
when `s = t + d * r`. -/
def bls48PowCof {R : Type*} [CommRing R] (s t d : R) : ℕ → R
  | 0 => 0
  | n + 1 => t * bls48PowCof s t d n + d * s ^ n

lemma bls48_pow_shift {R : Type*} [CommRing R] (s t d r : R)
    (h : s = t + d * r) (n : ℕ) :
    s ^ n = t ^ n + r * bls48PowCof s t d n := by
  induction n with
  | zero =>
    simp [bls48PowCof]
  | succ n ih =>
    calc
      s ^ (n + 1) = s ^ n * s := by rw [pow_succ]
      _ = (t ^ n + r * bls48PowCof s t d n) * s := by rw [ih]
      _ = (t ^ n + r * bls48PowCof s t d n) * (t + d * r) := by
        exact congrArg (fun x => (t ^ n + r * bls48PowCof s t d n) * x) h
      _ = t ^ (n + 1) + r * (t * bls48PowCof s t d n + d * s ^ n) := by
        rw [pow_succ, ih]
        ring
      _ = t ^ (n + 1) + r * bls48PowCof s t d (n + 1) := by
        rfl

/-- Integer cofactor of the cleared cyclotomic value. -/
def bls48Q {R : Type*} [CommRing R] (z : R) : R :=
  let s := bls48S z
  let t := 3 * z
  let d := (z - 1) ^ 2
  43046721 + bls48PowCof s t d 16 - 6561 * bls48PowCof s t d 8

/-- If `3 p = s(z)` and `3^16` is a unit, then `r(z)` divides `Phi_48(p)`. -/
theorem j0_bls48_phi48_div {R : Type*} [CommRing R] (z p u : R)
    (hp : 3 * p = bls48S z) (hu : 43046721 * u = 1) :
    p ^ 16 - p ^ 8 + 1 = bls48R z * (u * bls48Q z) := by
  have hs : bls48S z = 3 * z + (z - 1) ^ 2 * bls48R z := by
    simp [bls48S]
    ring
  have h16 := bls48_pow_shift (bls48S z) (3 * z) ((z - 1) ^ 2) (bls48R z) hs 16
  have h8 := bls48_pow_shift (bls48S z) (3 * z) ((z - 1) ^ 2) (bls48R z) hs 8
  have hbase : (3 * z) ^ 16 - 6561 * (3 * z) ^ 8 + 43046721 =
      43046721 * bls48R z := by
    simp [bls48R]
    ring
  have hclear :
      (bls48S z) ^ 16 - 6561 * (bls48S z) ^ 8 + 43046721 =
        bls48R z * bls48Q z := by
    rw [h16, h8]
    simp [bls48Q]
    calc
      ((3 * z) ^ 16 + bls48R z * bls48PowCof (bls48S z) (3 * z) ((z - 1) ^ 2) 16) -
            6561 * ((3 * z) ^ 8 + bls48R z * bls48PowCof (bls48S z) (3 * z) ((z - 1) ^ 2) 8) +
            43046721
          = ((3 * z) ^ 16 - 6561 * (3 * z) ^ 8 + 43046721) +
              bls48R z *
                (bls48PowCof (bls48S z) (3 * z) ((z - 1) ^ 2) 16 -
                  6561 * bls48PowCof (bls48S z) (3 * z) ((z - 1) ^ 2) 8) := by
            ring
      _ = 43046721 * bls48R z +
              bls48R z *
                (bls48PowCof (bls48S z) (3 * z) ((z - 1) ^ 2) 16 -
                  6561 * bls48PowCof (bls48S z) (3 * z) ((z - 1) ^ 2) 8) := by
            rw [hbase]
      _ = bls48R z *
            (43046721 + bls48PowCof (bls48S z) (3 * z) ((z - 1) ^ 2) 16 -
              6561 * bls48PowCof (bls48S z) (3 * z) ((z - 1) ^ 2) 8) := by
            ring
  have hscale :
      43046721 * (p ^ 16 - p ^ 8 + 1) =
        (bls48S z) ^ 16 - 6561 * (bls48S z) ^ 8 + 43046721 := by
    rw [← hp]
    ring
  calc
    p ^ 16 - p ^ 8 + 1 = u * (43046721 * (p ^ 16 - p ^ 8 + 1)) := by
      rw [← mul_assoc, mul_comm u 43046721, hu, one_mul]
    _ = u * (bls48R z * bls48Q z) := by
      rw [hscale, hclear]
    _ = bls48R z * (u * bls48Q z) := by
      ring
