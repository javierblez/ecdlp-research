import Mathlib.Tactic

/-!
# T-9923 (Wave R991 Step 1): Exact Closed Form and Algebraic Properties of `a = 0` Semaev `S_4`

Machine-checks the `a = 0` (`j = 0`) 4th Semaev summation polynomial
`S_4(b; x1, x2, x3, x4) = Res_z(S_3(b; x1, x2, z), S_3(b; x3, x4, z))`
over any commutative ring `[CommRing R]`:

1. **Exact 18-term elementary-symmetric closed form (`semaev4_eq_sym`):**
   Proves `semaev4Res b x1 x2 x3 x4 = semaev4Sym b e1 e2 e3 e4` identically in `R`.
2. **Full `S_4`-symmetry (`semaev4_swap12`, `semaev4_swap23`, `semaev4_swap34`):**
   Immediate from the symmetric closed form.
3. **Exact CM `phi`-invariance (`semaev4_phi_invariant`):**
   Whenever `beta^3 = 1`, `semaev4Res b (beta*x1) (beta*x2) (beta*x3) (beta*x4) = semaev4Res b x1 x2 x3 x4`.
4. **Weight-12 isomorphism scaling (`semaev4_iso_scale`):**
   Under the sextic isomorphism `(x, y) |-> (u^2 * x, u^3 * y)` (`b |-> u^6 * b`),
   `semaev4Res (u^6*b) (u^2*x1) (u^2*x2) (u^2*x3) (u^2*x4) = u^24 * semaev4Res b x1 x2 x3 x4`.
5. **Exact common-root resultant soundness (`semaev4_vanishes_of_common_root`):**
   If there exists `z : R` with `semaev3 b x1 x2 z = 0` and `semaev3 b x3 x4 z = 0`
   (the geometric condition `P1 + P2 = -(P3 + P4)` with intermediate `x`-coordinate `z`),
   then `semaev4Res b x1 x2 x3 x4 = 0`.
-/

namespace ECDLP.R991

/-- Quadratic coefficients of the `a = 0` 3rd Semaev polynomial
`S_3(b; u, v, z) = A * z^2 + B * z + C`. -/
def s3A {R : Type*} [CommRing R] (u v : R) : R :=
  (u - v) ^ 2

def s3B {R : Type*} [CommRing R] (b u v : R) : R :=
  -2 * (u * v * (u + v) + 2 * b)

def s3C {R : Type*} [CommRing R] (b u v : R) : R :=
  u ^ 2 * v ^ 2 - 4 * b * (u + v)

/-- The `a = 0` 3rd Semaev summation polynomial `S_3(b; u, v, z)`. -/
def semaev3 {R : Type*} [CommRing R] (b u v z : R) : R :=
  s3A u v * z ^ 2 + s3B b u v * z + s3C b u v

/-- The `a = 0` 4th Semaev summation polynomial defined directly as the Sylvester resultant
of the two `S_3` quadratics `Res_z(S_3(b; x1, x2, z), S_3(b; x3, x4, z))`. -/
def semaev4Res {R : Type*} [CommRing R] (b x1 x2 x3 x4 : R) : R :=
  let A1 := s3A x1 x2
  let B1 := s3B b x1 x2
  let C1 := s3C b x1 x2
  let A2 := s3A x3 x4
  let B2 := s3B b x3 x4
  let C2 := s3C b x3 x4
  (A1 * C2 - A2 * C1) ^ 2 - (A1 * B2 - A2 * B1) * (B1 * C2 - B2 * C1)

/-- Elementary symmetric polynomials of `(x1, x2, x3, x4)`. -/
def esym1 {R : Type*} [CommRing R] (x1 x2 x3 x4 : R) : R :=
  x1 + x2 + x3 + x4

def esym2 {R : Type*} [CommRing R] (x1 x2 x3 x4 : R) : R :=
  x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4

def esym3 {R : Type*} [CommRing R] (x1 x2 x3 x4 : R) : R :=
  x1 * x2 * x3 + x1 * x2 * x4 + x1 * x3 * x4 + x2 * x3 * x4

def esym4 {R : Type*} [CommRing R] (x1 x2 x3 x4 : R) : R :=
  x1 * x2 * x3 * x4

/-- Exact 18-term elementary-symmetric closed form of `S_4^(a=0)(b; e1, e2, e3, e4)`. -/
def semaev4Sym {R : Type*} [CommRing R] (b e1 e2 e3 e4 : R) : R :=
  (e3 ^ 4 - 8 * e2 * e3 ^ 2 * e4 + 16 * e2 ^ 2 * e4 ^ 2 - 64 * e4 ^ 3) +
  8 * b * (-3 * e3 ^ 3 + 4 * e2 * e3 * e4 - 24 * e1 * e4 ^ 2 - e1 * e2 * e3 ^ 2 + 4 * e1 * e2 ^ 2 * e4) +
  16 * b ^ 2 * (12 * e3 ^ 2 + 16 * e2 * e4 - 4 * e2 ^ 3 + 2 * e1 * e2 * e3 - 12 * e1 ^ 2 * e4 + e1 ^ 2 * e2 ^ 2) +
  64 * b ^ 3 * (-8 * e3 + 4 * e1 * e2 - e1 ^ 3)

/-- **Theorem 1 (Exact 18-Term Symmetric Closed Form):**
The Sylvester resultant `semaev4Res b x1 x2 x3 x4` equals `semaev4Sym b e1 e2 e3 e4`
identically over every `[CommRing R]`. -/
theorem semaev4_eq_sym {R : Type*} [CommRing R] (b x1 x2 x3 x4 : R) :
    semaev4Res b x1 x2 x3 x4 =
      semaev4Sym b (esym1 x1 x2 x3 x4) (esym2 x1 x2 x3 x4)
        (esym3 x1 x2 x3 x4) (esym4 x1 x2 x3 x4) := by
  unfold semaev4Res semaev4Sym s3A s3B s3C esym1 esym2 esym3 esym4
  dsimp only
  ring

/-- **Theorem 2a (Full `S_4` Symmetry — Generator `(1 2)`):** -/
theorem semaev4_swap12 {R : Type*} [CommRing R] (b x1 x2 x3 x4 : R) :
    semaev4Res b x2 x1 x3 x4 = semaev4Res b x1 x2 x3 x4 := by
  rw [semaev4_eq_sym, semaev4_eq_sym]
  unfold esym1 esym2 esym3 esym4
  have h1 : x2 + x1 + x3 + x4 = x1 + x2 + x3 + x4 := by ring
  have h2 : x2 * x1 + x2 * x3 + x2 * x4 + x1 * x3 + x1 * x4 + x3 * x4 =
      x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4 := by ring
  have h3 : x2 * x1 * x3 + x2 * x1 * x4 + x2 * x3 * x4 + x1 * x3 * x4 =
      x1 * x2 * x3 + x1 * x2 * x4 + x1 * x3 * x4 + x2 * x3 * x4 := by ring
  have h4 : x2 * x1 * x3 * x4 = x1 * x2 * x3 * x4 := by ring
  rw [h1, h2, h3, h4]

/-- **Theorem 2b (Full `S_4` Symmetry — Generator `(2 3)`):** -/
theorem semaev4_swap23 {R : Type*} [CommRing R] (b x1 x2 x3 x4 : R) :
    semaev4Res b x1 x3 x2 x4 = semaev4Res b x1 x2 x3 x4 := by
  rw [semaev4_eq_sym, semaev4_eq_sym]
  unfold esym1 esym2 esym3 esym4
  have h1 : x1 + x3 + x2 + x4 = x1 + x2 + x3 + x4 := by ring
  have h2 : x1 * x3 + x1 * x2 + x1 * x4 + x3 * x2 + x3 * x4 + x2 * x4 =
      x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4 := by ring
  have h3 : x1 * x3 * x2 + x1 * x3 * x4 + x1 * x2 * x4 + x3 * x2 * x4 =
      x1 * x2 * x3 + x1 * x2 * x4 + x1 * x3 * x4 + x2 * x3 * x4 := by ring
  have h4 : x1 * x3 * x2 * x4 = x1 * x2 * x3 * x4 := by ring
  rw [h1, h2, h3, h4]

/-- **Theorem 2c (Full `S_4` Symmetry — Generator `(3 4)`):** -/
theorem semaev4_swap34 {R : Type*} [CommRing R] (b x1 x2 x3 x4 : R) :
    semaev4Res b x1 x2 x4 x3 = semaev4Res b x1 x2 x3 x4 := by
  rw [semaev4_eq_sym, semaev4_eq_sym]
  unfold esym1 esym2 esym3 esym4
  have h1 : x1 + x2 + x4 + x3 = x1 + x2 + x3 + x4 := by ring
  have h2 : x1 * x2 + x1 * x4 + x1 * x3 + x2 * x4 + x2 * x3 + x4 * x3 =
      x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4 := by ring
  have h3 : x1 * x2 * x4 + x1 * x2 * x3 + x1 * x4 * x3 + x2 * x4 * x3 =
      x1 * x2 * x3 + x1 * x2 * x4 + x1 * x3 * x4 + x2 * x3 * x4 := by ring
  have h4 : x1 * x2 * x4 * x3 = x1 * x2 * x3 * x4 := by ring
  rw [h1, h2, h3, h4]

/-- **Theorem 3 (Strict CM `phi`-Invariance — `G_6` Scaling Law):**
Whenever `beta^3 = 1`, `semaev4Sym b (beta*e1) (beta^2*e2) (beta^3*e3) (beta^4*e4) = semaev4Sym b e1 e2 e3 e4`,
hence `semaev4Res` is strictly invariant under the diagonal CM action `phi(x_i, y_i) = (beta*x_i, y_i)`. -/
theorem semaev4_phi_invariant {R : Type*} [CommRing R]
    (b beta x1 x2 x3 x4 : R) (hbeta : beta ^ 3 = 1) :
    semaev4Res b (beta * x1) (beta * x2) (beta * x3) (beta * x4) =
      semaev4Res b x1 x2 x3 x4 := by
  rw [semaev4_eq_sym, semaev4_eq_sym]
  have he1 : esym1 (beta * x1) (beta * x2) (beta * x3) (beta * x4) =
      beta * esym1 x1 x2 x3 x4 := by unfold esym1; ring
  have he2 : esym2 (beta * x1) (beta * x2) (beta * x3) (beta * x4) =
      beta ^ 2 * esym2 x1 x2 x3 x4 := by unfold esym2; ring
  have he3 : esym3 (beta * x1) (beta * x2) (beta * x3) (beta * x4) =
      esym3 x1 x2 x3 x4 := by
    unfold esym3
    calc beta * x1 * (beta * x2) * (beta * x3) + beta * x1 * (beta * x2) * (beta * x4) +
         beta * x1 * (beta * x3) * (beta * x4) + beta * x2 * (beta * x3) * (beta * x4)
        = beta ^ 3 * (x1 * x2 * x3 + x1 * x2 * x4 + x1 * x3 * x4 + x2 * x3 * x4) := by ring
      _ = x1 * x2 * x3 + x1 * x2 * x4 + x1 * x3 * x4 + x2 * x3 * x4 := by rw [hbeta, one_mul]
  have he4 : esym4 (beta * x1) (beta * x2) (beta * x3) (beta * x4) =
      beta * esym4 x1 x2 x3 x4 := by
    unfold esym4
    calc beta * x1 * (beta * x2) * (beta * x3) * (beta * x4)
        = beta ^ 3 * (beta * (x1 * x2 * x3 * x4)) := by ring
      _ = beta * (x1 * x2 * x3 * x4) := by rw [hbeta, one_mul]
  rw [he1, he2, he3, he4]
  generalize esym1 x1 x2 x3 x4 = E1
  generalize esym2 x1 x2 x3 x4 = E2
  generalize esym3 x1 x2 x3 x4 = E3
  generalize esym4 x1 x2 x3 x4 = E4
  unfold semaev4Sym
  have hb6 : beta ^ 6 = 1 := by calc beta ^ 6 = (beta ^ 3) ^ 2 := by ring
    _ = 1 := by rw [hbeta]; ring
  linear_combination
    (-64 * E4 ^ 3 - 8 * E2 * E3 ^ 2 * E4 + 32 * b * E2 * E3 * E4 - 8 * b * E1 * E2 * E3 ^ 2 -
      192 * b * E1 * E4 ^ 2 + 256 * b ^ 2 * E2 * E4 + 32 * b ^ 2 * E1 * E2 * E3 -
      192 * b ^ 2 * E1 ^ 2 * E4 + 256 * b ^ 3 * E1 * E2 - 64 * b ^ 3 * E1 ^ 3) * hbeta +
    (16 * E2 ^ 2 * E4 ^ 2 + 32 * b * E1 * E2 ^ 2 * E4 - 64 * b ^ 2 * E2 ^ 3 +
      16 * b ^ 2 * E1 ^ 2 * E2 ^ 2) * hb6

/-- **Theorem 4 (Weight-12 Sextic Isomorphism Scaling):**
Under `b |-> u^6 * b`, `x_i |-> u^2 * x_i`, `semaev4Res` scales by `u^24`. -/
theorem semaev4_iso_scale {R : Type*} [CommRing R]
    (b u x1 x2 x3 x4 : R) :
    semaev4Res (u ^ 6 * b) (u ^ 2 * x1) (u ^ 2 * x2) (u ^ 2 * x3) (u ^ 2 * x4) =
      u ^ 24 * semaev4Res b x1 x2 x3 x4 := by
  rw [semaev4_eq_sym, semaev4_eq_sym]
  have he1 : esym1 (u ^ 2 * x1) (u ^ 2 * x2) (u ^ 2 * x3) (u ^ 2 * x4) =
      u ^ 2 * esym1 x1 x2 x3 x4 := by unfold esym1; ring
  have he2 : esym2 (u ^ 2 * x1) (u ^ 2 * x2) (u ^ 2 * x3) (u ^ 2 * x4) =
      u ^ 4 * esym2 x1 x2 x3 x4 := by unfold esym2; ring
  have he3 : esym3 (u ^ 2 * x1) (u ^ 2 * x2) (u ^ 2 * x3) (u ^ 2 * x4) =
      u ^ 6 * esym3 x1 x2 x3 x4 := by unfold esym3; ring
  have he4 : esym4 (u ^ 2 * x1) (u ^ 2 * x2) (u ^ 2 * x3) (u ^ 2 * x4) =
      u ^ 8 * esym4 x1 x2 x3 x4 := by unfold esym4; ring
  rw [he1, he2, he3, he4]
  generalize esym1 x1 x2 x3 x4 = E1
  generalize esym2 x1 x2 x3 x4 = E2
  generalize esym3 x1 x2 x3 x4 = E3
  generalize esym4 x1 x2 x3 x4 = E4
  unfold semaev4Sym
  ring

/-- **Theorem 5 (General Sylvester Quadratic Resultant Bezout Identity):**
For any two quadratics `f(z) = A1*z^2 + B1*z + C1` and `g(z) = A2*z^2 + B2*z + C2`,
their resultant vanishes whenever they share a common root `z : R`. -/
theorem quad_resultant_vanishes {R : Type*} [CommRing R]
    (A1 B1 C1 A2 B2 C2 z : R)
    (hf : A1 * z ^ 2 + B1 * z + C1 = 0)
    (hg : A2 * z ^ 2 + B2 * z + C2 = 0) :
    (A1 * C2 - A2 * C1) ^ 2 - (A1 * B2 - A2 * B1) * (B1 * C2 - B2 * C1) = 0 := by
  have h1 : (A1 * B2 - A2 * B1) * z + (A1 * C2 - A2 * C1) = 0 := by
    linear_combination A1 * hg - A2 * hf
  have h2 : (A1 * B2 - A2 * B1) * z ^ 2 - (B1 * C2 - B2 * C1) = 0 := by
    linear_combination B2 * hf - B1 * hg
  linear_combination
    (A1 * C2 - A2 * C1 - (A1 * B2 - A2 * B1) * z) * h1 +
    (A1 * B2 - A2 * B1) * h2

/-- **Theorem 6 (4-Point Sum Soundness of `S_4^(a=0)`):**
Whenever `S_3(b; x1, x2, z) = 0` and `S_3(b; x3, x4, z) = 0` for some intermediate
`x`-coordinate `z` (i.e. `P1 + P2 = R` and `P3 + P4 = -R`, so `P1 + P2 + P3 + P4 = O`),
`semaev4Res b x1 x2 x3 x4 = 0` (and equivalently `semaev4Sym = 0`). -/
theorem semaev4_vanishes_of_common_root {R : Type*} [CommRing R]
    (b x1 x2 x3 x4 z : R)
    (h12 : semaev3 b x1 x2 z = 0)
    (h34 : semaev3 b x3 x4 z = 0) :
    semaev4Res b x1 x2 x3 x4 = 0 := by
  unfold semaev4Res
  dsimp only
  exact quad_resultant_vanishes
    (s3A x1 x2) (s3B b x1 x2) (s3C b x1 x2)
    (s3A x3 x4) (s3B b x3 x4) (s3C b x3 x4) z h12 h34

end ECDLP.R991
