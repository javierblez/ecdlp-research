import Mathlib.Tactic

/-!
# Truncated formal group law, invariant differential, and p-adic logarithm
of short-Weierstrass curves `y^2 = x^3 + a x + b`.

Over a field `K` with `2, 3, 5, 7 ≠ 0`, in local uniformizer `z = -x/y`,
`w = -1/y`, this file formalizes:

1. the truncated Hensel expansion `w(z) = z^3 + a z^7 + b z^9 + 2 a^2 z^11`
   satisfying `w ≡ z^3 + a z w^2 + b w^3 (mod z^13)`;
2. the invariant differential density `f_ω(z) = 1 + 2 a z^4 + 3 b z^6 +
   6 a^2 z^8` satisfying `z w'(z) - w(z) ≡ 2 w(z) f_ω(z) (mod z^13)`;
3. the truncated formal logarithm `L`, formal exponential `E`, derivative
   identity `L' = f_ω`, and compositional inverse identities modulo `t^10`
   and `z^10`;
4. the degree-5 formal group law `F6`, its commutativity/identity/exact
   inversion, associativity modulo total degree `6`, and logarithm
   linearization modulo total degree `6`;
5. the truncated scalar multiplication `[n]_E(z)` and its logarithm
   linearization `L([n]_E(z)) ≡ n L(z) (mod z^10)`, together with the
   `p^2 = 0` kernel linearization collapse `[n]_E(z) ≡ n z` for
   `z ∈ p R` (with an explicit `ZMod (p^2)` instance).

The algebraic `p^2 = 0` collapse is proved over any commutative ring for
arbitrary degree-5/7/9 coefficient choices and instantiated over
`ZMod (p^2)`. No ECDLP security or complexity claim is made.
-/

namespace ECDLP.FormalGroupSmart9

noncomputable section

section General

variable {R : Type*} [CommRing R]

/-- Generic odd polynomial `t + c5 t^5 + c7 t^7 + c9 t^9`, used for the
truncated logarithm, exponential, and scalar multiplication. -/
def poly9 (c5 c7 c9 t : R) : R :=
  t + c5 * t ^ 5 + c7 * t ^ 7 + c9 * t ^ 9

/-- Truncated Hensel series `w(z) = z^3 + a z^7 + b z^9 + 2 a^2 z^11`. -/
def wSer (a b z : R) : R :=
  z ^ 3 + a * z ^ 7 + b * z ^ 9 + 2 * a ^ 2 * z ^ 11

/-- Formal derivative of `wSer` with respect to `z`. -/
def wSerDeriv (a b z : R) : R :=
  3 * z ^ 2 + 7 * a * z ^ 6 + 9 * b * z ^ 8 + 22 * a ^ 2 * z ^ 10

/-- Invariant differential density
`f_ω(z) = 1 + 2 a z^4 + 3 b z^6 + 6 a^2 z^8`. -/
def fOmega (a b z : R) : R :=
  1 + 2 * a * z ^ 4 + 3 * b * z ^ 6 + 6 * a ^ 2 * z ^ 8

/-- Hensel identity `w ≡ z^3 + a z w^2 + b w^3 (mod z^13)`. -/
theorem wSer_curve_mod_z13 (a b z : R) :
    ∃ Q : R,
      wSer a b z - (z ^ 3 + a * z * (wSer a b z) ^ 2 + b * (wSer a b z) ^ 3) =
        z ^ 13 * Q := by
  refine ⟨-8 * a ^ 6 * b * z ^ 20 - 12 * a ^ 5 * b * z ^ 16 -
    4 * a ^ 5 * z ^ 10 - 12 * a ^ 4 * b ^ 2 * z ^ 18 -
    18 * a ^ 4 * b * z ^ 12 - 4 * a ^ 4 * z ^ 6 -
    12 * a ^ 3 * b ^ 2 * z ^ 14 - 17 * a ^ 3 * b * z ^ 8 -
    5 * a ^ 3 * z ^ 2 - 6 * a ^ 2 * b ^ 3 * z ^ 16 -
    15 * a ^ 2 * b ^ 2 * z ^ 10 - 11 * a ^ 2 * b * z ^ 4 -
    3 * a * b ^ 3 * z ^ 12 - 7 * a * b ^ 2 * z ^ 6 - 5 * a * b -
    b ^ 4 * z ^ 14 - 3 * b ^ 3 * z ^ 8 - 3 * b ^ 2 * z ^ 2, ?_⟩
  unfold wSer
  ring

/-- Invariant differential identity
`z w'(z) - w(z) ≡ 2 w(z) f_ω(z) (mod z^13)`. -/
theorem invariant_differential_mod_z13 (a b z : R) :
    ∃ Q : R,
      z * wSerDeriv a b z - wSer a b z - 2 * wSer a b z * fOmega a b z =
        z ^ 13 * Q := by
  refine ⟨-24 * a ^ 4 * z ^ 6 - 20 * a ^ 3 * z ^ 2 -
    24 * a ^ 2 * b * z ^ 4 - 10 * a * b - 6 * b ^ 2 * z ^ 2, ?_⟩
  unfold wSer wSerDeriv fOmega
  ring

/-- Degree-5 correction term of the short-Weierstrass formal group law. -/
def h5 (a x y : R) : R :=
  -2 * a * x * y * (x ^ 3 + 2 * x ^ 2 * y + 2 * x * y ^ 2 + y ^ 3)

/-- Degree-5 truncated formal group law
`F_6(x, y) = x + y - 2 a x y (x^3 + 2 x^2 y + 2 x y^2 + y^3)`. -/
def F6 (a x y : R) : R := x + y + h5 a x y

lemma F6_formula (a x y : R) :
    F6 a x y = x + y - 2 * a * x * y *
      (x ^ 3 + 2 * x ^ 2 * y + 2 * x * y ^ 2 + y ^ 3) := by
  unfold F6 h5
  ring

lemma F6_comm (a x y : R) : F6 a x y = F6 a y x := by
  unfold F6 h5
  ring

lemma F6_zero_right (a x : R) : F6 a x 0 = x := by
  unfold F6 h5
  ring

lemma F6_zero_left (a x : R) : F6 a 0 x = x := by
  unfold F6 h5
  ring

lemma F6_neg_right (a x : R) : F6 a x (-x) = 0 := by
  unfold F6 h5
  ring

lemma F6_neg_left (a x : R) : F6 a (-x) x = 0 := by
  unfold F6 h5
  ring

/-- Exact 2-cocycle identity for `h5`. -/
lemma h5_cocycle (a t1 t2 t3 : R) :
    h5 a t1 t2 + h5 a (t1 + t2) t3 = h5 a t2 t3 + h5 a t1 (t2 + t3) := by
  unfold h5
  ring

lemma h5_scale (a s t1 t2 : R) :
    h5 a (s * t1) (s * t2) = s ^ 5 * h5 a t1 t2 := by
  unfold h5
  ring

lemma h5_perturb_left (a s u v H : R) :
    ∃ Q : R, h5 a (s * u + s ^ 5 * H) (s * v) - s ^ 5 * h5 a u v = s ^ 9 * Q := by
  refine ⟨-2 * a * v * H * (4 * u ^ 3 + 6 * u ^ 2 * v + 4 * u * v ^ 2 + v ^ 3) -
    2 * a * v * H ^ 2 * s ^ 4 * (6 * u ^ 2 + 6 * u * v + 2 * v ^ 2) -
    2 * a * v * H ^ 3 * s ^ 8 * (4 * u + 2 * v) -
    2 * a * v * H ^ 4 * s ^ 12, ?_⟩
  unfold h5
  ring

lemma h5_perturb_right (a s u v H : R) :
    ∃ Q : R, h5 a (s * u) (s * v + s ^ 5 * H) - s ^ 5 * h5 a u v = s ^ 9 * Q := by
  rcases h5_perturb_left a s v u H with ⟨Q, hQ⟩
  refine ⟨Q, ?_⟩
  have hsym1 : h5 a (s * u) (s * v + s ^ 5 * H) = h5 a (s * v + s ^ 5 * H) (s * u) := by
    unfold h5; ring
  have hsym2 : h5 a u v = h5 a v u := by unfold h5; ring
  rw [hsym1, hsym2]
  exact hQ

/-- Graded associativity of `F6` modulo `s^9` (hence modulo total degree `6`). -/
theorem F6_assoc_mod_deg9 (a s t1 t2 t3 : R) :
    ∃ Q : R,
      F6 a (F6 a (s * t1) (s * t2)) (s * t3) -
      F6 a (s * t1) (F6 a (s * t2) (s * t3)) = s ^ 9 * Q := by
  have hL : F6 a (s * t1) (s * t2) = s * (t1 + t2) + s ^ 5 * h5 a t1 t2 := by
    unfold F6; rw [h5_scale]; ring
  have hR : F6 a (s * t2) (s * t3) = s * (t2 + t3) + s ^ 5 * h5 a t2 t3 := by
    unfold F6; rw [h5_scale]; ring
  rcases h5_perturb_left a s (t1 + t2) t3 (h5 a t1 t2) with ⟨Q1, hQ1⟩
  rcases h5_perturb_right a s t1 (t2 + t3) (h5 a t2 t3) with ⟨Q2, hQ2⟩
  refine ⟨Q1 - Q2, ?_⟩
  have hc := h5_cocycle a t1 t2 t3
  unfold F6
  rw [show s * t1 + s * t2 + h5 a (s * t1) (s * t2) =
      s * (t1 + t2) + s ^ 5 * h5 a t1 t2 from hL]
  rw [show s * t2 + s * t3 + h5 a (s * t2) (s * t3) =
      s * (t2 + t3) + s ^ 5 * h5 a t2 t3 from hR]
  linear_combination hQ1 - hQ2 + s ^ 5 * hc

/-- Graded associativity of `F6` modulo total degree `6`:
`F6(F6(s t1, s t2), s t3) - F6(s t1, F6(s t2, s t3))` is divisible by `s^6`. -/
theorem F6_assoc_mod_deg6 (a s t1 t2 t3 : R) :
    ∃ Q : R,
      F6 a (F6 a (s * t1) (s * t2)) (s * t3) -
      F6 a (s * t1) (F6 a (s * t2) (s * t3)) = s ^ 6 * Q := by
  rcases F6_assoc_mod_deg9 a s t1 t2 t3 with ⟨Q, hQ⟩
  exact ⟨s ^ 3 * Q, by linear_combination hQ⟩

/-- Coefficient `A = d5 + d7 t^2 + d9 t^4` in `poly9 d5 d7 d9 t =
`t (1 + t^4 A)`. -/
def Acoef (d5 d7 d9 t : R) : R := d5 + d7 * t ^ 2 + d9 * t ^ 4

lemma poly9_pow5_mod (d5 d7 d9 t : R) :
    poly9 d5 d7 d9 t ^ 5 - (t ^ 5 + 5 * d5 * t ^ 9) =
      t ^ 10 * (5 * t * (d7 + d9 * t ^ 2) +
        10 * t ^ 3 * Acoef d5 d7 d9 t ^ 2 +
        10 * t ^ 7 * Acoef d5 d7 d9 t ^ 3 +
        5 * t ^ 11 * Acoef d5 d7 d9 t ^ 4 +
        t ^ 15 * Acoef d5 d7 d9 t ^ 5) := by
  unfold poly9 Acoef
  ring

lemma poly9_pow7_mod (d5 d7 d9 t : R) :
    poly9 d5 d7 d9 t ^ 7 - t ^ 7 =
      t ^ 10 * (t * (7 * Acoef d5 d7 d9 t +
        21 * t ^ 4 * Acoef d5 d7 d9 t ^ 2 +
        35 * t ^ 8 * Acoef d5 d7 d9 t ^ 3 +
        35 * t ^ 12 * Acoef d5 d7 d9 t ^ 4 +
        21 * t ^ 16 * Acoef d5 d7 d9 t ^ 5 +
        7 * t ^ 20 * Acoef d5 d7 d9 t ^ 6 +
        t ^ 24 * Acoef d5 d7 d9 t ^ 7)) := by
  unfold poly9 Acoef
  ring

lemma poly9_pow9_mod (d5 d7 d9 t : R) :
    poly9 d5 d7 d9 t ^ 9 - t ^ 9 =
      t ^ 10 * (t ^ 3 * (9 * Acoef d5 d7 d9 t +
        36 * t ^ 4 * Acoef d5 d7 d9 t ^ 2 +
        84 * t ^ 8 * Acoef d5 d7 d9 t ^ 3 +
        126 * t ^ 12 * Acoef d5 d7 d9 t ^ 4 +
        126 * t ^ 16 * Acoef d5 d7 d9 t ^ 5 +
        84 * t ^ 20 * Acoef d5 d7 d9 t ^ 6 +
        36 * t ^ 24 * Acoef d5 d7 d9 t ^ 7 +
        9 * t ^ 28 * Acoef d5 d7 d9 t ^ 8 +
        t ^ 32 * Acoef d5 d7 d9 t ^ 9)) := by
  unfold poly9 Acoef
  ring

/-- Composition identity for `poly9`: under the three low-order coefficient
cancellation conditions, `poly9 c5 c7 c9 (poly9 d5 d7 d9 t) - t` is divisible
by `t^10`. -/
theorem poly9_comp_mod_t10
    (c5 c7 c9 d5 d7 d9 t : R)
    (h5 : d5 + c5 = 0) (h7 : d7 + c7 = 0)
    (h9 : d9 + 5 * c5 * d5 + c9 = 0) :
    ∃ Q : R, poly9 c5 c7 c9 (poly9 d5 d7 d9 t) - t = t ^ 10 * Q := by
  refine ⟨c5 * (5 * t * (d7 + d9 * t ^ 2) +
        10 * t ^ 3 * Acoef d5 d7 d9 t ^ 2 +
        10 * t ^ 7 * Acoef d5 d7 d9 t ^ 3 +
        5 * t ^ 11 * Acoef d5 d7 d9 t ^ 4 +
        t ^ 15 * Acoef d5 d7 d9 t ^ 5) +
      c7 * (t * (7 * Acoef d5 d7 d9 t +
        21 * t ^ 4 * Acoef d5 d7 d9 t ^ 2 +
        35 * t ^ 8 * Acoef d5 d7 d9 t ^ 3 +
        35 * t ^ 12 * Acoef d5 d7 d9 t ^ 4 +
        21 * t ^ 16 * Acoef d5 d7 d9 t ^ 5 +
        7 * t ^ 20 * Acoef d5 d7 d9 t ^ 6 +
        t ^ 24 * Acoef d5 d7 d9 t ^ 7)) +
      c9 * (t ^ 3 * (9 * Acoef d5 d7 d9 t +
        36 * t ^ 4 * Acoef d5 d7 d9 t ^ 2 +
        84 * t ^ 8 * Acoef d5 d7 d9 t ^ 3 +
        126 * t ^ 12 * Acoef d5 d7 d9 t ^ 4 +
        126 * t ^ 16 * Acoef d5 d7 d9 t ^ 5 +
        84 * t ^ 20 * Acoef d5 d7 d9 t ^ 6 +
        36 * t ^ 24 * Acoef d5 d7 d9 t ^ 7 +
        9 * t ^ 28 * Acoef d5 d7 d9 t ^ 8 +
        t ^ 32 * Acoef d5 d7 d9 t ^ 9)), ?_⟩
  have h5' : c5 * (poly9 d5 d7 d9 t ^ 5) -
      c5 * (t ^ 5 + 5 * d5 * t ^ 9) =
      t ^ 10 * (c5 * (5 * t * (d7 + d9 * t ^ 2) +
        10 * t ^ 3 * Acoef d5 d7 d9 t ^ 2 +
        10 * t ^ 7 * Acoef d5 d7 d9 t ^ 3 +
        5 * t ^ 11 * Acoef d5 d7 d9 t ^ 4 +
        t ^ 15 * Acoef d5 d7 d9 t ^ 5)) := by
    linear_combination c5 * poly9_pow5_mod d5 d7 d9 t
  have h7' : c7 * (poly9 d5 d7 d9 t ^ 7) - c7 * t ^ 7 =
      t ^ 10 * (c7 * (t * (7 * Acoef d5 d7 d9 t +
        21 * t ^ 4 * Acoef d5 d7 d9 t ^ 2 +
        35 * t ^ 8 * Acoef d5 d7 d9 t ^ 3 +
        35 * t ^ 12 * Acoef d5 d7 d9 t ^ 4 +
        21 * t ^ 16 * Acoef d5 d7 d9 t ^ 5 +
        7 * t ^ 20 * Acoef d5 d7 d9 t ^ 6 +
        t ^ 24 * Acoef d5 d7 d9 t ^ 7))) := by
    linear_combination c7 * poly9_pow7_mod d5 d7 d9 t
  have h9' : c9 * (poly9 d5 d7 d9 t ^ 9) - c9 * t ^ 9 =
      t ^ 10 * (c9 * (t ^ 3 * (9 * Acoef d5 d7 d9 t +
        36 * t ^ 4 * Acoef d5 d7 d9 t ^ 2 +
        84 * t ^ 8 * Acoef d5 d7 d9 t ^ 3 +
        126 * t ^ 12 * Acoef d5 d7 d9 t ^ 4 +
        126 * t ^ 16 * Acoef d5 d7 d9 t ^ 5 +
        84 * t ^ 20 * Acoef d5 d7 d9 t ^ 6 +
        36 * t ^ 24 * Acoef d5 d7 d9 t ^ 7 +
        9 * t ^ 28 * Acoef d5 d7 d9 t ^ 8 +
        t ^ 32 * Acoef d5 d7 d9 t ^ 9))) := by
    linear_combination c9 * poly9_pow9_mod d5 d7 d9 t
  unfold poly9 at h5' h7' h9' ⊢
  linear_combination h5' + h7' + h9' + t ^ 5 * h5 + t ^ 7 * h7 + t ^ 9 * h9

/-- Abstract logarithm additivity for `F6` modulo total degree `6`, in
scaled form with a scaling parameter `s`. -/
theorem F6_log_add_mod_deg6_abstract
    (a c5 c7 c9 s z1 z2 : R)
    (hH : h5 a z1 z2 + c5 * ((z1 + z2) ^ 5 - z1 ^ 5 - z2 ^ 5) = 0) :
    ∃ Q : R,
      poly9 c5 c7 c9 (F6 a (s * z1) (s * z2)) -
          (poly9 c5 c7 c9 (s * z1) + poly9 c5 c7 c9 (s * z2)) =
        s ^ 6 * Q := by
  set u : R := z1 + z2 with hu
  set H : R := h5 a z1 z2 with hHdef
  set B : R := s ^ 4 * H with hB
  set A : R := u + B with hA
  set P5 : R := 5 * u ^ 4 + 10 * u ^ 3 * B + 10 * u ^ 2 * B ^ 2 +
    5 * u * B ^ 3 + B ^ 4 with hP5def
  have hzero : H + c5 * (u ^ 5 - z1 ^ 5 - z2 ^ 5) = 0 := by
    rw [hu, hHdef]; exact hH
  have hP5 : A ^ 5 - u ^ 5 = B * P5 := by
    rw [hA, hP5def]; ring
  have hF : F6 a (s * z1) (s * z2) = s * A := by
    rw [hA, hu, hB, hHdef]
    unfold F6 h5
    ring
  refine ⟨c5 * s ^ 3 * H * P5 +
      c7 * s * (A ^ 7 - z1 ^ 7 - z2 ^ 7) +
      c9 * s ^ 3 * (A ^ 9 - z1 ^ 9 - z2 ^ 9), ?_⟩
  rw [hF]
  unfold poly9
  linear_combination s * hA + s * hu + s * hB + s ^ 5 * hzero +
    c5 * s ^ 5 * hP5 + c5 * s ^ 5 * P5 * hB

/-- Scalar polynomial `n z + A5 z^5 + A7 z^7 + A9 z^9`. -/
def scalarPoly (n A5 A7 A9 z : R) : R :=
  n * z + A5 * z ^ 5 + A7 * z ^ 7 + A9 * z ^ 9

/-- Truncated scalar multiplication core with arbitrary degree-5/7/9
coefficients `c5, c7, d9`. -/
def scalarMulCore (c5 c7 d9 n z : R) : R :=
  scalarPoly n (c5 * (n - n ^ 5)) (c7 * (n - n ^ 7)) d9 z

/-- `S = A5 + A7 z^2 + A9 z^4` arising from factoring `z^4` out of the
scalar polynomial. -/
def S5 (A5 A7 A9 z : R) : R := A5 + A7 * z ^ 2 + A9 * z ^ 4

lemma scalar_pow5_mod (n A5 A7 A9 z : R) :
    scalarPoly n A5 A7 A9 z ^ 5 - (n ^ 5 * z ^ 5 + 5 * n ^ 4 * A5 * z ^ 9) =
      z ^ 10 * (5 * n ^ 4 * z * (A7 + A9 * z ^ 2) +
        10 * n ^ 3 * z ^ 3 * S5 A5 A7 A9 z ^ 2 +
        10 * n ^ 2 * z ^ 7 * S5 A5 A7 A9 z ^ 3 +
        5 * n * z ^ 11 * S5 A5 A7 A9 z ^ 4 +
        z ^ 15 * S5 A5 A7 A9 z ^ 5) := by
  unfold scalarPoly S5
  ring

lemma scalar_pow7_mod (n A5 A7 A9 z : R) :
    scalarPoly n A5 A7 A9 z ^ 7 - n ^ 7 * z ^ 7 =
      z ^ 10 * (z * (7 * n ^ 6 * S5 A5 A7 A9 z +
        21 * n ^ 5 * z ^ 4 * S5 A5 A7 A9 z ^ 2 +
        35 * n ^ 4 * z ^ 8 * S5 A5 A7 A9 z ^ 3 +
        35 * n ^ 3 * z ^ 12 * S5 A5 A7 A9 z ^ 4 +
        21 * n ^ 2 * z ^ 16 * S5 A5 A7 A9 z ^ 5 +
        7 * n * z ^ 20 * S5 A5 A7 A9 z ^ 6 +
        z ^ 24 * S5 A5 A7 A9 z ^ 7)) := by
  unfold scalarPoly S5
  ring

lemma scalar_pow9_mod (n A5 A7 A9 z : R) :
    scalarPoly n A5 A7 A9 z ^ 9 - n ^ 9 * z ^ 9 =
      z ^ 10 * (z ^ 3 * (9 * n ^ 8 * S5 A5 A7 A9 z +
        36 * n ^ 7 * z ^ 4 * S5 A5 A7 A9 z ^ 2 +
        84 * n ^ 6 * z ^ 8 * S5 A5 A7 A9 z ^ 3 +
        126 * n ^ 5 * z ^ 12 * S5 A5 A7 A9 z ^ 4 +
        126 * n ^ 4 * z ^ 16 * S5 A5 A7 A9 z ^ 5 +
        84 * n ^ 3 * z ^ 20 * S5 A5 A7 A9 z ^ 6 +
        36 * n ^ 2 * z ^ 24 * S5 A5 A7 A9 z ^ 7 +
        9 * n * z ^ 28 * S5 A5 A7 A9 z ^ 8 +
        z ^ 32 * S5 A5 A7 A9 z ^ 9)) := by
  unfold scalarPoly S5
  ring

/-- Abstract scalar linearization: if the degree-5,7,9 coefficients satisfy
the three low-order cancellation identities, then
`poly9 (scalarPoly n A5 A7 A9 z) - n * poly9 z` is divisible by `z^10`. -/
theorem scalar_linear_mod_t10
    (c5 c7 c9 n A5 A7 A9 z : R)
    (hA5 : A5 + c5 * n ^ 5 = c5 * n)
    (hA7 : A7 + c7 * n ^ 7 = c7 * n)
    (hA9 : A9 + 5 * c5 * n ^ 4 * A5 + c9 * n ^ 9 = c9 * n) :
    ∃ Q : R,
      poly9 c5 c7 c9 (scalarPoly n A5 A7 A9 z) -
          n * poly9 c5 c7 c9 z = z ^ 10 * Q := by
  refine ⟨c5 * (5 * n ^ 4 * z * (A7 + A9 * z ^ 2) +
        10 * n ^ 3 * z ^ 3 * S5 A5 A7 A9 z ^ 2 +
        10 * n ^ 2 * z ^ 7 * S5 A5 A7 A9 z ^ 3 +
        5 * n * z ^ 11 * S5 A5 A7 A9 z ^ 4 +
        z ^ 15 * S5 A5 A7 A9 z ^ 5) +
      c7 * (z * (7 * n ^ 6 * S5 A5 A7 A9 z +
        21 * n ^ 5 * z ^ 4 * S5 A5 A7 A9 z ^ 2 +
        35 * n ^ 4 * z ^ 8 * S5 A5 A7 A9 z ^ 3 +
        35 * n ^ 3 * z ^ 12 * S5 A5 A7 A9 z ^ 4 +
        21 * n ^ 2 * z ^ 16 * S5 A5 A7 A9 z ^ 5 +
        7 * n * z ^ 20 * S5 A5 A7 A9 z ^ 6 +
        z ^ 24 * S5 A5 A7 A9 z ^ 7)) +
      c9 * (z ^ 3 * (9 * n ^ 8 * S5 A5 A7 A9 z +
        36 * n ^ 7 * z ^ 4 * S5 A5 A7 A9 z ^ 2 +
        84 * n ^ 6 * z ^ 8 * S5 A5 A7 A9 z ^ 3 +
        126 * n ^ 5 * z ^ 12 * S5 A5 A7 A9 z ^ 4 +
        126 * n ^ 4 * z ^ 16 * S5 A5 A7 A9 z ^ 5 +
        84 * n ^ 3 * z ^ 20 * S5 A5 A7 A9 z ^ 6 +
        36 * n ^ 2 * z ^ 24 * S5 A5 A7 A9 z ^ 7 +
        9 * n * z ^ 28 * S5 A5 A7 A9 z ^ 8 +
        z ^ 32 * S5 A5 A7 A9 z ^ 9)), ?_⟩
  have h5' : c5 * (scalarPoly n A5 A7 A9 z ^ 5) -
      c5 * (n ^ 5 * z ^ 5 + 5 * n ^ 4 * A5 * z ^ 9) =
      z ^ 10 * (c5 * (5 * n ^ 4 * z * (A7 + A9 * z ^ 2) +
        10 * n ^ 3 * z ^ 3 * S5 A5 A7 A9 z ^ 2 +
        10 * n ^ 2 * z ^ 7 * S5 A5 A7 A9 z ^ 3 +
        5 * n * z ^ 11 * S5 A5 A7 A9 z ^ 4 +
        z ^ 15 * S5 A5 A7 A9 z ^ 5)) := by
    linear_combination c5 * scalar_pow5_mod n A5 A7 A9 z
  have h7' : c7 * (scalarPoly n A5 A7 A9 z ^ 7) - c7 * (n ^ 7 * z ^ 7) =
      z ^ 10 * (c7 * (z * (7 * n ^ 6 * S5 A5 A7 A9 z +
        21 * n ^ 5 * z ^ 4 * S5 A5 A7 A9 z ^ 2 +
        35 * n ^ 4 * z ^ 8 * S5 A5 A7 A9 z ^ 3 +
        35 * n ^ 3 * z ^ 12 * S5 A5 A7 A9 z ^ 4 +
        21 * n ^ 2 * z ^ 16 * S5 A5 A7 A9 z ^ 5 +
        7 * n * z ^ 20 * S5 A5 A7 A9 z ^ 6 +
        z ^ 24 * S5 A5 A7 A9 z ^ 7))) := by
    linear_combination c7 * scalar_pow7_mod n A5 A7 A9 z
  have h9' : c9 * (scalarPoly n A5 A7 A9 z ^ 9) - c9 * (n ^ 9 * z ^ 9) =
      z ^ 10 * (c9 * (z ^ 3 * (9 * n ^ 8 * S5 A5 A7 A9 z +
        36 * n ^ 7 * z ^ 4 * S5 A5 A7 A9 z ^ 2 +
        84 * n ^ 6 * z ^ 8 * S5 A5 A7 A9 z ^ 3 +
        126 * n ^ 5 * z ^ 12 * S5 A5 A7 A9 z ^ 4 +
        126 * n ^ 4 * z ^ 16 * S5 A5 A7 A9 z ^ 5 +
        84 * n ^ 3 * z ^ 20 * S5 A5 A7 A9 z ^ 6 +
        36 * n ^ 2 * z ^ 24 * S5 A5 A7 A9 z ^ 7 +
        9 * n * z ^ 28 * S5 A5 A7 A9 z ^ 8 +
        z ^ 32 * S5 A5 A7 A9 z ^ 9))) := by
    linear_combination c9 * scalar_pow9_mod n A5 A7 A9 z
  unfold poly9 scalarPoly at h5' h7' h9' ⊢
  linear_combination h5' + h7' + h9' + z ^ 5 * hA5 + z ^ 7 * hA7 + z ^ 9 * hA9

/-- Kernel linearization collapse over any commutative ring with `p^2 = 0`:
for any coefficient choices, `[n]_E(p u) = n (p u)`. -/
theorem scalarMulCore_kernel_collapse
    (c5 c7 d9 n p u : R) (hp2 : p ^ 2 = 0) :
    scalarMulCore c5 c7 d9 n (p * u) = n * (p * u) := by
  have hz2 : (p * u) ^ 2 = 0 := by
    calc (p * u) ^ 2 = p ^ 2 * u ^ 2 := by ring
      _ = 0 := by rw [hp2, zero_mul]
  have hz5 : (p * u) ^ 5 = 0 := by
    calc (p * u) ^ 5 = (p * u) ^ 2 * (p * u) ^ 3 := by ring
      _ = 0 * (p * u) ^ 3 := by rw [hz2]
      _ = 0 := zero_mul _
  have hz7 : (p * u) ^ 7 = 0 := by
    calc (p * u) ^ 7 = (p * u) ^ 2 * (p * u) ^ 5 := by ring
      _ = 0 * (p * u) ^ 5 := by rw [hz2]
      _ = 0 := zero_mul _
  have hz9 : (p * u) ^ 9 = 0 := by
    calc (p * u) ^ 9 = (p * u) ^ 2 * (p * u) ^ 7 := by ring
      _ = 0 * (p * u) ^ 7 := by rw [hz2]
      _ = 0 := zero_mul _
  unfold scalarMulCore scalarPoly
  rw [hz5, hz7, hz9]
  ring

/-- Cleared-denominator version of the scalar-multiplication formula with
`105 = 3 * 5 * 7`; valid over any commutative ring. -/
def scalarMulCleared (a b n z : R) : R :=
  105 * n * z + (42 * a) * (n - n ^ 5) * z ^ 5 +
    (45 * b) * (n - n ^ 7) * z ^ 7 +
    (70 * a ^ 2 * n - 84 * a ^ 2 * n ^ 5 + 14 * a ^ 2 * n ^ 9) * z ^ 9

theorem scalarMulCleared_kernel_collapse
    (a b n p u : R) (hp2 : p ^ 2 = 0) :
    scalarMulCleared a b n (p * u) = 105 * n * (p * u) := by
  have hz2 : (p * u) ^ 2 = 0 := by
    calc (p * u) ^ 2 = p ^ 2 * u ^ 2 := by ring
      _ = 0 := by rw [hp2, zero_mul]
  have hz5 : (p * u) ^ 5 = 0 := by
    calc (p * u) ^ 5 = (p * u) ^ 2 * (p * u) ^ 3 := by ring
      _ = 0 * (p * u) ^ 3 := by rw [hz2]
      _ = 0 := zero_mul _
  have hz7 : (p * u) ^ 7 = 0 := by
    calc (p * u) ^ 7 = (p * u) ^ 2 * (p * u) ^ 5 := by ring
      _ = 0 * (p * u) ^ 5 := by rw [hz2]
      _ = 0 := zero_mul _
  have hz9 : (p * u) ^ 9 = 0 := by
    calc (p * u) ^ 9 = (p * u) ^ 2 * (p * u) ^ 7 := by ring
      _ = 0 * (p * u) ^ 7 := by rw [hz2]
      _ = 0 := zero_mul _
  unfold scalarMulCleared
  rw [hz5, hz7, hz9]
  ring

/-- In `ZMod (p^2)`, `(p : ZMod (p^2))^2 = 0`. -/
theorem zmod_p_sq_zero (p : Nat) : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- Explicit `ZMod (p^2)` kernel collapse for arbitrary coefficients:
if `z = p u`, then `[n]_E(z) = n z`. -/
theorem scalarMulCore_zmod_p_sq_collapse
    (p : Nat) (c5 c7 d9 n u : ZMod (p ^ 2)) :
    scalarMulCore c5 c7 d9 n ((p : ZMod (p ^ 2)) * u) =
      n * ((p : ZMod (p ^ 2)) * u) :=
  scalarMulCore_kernel_collapse c5 c7 d9 n p u (zmod_p_sq_zero p)

/-- Explicit `ZMod (p^2)` kernel collapse for the cleared-denominator
formula. -/
theorem scalarMulCleared_zmod_p_sq_collapse
    (p : Nat) (a b n u : ZMod (p ^ 2)) :
    scalarMulCleared a b n ((p : ZMod (p ^ 2)) * u) =
      105 * n * ((p : ZMod (p ^ 2)) * u) :=
  scalarMulCleared_kernel_collapse a b n p u (zmod_p_sq_zero p)

end General

section Field

variable {K : Type*} [Field K]

lemma fifteen_ne_zero (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) :
    (15 : K) ≠ 0 := by
  have h : (15 : K) = (3 : K) * 5 := by norm_num
  rw [h]
  exact mul_ne_zero h3 h5

/-- Truncated formal logarithm
`L(z) = z + (2a/5) z^5 + (3b/7) z^7 + (2a^2/3) z^9`. -/
def L (a b z : K) : K :=
  poly9 (2 * a / 5) (3 * b / 7) (2 * a ^ 2 / 3) z

/-- Truncated formal exponential
`E(t) = t - (2a/5) t^5 - (3b/7) t^7 + (2a^2/15) t^9`. -/
def E (a b t : K) : K :=
  poly9 (-(2 * a / 5)) (-(3 * b / 7)) (2 * a ^ 2 / 15) t

/-- Derivative of `L` in terms of its formal coefficients:
`1 + 5*(2a/5) z^4 + 7*(3b/7) z^6 + 9*(2a^2/3) z^8`. -/
def LDeriv (a b z : K) : K :=
  1 + 5 * (2 * a / 5) * z ^ 4 + 7 * (3 * b / 7) * z ^ 6 +
    9 * (2 * a ^ 2 / 3) * z ^ 8

/-- `L'(z) = f_ω(z)`. -/
theorem LDeriv_eq_fOmega {a b z : K}
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (h7 : (7 : K) ≠ 0) :
    LDeriv a b z = fOmega a b z := by
  unfold LDeriv fOmega
  field_simp [h3, h5, h7]
  ring

/-- `L(E(t)) ≡ t (mod t^10)`. -/
theorem L_comp_E_mod_t10 (a b t : K)
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (h7 : (7 : K) ≠ 0) :
    ∃ Q : K, L a b (E a b t) - t = t ^ 10 * Q := by
  unfold L E
  have _ := h7
  apply poly9_comp_mod_t10
  · ring
  · ring
  · have h15 := fifteen_ne_zero h3 h5
    field_simp [h3, h5, h7, h15]
    ring

/-- `E(L(z)) ≡ z (mod z^10)`. -/
theorem E_comp_L_mod_z10 (a b z : K)
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (h7 : (7 : K) ≠ 0) :
    ∃ Q : K, E a b (L a b z) - z = z ^ 10 * Q := by
  unfold E L
  have _ := h7
  apply poly9_comp_mod_t10
  · ring
  · ring
  · have h15 := fifteen_ne_zero h3 h5
    field_simp [h3, h5, h7, h15]
    ring

/-- Logarithm linearization for `F6` modulo total degree `6` in scaled form:
`L(F6(s z1, s z2)) ≡ L(s z1) + L(s z2) (mod s^6)`. -/
theorem F6_log_add_mod_deg6 (a b s z1 z2 : K)
    (h5ne : (5 : K) ≠ 0) :
    ∃ Q : K,
      L a b (F6 a (s * z1) (s * z2)) -
          (L a b (s * z1) + L a b (s * z2)) = s ^ 6 * Q := by
  unfold L
  apply F6_log_add_mod_deg6_abstract
  unfold h5
  field_simp [h5ne]
  ring

/-- Truncated scalar multiplication in the local parameter `z`:
`[n]_E(z) = n z + (2a/5)(n - n^5) z^5 + (3b/7)(n - n^7) z^7 +
((2a^2/3)n - (4a^2/5)n^5 + (2a^2/15)n^9) z^9`. -/
def scalarMul (a b n z : K) : K :=
  scalarMulCore (2 * a / 5) (3 * b / 7)
    ((2 * a ^ 2 / 3) * n - (4 * a ^ 2 / 5) * n ^ 5 +
      (2 * a ^ 2 / 15) * n ^ 9) n z

/-- Scalar-multiplication linearization:
`L([n]_E(z)) ≡ n L(z) (mod z^10)` for all `n ∈ K`. -/
theorem L_scalarMul_mod_z10 (a b n z : K)
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (h7 : (7 : K) ≠ 0) :
    ∃ Q : K, L a b (scalarMul a b n z) - n * L a b z = z ^ 10 * Q := by
  unfold L scalarMul scalarMulCore scalarPoly
  have _ := h7
  apply scalar_linear_mod_t10
  · ring
  · ring
  · have h15 := fifteen_ne_zero h3 h5
    field_simp [h3, h5, h7, h15]
    ring

/-- Field-valued kernel collapse: over any field, if `p^2 = 0` and
`z = p u`, then `[n]_E(z) = n z`. -/
theorem scalarMul_kernel_collapse (a b n p u : K) (hp2 : p ^ 2 = 0) :
    scalarMul a b n (p * u) = n * (p * u) :=
  scalarMulCore_kernel_collapse (2 * a / 5) (3 * b / 7)
    ((2 * a ^ 2 / 3) * n - (4 * a ^ 2 / 5) * n ^ 5 +
      (2 * a ^ 2 / 15) * n ^ 9) n p u hp2

/-- Compatibility of the cleared-denominator and field scalar formulas. -/
theorem scalarMulCleared_eq (a b n z : K)
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (h7 : (7 : K) ≠ 0) :
    scalarMulCleared a b n z = 105 * scalarMul a b n z := by
  unfold scalarMulCleared scalarMul scalarMulCore scalarPoly
  have h15 := fifteen_ne_zero h3 h5
  field_simp [h3, h5, h7, h15]
  ring

end Field

end

end ECDLP.FormalGroupSmart9
