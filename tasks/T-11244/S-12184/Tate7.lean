import Mathlib.Tactic

/-!
# Tate 7-torsion Vélu 7-isogeny, `X_0(7)` Hauptmodul, and Fricke involution

Over an arbitrary field `K`, define the Tate 7-torsion universal curve
`E_d : y^2 + (1-c)xy - by = x^3 - bx^2` with `b = d^3 - d^2` and
`c = d^2 - d`.  We prove exact discriminant formulas, the three half-kernel
representatives lie on `E_d`, the explicit Vélu 7-isogeny maps affine points
with `x` avoiding the kernel x-coordinates to the codomain `E'_d`, the
`X_0(7)` Hauptmodul `j`-invariant formulas, and the Fricke involution
identities (with `(49 : K) ≠ 0` for the involution).

All nontrivial proofs are purely algebraic checks over `K`; no elliptic
curve security or ECDLP complexity claim is made.
-/

namespace ECDLP
namespace Tate7

noncomputable section

variable {K : Type*} [Field K]

/-- Abbreviation for powers, used to keep large polynomial definitions fast
to elaborate while remaining definitionally equal to `z ^ n`. -/
abbrev kpow (z : K) (n : Nat) : K := z ^ n

/-- `b = d^3 - d^2`. -/
def b (d : K) : K := d ^ 3 - d ^ 2

/-- `c = d^2 - d`. -/
def c (d : K) : K := d ^ 2 - d

/-- Cubic factor `d^3 - 8d^2 + 5d + 1` in the discriminant. -/
def shape (d : K) : K := d ^ 3 - 8 * d ^ 2 + 5 * d + 1

/-- Curve equation of `E_d`. -/
def curveE (d x y : K) : Prop :=
  y ^ 2 + (1 - c d) * x * y - b d * y = x ^ 3 - b d * x ^ 2

/-- Codomain coefficients `A_4 = -5v`, `A_6 = -((1-c)^2 - 4b)v - 7w`. -/
def A4 (d : K) : K :=
  -5 * d * (d - 1) * (d ^ 2 - d + 1) *
    (d ^ 3 + 2 * d ^ 2 - 5 * d + 1)

/-- Codomain coefficient `A_6`. -/
def A6 (d : K) : K :=
  -d * (d - 1) *
    (d ^ 9 + 9 * d ^ 8 - 37 * d ^ 7 + 70 * d ^ 6 - 132 * d ^ 5 +
      211 * d ^ 4 - 182 * d ^ 3 + 76 * d ^ 2 - 18 * d + 1)

/-- Horner-expanded polynomial `W = -Xn^3 + b D^2 Xn^2 - A4 D^4 Xn - A6 D^6`,
used to split the large algebraic verification into fast kernel-checkable parts. -/
def W_exp (d x : K) : K :=
  kpow d 30*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(18 - d) - 153) + 816) - 3060) + 8568) - 18564) + 31824) - 43758) + 48620) - 43758) + 31824) - 18564) + 8568) - 3060) + 816) - 153) + 18) - 1) + x*(kpow d 28*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(60 - 3*d) - 552) + 3111) - 12036) + 33864) - 71400) + 114036) - 136578) + 116688) - 58344) - 6630) + 45084) - 48552) + 32232) - 14892) + 4845) - 1068) + 144) - 9) + x*(kpow d 26*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(76 - 3*d) - 824) + 5218) - 21848) + 64240) - 136088) + 206632) - 211874) + 110344) + 53768) - 171652) + 173108) - 90256) + 7256) + 27656) - 24211) + 11084) - 3088) + 498) - 36) + x*(kpow d 24*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(41 - d) - 592) + 4535) - 21557) + 68183) - 146089) + 201931) - 133075) - 102479) + 373347) - 457379) + 284089) - 22255) - 119771) + 104761) - 34864) - 5678) + 10545) - 4568) + 960) - 84) + x*(kpow d 22*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(9*d - 218) + 2209) - 12438) + 42662) - 87627) + 78090) + 109553) - 495486) + 837759) - 798408) + 360373) + 90792) - 215939) + 77646) + 56811) - 70619) + 28071) - 1137) - 3067) + 1090) - 126) + x*(kpow d 20*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(2*d - 61) + 751) - 4828) + 17075) - 26836) - 32893) + 274263) - 681468) + 930926) - 625755) - 136903) + 716040) - 673610) + 270643) - 1895) - 15426) - 34053) + 35156) - 12269) + 609) + 658) - 126) + x*(kpow d 18*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d - 22) + 223) - 1212) + 2522) + 10160) - 94014) + 337870) - 708024) + 873676) - 447623) - 389662) + 855972) - 517960) - 123803) + 382302) - 233581) + 56394) - 11720) + 17730) - 12090) + 2904) + 41) - 84) + x*(kpow d 16*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(51 - 4*d) - 182) - 952) + 13554) - 71953) + 223401) - 419971) + 390720) + 157099) - 984858) + 1297568) - 722385) - 79700) + 317785) - 74439) - 114398) + 91056) - 25782) + 7062) - 5871) + 2503) - 268) - 36) + x*(kpow d 14*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(5*d - 11) - 525) + 5562) - 27563) + 77757) - 107562) - 55561) + 567702) - 1188163) + 1272835) - 573695) - 231068) + 388506) - 61695) - 138636) + 76705) + 8364) - 16786) + 4771) - 1861) + 1163) - 235) - 9) + x*(kpow d 12*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(14 - d) - 182) + 1512) - 7002) + 16642) - 4475) - 101001) + 341537) - 544674) + 344062) + 331231) - 924839) + 876575) - 396632) + 77259) - 52953) + 76954) - 42164) + 8109) + 163) - 367) + 343) - 110) - 1) + x*(kpow d 11*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(14*d - 169) + 1291) - 8005) + 37161) - 121983) + 280152) - 444590) + 469757) - 320512) + 218309) - 376487) + 625662) - 627367) + 380355) - 151704) + 58667) - 31013) + 13280) - 3214) + 379) + 52) - 35) + x*(kpow d 9*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(-4*d - 13) + 383) - 2593) + 11988) - 44475) + 129685) - 290293) + 499289) - 664052) + 692592) - 601376) + 498551) - 425393) + 323570) - 182084) + 69432) - 19728) + 6302) - 2226) + 476) - 23) - 8) + x*(kpow d 7*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d + 6) + 58) - 1449) + 10199) - 42936) + 126361) - 271123) + 434493) - 545258) + 576244) - 537756) + 433746) - 295368) + 180820) - 105134) + 50258) - 15425) + 2634) - 546) + 195) - 19) - 1) + x*(kpow d 6*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(-4*d - 19) + 256) - 500) - 3174) + 26312) - 98672) + 229991) - 358485) + 396299) - 342750) + 260653) - 175150) + 94164) - 42013) + 19406) - 7877) + 1618) - 79) + 28) - 4) + x*(kpow d 5*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(14*d - 96) + 430) - 1840) + 6612) - 20630) + 56468) - 117497) + 167989) - 164093) + 119426) - 75296) + 41171) - 15956) + 4596) - 1895) + 644) - 49) + 2) + x*(kpow d 3*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(5 - d) - 54) + 167) + 522) - 4400) + 13389) - 27832) + 44337) - 50755) + 39592) - 22881) + 12083) - 5271) + 1153) - 135) + 94) - 14) + 1) + x*(kpow d 3*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(2*d + 55) - 438) + 1124) - 613) - 2704) + 7560) - 10507) + 9068) - 4902) + 2013) - 957) + 305) - 5) - 1) + x*(kpow d 2*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(1 - 4*d) + 158) - 753) + 1264) - 561) - 833) + 1314) - 764) + 198) - 45) + 29) - 4) + x*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d*(d - 8) + 5) + 189) - 460) + 323) + 3) - 64) + 11) + 1) - 1) + x*(d*(d*(d*(d*(d*(d*(2*d - 21) - 14) + 76) - 40) - 1) - 2) + x*(d*(d*(7*d - 1) - 6) - x))))))))))))))))))))

/-- Curve equation of codomain `E'_d`. -/
def curveEp (d X Y : K) : Prop :=
  Y ^ 2 + (1 - c d) * X * Y - b d * Y =
    X ^ 3 - b d * X ^ 2 + A4 d * X + A6 d

/-- Auxiliary Vélu functions
`g_x(Q) = 3 x_Q^2 - 2 b x_Q - (1-c) y_Q`. -/
def gx (b0 c0 qx qy : K) : K :=
  3 * qx ^ 2 - 2 * b0 * qx - (1 - c0) * qy

/-- `g_y(Q) = -(2 y_Q + (1-c) x_Q - b)`. -/
def gy (b0 c0 qx qy : K) : K :=
  -(2 * qy + (1 - c0) * qx - b0)

/-- `v_Q = 2 g_x(Q) - (1-c) g_y(Q)`. -/
def vQ (b0 c0 qx qy : K) : K :=
  2 * gx b0 c0 qx qy - (1 - c0) * gy b0 c0 qx qy

/-- `u_Q = g_y(Q)^2`. -/
def uQ (b0 c0 qx qy : K) : K :=
  (gy b0 c0 qx qy) ^ 2

/-- Sum `v = Σ_{Q in S} v_Q` over the half-system
`S = {(0,0), (b,bc), (c,b-c)}`. -/
def vSum (d : K) : K :=
  vQ (b d) (c d) 0 0 +
    vQ (b d) (c d) (b d) (b d * c d) +
    vQ (b d) (c d) (c d) (b d - c d)

/-- Sum `w = Σ_{Q in S} (u_Q + x_Q v_Q)`. -/
def wSum (d : K) : K :=
  uQ (b d) (c d) 0 0 +
    (uQ (b d) (c d) (b d) (b d * c d) +
      b d * vQ (b d) (c d) (b d) (b d * c d)) +
    (uQ (b d) (c d) (c d) (b d - c d) +
      c d * vQ (b d) (c d) (c d) (b d - c d))

/-- Explicit simplified `v_Q` values at the three kernel points. -/
def V1 (d : K) : K := d ^ 2 * (d - 1) * (d ^ 2 - d - 1)
def U1 (d : K) : K := d ^ 4 * (d - 1) ^ 2
def V2 (d : K) : K := d ^ 3 * (d - 1) ^ 2 * (d ^ 2 + d - 1)
def U2 (d : K) : K := d ^ 6 * (d - 1) ^ 4
def V3 (d : K) : K := d * (d - 1) ^ 3 * (d ^ 2 - 3 * d + 1)
def U3 (d : K) : K := d ^ 2 * (d - 1) ^ 6

/-- Explicit polynomial `v_x` in the simplified `x`-coordinate map. -/
def Xn (d x : K) : K :=
  d ^ 6 * x ^ 2 * (-d * (d - 1) + x) ^ 2 *
      (d ^ 4 - 4 * d ^ 3 + 6 * d ^ 2 - 4 * d + 1) +
    d ^ 4 * (-d * (d - 1) + x) ^ 2 * (-d ^ 2 * (d - 1) + x) ^ 2 *
      (d ^ 2 - 2 * d + 1) +
    d ^ 3 * x ^ 2 * (-d * (d - 1) + x) ^ 2 *
      (-d ^ 2 * (d - 1) + x) *
      (d ^ 4 - d ^ 3 - 2 * d ^ 2 + 3 * d - 1) +
    d ^ 2 * x ^ 2 * (-d ^ 2 * (d - 1) + x) ^ 2 *
      (d ^ 6 - 6 * d ^ 5 + 15 * d ^ 4 - 20 * d ^ 3 + 15 * d ^ 2 -
        6 * d + 1) +
    d ^ 2 * x * (-d * (d - 1) + x) ^ 2 *
      (-d ^ 2 * (d - 1) + x) ^ 2 * (d ^ 3 - 2 * d ^ 2 + 1) +
    d * x ^ 2 * (-d * (d - 1) + x) *
      (-d ^ 2 * (d - 1) + x) ^ 2 *
      (d ^ 5 - 6 * d ^ 4 + 13 * d ^ 3 - 13 * d ^ 2 + 6 * d - 1) +
    x ^ 3 * (-d * (d - 1) + x) ^ 2 * (-d ^ 2 * (d - 1) + x) ^ 2

/-- Denominator polynomial `D = x(x-b)(x-c)`; `phiX = Xn / D^2`. -/
def den (d x : K) : K := x * (x - b d) * (x - c d)

/-- Factors of the `y`-coefficient `S` of the `y`-numerator of `phiY`. -/
def S1 (d x : K) : K :=
  -d ^ 7 + 2 * d ^ 6 - d ^ 5 * x - d ^ 5 + 3 * d ^ 4 * x -
    2 * d ^ 3 * x + d ^ 2 * x ^ 2 - d * x ^ 2 + x ^ 3
def S2 (d x : K) : K :=
  -d ^ 6 + 3 * d ^ 5 + 2 * d ^ 4 * x - 3 * d ^ 4 + d ^ 3 * x ^ 2 -
    3 * d ^ 3 * x + d ^ 3 - 5 * d ^ 2 * x ^ 2 + 4 * d * x ^ 2 +
    d * x + x ^ 3
def S3 (d x : K) : K :=
  -2 * d ^ 8 - d ^ 7 * x + 6 * d ^ 7 + 7 * d ^ 6 * x - 6 * d ^ 6 -
    10 * d ^ 5 * x + 2 * d ^ 5 + 3 * d ^ 4 * x - 4 * d ^ 3 * x ^ 2 +
    d ^ 3 * x + 4 * d ^ 2 * x ^ 2 + x ^ 3

/-- `y`-coefficient numerator `S = S1 S2 S3`. -/
def S (d x : K) : K := S1 d x * S2 d x * S3 d x

/-- Big factor in the constant `y`-numerator `T`. -/
def Tinner (d x : K) : K :=
  kpow d 22 + 2 * kpow d 21 * x - 8 * kpow d 21 + kpow d 20 * kpow x 2 -
    19 * kpow d 20 * x + 28 * kpow d 20 - 14 * kpow d 19 * kpow x 2 +
    72 * kpow d 19 * x - 56 * kpow d 19 - 4 * kpow d 18 * kpow x 3 +
    65 * kpow d 18 * kpow x 2 - 140 * kpow d 18 * x + 70 * kpow d 18 +
    31 * kpow d 17 * kpow x 3 - 129 * kpow d 17 * kpow x 2 + 140 * kpow d 17 * x -
    56 * kpow d 17 + 4 * kpow d 16 * kpow x 4 - 75 * kpow d 16 * kpow x 3 +
    77 * kpow d 16 * kpow x 2 - 42 * kpow d 16 * x + 28 * kpow d 16 -
    kpow d 15 * kpow x 5 - 11 * kpow d 15 * kpow x 4 + 19 * kpow d 15 * kpow x 3 +
    119 * kpow d 15 * kpow x 2 - 56 * kpow d 15 * x - 8 * kpow d 15 +
    5 * kpow d 14 * kpow x 5 - 48 * kpow d 14 * kpow x 4 + 183 * kpow d 14 * kpow x 3 -
    231 * kpow d 14 * kpow x 2 + 68 * kpow d 14 * x + kpow d 14 -
    26 * kpow d 13 * kpow x 5 + 234 * kpow d 13 * kpow x 4 - 251 * kpow d 13 * kpow x 3 +
    125 * kpow d 13 * kpow x 2 - 30 * kpow d 13 * x + 4 * kpow d 12 * kpow x 6 +
    89 * kpow d 12 * kpow x 5 - 319 * kpow d 12 * kpow x 4 + 29 * kpow d 12 * kpow x 3 +
    14 * kpow d 12 * kpow x 2 + 5 * kpow d 12 * x - 13 * kpow d 11 * kpow x 6 -
    102 * kpow d 11 * kpow x 5 + 96 * kpow d 11 * kpow x 4 + 145 * kpow d 11 * kpow x 3 -
    37 * kpow d 11 * kpow x 2 + 19 * kpow d 10 * kpow x 6 - 73 * kpow d 10 * kpow x 5 +
    91 * kpow d 10 * kpow x 4 - 79 * kpow d 10 * kpow x 3 + 10 * kpow d 10 * kpow x 2 -
    9 * kpow d 9 * kpow x 7 - 39 * kpow d 9 * kpow x 6 + 210 * kpow d 9 * kpow x 5 -
    2 * kpow d 9 * kpow x 4 - 8 * kpow d 9 * kpow x 3 + 35 * kpow d 8 * kpow x 7 +
    37 * kpow d 8 * kpow x 6 - 84 * kpow d 8 * kpow x 5 - 69 * kpow d 8 * kpow x 4 +
    10 * kpow d 8 * kpow x 3 + kpow d 7 * kpow x 8 - 51 * kpow d 7 * kpow x 7 +
    52 * kpow d 7 * kpow x 6 - 25 * kpow d 7 * kpow x 5 + 19 * kpow d 7 * kpow x 4 +
    40 * kpow d 6 * kpow x 7 - 88 * kpow d 6 * kpow x 6 - 10 * kpow d 6 * kpow x 5 +
    5 * kpow d 6 * kpow x 4 - 8 * kpow d 5 * kpow x 8 - 8 * kpow d 5 * kpow x 7 +
    16 * kpow d 5 * kpow x 6 + 16 * kpow d 5 * kpow x 5 + 13 * kpow d 4 * kpow x 8 -
    28 * kpow d 4 * kpow x 7 + 8 * kpow d 4 * kpow x 6 + kpow d 4 * kpow x 5 -
    8 * kpow d 3 * kpow x 8 + 20 * kpow d 3 * kpow x 7 + 4 * kpow d 3 * kpow x 6 -
    kpow d 2 * kpow x 8 + kpow d 2 * kpow x 7 + 5 * d * kpow x 8 - kpow x 8

/-- Constant `y`-numerator `T = d(d-1) Tinner`. -/
def T (d x : K) : K := d * (d - 1) * Tinner d x

/-- Linear-in-`y` numerator `Yn = S y + T` of the `y`-coordinate. -/
def Yn (d x y : K) : K := S d x * y + T d x

/-- Explicit Vélu `x`-coordinate formula from the half-system. -/
def phiXv (d x : K) : K :=
  x + (vQ (b d) (c d) 0 0 / x + uQ (b d) (c d) 0 0 / x ^ 2) +
    (vQ (b d) (c d) (b d) (b d * c d) / (x - b d) +
      uQ (b d) (c d) (b d) (b d * c d) / (x - b d) ^ 2) +
    (vQ (b d) (c d) (c d) (b d - c d) / (x - c d) +
      uQ (b d) (c d) (c d) (b d - c d) / (x - c d) ^ 2)

/-- Explicit Vélu `y`-coordinate formula from the half-system. -/
def phiYv (d x y : K) : K :=
  y -
    (uQ (b d) (c d) 0 0 * (2 * y + (1 - c d) * x - b d) / x ^ 3 +
      vQ (b d) (c d) 0 0 * ((1 - c d) * x + y) / x ^ 2 +
      ((1 - c d) * uQ (b d) (c d) 0 0 -
          gx (b d) (c d) 0 0 * gy (b d) (c d) 0 0) / x ^ 2) -
    (uQ (b d) (c d) (b d) (b d * c d) *
          (2 * y + (1 - c d) * x - b d) / (x - b d) ^ 3 +
      vQ (b d) (c d) (b d) (b d * c d) *
          ((1 - c d) * (x - b d) + y - b d * c d) / (x - b d) ^ 2 +
      ((1 - c d) * uQ (b d) (c d) (b d) (b d * c d) -
          gx (b d) (c d) (b d) (b d * c d) *
            gy (b d) (c d) (b d) (b d * c d)) / (x - b d) ^ 2) -
    (uQ (b d) (c d) (c d) (b d - c d) *
          (2 * y + (1 - c d) * x - b d) / (x - c d) ^ 3 +
      vQ (b d) (c d) (c d) (b d - c d) *
          ((1 - c d) * (x - c d) + y - (b d - c d)) / (x - c d) ^ 2 +
      ((1 - c d) * uQ (b d) (c d) (c d) (b d - c d) -
          gx (b d) (c d) (c d) (b d - c d) *
            gy (b d) (c d) (c d) (b d - c d)) / (x - c d) ^ 2)

/-- Simplified fraction form of `phiXv`. -/
def phiX (d x : K) : K :=
  x + V1 d / x + U1 d / x ^ 2 + V2 d / (x - b d) +
    U2 d / (x - b d) ^ 2 + V3 d / (x - c d) +
    U3 d / (x - c d) ^ 2

/-- Simplified fraction form of `phiYv`. -/
def phiY (d x y : K) : K :=
  y - (U1 d * (2 * y + (1 - c d) * x - b d) / x ^ 3 +
       V1 d * ((1 - c d) * x + y) / x ^ 2 +
       (1 - c d) * U1 d / x ^ 2) -
    (U2 d * (2 * y + (1 - c d) * x - b d) / (x - b d) ^ 3 +
     V2 d * ((1 - c d) * (x - b d) + y - b d * c d) /
       (x - b d) ^ 2 +
     d ^ 7 * (d - 1) ^ 4 / (x - b d) ^ 2) -
    (U3 d * (2 * y + (1 - c d) * x - b d) / (x - c d) ^ 3 +
     V3 d * ((1 - c d) * (x - c d) + y - (b d - c d)) /
       (x - c d) ^ 2 +
     (-d ^ 3 * (d - 2) * (d - 1) ^ 6) / (x - c d) ^ 2)

/-- `X_0(7)` Hauptmodul `s = (d^3 - 8d^2 + 5d + 1)/(d(d-1))`. -/
def hauptmodul (d : K) : K := shape d / (d * (d - 1))

/-- Rational `j`-invariant of `E_d` in Hauptmodul coordinates. -/
def jE_s (s : K) : K :=
  (s ^ 2 + 13 * s + 49) * (s ^ 2 + 5 * s + 1) ^ 3 / s

/-- Rational `j`-invariant of `E'_d` in Hauptmodul coordinates. -/
def jEp_s (s : K) : K :=
  (s ^ 2 + 13 * s + 49) * (s ^ 2 + 245 * s + 2401) ^ 3 / s ^ 7

/-- Fricke involution `w_7(s) = 49/s`. -/
def w7 (s : K) : K := 49 / s

/-- General long-Weierstrass invariants. -/
def wB2 (a1 a2 : K) : K := a1 ^ 2 + 4 * a2
def wB4 (a1 _a2 a3 a4 : K) : K := 2 * a4 + a1 * a3
def wB6 (a3 a6 : K) : K := a3 ^ 2 + 4 * a6
def wB8 (a1 a2 a3 a4 a6 : K) : K :=
  a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2
def wC4 (a1 a2 a3 a4 : K) : K := wB2 a1 a2 ^ 2 - 24 * wB4 a1 a2 a3 a4
def wDisc (a1 a2 a3 a4 a6 : K) : K :=
  -(wB2 a1 a2) ^ 2 * wB8 a1 a2 a3 a4 a6 -
    8 * (wB4 a1 a2 a3 a4) ^ 3 -
    27 * (wB6 a3 a6) ^ 2 +
    9 * (wB2 a1 a2) * (wB4 a1 a2 a3 a4) * (wB6 a3 a6)
def wJ (a1 a2 a3 a4 a6 : K) : K :=
  (wC4 a1 a2 a3 a4) ^ 3 / wDisc a1 a2 a3 a4 a6

/-- Coefficients of `E_d`. -/
def a1E (d : K) : K := 1 - c d
def a2E (d : K) : K := -b d
def a3E (d : K) : K := -b d

/-- Three kernel representatives lie on `E_d`. -/
lemma kernel_points_on_curve (d : K) :
    curveE d 0 0 ∧ curveE d (b d) (b d * c d) ∧
      curveE d (c d) (b d - c d) := by
  unfold curveE b c
  refine ⟨?_, ?_, ?_⟩ <;> ring

lemma vSum_eq (d : K) :
    vSum d =
      d * (d - 1) * (d ^ 2 - d + 1) * (d ^ 3 + 2 * d ^ 2 - 5 * d + 1) := by
  unfold vSum vQ gx gy b c
  ring

lemma wSum_eq (d : K) :
    wSum d =
      d ^ 2 * (d - 1) ^ 2 *
        (2 * d ^ 6 - 2 * d ^ 5 + d ^ 4 - 8 * d ^ 3 + 15 * d ^ 2 -
          9 * d + 2) := by
  unfold wSum uQ vQ gx gy b c
  ring

lemma A4_eq_vSum (d : K) : A4 d = -5 * vSum d := by
  rw [vSum_eq]
  unfold A4
  ring

lemma A6_eq_wSum (d : K) :
    A6 d = -((1 - c d) ^ 2 - 4 * b d) * vSum d - 7 * wSum d := by
  rw [vSum_eq, wSum_eq]
  unfold A6 b c
  ring

/-- Pointwise values and constants used to identify `phiXv`, `phiYv`. -/
lemma vQ_P1 (d : K) : vQ (b d) (c d) 0 0 = V1 d := by
  unfold vQ gx gy V1 b c; ring
lemma uQ_P1 (d : K) : uQ (b d) (c d) 0 0 = U1 d := by
  unfold uQ gy U1 b c; ring
lemma vQ_P2 (d : K) :
    vQ (b d) (c d) (b d) (b d * c d) = V2 d := by
  unfold vQ gx gy V2 b c; ring
lemma uQ_P2 (d : K) :
    uQ (b d) (c d) (b d) (b d * c d) = U2 d := by
  unfold uQ gy U2 b c; ring
lemma vQ_P3 (d : K) :
    vQ (b d) (c d) (c d) (b d - c d) = V3 d := by
  unfold vQ gx gy V3 b c; ring
lemma uQ_P3 (d : K) :
    uQ (b d) (c d) (c d) (b d - c d) = U3 d := by
  unfold uQ gy U3 b c; ring

lemma const_P1 (d : K) :
    (1 - c d) * uQ (b d) (c d) 0 0 -
        gx (b d) (c d) 0 0 * gy (b d) (c d) 0 0 =
      (1 - c d) * U1 d := by
  unfold uQ gx gy U1 b c; ring

lemma const_P2 (d : K) :
    (1 - c d) * uQ (b d) (c d) (b d) (b d * c d) -
        gx (b d) (c d) (b d) (b d * c d) *
          gy (b d) (c d) (b d) (b d * c d) =
      d ^ 7 * (d - 1) ^ 4 := by
  unfold uQ gx gy b c; ring

lemma const_P3 (d : K) :
    (1 - c d) * uQ (b d) (c d) (c d) (b d - c d) -
        gx (b d) (c d) (c d) (b d - c d) *
          gy (b d) (c d) (c d) (b d - c d) =
      -d ^ 3 * (d - 2) * (d - 1) ^ 6 := by
  unfold uQ gx gy b c; ring

lemma phiXv_eq_phiX (d x : K) : phiXv d x = phiX d x := by
  unfold phiXv phiX
  rw [vQ_P1, uQ_P1, vQ_P2, uQ_P2, vQ_P3, uQ_P3]
  abel

lemma phiYv_eq_phiY (d x y : K) : phiYv d x y = phiY d x y := by
  unfold phiYv phiY
  rw [const_P1, const_P2, const_P3, vQ_P1, uQ_P1, vQ_P2, uQ_P2,
    vQ_P3, uQ_P3]

/-- Fraction identity for the simplified `x`-map: `phiX = Xn / D^2`. -/
lemma phiX_eq {d x : K} (hx : x ≠ 0) (hxb : x ≠ b d) (hxc : x ≠ c d) :
    phiX d x = Xn d x / den d x ^ 2 := by
  unfold phiX Xn den V1 U1 V2 U2 V3 U3
  field_simp [hx, hxb, hxc]
  unfold b c
  ring

/-- Fraction identity for the simplified `y`-map: `phiY = (S y + T)/D^3`. -/
lemma phiY_eq {d x y : K} (hx : x ≠ 0) (hxb : x ≠ b d) (hxc : x ≠ c d) :
    phiY d x y = Yn d x y / den d x ^ 3 := by
  unfold phiY Yn T S S1 S2 S3 Tinner den V1 U1 V2 U2 V3 U3
  field_simp [hx, hxb, hxc]
  unfold b c
  ring

lemma coeff_y (d x : K) :
    2 * T d x + (1 - c d) * den d x * Xn d x - b d * den d x ^ 3 =
      S d x * ((1 - c d) * x - b d) := by
  unfold S S1 S2 S3 T Tinner Xn den b c
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma W_exp_ident (d x : K) :
    -Xn d x ^ 3 + b d * den d x ^ 2 * Xn d x ^ 2 -
        A4 d * den d x ^ 4 * Xn d x - A6 d * den d x ^ 6 =
      W_exp d x := by
  unfold W_exp Xn den b c A4 A6 kpow
  ring1

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma const_fac (d x : K) :
    T d x * (S d x * ((1 - c d) * x - b d) - T d x) + W_exp d x =
      S d x ^ 2 * (-x ^ 3 + b d * x ^ 2) := by
  unfold W_exp S S1 S2 S3 T Tinner b c kpow
  ring1

lemma const_part (d x : K) :
    T d x ^ 2 + (1 - c d) * den d x * Xn d x * T d x -
        b d * den d x ^ 3 * T d x -
        Xn d x ^ 3 - (-b d) * den d x ^ 2 * Xn d x ^ 2 -
        A4 d * den d x ^ 4 * Xn d x - A6 d * den d x ^ 6 =
      S d x ^ 2 * (-x ^ 3 + b d * x ^ 2) := by
  have hU :
      T d x + ((1 - c d) * den d x * Xn d x - b d * den d x ^ 3) =
        S d x * ((1 - c d) * x - b d) - T d x := by
    linear_combination coeff_y d x
  have hTpart :
      T d x ^ 2 +
          ((1 - c d) * den d x * Xn d x - b d * den d x ^ 3) * T d x =
        T d x * (S d x * ((1 - c d) * x - b d) - T d x) := by
    calc
      T d x ^ 2 +
          ((1 - c d) * den d x * Xn d x - b d * den d x ^ 3) * T d x
          = T d x * (T d x +
              ((1 - c d) * den d x * Xn d x - b d * den d x ^ 3)) := by
            ring1
      _ = T d x * (S d x * ((1 - c d) * x - b d) - T d x) := by
            rw [hU]
  have hW := W_exp_ident d x
  have hF := const_fac d x
  calc
    T d x ^ 2 + (1 - c d) * den d x * Xn d x * T d x -
        b d * den d x ^ 3 * T d x -
        Xn d x ^ 3 - (-b d) * den d x ^ 2 * Xn d x ^ 2 -
        A4 d * den d x ^ 4 * Xn d x - A6 d * den d x ^ 6
        = (T d x ^ 2 +
              ((1 - c d) * den d x * Xn d x - b d * den d x ^ 3) * T d x) +
            (-Xn d x ^ 3 + b d * den d x ^ 2 * Xn d x ^ 2 -
              A4 d * den d x ^ 4 * Xn d x - A6 d * den d x ^ 6) := by
            ring1
    _ = T d x * (S d x * ((1 - c d) * x - b d) - T d x) + W_exp d x := by
            rw [hTpart, hW]
    _ = S d x ^ 2 * (-x ^ 3 + b d * x ^ 2) := hF

lemma velu_factor (d x y : K) :
    Yn d x y ^ 2 + (1 - c d) * den d x * Xn d x * Yn d x y +
        (-b d) * den d x ^ 3 * Yn d x y -
        Xn d x ^ 3 - (-b d) * den d x ^ 2 * Xn d x ^ 2 -
        A4 d * den d x ^ 4 * Xn d x - A6 d * den d x ^ 6 =
      S d x ^ 2 * (y ^ 2 + (1 - c d) * x * y - b d * y -
        x ^ 3 + b d * x ^ 2) := by
  have hA := coeff_y d x
  have hB := const_part d x
  unfold Yn
  linear_combination hB + S d x * y * hA

/-- Explicit Vélu 7-isogeny maps affine points avoiding kernel
`x`-coordinates into the codomain `E'_d`. -/
lemma phi_maps_to_codomain {d x y : K}
    (hx : x ≠ 0) (hxb : x ≠ b d) (hxc : x ≠ c d)
    (hpt : curveE d x y) :
    curveEp d (phiXv d x) (phiYv d x y) := by
  rw [phiXv_eq_phiX, phiYv_eq_phiY]
  have hxb' : x - b d ≠ 0 := sub_ne_zero.mpr hxb
  have hxc' : x - c d ≠ 0 := sub_ne_zero.mpr hxc
  have hden : den d x ≠ 0 := by
    unfold den
    exact mul_ne_zero (mul_ne_zero hx hxb') hxc'
  rw [phiX_eq hx hxb hxc, phiY_eq hx hxb hxc]
  unfold curveEp at *
  unfold curveE at hpt
  have hfE : y ^ 2 + (1 - c d) * x * y - b d * y - x ^ 3 + b d * x ^ 2 = 0 := by
    linear_combination hpt
  have hN : Yn d x y ^ 2 + (1 - c d) * den d x * Xn d x * Yn d x y +
      (-b d) * den d x ^ 3 * Yn d x y - Xn d x ^ 3 -
      (-b d) * den d x ^ 2 * Xn d x ^ 2 -
      A4 d * den d x ^ 4 * Xn d x - A6 d * den d x ^ 6 = 0 := by
    rw [velu_factor, hfE, mul_zero]
  field_simp [hden]
  linear_combination hN

/-- Discriminant formula for `E_d`. -/
lemma disc_E_eq (d : K) :
    wDisc (a1E d) (a2E d) (a3E d) 0 0 =
      d ^ 7 * (d - 1) ^ 7 * shape d := by
  unfold wDisc wB2 wB4 wB6 wB8 a1E a2E a3E b c shape
  ring

/-- Discriminant formula for `E'_d`. -/
lemma disc_Ep_eq (d : K) :
    wDisc (a1E d) (a2E d) (a3E d) (A4 d) (A6 d) =
      d * (d - 1) * shape d ^ 7 := by
  unfold wDisc wB2 wB4 wB6 wB8 a1E a2E a3E b c shape A4 A6
  ring

lemma disc_E_ne_zero {d : K} (hd0 : d ≠ 0) (hd1 : d ≠ 1)
    (hshape : shape d ≠ 0) :
    wDisc (a1E d) (a2E d) (a3E d) 0 0 ≠ 0 := by
  rw [disc_E_eq]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 7 hd0)
    (pow_ne_zero 7 (sub_ne_zero.mpr hd1))) hshape

lemma disc_Ep_ne_zero {d : K} (hd0 : d ≠ 0) (hd1 : d ≠ 1)
    (hshape : shape d ≠ 0) :
    wDisc (a1E d) (a2E d) (a3E d) (A4 d) (A6 d) ≠ 0 := by
  rw [disc_Ep_eq]
  have hd1' : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
  exact mul_ne_zero (mul_ne_zero hd0 hd1') (pow_ne_zero 7 hshape)

lemma c4_E_eq (d : K) :
    wC4 (a1E d) (a2E d) (a3E d) 0 =
      (d ^ 2 - d + 1) *
        (d ^ 6 - 11 * d ^ 5 + 30 * d ^ 4 - 15 * d ^ 3 - 10 * d ^ 2 +
          5 * d + 1) := by
  unfold wC4 wB2 wB4 a1E a2E a3E b c
  ring

lemma c4_Ep_eq (d : K) :
    wC4 (a1E d) (a2E d) (a3E d) (A4 d) =
      (d ^ 2 - d + 1) *
        (d ^ 6 + 229 * d ^ 5 + 270 * d ^ 4 - 1695 * d ^ 3 +
          1430 * d ^ 2 - 235 * d + 1) := by
  unfold wC4 wB2 wB4 a1E a2E a3E b c A4
  ring

lemma hauptmodul_ne_zero {d : K} (hd0 : d ≠ 0) (hd1 : d ≠ 1)
    (hshape : shape d ≠ 0) : hauptmodul d ≠ 0 := by
  unfold hauptmodul
  have hd1' : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
  exact div_ne_zero hshape (mul_ne_zero hd0 hd1')

lemma jE_hauptmodul {d : K} (hd0 : d ≠ 0) (hd1 : d ≠ 1)
    (hshape : shape d ≠ 0) :
    wJ (a1E d) (a2E d) (a3E d) 0 0 = jE_s (hauptmodul d) := by
  have _ := hshape
  have hd1' : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
  rw [wJ, c4_E_eq, disc_E_eq]
  unfold jE_s hauptmodul shape
  field_simp [hd0, hd1', hshape]
  ring

lemma jEp_hauptmodul {d : K} (hd0 : d ≠ 0) (hd1 : d ≠ 1)
    (hshape : shape d ≠ 0) :
    wJ (a1E d) (a2E d) (a3E d) (A4 d) (A6 d) = jEp_s (hauptmodul d) := by
  have _ := hshape
  have hd1' : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
  rw [wJ, c4_Ep_eq, disc_Ep_eq]
  unfold jEp_s hauptmodul shape
  field_simp [hd0, hd1', hshape]
  ring

lemma w7_involution {s : K} (h49 : (49 : K) ≠ 0) (hs : s ≠ 0) :
    w7 (w7 s) = s := by
  unfold w7
  field_simp [hs, h49]

lemma jE_w7_eq_jEp_s {s : K} (h49 : (49 : K) ≠ 0) (hs : s ≠ 0) :
    jE_s (w7 s) = jEp_s s := by
  unfold jE_s jEp_s w7
  field_simp [hs, h49]
  ring

lemma jEp_w7_eq_jE_s {s : K} (h49 : (49 : K) ≠ 0) (hs : s ≠ 0) :
    jEp_s (w7 s) = jE_s s := by
  unfold jE_s jEp_s w7
  field_simp [hs, h49]
  ring

lemma fricke_identities {s : K} (h49 : (49 : K) ≠ 0) (hs : s ≠ 0) :
    w7 (w7 s) = s ∧
      jE_s (w7 s) = jEp_s s ∧
      jEp_s (w7 s) = jE_s s :=
  ⟨w7_involution h49 hs, jE_w7_eq_jEp_s h49 hs,
    jEp_w7_eq_jE_s h49 hs⟩

end

end Tate7
end ECDLP
