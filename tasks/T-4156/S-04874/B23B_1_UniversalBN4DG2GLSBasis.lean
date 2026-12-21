import Mathlib.Tactic.Ring

namespace B23B_1

def pBN {R : Type*} [CommRing R] (u : R) : R := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
def rBN {R : Type*} [CommRing R] (u : R) : R := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

def det3 {R : Type*} [CommRing R]
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : R) : R :=
  a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)

def det4 {R : Type*} [CommRing R]
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : R) : R :=
  a00 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 -
  a01 * det3 a10 a12 a13 a20 a22 a23 a30 a32 a33 +
  a02 * det3 a10 a11 a13 a20 a21 a23 a30 a31 a33 -
  a03 * det3 a10 a11 a12 a20 a21 a22 a30 a31 a32

/-- Universal Barreto-Naehrig (`BN254`/`BN382`/`BN462`) 4D `G_2` GLS Quarter-Width Unimodular
    Short Lattice Basis Theorem over ANY `CommRing R`:
    1. `p_BN(u) = r_BN(u) + 6*u^2` (so Frobenius eigenvalue `p ≡ 6*u^2 mod r`).
    2. All 4 `O(u)`-width vectors `v0, v1, v2, v3` satisfy exact kernel divisibility
       `r_BN(u) ∣ (v_i · (1, 6*u^2, (6*u^2)^2, (6*u^2)^3))`.
    3. Exact unimodular 4x4 lattice determinant: `det([v0, v1, v2, v3]) = -r_BN(u)` identically! -/
theorem universal_bn_4d_g2_gls_basis {R : Type*} [CommRing R] (u : R) :
    let pb := 6 * u ^ 2
    let r := rBN u
    (pBN u = r + pb) ∧
    ((u + 1) + u * pb + u * pb ^ 2 + (-2 * u) * pb ^ 3 = (-12 * u ^ 3 + 12 * u ^ 2 - 5 * u + 1) * r) ∧
    ((2 * u + 1) + (-u) * pb + (-u - 1) * pb ^ 2 + (-u) * pb ^ 3 = (-6 * u ^ 3 + 6 * u ^ 2 - 4 * u + 1) * r) ∧
    ((2 * u) + (2 * u + 1) * pb + (2 * u + 1) * pb ^ 2 + (2 * u + 1) * pb ^ 3 =
      (12 * u ^ 3 - 6 * u ^ 2 + 2 * u) * r) ∧
    ((2 * u) + (u + 1) * pb + (-u) * pb ^ 2 + u * pb ^ 3 = (6 * u ^ 3 - 6 * u ^ 2 + 2 * u) * r) ∧
    (det4 (u + 1) u u (-2 * u)
          (2 * u + 1) (-u) (-u - 1) (-u)
          (2 * u) (2 * u + 1) (2 * u + 1) (2 * u + 1)
          (2 * u) (u + 1) (-u) u = -r) := by
  unfold pBN rBN det4 det3
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

end B23B_1
