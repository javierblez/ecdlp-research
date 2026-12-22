import Mathlib

namespace ECDLP
namespace R350J0

/-- First projective coordinate of the Fermat-to-Weierstrass forward map. -/
def fwdX {R : Type*} [CommRing R] (c U V W : R) : R :=
  -12 * c ^ 2 * W

/-- Second projective coordinate of the Fermat-to-Weierstrass forward map. -/
def fwdY {R : Type*} [CommRing R] (c U V W : R) : R :=
  36 * c ^ 3 * (U - V)

/-- Third projective coordinate of the Fermat-to-Weierstrass forward map. -/
def fwdZ {R : Type*} [CommRing R] (c U V W : R) : R :=
  U + V

/-- First projective coordinate of the Weierstrass-to-Fermat inverse map. -/
def invU {R : Type*} [CommRing R] (c X Y Z : R) : R :=
  36 * c ^ 3 * Z + Y

/-- Second projective coordinate of the Weierstrass-to-Fermat inverse map. -/
def invV {R : Type*} [CommRing R] (c X Y Z : R) : R :=
  36 * c ^ 3 * Z - Y

/-- Third projective coordinate of the Weierstrass-to-Fermat inverse map. -/
def invW {R : Type*} [CommRing R] (c X Y Z : R) : R :=
  -6 * c * X

/-- H1: the forward map sends the Fermat cubic to the j = 0 Weierstrass cubic. -/
theorem H1 {R : Type*} [CommRing R] (c U V W : R)
    (hF : U ^ 3 + V ^ 3 + W ^ 3 = 0) :
    (fwdY c U V W) ^ 2 * fwdZ c U V W
      = (fwdX c U V W) ^ 3 - 432 * c ^ 6 * (fwdZ c U V W) ^ 3 := by
  simp only [fwdX, fwdY, fwdZ]
  have hid :
      (36 * c ^ 3 * (U - V)) ^ 2 * (U + V) -
          ((-12 * c ^ 2 * W) ^ 3 - 432 * c ^ 6 * (U + V) ^ 3)
        = 1728 * c ^ 6 * (U ^ 3 + V ^ 3 + W ^ 3) := by
    ring
  rw [hF, mul_zero] at hid
  exact sub_eq_zero.mp hid

/-- H2: the inverse map sends the Weierstrass cubic to the Fermat cubic. -/
theorem H2 {R : Type*} [CommRing R] (c X Y Z : R)
    (hW : Y ^ 2 * Z = X ^ 3 - 432 * c ^ 6 * Z ^ 3) :
    (invU c X Y Z) ^ 3 + (invV c X Y Z) ^ 3 + (invW c X Y Z) ^ 3 = 0 := by
  simp only [invU, invV, invW]
  have hid :
      (36 * c ^ 3 * Z + Y) ^ 3 + (36 * c ^ 3 * Z - Y) ^ 3 + (-6 * c * X) ^ 3
        = 216 * c ^ 3 * (Y ^ 2 * Z - X ^ 3 + 432 * c ^ 6 * Z ^ 3) := by
    ring
  have hzero : Y ^ 2 * Z - X ^ 3 + 432 * c ^ 6 * Z ^ 3 = 0 := by
    rw [hW]
    ring
  rw [hzero, mul_zero] at hid
  exact hid

/-- Projective round trip: forward after inverse is multiplication by 72 c^3. -/
theorem H2_roundtrip_inv_fwd {R : Type*} [CommRing R] (c X Y Z : R) :
    fwdX c (invU c X Y Z) (invV c X Y Z) (invW c X Y Z) = 72 * c ^ 3 * X ∧
    fwdY c (invU c X Y Z) (invV c X Y Z) (invW c X Y Z) = 72 * c ^ 3 * Y ∧
    fwdZ c (invU c X Y Z) (invV c X Y Z) (invW c X Y Z) = 72 * c ^ 3 * Z := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [fwdX, fwdY, fwdZ, invU, invV, invW] <;> ring

/-- Projective round trip: inverse after forward is multiplication by 72 c^3. -/
theorem H2_roundtrip_fwd_inv {R : Type*} [CommRing R] (c U V W : R) :
    invU c (fwdX c U V W) (fwdY c U V W) (fwdZ c U V W) = 72 * c ^ 3 * U ∧
    invV c (fwdX c U V W) (fwdY c U V W) (fwdZ c U V W) = 72 * c ^ 3 * V ∧
    invW c (fwdX c U V W) (fwdY c U V W) (fwdZ c U V W) = 72 * c ^ 3 * W := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [fwdX, fwdY, fwdZ, invU, invV, invW] <;> ring

/-- H3: CM omega-equivariance on the Fermat cubic when omega^3 - 1 = q p. -/
theorem H3 {R : Type*} [CommRing R] (omega q p U V W : R)
    (hω : omega ^ 3 - 1 = q * p)
    (hF : U ^ 3 + V ^ 3 + W ^ 3 = 0) :
    U ^ 3 + V ^ 3 + (omega * W) ^ 3 = q * p * W ^ 3 := by
  calc
    U ^ 3 + V ^ 3 + (omega * W) ^ 3
        = (omega ^ 3 - 1) * W ^ 3 + (U ^ 3 + V ^ 3 + W ^ 3) := by ring
    _ = q * p * W ^ 3 + 0 := by rw [hω, hF]
    _ = q * p * W ^ 3 := by ring

/-- The CM map (U,V,W) -> (U,V,omega W) conjugates to (X,Y,Z) -> (omega X,Y,Z). -/
theorem H3_conjugation {R : Type*} [CommRing R] (c omega U V W : R) :
    fwdX c U V (omega * W) = omega * fwdX c U V W ∧
    fwdY c U V (omega * W) = fwdY c U V W ∧
    fwdZ c U V (omega * W) = fwdZ c U V W := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [fwdX, fwdY, fwdZ] <;> ring

/-- On the Weierstrass model, a cube root of unity acts by (X,Y,Z) -> (omega X,Y,Z). -/
theorem H3_glv {R : Type*} [CommRing R] (c omega U V W : R)
    (hω : omega ^ 3 = 1)
    (hF : U ^ 3 + V ^ 3 + W ^ 3 = 0) :
    (fwdY c U V W) ^ 2 * fwdZ c U V W
      = (omega * fwdX c U V W) ^ 3 - 432 * c ^ 6 * (fwdZ c U V W) ^ 3 := by
  rw [mul_pow, hω, one_mul]
  exact H1 c U V W hF

/-- Main synthesis of H1, H2, H3 and the exact projective round trips. -/
theorem main {R : Type*} [CommRing R] (c omega q p U V W X Y Z : R)
    (hω : omega ^ 3 - 1 = q * p)
    (hF : U ^ 3 + V ^ 3 + W ^ 3 = 0)
    (hW : Y ^ 2 * Z = X ^ 3 - 432 * c ^ 6 * Z ^ 3) :
    ((fwdY c U V W) ^ 2 * fwdZ c U V W
        = (fwdX c U V W) ^ 3 - 432 * c ^ 6 * (fwdZ c U V W) ^ 3) ∧
    ((invU c X Y Z) ^ 3 + (invV c X Y Z) ^ 3 + (invW c X Y Z) ^ 3 = 0) ∧
    (U ^ 3 + V ^ 3 + (omega * W) ^ 3 = q * p * W ^ 3) ∧
    (fwdX c U V (omega * W) = omega * fwdX c U V W ∧
      fwdY c U V (omega * W) = fwdY c U V W ∧
      fwdZ c U V (omega * W) = fwdZ c U V W) ∧
    (fwdX c (invU c X Y Z) (invV c X Y Z) (invW c X Y Z) = 72 * c ^ 3 * X ∧
      fwdY c (invU c X Y Z) (invV c X Y Z) (invW c X Y Z) = 72 * c ^ 3 * Y ∧
      fwdZ c (invU c X Y Z) (invV c X Y Z) (invW c X Y Z) = 72 * c ^ 3 * Z) ∧
    (invU c (fwdX c U V W) (fwdY c U V W) (fwdZ c U V W) = 72 * c ^ 3 * U ∧
      invV c (fwdX c U V W) (fwdY c U V W) (fwdZ c U V W) = 72 * c ^ 3 * V ∧
      invW c (fwdX c U V W) (fwdY c U V W) (fwdZ c U V W) = 72 * c ^ 3 * W) := by
  refine ⟨H1 c U V W hF, H2 c X Y Z hW, H3 omega q p U V W hω hF,
    H3_conjugation c omega U V W, H2_roundtrip_inv_fwd c X Y Z,
    H2_roundtrip_fwd_inv c U V W⟩

end R350J0
end ECDLP
