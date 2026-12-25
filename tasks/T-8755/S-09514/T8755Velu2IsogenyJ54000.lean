import Mathlib.Tactic

namespace ECDLP.R411J0

def veluA' {R : Type*} [CommRing R] (c : R) : R :=
  -15 * c ^ 2

def veluB' {R : Type*} [CommRing R] (c : R) : R :=
  22 * c ^ 3

def discD {R : Type*} [CommRing R] (A B : R) : R :=
  4 * A ^ 3 + 27 * B ^ 2

def veluPhi2XNum {R : Type*} [CommRing R] (c x : R) : R :=
  x ^ 2 + c * x + 3 * c ^ 2

def veluPhi2YNum {R : Type*} [CommRing R] (c x y : R) : R :=
  y * (x ^ 2 + 2 * c * x - 2 * c ^ 2)

theorem velu_codomain_from_kernel {R : Type*} [CommRing R] (c : R) :
    let x0 := -c
    let gx := 3 * x0 ^ 2
    let v := gx
    let w := x0 * gx
    0 - 5 * v = veluA' c ∧ c ^ 3 - 7 * w = veluB' c := by
  unfold veluA' veluB'
  exact ⟨by ring, by ring⟩

theorem codomain_disc_eq {R : Type*} [CommRing R] (c : R) :
    discD (veluA' c) (veluB' c) = -432 * c ^ 6 := by
  unfold discD veluA' veluB'
  ring

theorem codomain_disc_ratio_domain {R : Type*} [CommRing R] (c : R) :
    discD (veluA' c) (veluB' c) = -16 * discD 0 (c ^ 3) := by
  unfold discD veluA' veluB'
  ring

theorem codomain_j_cleared {R : Type*} [CommRing R] (c : R) :
    1728 * (4 * (veluA' c) ^ 3) = 54000 * discD (veluA' c) (veluB' c) := by
  unfold discD veluA' veluB'
  ring

theorem codomain_j_field {K : Type*} [Field K] (c : K)
    (hD : discD (veluA' c) (veluB' c) ≠ 0) :
    1728 * (4 * (veluA' c) ^ 3) / discD (veluA' c) (veluB' c) = 54000 := by
  rw [codomain_j_cleared c, mul_div_cancel_right₀ 54000 hD]

theorem velu_phi2_preserves_cleared {R : Type*} [CommRing R] (c x y : R)
    (hE : y ^ 2 = x ^ 3 + c ^ 3) :
    (veluPhi2YNum c x y) ^ 2 =
      (veluPhi2XNum c x) ^ 3 * (x + c) +
        veluA' c * veluPhi2XNum c x * (x + c) ^ 3 +
        veluB' c * (x + c) ^ 4 := by
  unfold veluPhi2YNum veluPhi2XNum veluA' veluB'
  linear_combination (x ^ 2 + 2 * c * x - 2 * c ^ 2) ^ 2 * hE

theorem velu_phi2_preserves_field {K : Type*} [Field K] (c x y : K)
    (hE : y ^ 2 = x ^ 3 + c ^ 3) (hxc : x + c ≠ 0) :
    (veluPhi2YNum c x y / (x + c) ^ 2) ^ 2 =
      (veluPhi2XNum c x / (x + c)) ^ 3 +
        veluA' c * (veluPhi2XNum c x / (x + c)) +
        veluB' c := by
  have hu4 : (x + c) ^ 4 ≠ 0 := pow_ne_zero 4 hxc
  have hcl := velu_phi2_preserves_cleared c x y hE
  apply mul_right_cancel₀ hu4
  rw [div_pow, add_mul, add_mul, div_pow]
  have h1 : (veluPhi2YNum c x y) ^ 2 / ((x + c) ^ 2) ^ 2 * (x + c) ^ 4 =
      (veluPhi2YNum c x y) ^ 2 := by
    have hp : ((x + c) ^ 2) ^ 2 = (x + c) ^ 4 := by ring
    rw [hp, div_mul_cancel₀ _ hu4]
  have h2 : (veluPhi2XNum c x) ^ 3 / (x + c) ^ 3 * (x + c) ^ 4 =
      (veluPhi2XNum c x) ^ 3 * (x + c) := by
    have hp : (x + c) ^ 4 = (x + c) ^ 3 * (x + c) := by ring
    rw [hp, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 hxc)]
  have h3 : veluA' c * (veluPhi2XNum c x / (x + c)) * (x + c) ^ 4 =
      veluA' c * veluPhi2XNum c x * (x + c) ^ 3 := by
    have hp : (x + c) ^ 4 = (x + c) * (x + c) ^ 3 := by ring
    rw [hp, mul_assoc (veluA' c), ← mul_assoc (veluPhi2XNum c x / (x + c)),
      div_mul_cancel₀ _ hxc]
    ring
  rw [h1, h2, h3]
  exact hcl

theorem H1 {R : Type*} [CommRing R] (c : R) :
    let A' := -15 * c ^ 2
    let B' := 22 * c ^ 3
    let D' := 4 * A' ^ 3 + 27 * B' ^ 2
    D' = -432 * c ^ 6 ∧ 1728 * (4 * A' ^ 3) = 54000 * D' := by
  exact ⟨codomain_disc_eq c, codomain_j_cleared c⟩

end ECDLP.R411J0
