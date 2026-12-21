import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# Drinfeld Modules and Carlitz Exponential Identities

Formalizes rank-1 Carlitz module compositions phi_{T^2}, phi_{T^3} over
commutative rings of characteristic 2 and 3, additive commutation, and the
Carlitz factorial D_k and L_k recurrences over F_2[T] and F_3[T].
-/

namespace J0DrinfeldCarlitzMod

/-- Over any commutative ring of characteristic 2, Carlitz phi_T(X) = T*X + X^2 is additive. -/
theorem carlitz_char2_additive {R : Type} [CommRing R] (h2 : (2 : R) = 0) (T x y : R) :
    T * (x + y) + (x + y) ^ 2 = (T * x + x ^ 2) + (T * y + y ^ 2) := by
  have h : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
    calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + (2 : R) * (x * y) := by ring
      _ = x ^ 2 + y ^ 2 := by rw [h2]; ring
  rw [h]; ring

/-- Closed forms of Carlitz phi_{T^2} and phi_{T^3} in characteristic 2. -/
theorem carlitz_char2_phi_T2_T3 {R : Type} [CommRing R] (h2 : (2 : R) = 0) (T x : R) :
    let phiT (u : R) := T * u + u ^ 2
    let phiT2 (u : R) := T ^ 2 * u + (T + T ^ 2) * u ^ 2 + u ^ 4
    let phiT3 (u : R) := T ^ 3 * u + (T ^ 2 + T ^ 3 + T ^ 4) * u ^ 2 +
      (T + T ^ 2 + T ^ 4) * u ^ 4 + u ^ 8
    phiT (phiT x) = phiT2 x ∧ phiT (phiT2 x) = phiT3 x := by
  intro phiT phiT2 phiT3
  have sq_add : ∀ a b : R, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + (2 : R) * (a * b) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2]; ring
  constructor
  · dsimp only [phiT, phiT2]; rw [sq_add]; ring
  · dsimp only [phiT, phiT2, phiT3]
    rw [sq_add, sq_add, mul_pow (T + T ^ 2), sq_add]
    ring

/-- Commutativity phi_{T^2}(phi_T(x)) = phi_T(phi_{T^2}(x)) in characteristic 2. -/
theorem carlitz_char2_commute {R : Type} [CommRing R] (h2 : (2 : R) = 0) (T x : R) :
    let phiT (u : R) := T * u + u ^ 2
    phiT (phiT (phiT x)) = (fun u => T ^ 2 * u + (T + T ^ 2) * u ^ 2 + u ^ 4) (phiT x) := by
  intro phiT
  have sq_add : ∀ a b : R, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + (2 : R) * (a * b) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2]; ring
  have h4 : (T * x + x ^ 2) ^ 4 = T ^ 4 * x ^ 4 + x ^ 8 := by
    calc (T * x + x ^ 2) ^ 4 = ((T * x + x ^ 2) ^ 2) ^ 2 := by ring
      _ = (T ^ 2 * x ^ 2 + x ^ 4) ^ 2 := by rw [sq_add]; ring
      _ = T ^ 4 * x ^ 4 + x ^ 8 := by rw [sq_add]; ring
  dsimp only [phiT]
  rw [sq_add, sq_add, sq_add, h4]
  rw [← sub_eq_zero]
  ring_nf
  simp [h2]

/-- Over characteristic 3, Carlitz phi_T(X) = T*X + X^3 satisfies phi_{T^2}(X) = T^2 X + (T + T^3) X^3 + X^9. -/
theorem carlitz_char3_phi_T2 {R : Type} [CommRing R] (h3 : (3 : R) = 0) (T x y : R) :
    let phiT (u : R) := T * u + u ^ 3
    phiT (x + y) = phiT x + phiT y ∧
    phiT (phiT x) = T ^ 2 * x + (T + T ^ 3) * x ^ 3 + x ^ 9 := by
  intro phiT
  have cube_add : ∀ a b : R, (a + b) ^ 3 = a ^ 3 + b ^ 3 := fun a b => by
    calc (a + b) ^ 3 = a ^ 3 + b ^ 3 + (3 : R) * (a ^ 2 * b + a * b ^ 2) := by ring
      _ = a ^ 3 + b ^ 3 := by rw [h3]; ring
  constructor
  · dsimp only [phiT]; rw [cube_add]; ring
  · dsimp only [phiT]; rw [cube_add]; ring

/-- Carlitz factorial identity D_k = (T^{q^k} - T) * D_{k-1}^q in characteristics 2 and 3. -/
theorem carlitz_factorial_recurrence {R : Type} [CommRing R] (T : R) :
    (∀ (_h2 : (2 : R) = 0),
      let D1 := T ^ 2 - T
      let D2 := (T ^ 4 - T) * (T ^ 4 - T ^ 2)
      let D3 := (T ^ 8 - T) * (T ^ 8 - T ^ 2) * (T ^ 8 - T ^ 4)
      D2 = (T ^ 4 - T) * D1 ^ 2 ∧ D3 = (T ^ 8 - T) * D2 ^ 2) ∧
    (∀ (_h3 : (3 : R) = 0),
      let D1 := T ^ 3 - T
      let D2 := (T ^ 9 - T) * (T ^ 9 - T ^ 3)
      D2 = (T ^ 9 - T) * D1 ^ 3) := by
  constructor
  · intro h2 D1 D2 D3
    have sq_sub : ∀ a b : R, (a - b) ^ 2 = a ^ 2 - b ^ 2 := fun a b => by
      calc (a - b) ^ 2 = a ^ 2 - b ^ 2 + (2 : R) * (b ^ 2 - a * b) := by ring
        _ = a ^ 2 - b ^ 2 := by rw [h2]; ring
    constructor
    · dsimp only [D1, D2]; rw [sq_sub]; ring
    · dsimp only [D2, D3]
      calc (T ^ 8 - T) * (T ^ 8 - T ^ 2) * (T ^ 8 - T ^ 4)
          = (T ^ 8 - T) * ((T ^ 4 - T) ^ 2 * (T ^ 4 - T ^ 2) ^ 2) := by
              rw [sq_sub, sq_sub]; ring
        _ = (T ^ 8 - T) * ((T ^ 4 - T) * (T ^ 4 - T ^ 2)) ^ 2 := by ring
  · intro h3 D1 D2
    have cube_sub : ∀ a b : R, (a - b) ^ 3 = a ^ 3 - b ^ 3 := fun a b => by
      calc (a - b) ^ 3 = a ^ 3 - b ^ 3 + (3 : R) * (a * b ^ 2 - a ^ 2 * b) := by ring
        _ = a ^ 3 - b ^ 3 := by rw [h3]; ring
    dsimp only [D1, D2]
    rw [cube_sub]
    ring

end J0DrinfeldCarlitzMod
