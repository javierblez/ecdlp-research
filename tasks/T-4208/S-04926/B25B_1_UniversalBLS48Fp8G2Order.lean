import Mathlib.Tactic.Ring

namespace B25B_1

def rBLS48 {R : Type*} [CommRing R] (u : R) : R := u ^ 16 - u ^ 8 + 1
def pBLS48_3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) ^ 2 * rBLS48 u + 3 * u
def yBLS48_3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) * (2 * u ^ 8 - 1)

/-- Universal `BLS48` (`k = 48, j = 0`) `F_{p^8}` Octic Cornacchia Norm & `G_2` Sextic-Twist
    Subgroup-Order Divisibility Theorem over ANY `CommRing R`:
    1. `4 * (3*p)^8 = (81*t_8)^2 + 3 * (81*y_8)^2`.
    2. `r_BLS48(u) ∣ (2 * ((3*p)^8 + 6561) - 81 * (81*t_8 - 3 * (81*y_8)))`
       (proving `r_BLS48(u) ∣ #E'(F_{p^8}) = p^8 + 1 - (t_8 - 3*y_8)/2` for EVERY `BLS48` curve!). -/
theorem universal_bls48_fp8_g2_order {R : Type*} [CommRing R] (u : R) :
    let r := rBLS48 u
    let p3 := pBLS48_3 u
    let t := u + 1
    let y3 := yBLS48_3 u
    let t2_3 := 3 * t ^ 2 - 2 * p3
    let y2_3 := t * y3
    let t4_9 := t2_3 ^ 2 - 2 * p3 ^ 2
    let y4_9 := t2_3 * y2_3
    let t8_81 := t4_9 ^ 2 - 2 * p3 ^ 4
    let y8_81 := t4_9 * y4_9
    (4 * p3 ^ 8 = t8_81 ^ 2 + 3 * y8_81 ^ 2) ∧
    (r ∣ (2 * (p3 ^ 8 + 6561) - 81 * (t8_81 - 3 * y8_81))) := by
  dsimp only
  set r := rBLS48 u
  set A := (u - 1) ^ 2
  set p3 := pBLS48_3 u
  set t := u + 1
  set y3 := yBLS48_3 u
  set t2_3 := 3 * t ^ 2 - 2 * p3
  set y2_3 := t * y3
  set t4_9 := t2_3 ^ 2 - 2 * p3 ^ 2
  set y4_9 := t2_3 * y2_3
  set t8_81 := t4_9 ^ 2 - 2 * p3 ^ 4
  set y8_81 := t4_9 * y4_9
  have hcm1 : 4 * p3 = 3 * t ^ 2 + y3 ^ 2 := by
    dsimp only [p3, pBLS48_3, r, rBLS48, t, y3, yBLS48_3]; ring
  have hcm2 : 4 * p3 ^ 2 = t2_3 ^ 2 + 3 * y2_3 ^ 2 := by
    calc 4 * p3 ^ 2 = (3 * t ^ 2 - 2 * p3) ^ 2 + 3 * t ^ 2 * (4 * p3 - 3 * t ^ 2) := by ring
      _ = t2_3 ^ 2 + 3 * t ^ 2 * (y3 ^ 2) := by rw [hcm1]; ring
      _ = t2_3 ^ 2 + 3 * y2_3 ^ 2 := by dsimp only [y2_3]; ring
  have hcm4 : 4 * p3 ^ 4 = t4_9 ^ 2 + 3 * y4_9 ^ 2 := by
    calc 4 * p3 ^ 4 = (t2_3 ^ 2 - 2 * p3 ^ 2) ^ 2 + t2_3 ^ 2 * (4 * p3 ^ 2 - t2_3 ^ 2) := by ring
      _ = t4_9 ^ 2 + t2_3 ^ 2 * (3 * y2_3 ^ 2) := by rw [hcm2]; ring
      _ = t4_9 ^ 2 + 3 * y4_9 ^ 2 := by dsimp only [y4_9]; ring
  have hcm8 : 4 * p3 ^ 8 = t8_81 ^ 2 + 3 * y8_81 ^ 2 := by
    calc 4 * p3 ^ 8 = (t4_9 ^ 2 - 2 * p3 ^ 4) ^ 2 + t4_9 ^ 2 * (4 * p3 ^ 4 - t4_9 ^ 2) := by ring
      _ = t8_81 ^ 2 + t4_9 ^ 2 * (3 * y4_9 ^ 2) := by rw [hcm4]; ring
      _ = t8_81 ^ 2 + 3 * y8_81 ^ 2 := by dsimp only [y8_81]; ring
  refine ⟨hcm8, ?_⟩
  -- Clean tower of congruences mod `r = u^16 - u^8 + 1` (zero high-degree expansion!):
  have hp_mod : p3 = A * r + 3 * u := rfl
  have hp2_mod : ∃ q, p3 ^ 2 = q * r + 9 * u ^ 2 := ⟨A ^ 2 * r + 6 * u * A, by rw [hp_mod]; ring⟩
  rcases hp2_mod with ⟨qp2, hqp2⟩
  have hp4_mod : ∃ q, p3 ^ 4 = q * r + 81 * u ^ 4 :=
    ⟨qp2 ^ 2 * r + 18 * u ^ 2 * qp2, by calc p3 ^ 4 = (p3 ^ 2) ^ 2 := by ring
      _ = (qp2 * r + 9 * u ^ 2) ^ 2 := by rw [hqp2]
      _ = (qp2 ^ 2 * r + 18 * u ^ 2 * qp2) * r + 81 * u ^ 4 := by ring⟩
  rcases hp4_mod with ⟨qp4, hqp4⟩
  have hp8_mod : ∃ q, p3 ^ 8 = q * r + 6561 * u ^ 8 :=
    ⟨qp4 ^ 2 * r + 162 * u ^ 4 * qp4, by calc p3 ^ 8 = (p3 ^ 4) ^ 2 := by ring
      _ = (qp4 * r + 81 * u ^ 4) ^ 2 := by rw [hqp4]
      _ = (qp4 ^ 2 * r + 162 * u ^ 4 * qp4) * r + 6561 * u ^ 8 := by ring⟩
  rcases hp8_mod with ⟨qp8, hqp8⟩
  have ht2_mod : t2_3 = (-2 * A) * r + 3 * (u ^ 2 + 1) := by dsimp only [t2_3, t]; rw [hp_mod]; ring
  have ht4_mod : ∃ q, t4_9 = q * r + 9 * (u ^ 4 + 1) :=
    ⟨4 * A ^ 2 * r - 12 * A * (u ^ 2 + 1) - 2 * qp2, by dsimp only [t4_9]; rw [ht2_mod, hqp2]; ring⟩
  rcases ht4_mod with ⟨qt4, hqt4⟩
  have ht8_mod : ∃ q, t8_81 = q * r + 81 * (u ^ 8 + 1) :=
    ⟨qt4 ^ 2 * r + 18 * (u ^ 4 + 1) * qt4 - 2 * qp4, by dsimp only [t8_81]; rw [hqt4, hqp4]; ring⟩
  rcases ht8_mod with ⟨qt8, hqt8⟩
  have hy8_mod : ∃ q, y8_81 = q * r + (-27) * (u ^ 8 + 1) := by
    have hrem : 27 * (u ^ 4 + 1) * (u ^ 2 + 1) * ((u + 1) * (u - 1) * (2 * u ^ 8 - 1)) =
        54 * r + (-27) * (u ^ 8 + 1) := by dsimp only [r, rBLS48]; ring
    refine ⟨qt4 * y4_9 + 9 * (u ^ 4 + 1) * (-2 * A) * y2_3 + 54, ?_⟩
    calc y8_81 = (qt4 * r + 9 * (u ^ 4 + 1)) * y4_9 := by dsimp only [y8_81]; rw [hqt4]
      _ = qt4 * y4_9 * r + 9 * (u ^ 4 + 1) * (((-2 * A) * r + 3 * (u ^ 2 + 1)) * y2_3) := by
            dsimp only [y4_9]; rw [ht2_mod]; ring
      _ = (qt4 * y4_9 + 9 * (u ^ 4 + 1) * (-2 * A) * y2_3) * r +
            27 * (u ^ 4 + 1) * (u ^ 2 + 1) * ((u + 1) * (u - 1) * (2 * u ^ 8 - 1)) := by
            dsimp only [y2_3, t, y3, yBLS48_3]; ring
      _ = (qt4 * y4_9 + 9 * (u ^ 4 + 1) * (-2 * A) * y2_3) * r + (54 * r + (-27) * (u ^ 8 + 1)) := by
            rw [hrem]
      _ = (qt4 * y4_9 + 9 * (u ^ 4 + 1) * (-2 * A) * y2_3 + 54) * r + (-27) * (u ^ 8 + 1) := by ring
  rcases hy8_mod with ⟨qy8, hqy8⟩
  refine ⟨2 * qp8 - 81 * qt8 + 243 * qy8, ?_⟩
  rw [hqp8, hqt8, hqy8]; ring

end B25B_1
