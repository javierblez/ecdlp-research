import Mathlib.Tactic.Ring

namespace B24H_2

def rBLS24 {R : Type*} [CommRing R] (u : R) : R := u ^ 8 - u ^ 4 + 1
def pBLS24_3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) ^ 2 * rBLS24 u + 3 * u
def yBLS24_3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) * (2 * u ^ 4 - 1)

/-- Universal `BLS24` (`k = 24, j = 0`) `F_{p^4}` Quartic Cornacchia Norm & `G_2` Sextic-Twist
    Subgroup-Order Divisibility Theorem over ANY `CommRing R`:
    1. `4 * (3*p)^4 = (9*t_4)^2 + 3 * (9*y_4)^2` (exact quartic Cornacchia norm!).
    2. `r_BLS24(u) ∣ (2 * ((3*p)^4 + 81) - 9 * (9*t_4 - 3 * (9*y_4)))`
       (proving `r_BLS24(u) ∣ #E'(F_{p^4}) = p^4 + 1 - (t_4 - 3*y_4)/2` for EVERY `BLS24` curve!). -/
theorem universal_bls24_fp4_g2_order {R : Type*} [CommRing R] (u : R) :
    let r := rBLS24 u
    let p3 := pBLS24_3 u
    let t := u + 1
    let y3 := yBLS24_3 u
    let t2_3 := 3 * t ^ 2 - 2 * p3
    let y2_3 := t * y3
    let t4_9 := t2_3 ^ 2 - 2 * p3 ^ 2
    let y4_9 := t2_3 * y2_3
    (4 * p3 ^ 4 = t4_9 ^ 2 + 3 * y4_9 ^ 2) ∧
    (r ∣ (2 * (p3 ^ 4 + 81) - 9 * (t4_9 - 3 * y4_9))) := by
  dsimp only
  set r := rBLS24 u
  set A := (u - 1) ^ 2
  set p3 := pBLS24_3 u
  set t := u + 1
  set y3 := yBLS24_3 u
  set t2_3 := 3 * t ^ 2 - 2 * p3
  set y2_3 := t * y3
  set t4_9 := t2_3 ^ 2 - 2 * p3 ^ 2
  set y4_9 := t2_3 * y2_3
  have hcm1 : 4 * p3 = 3 * t ^ 2 + y3 ^ 2 := by
    dsimp only [p3, pBLS24_3, r, rBLS24, t, y3, yBLS24_3]; ring
  have hcm2 : 4 * p3 ^ 2 = t2_3 ^ 2 + 3 * y2_3 ^ 2 := by
    calc 4 * p3 ^ 2 = (3 * t ^ 2 - 2 * p3) ^ 2 + 3 * t ^ 2 * (4 * p3 - 3 * t ^ 2) := by ring
      _ = t2_3 ^ 2 + 3 * t ^ 2 * (y3 ^ 2) := by rw [hcm1]; ring
      _ = t2_3 ^ 2 + 3 * y2_3 ^ 2 := by dsimp only [y2_3]; ring
  have hcm4 : 4 * p3 ^ 4 = t4_9 ^ 2 + 3 * y4_9 ^ 2 := by
    calc 4 * p3 ^ 4 = (t2_3 ^ 2 - 2 * p3 ^ 2) ^ 2 + t2_3 ^ 2 * (4 * p3 ^ 2 - t2_3 ^ 2) := by ring
      _ = t4_9 ^ 2 + t2_3 ^ 2 * (3 * y2_3 ^ 2) := by rw [hcm2]; ring
      _ = t4_9 ^ 2 + 3 * y4_9 ^ 2 := by dsimp only [y4_9]; ring
  refine ⟨hcm4, ?_⟩
  -- Clean modular congruences mod `r = u^8 - u^4 + 1` (zero high-degree expansion!):
  have hp_mod : p3 = A * r + 3 * u := rfl
  have ht2_mod : t2_3 = (-2 * A) * r + 3 * (u ^ 2 + 1) := by
    dsimp only [t2_3, t]; rw [hp_mod]; ring
  have ht4_mod : ∃ q1, t4_9 = q1 * r + 9 * (u ^ 4 + 1) := by
    refine ⟨4 * A ^ 2 * r - 12 * A * (u ^ 2 + 1) - 2 * (A ^ 2 * r + 6 * u * A), ?_⟩
    dsimp only [t4_9]; rw [ht2_mod, hp_mod]; ring
  have hy4_mod : ∃ q2, y4_9 = q2 * r + (-3) * (u ^ 4 + 1) := by
    have hrem : 3 * (u ^ 2 + 1) * ((u + 1) * (u - 1) * (2 * u ^ 4 - 1)) =
        6 * r + (-3) * (u ^ 4 + 1) := by dsimp only [r, rBLS24]; ring
    refine ⟨(-2 * A) * y2_3 + 6, ?_⟩
    calc y4_9 = ((-2 * A) * r + 3 * (u ^ 2 + 1)) * y2_3 := by dsimp only [y4_9]; rw [ht2_mod]
      _ = (-2 * A) * y2_3 * r + 3 * (u ^ 2 + 1) * ((u + 1) * (u - 1) * (2 * u ^ 4 - 1)) := by
            dsimp only [y2_3, t, y3, yBLS24_3]; ring
      _ = (-2 * A) * y2_3 * r + (6 * r + (-3) * (u ^ 4 + 1)) := by rw [hrem]
      _ = ((-2 * A) * y2_3 + 6) * r + (-3) * (u ^ 4 + 1) := by ring
  have hp4_mod : ∃ q0, p3 ^ 4 = q0 * r + 81 * u ^ 4 := by
    refine ⟨A ^ 4 * r ^ 3 + 12 * u * A ^ 3 * r ^ 2 + 54 * u ^ 2 * A ^ 2 * r + 108 * u ^ 3 * A, ?_⟩
    rw [hp_mod]; ring
  rcases hp4_mod with ⟨q0, hq0⟩
  rcases ht4_mod with ⟨q1, hq1⟩
  rcases hy4_mod with ⟨q2, hq2⟩
  refine ⟨2 * q0 - 9 * q1 + 27 * q2, ?_⟩
  rw [hq0, hq1, hq2]; ring

end B24H_2
