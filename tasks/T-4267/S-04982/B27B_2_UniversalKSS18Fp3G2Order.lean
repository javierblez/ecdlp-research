import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B27B_2

def P21 {R : Type*} [CommRing R] (w : R) : R :=
  w ^ 8 + 5 * w ^ 7 + 7 * w ^ 6 + 37 * w ^ 5 + 188 * w ^ 4 + 259 * w ^ 3 + 343 * w ^ 2 + 1763 * w + 2401

def T7 {R : Type*} [CommRing R] (w : R) : R := w ^ 4 + 16 * w + 7

def Y21 {R : Type*} [CommRing R] (w : R) : R := 5 * w ^ 4 + 14 * w ^ 3 + 94 * w + 259

def R343 {R : Type*} [CommRing R] (w : R) : R := w ^ 6 + 37 * w ^ 3 + 343

/-- Universal `KSS18` (`k = 18, j = 0, D = 3`) Cubic-Extension `F_{p^3}` Cornacchia Norm & `G_2`
    Sextic-Twist Subgroup Divisibility Theorem over ANY `CommRing R`. -/
theorem universal_kss18_fp3_g2_order {R : Type*} [CommRing R] (w : R) :
    let P := P21 w
    let T := T7 w
    let Y := Y21 w
    let r := R343 w
    let t3s := 27 * T * (T ^ 2 - 7 * P)
    let y3s := 3 * Y * (3 * T ^ 2 - 7 * P)
    (37044 * P ^ 3 = t3s ^ 2 + 3 * y3s ^ 2) ∧
    (r ∣ (2 * P ^ 3 + 18522 - t3s + 3 * y3s)) := by
  dsimp only
  set P := P21 w
  set T := T7 w
  set Y := Y21 w
  set r := R343 w
  have hcm1 : 28 * P = 3 * T ^ 2 + Y ^ 2 := by
    dsimp only [P, P21, T, T7, Y, Y21]; ring
  have hcm3 : 37044 * P ^ 3 = (27 * T * (T ^ 2 - 7 * P)) ^ 2 + 3 * (3 * Y * (3 * T ^ 2 - 7 * P)) ^ 2 := by
    have hY2 : Y ^ 2 = 28 * P - 3 * T ^ 2 := by
      calc Y ^ 2 = (3 * T ^ 2 + Y ^ 2) - 3 * T ^ 2 := by ring
        _ = 28 * P - 3 * T ^ 2 := by rw [← hcm1]
    symm
    calc (27 * T * (T ^ 2 - 7 * P)) ^ 2 + 3 * (3 * Y * (3 * T ^ 2 - 7 * P)) ^ 2
        = 729 * T ^ 2 * (T ^ 2 - 7 * P) ^ 2 + 27 * Y ^ 2 * (3 * T ^ 2 - 7 * P) ^ 2 := by ring
      _ = 729 * T ^ 2 * (T ^ 2 - 7 * P) ^ 2 + 27 * (28 * P - 3 * T ^ 2) * (3 * T ^ 2 - 7 * P) ^ 2 := by rw [hY2]
      _ = 37044 * P ^ 3 := by ring
  refine ⟨hcm3, ?_⟩
  set A := w ^ 4 + 16 * w
  set Q := w ^ 2 + 5 * w + 7
  have hP : P = Q * r + 3 * A := by dsimp only [P, P21, Q, r, R343, A]; ring
  have hT : T = A + 7 := rfl
  have hrem : (A ^ 3 + 343) + Y * (A ^ 2 + 7 * A + 49) =
      (6 * w ^ 6 + 14 * w ^ 5 + 80 * w ^ 3 + 224 * w ^ 2 + 98 * w + 38) * r := by
    dsimp only [A, Y, Y21, r, R343]; ring
  refine ⟨2 * Q ^ 3 * r ^ 2 + 18 * Q ^ 2 * A * r + 54 * Q * A ^ 2 + 189 * Q * (A + 7) - 63 * Q * Y +
      27 * (6 * w ^ 6 + 14 * w ^ 5 + 80 * w ^ 3 + 224 * w ^ 2 + 98 * w + 38), ?_⟩
  calc 2 * P ^ 3 + 18522 - 27 * T * (T ^ 2 - 7 * P) + 3 * (3 * Y * (3 * T ^ 2 - 7 * P))
      = 2 * (Q * r + 3 * A) ^ 3 + 18522 - 27 * (A + 7) * ((A + 7) ^ 2 - 7 * (Q * r + 3 * A)) +
        9 * Y * (3 * (A + 7) ^ 2 - 7 * (Q * r + 3 * A)) := by rw [hP, hT]; ring
    _ = r * (2 * Q ^ 3 * r ^ 2 + 18 * Q ^ 2 * A * r + 54 * Q * A ^ 2 + 189 * Q * (A + 7) - 63 * Q * Y) +
        27 * ((A ^ 3 + 343) + Y * (A ^ 2 + 7 * A + 49)) := by ring
    _ = r * (2 * Q ^ 3 * r ^ 2 + 18 * Q ^ 2 * A * r + 54 * Q * A ^ 2 + 189 * Q * (A + 7) - 63 * Q * Y) +
        27 * ((6 * w ^ 6 + 14 * w ^ 5 + 80 * w ^ 3 + 224 * w ^ 2 + 98 * w + 38) * r) := by rw [hrem]
    _ = r * (2 * Q ^ 3 * r ^ 2 + 18 * Q ^ 2 * A * r + 54 * Q * A ^ 2 + 189 * Q * (A + 7) - 63 * Q * Y +
        27 * (6 * w ^ 6 + 14 * w ^ 5 + 80 * w ^ 3 + 224 * w ^ 2 + 98 * w + 38)) := by ring

end B27B_2
