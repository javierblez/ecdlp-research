import Mathlib.Tactic.Ring

namespace B21H_1

def R36 {R : Type*} [CommRing R] (u : R) : R := u ^ 12 + 683 * u ^ 6 + 117649
def T36 {R : Type*} [CommRing R] (u : R) : R := 2 * u ^ 7 + 757 * u + 259
def Y36 {R : Type*} [CommRing R] (u : R) : R := -4 * u ^ 7 + 14 * u ^ 6 - 1255 * u + 4781
def P36 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 14 - 4 * u ^ 13 + 7 * u ^ 12 + 683 * u ^ 8 - 2510 * u ^ 7 + 4781 * u ^ 6 +
  117649 * u ^ 2 - 386569 * u + 823543
def eNorm {R : Type*} [CommRing R] (a b : R) : R := a ^ 2 - a * b + b ^ 2

/-- Universal `KSS36` (`k = 36, j = 0, D = 3`, Kachisa-Schaefer-Scott 2008) Theorem over ANY `CommRing R`:
    1. Exact Cornacchia CM norm: `28 * P36 = 3 * T36^2 + Y36^2` (`4*p = t^2 + 3*y^2`).
    2. Exact group order: `P36 + 28749 - 111 * T36 = (u^2 - 4*u + 7) * R36` (`r ∣ p + 1 - t`).
    3. Exact `k = 36` cyclotomic divisibility: `R36 ∣ ((T36 - 259)^12 - 259^6*(T36 - 259)^6 + 259^12)`.
    4. Exact hexagonal GLV basis `v1 = (u^6 + 360, 37), v2 = (-37, u^6 + 323)`:
       `det(v1, v2) = eNorm(v1) = eNorm(v2) = R36`! -/
theorem universal_kss36_family_laws {R : Type*} [CommRing R] (u : R) :
    (28 * P36 u = 3 * T36 u ^ 2 + Y36 u ^ 2) ∧
    (P36 u + 28749 - 111 * T36 u = (u ^ 2 - 4 * u + 7) * R36 u) ∧
    (R36 u ∣ ((T36 u - 259) ^ 12 - 259 ^ 6 * (T36 u - 259) ^ 6 + 259 ^ 12)) ∧
    ((u ^ 6 + 360) * (u ^ 6 + 323) - 37 * (-37) = R36 u ∧
      eNorm (u ^ 6 + 360) 37 = R36 u ∧ eNorm (-37) (u ^ 6 + 323) = R36 u) := by
  refine ⟨by unfold P36 T36 Y36; ring, by unfold P36 T36 R36; ring, ?_,
    ⟨by unfold R36; ring, by unfold eNorm R36; ring, by unfold eNorm R36; ring⟩⟩
  -- 3-step modular reduction of `(T36 - 259)^6 mod R36` -> `(7^6 * 37^5) * (u^6 + 360)`:
  set r := R36 u
  set z := T36 u - 259
  set z2 := 296 * u ^ 8 + 102453 * u ^ 2
  set z3 := 24642 * u ^ 9 + 7908713 * u ^ 3
  set c6 : R := 7 ^ 6 * 37 ^ 5
  have hz2 : z ^ 2 = 4 * u ^ 2 * r + z2 := by unfold z T36 r R36 z2; ring
  have hz3 : z2 * z = 592 * u ^ 3 * r + z3 := by unfold z T36 r R36 z2 z3; ring
  have hz6 : z3 ^ 2 = (607228164 * u ^ 6 - 24963824520) * r + c6 * (u ^ 6 + 360) := by
    unfold r R36 z3 c6; ring
  have hpow3 : z ^ 3 = (4 * u ^ 2 * z + 592 * u ^ 3) * r + z3 := by
    calc z ^ 3 = z ^ 2 * z := by ring
      _ = (4 * u ^ 2 * r + z2) * z := by rw [hz2]
      _ = 4 * u ^ 2 * z * r + z2 * z := by ring
      _ = 4 * u ^ 2 * z * r + (592 * u ^ 3 * r + z3) := by rw [hz3]
      _ = (4 * u ^ 2 * z + 592 * u ^ 3) * r + z3 := by ring
  set A := 4 * u ^ 2 * z + 592 * u ^ 3
  have hpow6 : z ^ 6 = (A ^ 2 * r + 2 * A * z3 + (607228164 * u ^ 6 - 24963824520)) * r +
      c6 * (u ^ 6 + 360) := by
    calc z ^ 6 = (z ^ 3) ^ 2 := by ring
      _ = (A * r + z3) ^ 2 := by rw [hpow3]
      _ = (A ^ 2 * r + 2 * A * z3) * r + z3 ^ 2 := by ring
      _ = (A ^ 2 * r + 2 * A * z3) * r +
            ((607228164 * u ^ 6 - 24963824520) * r + c6 * (u ^ 6 + 360)) := by rw [hz6]
      _ = (A ^ 2 * r + 2 * A * z3 + (607228164 * u ^ 6 - 24963824520)) * r +
            c6 * (u ^ 6 + 360) := by ring
  set B := A ^ 2 * r + 2 * A * z3 + (607228164 * u ^ 6 - 24963824520)
  have hphi : (u ^ 6 + 360) ^ 2 - 37 * (u ^ 6 + 360) + 37 ^ 2 = r := by unfold r R36; ring
  have h259 : (259 : R) ^ 6 = 37 * c6 := by unfold c6; ring
  refine ⟨B ^ 2 * r + 2 * B * c6 * (u ^ 6 + 360) - 259 ^ 6 * B + c6 ^ 2, ?_⟩
  calc z ^ 12 - 259 ^ 6 * z ^ 6 + 259 ^ 12
      = (z ^ 6) ^ 2 - 259 ^ 6 * z ^ 6 + (259 ^ 6) ^ 2 := by ring
    _ = (B * r + c6 * (u ^ 6 + 360)) ^ 2 - 259 ^ 6 * (B * r + c6 * (u ^ 6 + 360)) + (259 ^ 6) ^ 2 := by
          rw [hpow6]
    _ = r * (B ^ 2 * r + 2 * B * c6 * (u ^ 6 + 360) - 259 ^ 6 * B) +
          (c6 ^ 2 * (u ^ 6 + 360) ^ 2 - 259 ^ 6 * c6 * (u ^ 6 + 360) + (259 ^ 6) ^ 2) := by ring
    _ = r * (B ^ 2 * r + 2 * B * c6 * (u ^ 6 + 360) - 259 ^ 6 * B) +
          c6 ^ 2 * ((u ^ 6 + 360) ^ 2 - 37 * (u ^ 6 + 360) + 37 ^ 2) := by rw [h259]; ring
    _ = r * (B ^ 2 * r + 2 * B * c6 * (u ^ 6 + 360) - 259 ^ 6 * B) + c6 ^ 2 * r := by rw [hphi]
    _ = r * (B ^ 2 * r + 2 * B * c6 * (u ^ 6 + 360) - 259 ^ 6 * B + c6 ^ 2) := by ring

end B21H_1
