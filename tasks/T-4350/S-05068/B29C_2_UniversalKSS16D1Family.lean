import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B29C_2

def P980 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 10 + 2 * u ^ 9 + 5 * u ^ 8 + 48 * u ^ 6 + 152 * u ^ 5 + 240 * u ^ 4 +
  625 * u ^ 2 + 2398 * u + 3125

def R125 {R : Type*} [CommRing R] (u : R) : R := u ^ 8 + 48 * u ^ 4 + 625

def T35 {R : Type*} [CommRing R] (u : R) : R := 2 * u ^ 5 + 41 * u + 35

def Y35 {R : Type*} [CommRing R] (u : R) : R := u ^ 5 + 5 * u ^ 4 + 38 * u + 120

/-- Universal Kachisa-Schaefer-Scott `KSS16` (`k = 16, j = 1728, D = 1`, Gaussian `ℤ[i]` CM) Family
    Theorem over ANY `CommRing R`. -/
theorem universal_kss16_d1_family {R : Type*} [CommRing R] (u : R) :
    let P := P980 u
    let r := R125 u
    let T := T35 u
    let Y := Y35 u
    (5 * P = T ^ 2 + Y ^ 2) ∧
    (P + 980 - 28 * T = (u ^ 2 + 2 * u + 5) * r) ∧
    ((u ^ 4 + 24) ^ 2 + 49 = r) ∧
    (P = (u ^ 2 + 2 * u + 5) * r + 28 * (2 * u ^ 5 + 41 * u)) ∧
    (r ∣ ((2 * u ^ 5 + 41 * u) ^ 8 + 35 ^ 8)) := by
  dsimp only [P980, R125, T35, Y35]
  refine ⟨by ring, by ring, by ring, by ring, ?_⟩
  set z := u ^ 4
  set r := z ^ 2 + 48 * z + 625
  have hr_eq : u ^ 8 + 48 * u ^ 4 + 625 = r := by dsimp only [r, z]; ring
  rw [hr_eq]
  -- Clean 3-step squaring tower mod r = z^2 + 48*z + 625:
  have h2 : (2 * z + 41) ^ 2 = 4 * r - (28 * z + 819) := by dsimp only [r]; ring
  have h4a : z * (28 * z + 819) ^ 2 = (784 * z + 8232) * r - 214375 * (z + 24) := by dsimp only [r]; ring
  have h4 : ∃ q4, (2 * u ^ 5 + 41 * u) ^ 4 = q4 * r - 214375 * (z + 24) := by
    refine ⟨z * (16 * r - 8 * (28 * z + 819)) + (784 * z + 8232), ?_⟩
    calc (2 * u ^ 5 + 41 * u) ^ 4 = z * ((2 * z + 41) ^ 2) ^ 2 := by dsimp only [z]; ring
      _ = z * (4 * r - (28 * z + 819)) ^ 2 := by rw [h2]
      _ = z * (16 * r - 8 * (28 * z + 819)) * r + z * (28 * z + 819) ^ 2 := by ring
      _ = z * (16 * r - 8 * (28 * z + 819)) * r + ((784 * z + 8232) * r - 214375 * (z + 24)) := by rw [h4a]
      _ = (z * (16 * r - 8 * (28 * z + 819)) + (784 * z + 8232)) * r - 214375 * (z + 24) := by ring
  rcases h4 with ⟨q4, hq4⟩
  have h8a : (214375 * (z + 24)) ^ 2 + 35 ^ 8 = 45956640625 * r := by dsimp only [r]; ring
  refine ⟨q4 ^ 2 * r - 428750 * (z + 24) * q4 + 45956640625, ?_⟩
  calc (2 * u ^ 5 + 41 * u) ^ 8 + 35 ^ 8
      = ((2 * u ^ 5 + 41 * u) ^ 4) ^ 2 + 35 ^ 8 := by ring
    _ = (q4 * r - 214375 * (z + 24)) ^ 2 + 35 ^ 8 := by rw [hq4]
    _ = (q4 ^ 2 * r - 428750 * (z + 24) * q4) * r + ((214375 * (z + 24)) ^ 2 + 35 ^ 8) := by ring
    _ = (q4 ^ 2 * r - 428750 * (z + 24) * q4) * r + 45956640625 * r := by rw [h8a]
    _ = r * (q4 ^ 2 * r - 428750 * (z + 24) * q4 + 45956640625) := by ring

end B29C_2
