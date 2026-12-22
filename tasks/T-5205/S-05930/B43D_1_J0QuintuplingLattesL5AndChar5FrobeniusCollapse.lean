import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B43D_1

def f4T {R : Type*} [CommRing R] (b t : R) : R := 2 * (t ^ 2 + 20 * b * t - 8 * b ^ 2)
def Y4T {R : Type*} [CommRing R] (b t : R) : R := 4 * (t + b)
def psi5T {R : Type*} [CommRing R] (b t : R) : R := (Y4T b t) ^ 2 * f4T b t - 27 * t * (t + 4 * b) ^ 3
def N8 {R : Type*} [CommRing R] (b t : R) : R :=
  (psi5T b t) ^ 2 - 3 * Y4T b t * f4T b t * (t + 4 * b) * (psi5T b t - (f4T b t) ^ 2)

def quintX {F : Type*} [Field F] (b x : F) : F :=
  x * N8 b (x ^ 3) / (psi5T b (x ^ 3)) ^ 2

def lattes5 {F : Type*} [Field F] (b t : F) : F :=
  t * (N8 b t) ^ 3 / (psi5T b t) ^ 6

/-- `j = 0` Quintupling Map `x([5]P)`, Degree-25 `G_6`-Quotient Lattès Map `L_5(b, t)` &
    Exact Characteristic-5 Supersingular Frobenius-Squared Collapse `x([5]P) = x^25 / b^8`. -/
theorem j0_quintupling_lattes_l5_and_char5_frob_collapse {F : Type*} [Field F] (b : F) :
    (∀ t : F, N8 b t =
      t ^ 8 - 2080 * b * t ^ 7 + 50320 * b ^ 2 * t ^ 6 + 367040 * b ^ 3 * t ^ 5 +
      2924800 * b ^ 4 * t ^ 4 + 3491840 * b ^ 5 * t ^ 3 + 2805760 * b ^ 6 * t ^ 2 +
      1064960 * b ^ 7 * t - 327680 * b ^ 8) ∧
    (∀ x : F, (quintX b x) ^ 3 = lattes5 b (x ^ 3)) ∧
    (∀ s t : F, s ≠ 0 → psi5T b t ≠ 0 → lattes5 (s * b) (s * t) = s * lattes5 b t) ∧
    ((5 : F) = 0 → b ≠ 0 →
      (∀ t : F, N8 b t = t ^ 8 ∧ psi5T b t = -b ^ 4 ∧ lattes5 b t = t ^ 25 / b ^ 24) ∧
      (∀ x : F, quintX b x = x ^ 25 / b ^ 8)) := by
  have hN8 : ∀ t : F, N8 b t =
      t ^ 8 - 2080 * b * t ^ 7 + 50320 * b ^ 2 * t ^ 6 + 367040 * b ^ 3 * t ^ 5 +
      2924800 * b ^ 4 * t ^ 4 + 3491840 * b ^ 5 * t ^ 3 + 2805760 * b ^ 6 * t ^ 2 +
      1064960 * b ^ 7 * t - 327680 * b ^ 8 := fun t => by
    unfold N8 psi5T Y4T f4T; ring
  have hpsi5 : ∀ t : F, psi5T b t =
      5 * (t ^ 4 + 76 * b * t ^ 3 - 48 * b ^ 2 * t ^ 2 - 320 * b ^ 3 * t - 51 * b ^ 4) - b ^ 4 := fun t => by
    unfold psi5T Y4T f4T; ring
  refine ⟨hN8, ?_, ?_, ?_⟩
  · intro x; unfold quintX lattes5; ring
  · intro s t hs hden
    unfold lattes5
    have hp : psi5T (s * b) (s * t) = s ^ 4 * psi5T b t := by unfold psi5T Y4T f4T; ring
    have hn : N8 (s * b) (s * t) = s ^ 8 * N8 b t := by unfold N8 psi5T Y4T f4T; ring
    rw [hp, hn]
    field_simp [hs, hden]
  · intro hc5 hb
    have hN8_5 : ∀ t : F, N8 b t = t ^ 8 := fun t => by
      have h5m : N8 b t = t ^ 8 + 5 * (-416 * b * t ^ 7 + 10064 * b ^ 2 * t ^ 6 +
          73408 * b ^ 3 * t ^ 5 + 584960 * b ^ 4 * t ^ 4 + 698368 * b ^ 5 * t ^ 3 +
          561152 * b ^ 6 * t ^ 2 + 212992 * b ^ 7 * t - 65536 * b ^ 8) := by
        rw [hN8 t]; ring
      rw [h5m, hc5]; ring
    have hpsi_5 : ∀ t : F, psi5T b t = -b ^ 4 := fun t => by rw [hpsi5 t, hc5]; ring
    constructor
    · intro t
      refine ⟨hN8_5 t, hpsi_5 t, ?_⟩
      unfold lattes5
      rw [hN8_5 t, hpsi_5 t]
      field_simp [hb]
    · intro x
      unfold quintX
      rw [hN8_5 (x ^ 3), hpsi_5 (x ^ 3)]
      field_simp [hb]

end B43D_1
