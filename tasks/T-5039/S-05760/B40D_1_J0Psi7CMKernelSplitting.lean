import Mathlib.Tactic.Ring

namespace B40D_1

def f3 {R : Type*} [CommRing R] (b x : R) : R := 3 * x * (x ^ 3 + 4 * b)
def f4 {R : Type*} [CommRing R] (b x : R) : R := 2 * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2)
def Y4 {R : Type*} [CommRing R] (b x : R) : R := 4 * (x ^ 3 + b)
def psi5 {R : Type*} [CommRing R] (b x : R) : R := (Y4 b x) ^ 2 * f4 b x - (f3 b x) ^ 3
def psi7 {R : Type*} [CommRing R] (b x : R) : R :=
  psi5 b x * (f3 b x) ^ 3 - (Y4 b x) ^ 2 * (f4 b x) ^ 3

/-- `j = 0` `7`-Division Polynomial `ψ_7(x)`, `G_6`-Invariance & Exact `[2 - ω]`/`[3 + ω]`
    CM Kernel Splitting Theorem over ANY `CommRing R`. -/
theorem j0_psi7_cm_kernel_splitting {R : Type*} [CommRing R] (b x ω : R) :
    (let t := x ^ 3
     psi7 b x = (7 * t ^ 2 - 4 * b * t + 16 * b ^ 2) *
       (t ^ 6 + 564 * b * t ^ 5 - 5808 * b ^ 2 * t ^ 4 - 123136 * b ^ 3 * t ^ 3 -
        189696 * b ^ 4 * t ^ 2 - 49152 * b ^ 5 * t + 4096 * b ^ 6)) ∧
    (ω ^ 3 = 1 → psi7 b (ω * x) = psi7 b x) ∧
    (ω ^ 2 + ω + 1 = 0 →
      ∀ t : R, 7 * (7 * t ^ 2 - 4 * b * t + 16 * b ^ 2) =
        (7 * t - 4 * (2 + 3 * ω) * b) * (7 * t - 4 * (-1 - 3 * ω) * b)) := by
  have hfac : psi7 b x = (7 * (x ^ 3) ^ 2 - 4 * b * (x ^ 3) + 16 * b ^ 2) *
      ((x ^ 3) ^ 6 + 564 * b * (x ^ 3) ^ 5 - 5808 * b ^ 2 * (x ^ 3) ^ 4 -
       123136 * b ^ 3 * (x ^ 3) ^ 3 - 189696 * b ^ 4 * (x ^ 3) ^ 2 -
       49152 * b ^ 5 * (x ^ 3) + 4096 * b ^ 6) := by
    unfold psi7 psi5 Y4 f4 f3; ring
  refine ⟨hfac, ?_, ?_⟩
  · intro hω3
    have hωx : (ω * x) ^ 3 = x ^ 3 := by
      calc (ω * x) ^ 3 = ω ^ 3 * x ^ 3 := by ring
        _ = 1 * x ^ 3 := by rw [hω3]
        _ = x ^ 3 := one_mul _
    unfold psi7 psi5 Y4 f4 f3
    have h3 : (3 * (ω * x) * ((ω * x) ^ 3 + 4 * b)) ^ 3 = (3 * x * (x ^ 3 + 4 * b)) ^ 3 := by
      calc (3 * (ω * x) * ((ω * x) ^ 3 + 4 * b)) ^ 3
          = 27 * (ω * x) ^ 3 * ((ω * x) ^ 3 + 4 * b) ^ 3 := by ring
        _ = 27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3 := by rw [hωx]
        _ = (3 * x * (x ^ 3 + 4 * b)) ^ 3 := by ring
    have h6 : (ω * x) ^ 6 = x ^ 6 := by
      calc (ω * x) ^ 6 = ((ω * x) ^ 3) ^ 2 := by ring
        _ = (x ^ 3) ^ 2 := by rw [hωx]
        _ = x ^ 6 := by ring
    rw [h3, hωx, h6]
  · intro hω t
    calc 7 * (7 * t ^ 2 - 4 * b * t + 16 * b ^ 2)
        = (7 * t - 4 * (2 + 3 * ω) * b) * (7 * t - 4 * (-1 - 3 * ω) * b) +
          144 * b ^ 2 * (ω ^ 2 + ω + 1) := by ring
      _ = (7 * t - 4 * (2 + 3 * ω) * b) * (7 * t - 4 * (-1 - 3 * ω) * b) := by rw [hω]; ring

end B40D_1
