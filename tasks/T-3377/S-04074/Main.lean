import Mathlib

theorem bezoutCrtUniqueness {R : Type*} [CommRing R]
    (x a u v s t m1 m2 : R)
    (h1 : x - a = u * m1)
    (h2 : x - a = v * m2)
    (hb : s * m1 + t * m2 = 1) :
    x - a = (s * v + t * u) * (m1 * m2) := by
  have h_left : s * m1 * (x - a) = s * m1 * (v * m2) :=
    congrArg (fun z : R => s * m1 * z) h2
  have h_right : t * m2 * (x - a) = t * m2 * (u * m1) :=
    congrArg (fun z : R => t * m2 * z) h1
  calc
    x - a = (x - a) * 1 := by ring
    _ = (x - a) * (s * m1 + t * m2) := by rw [hb]
    _ = s * m1 * (x - a) + t * m2 * (x - a) := by ring
    _ = s * m1 * (v * m2) + t * m2 * (u * m1) := by rw [h_left, h_right]
    _ = (s * v + t * u) * (m1 * m2) := by ring
