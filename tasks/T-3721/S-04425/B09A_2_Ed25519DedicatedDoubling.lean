import Mathlib.Tactic.Ring

namespace B09A_2

/-- Dedicated `d`-free Ed25519 (`a = -1`) doubling formula `dbl-2008-hwcd` returning extended
    coordinates `(X3, Y3, Z3, T3)` from `(X, Y, Z)`. -/
def hwcdDbl {R : Type*} [CommRing R] (X Y Z : R) : R × R × R × R :=
  let A := X ^ 2
  let B := Y ^ 2
  let C := 2 * Z ^ 2
  let D := -A
  let E := (X + Y) ^ 2 - A - B
  let G := D + B
  let F := G - C
  let H := D - B
  (E * F, G * H, F * G, E * H)

/-- Extended invariant `X3 * Y3 = Z3 * T3` and degree-4 projective homogeneity of `hwcdDbl`. -/
theorem hwcdDbl_invariant_and_scale {R : Type*} [CommRing R] (X Y Z lam : R) :
    let res := hwcdDbl X Y Z
    (res.1 * res.2.1 = res.2.2.1 * res.2.2.2) ∧
    hwcdDbl (lam * X) (lam * Y) (lam * Z) =
      (lam ^ 4 * res.1, lam ^ 4 * res.2.1, lam ^ 4 * res.2.2.1, lam ^ 4 * res.2.2.2) := by
  unfold hwcdDbl
  dsimp only
  refine ⟨by ring, ?_⟩
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Exact curve closure of `dbl-2008-hwcd`: for ANY twist constant `d`, if `(X, Y, Z)` lies on
    `(-X^2 + Y^2)*Z^2 = Z^4 + d*X^2*Y^2`, then `(X3, Y3, Z3)` lies on the exact same curve. -/
theorem hwcdDbl_curve_closure {R : Type*} [CommRing R] (d X Y Z : R)
    (hC : (-X ^ 2 + Y ^ 2) * Z ^ 2 = Z ^ 4 + d * X ^ 2 * Y ^ 2) :
    let res := hwcdDbl X Y Z
    let X3 := res.1
    let Y3 := res.2.1
    let Z3 := res.2.2.1
    (-X3 ^ 2 + Y3 ^ 2) * Z3 ^ 2 = Z3 ^ 4 + d * X3 ^ 2 * Y3 ^ 2 := by
  unfold hwcdDbl
  dsimp only
  have hsub : Z ^ 2 * (Y ^ 2 - X ^ 2 - Z ^ 2) = d * X ^ 2 * Y ^ 2 := by
    have := congrArg (· - Z ^ 4) hC
    calc Z ^ 2 * (Y ^ 2 - X ^ 2 - Z ^ 2) = (-X ^ 2 + Y ^ 2) * Z ^ 2 - Z ^ 4 := by ring
      _ = (Z ^ 4 + d * X ^ 2 * Y ^ 2) - Z ^ 4 := this
      _ = d * X ^ 2 * Y ^ 2 := by ring
  set G : R := -X ^ 2 + Y ^ 2
  set F : R := G - 2 * Z ^ 2
  set E : R := (X + Y) ^ 2 - X ^ 2 - Y ^ 2
  set H : R := -X ^ 2 - Y ^ 2
  have hcore : (-((E * F) ^ 2) + (G * H) ^ 2) * (F * G) ^ 2 - (F * G) ^ 4 =
      4 * F ^ 2 * G ^ 2 * H ^ 2 * (Z ^ 2 * (Y ^ 2 - X ^ 2 - Z ^ 2)) := by
    dsimp only [G, F, E, H]
    ring
  have hrhs : d * (E * F) ^ 2 * (G * H) ^ 2 =
      4 * F ^ 2 * G ^ 2 * H ^ 2 * (d * X ^ 2 * Y ^ 2) := by
    dsimp only [G, F, E, H]
    ring
  have hdiff : (-((E * F) ^ 2) + (G * H) ^ 2) * (F * G) ^ 2 - (F * G) ^ 4 =
      d * (E * F) ^ 2 * (G * H) ^ 2 := by
    rw [hcore, hsub, ← hrhs]
  have hfinal := congrArg (· + (F * G) ^ 4) hdiff
  simpa [sub_add_cancel, add_comm] using hfinal

end B09A_2
