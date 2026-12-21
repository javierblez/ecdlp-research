import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace B26D_2

def eMul7 (x y : ZMod 7 × ZMod 7) : ZMod 7 × ZMod 7 :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def prodMul7 (x y : ZMod 7 × ZMod 7) : ZMod 7 × ZMod 7 :=
  (x.1 * y.1, x.2 * y.2)

/-- Explicit CRT isomorphism `ℤ[ω]/(7) → F_7 × F_7` sending `ω ↦ (2, 4)` (roots of `X^2 + X + 1 = 0` in `F_7`). -/
def crtToProd (x : ZMod 7 × ZMod 7) : ZMod 7 × ZMod 7 :=
  (x.1 + 2 * x.2, x.1 + 4 * x.2)

/-- Inverse CRT map `F_7 × F_7 → ℤ[ω]/(7)` via orthogonal idempotents `e1 = (2, 3)` and `e2 = (6, 4)`. -/
def prodToCrt (p : ZMod 7 × ZMod 7) : ZMod 7 × ZMod 7 :=
  (2 * p.1 + 6 * p.2, 3 * p.1 + 4 * p.2)

private lemma crt_mul (x y : ZMod 7 × ZMod 7) :
    crtToProd (eMul7 x y) = prodMul7 (crtToProd x) (crtToProd y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  unfold crtToProd eMul7 prodMul7
  apply Prod.ext
  · calc (a * c - b * d) + 2 * (a * d + b * c - b * d)
        = (a + 2 * b) * (c + 2 * d) - 7 * (b * d) := by ring
      _ = (a + 2 * b) * (c + 2 * d) := by
            have h7 : (7 : ZMod 7) = 0 := by decide
            rw [h7]; ring
  · calc (a * c - b * d) + 4 * (a * d + b * c - b * d)
        = (a + 4 * b) * (c + 4 * d) - 21 * (b * d) := by ring
      _ = (a + 4 * b) * (c + 4 * d) := by
            have h21 : (21 : ZMod 7) = 0 := by decide
            rw [h21]; ring

private lemma crt_inv1 (x : ZMod 7 × ZMod 7) : prodToCrt (crtToProd x) = x := by
  rcases x with ⟨a, b⟩; unfold prodToCrt crtToProd
  have h7 : (7 : ZMod 7) = 0 := by decide
  apply Prod.ext
  · calc 2 * (a + 2 * b) + 6 * (a + 4 * b) = a + 7 * (a + 4 * b) := by ring
      _ = a := by rw [h7]; ring
  · calc 3 * (a + 2 * b) + 4 * (a + 4 * b) = b + 7 * (a + 3 * b) := by ring
      _ = b := by rw [h7]; ring

private lemma crt_inv2 (p : ZMod 7 × ZMod 7) : crtToProd (prodToCrt p) = p := by
  rcases p with ⟨u, v⟩; unfold crtToProd prodToCrt
  have h7 : (7 : ZMod 7) = 0 := by decide
  apply Prod.ext
  · calc (2 * u + 6 * v) + 2 * (3 * u + 4 * v) = u + 7 * (u + 2 * v) := by ring
      _ = u := by rw [h7]; ring
  · calc (2 * u + 6 * v) + 4 * (3 * u + 4 * v) = v + 7 * (2 * u + 3 * v) := by ring
      _ = v := by rw [h7]; ring

/-- Exact Split-Prime Chinese Remainder Theorem `ℤ[ω]/(7) ≅ F_7 × F_7`:
    1. `crtToProd` and `prodToCrt` are mutual-inverse ring isomorphisms `ℤ[ω]/(7) ≅ F_7 × F_7`.
    2. Orthogonal idempotents `e1 = (2, 3)` and `e2 = (6, 4)` satisfy `e1 + e2 = 1`, `e1*e2 = 0`, `e1^2 = e1`, `e2^2 = e2`.
    3. `x = (a, b)` is a unit in `ℤ[ω]/(7)` IF AND ONLY IF `a + 2*b ≠ 0 ∧ a + 4*b ≠ 0`! -/
theorem eisenstein_mod7_crt_split :
    (∀ x y, crtToProd (eMul7 x y) = prodMul7 (crtToProd x) (crtToProd y)) ∧
    (∀ x, prodToCrt (crtToProd x) = x ∧ crtToProd (prodToCrt x) = x) ∧
    (((2 : ZMod 7) + 6, (3 : ZMod 7) + 4) = (1, 0) ∧
     eMul7 (2, 3) (6, 4) = (0, 0) ∧
     eMul7 (2, 3) (2, 3) = (2, 3) ∧
     eMul7 (6, 4) (6, 4) = (6, 4) ∧
     crtToProd (2, 3) = (1, 0) ∧ crtToProd (6, 4) = (0, 1)) ∧
    (∀ x : ZMod 7 × ZMod 7,
      (∃ y : ZMod 7 × ZMod 7, eMul7 x y = (1, 0)) ↔ (x.1 + 2 * x.2 ≠ 0 ∧ x.1 + 4 * x.2 ≠ 0)) := by
  refine ⟨crt_mul, fun x => ⟨crt_inv1 x, crt_inv2 x⟩,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  intro x
  constructor
  · rintro ⟨y, hxy⟩
    have hm := congrArg crtToProd hxy
    rw [crt_mul] at hm
    have h1 : crtToProd (1, 0) = (1, 1) := by decide
    rw [h1] at hm
    unfold prodMul7 crtToProd at hm
    have hc1 : (x.1 + 2 * x.2) * (y.1 + 2 * y.2) = 1 := congrArg Prod.fst hm
    have hc2 : (x.1 + 4 * x.2) * (y.1 + 4 * y.2) = 1 := congrArg Prod.snd hm
    have h01 : (0 : ZMod 7) ≠ 1 := by decide
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rw [h0, zero_mul] at hc1; exact h01 hc1
    · rw [h0, zero_mul] at hc2; exact h01 hc2
  · rintro ⟨h1, h2⟩
    have hflt : ∀ t : ZMod 7, t ≠ 0 → t * (t * t * t * t * t) = 1 := by decide
    let a := x.1 + 2 * x.2
    let b := x.1 + 4 * x.2
    refine ⟨prodToCrt (a * a * a * a * a, b * b * b * b * b), ?_⟩
    have h1' : a * (a * a * a * a * a) = 1 := hflt a h1
    have h2' : b * (b * b * b * b * b) = 1 := hflt b h2
    have hres : crtToProd (eMul7 x (prodToCrt (a * a * a * a * a, b * b * b * b * b))) =
        crtToProd (1, 0) := by
      rw [crt_mul, crt_inv2]
      unfold prodMul7 crtToProd
      apply Prod.ext
      · calc a * (a * a * a * a * a) = 1 := h1'
          _ = 1 + 2 * 0 := by ring
      · calc b * (b * b * b * b * b) = 1 := h2'
          _ = 1 + 4 * 0 := by ring
    have hfin := congrArg prodToCrt hres
    rwa [crt_inv1, crt_inv1] at hfin

end B26D_2
