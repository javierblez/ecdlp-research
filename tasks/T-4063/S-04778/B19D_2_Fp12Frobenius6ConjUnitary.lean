import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

namespace B19D_2

abbrev Tower6 (R : Type*) := R × R × R × R × R × R

def t6Mul {R : Type*} [CommRing R] (xi : R) (a b : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  let (b0, b1, b2, b3, b4, b5) := b
  (a0 * b0 + xi * (a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1),
   a0 * b1 + a1 * b0 + xi * (a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2),
   a0 * b2 + a1 * b1 + a2 * b0 + xi * (a3 * b5 + a4 * b4 + a5 * b3),
   a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + xi * (a4 * b5 + a5 * b4),
   a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + xi * (a5 * b5),
   a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0)

def t6Conj {R : Type*} [CommRing R] (a : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  (a0, -a1, a2, -a3, a4, -a5)

def frob12 {R : Type*} [CommRing R] (σ : R →+* R) (g : R) (a : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  (σ a0, g * σ a1, g ^ 2 * σ a2, g ^ 3 * σ a3, g ^ 4 * σ a4, g ^ 5 * σ a5)

/-- Iterated `F_{p^{12}}` Frobenius Theorem over ANY `CommRing R` with involutive base Frobenius
    `σ^2 = id` (`F_{p^2}`):
    1. `frob12^2(a)` scales slot `k` by `c^k` where `c = g * σ g` (with no `σ` calls!).
    2. Whenever `c^3 = -1` (i.e. `ξ^((p^6 - 1)/6) = -1`), `frob12^6(a) = t6Conj a` identically! -/
theorem fp12_frob2_and_frob6_eq_conj {R : Type*} [CommRing R] (σ : R →+* R) (g : R)
    (hσ2 : ∀ x : R, σ (σ x) = x) (hc3 : (g * σ g) ^ 3 = -1) (a : Tower6 R) :
    let c := g * σ g
    let f2 := frob12 σ g (frob12 σ g a)
    (f2 = (a.1, c * a.2.1, c ^ 2 * a.2.2.1, c ^ 3 * a.2.2.2.1, c ^ 4 * a.2.2.2.2.1, c ^ 5 * a.2.2.2.2.2)) ∧
    ((frob12 σ g)^[6] a = t6Conj a) := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
  have hf2 : ∀ (x0 x1 x2 x3 x4 x5 : R),
      frob12 σ g (frob12 σ g (x0, x1, x2, x3, x4, x5)) =
      (x0, (g * σ g) * x1, (g * σ g) ^ 2 * x2, (g * σ g) ^ 3 * x3,
        (g * σ g) ^ 4 * x4, (g * σ g) ^ 5 * x5) := by
    intro x0 x1 x2 x3 x4 x5
    unfold frob12
    simp only [map_mul, map_pow, hσ2]
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  refine ⟨hf2 a0 a1 a2 a3 a4 a5, ?_⟩
  change frob12 σ g (frob12 σ g (frob12 σ g (frob12 σ g (frob12 σ g (frob12 σ g (a0, a1, a2, a3, a4, a5)))))) =
    t6Conj (a0, a1, a2, a3, a4, a5)
  rw [hf2, hf2, hf2]
  unfold t6Conj
  set c := g * σ g
  have hc6 : c ^ 6 = 1 := by calc c ^ 6 = (c ^ 3) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [hc3]
    _ = 1 := by ring
  have hc9 : c ^ 9 = -1 := by calc c ^ 9 = (c ^ 3) ^ 3 := by ring
    _ = (-1) ^ 3 := by rw [hc3]
    _ = -1 := by ring
  have hc12 : c ^ 12 = 1 := by calc c ^ 12 = (c ^ 6) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hc6]
    _ = 1 := by ring
  have hc15 : c ^ 15 = -1 := by calc c ^ 15 = (c ^ 3) ^ 5 := by ring
    _ = (-1) ^ 5 := by rw [hc3]
    _ = -1 := by ring
  apply Prod.ext; · ring
  apply Prod.ext; · calc c * (c * (c * a1)) = c ^ 3 * a1 := by ring
    _ = -1 * a1 := by rw [hc3]
    _ = -a1 := by ring
  apply Prod.ext; · calc c ^ 2 * (c ^ 2 * (c ^ 2 * a2)) = c ^ 6 * a2 := by ring
    _ = 1 * a2 := by rw [hc6]
    _ = a2 := by ring
  apply Prod.ext; · calc c ^ 3 * (c ^ 3 * (c ^ 3 * a3)) = c ^ 9 * a3 := by ring
    _ = -1 * a3 := by rw [hc9]
    _ = -a3 := by ring
  apply Prod.ext; · calc c ^ 4 * (c ^ 4 * (c ^ 4 * a4)) = c ^ 12 * a4 := by ring
    _ = 1 * a4 := by rw [hc12]
    _ = a4 := by ring
  · calc c ^ 5 * (c ^ 5 * (c ^ 5 * a5)) = c ^ 15 * a5 := by ring
      _ = -1 * a5 := by rw [hc15]
      _ = -a5 := by ring

/-- Final Exponentiation Easy-Part Unitary Theorem over ANY `CommRing R`:
    `t6Conj` is an involutive ring automorphism of `F_{p^{12}}`, and for ANY invertible element `f`
    (`f * f_inv = 1`), the easy-part output `u = conj(f) * f_inv` (`= f^(p^6 - 1)`) ALWAYS satisfies
    `u * conj(u) = 1` (proving `u⁻¹ = conj(u)` in the unitary torus `T_2(F_{p^6})`). -/
theorem easy_part_unitary_norm_one {R : Type*} [CommRing R] (xi : R) (f finv : Tower6 R)
    (hinv : t6Mul xi f finv = (1, 0, 0, 0, 0, 0)) :
    let u := t6Mul xi (t6Conj f) finv
    t6Mul xi u (t6Conj u) = (1, 0, 0, 0, 0, 0) := by
  have hmul_assoc : ∀ x y z : Tower6 R, t6Mul xi (t6Mul xi x y) z = t6Mul xi x (t6Mul xi y z) := by
    rintro ⟨x0,x1,x2,x3,x4,x5⟩ ⟨y0,y1,y2,y3,y4,y5⟩ ⟨z0,z1,z2,z3,z4,z5⟩
    unfold t6Mul
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  have hmul_comm : ∀ x y : Tower6 R, t6Mul xi x y = t6Mul xi y x := by
    rintro ⟨x0,x1,x2,x3,x4,x5⟩ ⟨y0,y1,y2,y3,y4,y5⟩
    unfold t6Mul
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  have hconj_mul : ∀ x y : Tower6 R, t6Conj (t6Mul xi x y) = t6Mul xi (t6Conj x) (t6Conj y) := by
    rintro ⟨x0,x1,x2,x3,x4,x5⟩ ⟨y0,y1,y2,y3,y4,y5⟩
    unfold t6Mul t6Conj
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  have hconj_invol : ∀ x : Tower6 R, t6Conj (t6Conj x) = x := by
    rintro ⟨x0,x1,x2,x3,x4,x5⟩; unfold t6Conj
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  have hconj_inv : t6Mul xi (t6Conj f) (t6Conj finv) = (1, 0, 0, 0, 0, 0) := by
    rw [← hconj_mul, hinv]; unfold t6Conj; simp
  have hone : t6Mul xi (1, 0, 0, 0, 0, 0) (1, 0, 0, 0, 0, 0) = (1, 0, 0, 0, 0, 0) := by
    unfold t6Mul; simp
  dsimp only
  rw [hconj_mul, hconj_invol]
  calc t6Mul xi (t6Mul xi (t6Conj f) finv) (t6Mul xi f (t6Conj finv))
      = t6Mul xi (t6Conj f) (t6Mul xi finv (t6Mul xi f (t6Conj finv))) := hmul_assoc _ _ _
    _ = t6Mul xi (t6Conj f) (t6Mul xi (t6Mul xi f finv) (t6Conj finv)) := by
          rw [← hmul_assoc finv f (t6Conj finv), hmul_comm finv f]
    _ = t6Mul xi (t6Mul xi (t6Conj f) (t6Conj finv)) (t6Mul xi f finv) := by
          rw [hmul_comm (t6Mul xi f finv) (t6Conj finv), ← hmul_assoc]
    _ = t6Mul xi (1, 0, 0, 0, 0, 0) (1, 0, 0, 0, 0, 0) := by rw [hconj_inv, hinv]
    _ = (1, 0, 0, 0, 0, 0) := hone

end B19D_2
