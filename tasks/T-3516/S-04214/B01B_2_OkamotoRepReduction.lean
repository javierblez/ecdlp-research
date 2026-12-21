import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B01B_2

/-- Okamoto representation collision to ECDLP: any two representations of the same group element
    `Y = a1•P + b1•Q = a2•P + b2•Q` yield `(b1 - b2)•Q = (a2 - a1)•P`, directly giving
    `log_P(Q) = (a2 - a1)/(b1 - b2) mod ord(P)` whenever `b1 != b2 (mod ord(P))`. -/
theorem okamoto_rep_collision_dlog {G : Type*} [AddCommGroup G]
    (P Q Y : G) (a1 b1 a2 b2 : ℤ)
    (h1 : a1 • P + b1 • Q = Y)
    (h2 : a2 • P + b2 • Q = Y) :
    (b1 - b2) • Q = (a2 - a1) • P := by
  have heq : a1 • P + b1 • Q = a2 • P + b2 • Q := h1.trans h2.symm
  rw [sub_zsmul, sub_zsmul]
  have hsub : (a1 • P + b1 • Q) - (a1 • P + b2 • Q) = (a2 • P + b2 • Q) - (a1 • P + b2 • Q) :=
    congrArg (· - (a1 • P + b2 • Q)) heq
  have hl : (a1 • P + b1 • Q) - (a1 • P + b2 • Q) = b1 • Q - b2 • Q := by abel
  have hr : (a2 • P + b2 • Q) - (a1 • P + b2 • Q) = a2 • P - a1 • P := by abel
  rw [hl, hr] at hsub
  simpa [sub_eq_add_neg] using hsub

/-- Okamoto sigma-protocol two-transcript special soundness: two accepting transcripts
    `(e1, s1, t1)` and `(e2, s2, t2)` sharing commitment `A` satisfy
    `(s1 - s2)•P + (t1 - t2)•Q = (e1 - e2)•Y`. -/
theorem okamoto_special_soundness {G : Type*} [AddCommGroup G]
    (P Q A Y : G) (e1 s1 t1 e2 s2 t2 : ℤ)
    (hv1 : s1 • P + t1 • Q = A + e1 • Y)
    (hv2 : s2 • P + t2 • Q = A + e2 • Y) :
    (s1 - s2) • P + (t1 - t2) • Q = (e1 - e2) • Y := by
  rw [sub_zsmul, sub_zsmul, sub_zsmul]
  have hsub : (s1 • P + t1 • Q) - (s2 • P + t2 • Q) = (A + e1 • Y) - (A + e2 • Y) := by
    rw [hv1, hv2]
  have hl : (s1 • P + t1 • Q) - (s2 • P + t2 • Q) = (s1 • P - s2 • P) + (t1 • Q - t2 • Q) := by abel
  have hr : (A + e1 • Y) - (A + e2 • Y) = e1 • Y - e2 • Y := by abel
  rw [hl, hr] at hsub
  simpa [sub_eq_add_neg] using hsub

/-- Combining an honest representation `Y = x•P + y•Q` with an extracted representation
    `(s1 - s2)•P + (t1 - t2)•Q = (e1 - e2)•Y` solves ECDLP whenever the witness differs. -/
theorem okamoto_witness_mismatch_dlog {G : Type*} [AddCommGroup G]
    (P Q Y : G) (x y ds dt de : ℤ)
    (hY : x • P + y • Q = Y)
    (hext : ds • P + dt • Q = de • Y) :
    (dt - de * y) • Q = (de * x - ds) • P := by
  have h1 : ds • P + dt • Q = de • Y := hext
  have h2 : (de * x) • P + (de * y) • Q = de • Y := by
    rw [mul_zsmul, mul_zsmul, ← zsmul_add, hY]
  exact okamoto_rep_collision_dlog P Q (de • Y) ds dt (de * x) (de * y) h1 h2

end B01B_2
