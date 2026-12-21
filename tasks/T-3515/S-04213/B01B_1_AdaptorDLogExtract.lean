import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B01B_1

/-- Schnorr adaptor completeness: adding witness `t` (with `T = t • P`) to a valid
    pre-signature `s_pre • P = R + e • Q` produces a valid adapted signature. -/
theorem adaptor_complete {G : Type*} [AddCommGroup G]
    (P Q R T : G) (s_pre t e : ℤ)
    (hpre : s_pre • P = R + e • Q) (hT : T = t • P) :
    (s_pre + t) • P = (R + T) + e • Q := by
  rw [add_zsmul, hpre, hT]
  abel

/-- Schnorr adaptor discrete-log extraction: given a pre-signature `s_pre • P = R + e • Q`
    and an adapted signature `s • P = (R + T) + e • Q`, the difference `s - s_pre`
    is an exact discrete logarithm of `T` with respect to `P`. -/
theorem adaptor_extract_dlog {G : Type*} [AddCommGroup G]
    (P Q R T : G) (s_pre s e : ℤ)
    (hpre : s_pre • P = R + e • Q)
    (hadapt : s • P = (R + T) + e • Q) :
    (s - s_pre) • P = T := by
  rw [sub_zsmul, hadapt, hpre]
  abel

/-- Any two valid adaptor completions for the same `(R, T, e, Q)` yield the same group-level witness. -/
theorem adaptor_witness_unique {G : Type*} [AddCommGroup G]
    (P Q R T : G) (s_pre1 s1 s_pre2 s2 e : ℤ)
    (hpre1 : s_pre1 • P = R + e • Q) (had1 : s1 • P = (R + T) + e • Q)
    (hpre2 : s_pre2 • P = R + e • Q) (had2 : s2 • P = (R + T) + e • Q) :
    (s1 - s_pre1) • P = (s2 - s_pre2) • P := by
  rw [adaptor_extract_dlog P Q R T s_pre1 s1 e hpre1 had1,
      adaptor_extract_dlog P Q R T s_pre2 s2 e hpre2 had2]

end B01B_1
