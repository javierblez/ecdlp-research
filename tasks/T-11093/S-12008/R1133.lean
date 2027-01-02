import Mathlib.Tactic

namespace ECDLP
namespace R1133

/-! # R1133 Step 3: Non-CM curve collapse (`ECDLP.R1133.H3`) and main

General prime-field curves $E/\mathbb{F}_p : y^2=x^3+ax+b$ ($p>3$,
$4a^3+27b^2\not\equiv0\pmod p$) with $j(E)\notin\{0,1728\}$ have no
nontrivial automorphisms beyond $\{\pm1\}$, so the automorphism/endomorphism
quotient order satisfies `m <= 2`. Under quotient conservation
`m * W_eq^2 >= r` this collapses to `2 * W_eq^2 >= r`, and at `m = 1` to
`W_eq^2 >= r`.

The file also packages the R1133 H1 (2D GLV/quotient conservation) and H2
(Frobenius-discriminant degree conservation) results and a combined `main`.
-/

lemma four_mul_le_sq_add (W1 W2 : Nat) : 4 * W1 * W2 <= (W1 + W2) ^ 2 := by
  rcases le_total W1 W2 with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : 4 * W1 * (W1 + d) + d ^ 2 = (W1 + (W1 + d)) ^ 2 := by ring
    rw [← hEq]
    exact Nat.le_add_right _ _
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : 4 * (W2 + d) * W2 + d ^ 2 = ((W2 + d) + W2) ^ 2 := by ring
    rw [← hEq]
    exact Nat.le_add_right _ _

/-- R1133 H1: 2D GLV/BSGS and quotient-space conservation. -/
theorem H1 (r m B1 B2 W1 W2 W2D R_eff W_eq : Nat)
    (hcover : B1 * B2 >= r)
    (hW1 : W1 >= B1)
    (hW2 : W2 >= B2)
    (hW : W2D >= W1 + W2)
    (_hm : m >= 1)
    (h_eff_cover : m * R_eff >= r)
    (h_eff : W_eq ^ 2 >= R_eff) :
    W1 * W2 >= r ∧ W2D ^ 2 >= 4 * r ∧ m * W_eq ^ 2 >= r := by
  have h12 : B1 * B2 <= W1 * W2 := Nat.mul_le_mul hW1 hW2
  have hprod : W1 * W2 >= r := le_trans hcover h12
  have hamgm : 4 * W1 * W2 <= (W1 + W2) ^ 2 :=
    four_mul_le_sq_add W1 W2
  have hsq_sum : (W1 + W2) ^ 2 <= W2D ^ 2 :=
    Nat.pow_le_pow_left hW 2
  have h4r : 4 * r <= 4 * (W1 * W2) :=
    Nat.mul_le_mul_left 4 hprod
  have h4eq : 4 * (W1 * W2) = 4 * W1 * W2 := by ring
  have h2d : W2D ^ 2 >= 4 * r :=
    le_trans h4r (le_trans (le_of_eq h4eq) (le_trans hamgm hsq_sum))
  have hmul : m * R_eff <= m * W_eq ^ 2 :=
    Nat.mul_le_mul_left m h_eff
  have hquot : m * W_eq ^ 2 >= r := le_trans h_eff_cover hmul
  exact ⟨hprod, h2d, hquot⟩

/-- R1133 H2: Frobenius-discriminant endomorphism-degree conservation. -/
theorem H2 (p t u v D_min : Int)
    (hHasse : t ^ 2 <= 4 * p)
    (_hDmin : 0 <= D_min)
    (hDle : D_min <= 4 * p - t ^ 2)
    (hv : v ≠ 0) :
    4 * (u ^ 2 + u * v * t + v ^ 2 * p) =
        (2 * u + v * t) ^ 2 + v ^ 2 * (4 * p - t ^ 2) ∧
      4 * (u ^ 2 + u * v * t + v ^ 2 * p) >= 4 * p - t ^ 2 ∧
      4 * (u ^ 2 + u * v * t + v ^ 2 * p) >= D_min := by
  have hid : 4 * (u ^ 2 + u * v * t + v ^ 2 * p) =
      (2 * u + v * t) ^ 2 + v ^ 2 * (4 * p - t ^ 2) := by ring
  have hd_nonneg : 0 <= 4 * p - t ^ 2 := by linarith
  have hsq_nonneg : 0 <= (2 * u + v * t) ^ 2 := sq_nonneg _
  have hv2 : 1 <= v ^ 2 := by
    have hpos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
    omega
  have hv2d : 4 * p - t ^ 2 <= v ^ 2 * (4 * p - t ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hv2 hd_nonneg
    simpa using h
  have hge : 4 * p - t ^ 2 <=
      (2 * u + v * t) ^ 2 + v ^ 2 * (4 * p - t ^ 2) := by
    have h := add_le_add hsq_nonneg hv2d
    simpa using h
  have hfirst : 4 * (u ^ 2 + u * v * t + v ^ 2 * p) >= 4 * p - t ^ 2 := by
    rw [hid]
    exact hge
  have hsecond : 4 * (u ^ 2 + u * v * t + v ^ 2 * p) >= D_min :=
    le_trans hDle hfirst
  exact ⟨hid, hfirst, hsecond⟩

/-- `ECDLP.R1133.H3`: non-CM collapse ($j(E)\notin\{0,1728\}$ gives $m\le2$). -/
theorem H3 (r m W_eq : Nat)
    (_hm1 : 1 <= m)
    (hm2 : m <= 2)
    (hquot : m * W_eq ^ 2 >= r) :
    2 * W_eq ^ 2 >= r ∧ (m = 1 -> W_eq ^ 2 >= r) := by
  have hmul : m * W_eq ^ 2 <= 2 * W_eq ^ 2 :=
    Nat.mul_le_mul_right (W_eq ^ 2) hm2
  have h2 : 2 * W_eq ^ 2 >= r := le_trans hquot hmul
  refine ⟨h2, ?_⟩
  intro hm1eq
  subst m
  simpa using hquot

/-- Full R1133 `main`: packages H1, H2, and H3 conclusions. -/
theorem main (r m B1 B2 W1 W2 W2D R_eff W_eq : Nat)
    (p t u v D_min : Int)
    (hcover : B1 * B2 >= r)
    (hW1 : W1 >= B1)
    (hW2 : W2 >= B2)
    (hW : W2D >= W1 + W2)
    (hm1 : m >= 1)
    (hm2 : m <= 2)
    (h_eff_cover : m * R_eff >= r)
    (h_eff : W_eq ^ 2 >= R_eff)
    (hHasse : t ^ 2 <= 4 * p)
    (hDmin : 0 <= D_min)
    (hDle : D_min <= 4 * p - t ^ 2)
    (hv : v ≠ 0) :
    (W1 * W2 >= r ∧ W2D ^ 2 >= 4 * r ∧ m * W_eq ^ 2 >= r) ∧
      (4 * (u ^ 2 + u * v * t + v ^ 2 * p) =
          (2 * u + v * t) ^ 2 + v ^ 2 * (4 * p - t ^ 2) ∧
        4 * (u ^ 2 + u * v * t + v ^ 2 * p) >= 4 * p - t ^ 2 ∧
        4 * (u ^ 2 + u * v * t + v ^ 2 * p) >= D_min) ∧
      (2 * W_eq ^ 2 >= r ∧ (m = 1 -> W_eq ^ 2 >= r)) := by
  have h1 := H1 r m B1 B2 W1 W2 W2D R_eff W_eq
    hcover hW1 hW2 hW hm1 h_eff_cover h_eff
  have h2 := H2 p t u v D_min hHasse hDmin hDle hv
  have hquot : m * W_eq ^ 2 >= r := h1.2.2
  have h3 := H3 r m W_eq hm1 hm2 hquot
  exact ⟨h1, h2, h3⟩

end R1133
end ECDLP
