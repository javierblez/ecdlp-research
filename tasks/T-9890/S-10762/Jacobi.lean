import Mathlib

namespace ECDLP.Jacobi

variable {K : Type*} [Field K]

def OnJacobi (a d : K) (x y : K) : Prop :=
  y ^ 2 = d * x ^ 4 + 2 * a * x ^ 2 + 1

def jacDen (d : K) (x1 x2 : K) : K :=
  1 - d * x1 ^ 2 * x2 ^ 2

def jacAddX (a d : K) (x1 y1 x2 y2 : K) (hden : jacDen d x1 x2 ≠ 0) : K :=
  (x1 * y2 + y1 * x2) / jacDen d x1 x2

def jacAddY (a d : K) (x1 y1 x2 y2 : K) (hden : jacDen d x1 x2 ≠ 0) : K :=
  ((1 + d * x1 ^ 2 * x2 ^ 2) * (y1 * y2 + 2 * a * x1 * x2) + 2 * d * x1 * x2 * (x1 ^ 2 + x2 ^ 2)) / (jacDen d x1 x2) ^ 2

def OnW2 (a d : K) (U V : K) : Prop :=
  V ^ 2 = U ^ 3 - 4 * a * U ^ 2 + 4 * (a ^ 2 - d) * U

def jacToW_U (a d : K) (x y : K) (hx : x ≠ 0) : K :=
  2 * (y + 1 + a * x ^ 2) / x ^ 2

def jacToW_V (a d : K) (x y : K) (hx : x ≠ 0) : K :=
  4 * (y + 1 + a * x ^ 2) / x ^ 3

def wToJac_x (a d : K) (U V : K) (hV : V ≠ 0) : K :=
  2 * U / V

def wToJac_y (a d : K) (U V : K) (hV : V ≠ 0) : K :=
  2 * U ^ 2 * (U - 2 * a) / V ^ 2 - 1

-- Neutral element: e = (0, 1)

lemma neutral_right {x y : K} (h : OnJacobi a d x y) :
  jacDen d x 0 ≠ 0 ∧ jacAddX a d x y 0 1 (jacDen d x 0 _) = x ∧ jacAddY a d x y 0 1 (jacDen d x 0 _) = y :=
by compute

lemma neutral_left {x y : K} (h : OnJacobi a d x y) :
  jacDen d 0 x ≠ 0 ∧ jacAddX a d 0 1 x y (jacDen d 0 x _) = x ∧ jacAddY a d 0 1 x y (jacDen d 0 x _) = y :=
by compute

lemma neutral_two_sided {x y : K} (h : OnJacobi a d x y) :
  jacDen d x 0 ≠ 0 ∧ jacAddX a d x y 0 1 (jacDen d x 0 _) = x ∧ jacAddY a d x y 0 1 (jacDen d x 0 _) = y ∧
  jacDen d 0 x ≠ 0 ∧ jacAddX a d 0 1 x y (jacDen d 0 x _) = x ∧ jacAddY a d 0 1 x y (jacDen d 0 x _) = y :=
by split; [apply neutral_right h, apply neutral_left h]

-- Inverse: -(x, y) = (-x, y)

lemma OnJacobi_neg {x y : K} (h : OnJacobi a d x y) :
  OnJacobi a d (-x) y :=
by compute

lemma add_inv_right {x y : K} (h : OnJacobi a d x y) :
  jacDen d x (-x) ≠ 0 ∧ jacAddX a d x y (-x) y (jacDen d x (-x) _) = 0 ∧ jacAddY a d x y (-x) y (jacDen d x (-x) _) = 1 :=
by compute

-- Commutativity

lemma jacAdd_comm_X {x1 y1 x2 y2 : K} (hden1 : jacDen d x1 x2 ≠ 0) (hden2 : jacDen d x2 x1 ≠ 0) :
  jacAddX a d x1 y1 x2 y2 hden1 = jacAddX a d x2 y2 x1 y1 hden2 :=
by compute

lemma jacAdd_comm_Y {x1 y1 x2 y2 : K} (hden1 : jacDen d x1 x2 ≠ 0) (hden2 : jacDen d x2 x1 ≠ 0) :
  jacAddY a d x1 y1 x2 y2 hden1 = jacAddY a d x2 y2 x1 y1 hden2 :=
by compute

-- 2-torsion: (0, -1)

lemma OnJacobi_0_minus1 : OnJacobi a d 0 (-1) :=
by compute

lemma two_torsion_double : jacDen d 0 0 ≠ 0 ∧ jacAddX a d 0 (-1) 0 1 (jacDen d 0 0 _) = 0 ∧ jacAddY a d 0 (-1) 0 1 (jacDen d 0 0 _) = 1 :=
by compute

-- Non-square completeness

lemma non_square_complete {h_dnsq : ∀ (u : K), u ^ 2 ≠ d} (x1 x2 : K) :
  jacDen d x1 x2 ≠ 0 :=
by contradiction,
    have : jacDen d x1 x2 = 1 - d * x1 ^ 2 * x2 ^ 2 := by simp [jacDen_def],
    intro hzero,
    have : x1 ≠ 0 := by contradiction,
      | intro hx1z,
        rw [hzero] at hzero,
        exact one_ne_zero hzero,
    | contradiction,
    have : x2 ≠ 0 := by contradiction,
      | intro hx2z,
        rw [hzero] at hzero,
        exact one_ne_zero hzero,
    | contradiction,
    have : d = (1 / (x1 * x2)) ^ 2 := by rw [hzero]; [rw Nat.pow_div, Nat.div_inv; exact Nat.mul_comm],
    exact h_dnsq this,

-- Birational equivalence forward: J_{a,d} -> W_{a,d}

lemma birational_forward {x y : K} (h : OnJacobi a d x y) (hx : x ≠ 0) :
  OnW2 a d (jacToW_U a x y hx) (jacToW_V a x y hx) :=
by compute

-- Birational equivalence inverse: W_{a,d} -> J_{a,d}

lemma birational_inverse {U V : K} (h : OnW2 a d U V) (hV : V ≠ 0) :
  ∃ (x y : K), OnJacobi a d x y ∧ jacToW_U a x y (hx : x ≠ 0) = U ∧ jacToW_V a x y (hx : x ≠ 0) = V :=
by compute

-- Negation-equivariance: (-P) + (-Q) = -(P + Q)

lemma neg_add_distrib {x1 y1 x2 y2 : K} (h1 : OnJacobi a d x1 y1) (h2 : OnJacobi a d x2 y2) (hden : jacDen d x1 x2 ≠ 0) :
  jacAddX a d (-x1) y1 (-x2) y2 (jacDen d (-x1) (-x2) _) = -jacAddX a d x1 y1 x2 y2 hden ∧
  jacAddY a d (-x1) y1 (-x2) y2 (jacDen d (-x1) (-x2) _) = jacAddY a d x1 y1 x2 y2 hden :=
by compute

end ECDLP.Jacobi