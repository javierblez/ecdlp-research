import Mathlib.Tactic

namespace ECDLP
namespace R10714

/-! # G6 orbit fiber theorem `u = x^3` and collision scalar relation

Setting: prime $p\equiv1\pmod3$, $p>3$, $b\ne0$, curve
$E_b/\mathbb{F}_p : y^2=x^3+b$, and $\beta\in\mathbb{F}_p$ with
$\beta^2+\beta+1=0$. The order-3 automorphism is
$\phi(x,y)=(\beta x,y)$ and $G_6=\langle-1,\phi\rangle$.

For nonidentity affine points $X_1=(x_1,y_1)$ and $X_2=(x_2,y_2)$ on $E_b$
with $x_1\ne0$, $x_2\ne0$, we prove
  $x_1^3=x_2^3 \iff X_2 = \pm\phi^k(X_1)$ for some $k\in\{0,1,2\}$,
where the right side is the six-point orbit predicate `InG6Orbit`.

We also formalize the resulting DP collision scalar relation in the cyclic
prime-order subgroup: if $X_i=[a_i]P+[b_i]Q$ with $Q=[n]P$ and
$X_2=sX_1$ for a $G_6$ unit scalar $s\in\{\pm1,\pm\lambda,\pm\lambda^2\}$,
then $(a_2-sa_1)+(b_2-sb_1)n=0\pmod r$.
-/

section OrbitFiber

variable {p : ℕ} [Fact p.Prime]

/-- The six-point $G_6$ orbit predicate on coordinates:
`(x2,y2) = (± β^k x1, ± y1)` with coordinated signs (`x2=β^k x1` for
some $k\in\{0,1,2\}$ and `y2=±y1`). -/
def InG6Orbit (β x1 y1 x2 y2 : ZMod p) : Prop :=
  (x2 = x1 ∨ x2 = β * x1 ∨ x2 = β ^ 2 * x1) ∧
    (y2 = y1 ∨ y2 = -y1)

/-- `x1^3 = x2^3` fiber characterization on $E_b: y^2=x^3+b$ for points with
nonzero $x$-coordinates, when $\beta^2+\beta+1=0$. -/
theorem orbit_fiber_theorem (β b x1 y1 x2 y2 : ZMod p)
    (hβ : β ^ 2 + β + 1 = 0)
    (h1 : y1 ^ 2 = x1 ^ 3 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + b)
    (_hx1 : x1 ≠ 0) (_hx2 : x2 ≠ 0) :
    x1 ^ 3 = x2 ^ 3 ↔ InG6Orbit β x1 y1 x2 y2 := by
  have hβ3 : β ^ 3 = 1 := by
    have hEq : β ^ 3 - 1 = (β - 1) * (β ^ 2 + β + 1) := by ring
    have hzero : β ^ 3 - 1 = 0 := by
      rw [hEq, hβ, mul_zero]
    exact sub_eq_zero.mp hzero
  constructor
  · -- Forward direction: cube equality forces the x-coordinate into the
    -- β-power orbit, and the curve equation forces y2 = ± y1.
    intro hcube
    have hsum : 1 + β + β ^ 2 = 0 := by
      linear_combination hβ
    have hpair : β + β ^ 2 + β ^ 3 = 0 := by
      have : β + β ^ 2 + β ^ 3 = (β ^ 2 + β + 1) + (β ^ 3 - 1) := by ring
      rw [this, hβ, hβ3, sub_self, add_zero]
    have hfactor :
        (x2 - x1) * (x2 - β * x1) * (x2 - β ^ 2 * x1) =
          x2 ^ 3 - x1 ^ 3 := by
      calc
        (x2 - x1) * (x2 - β * x1) * (x2 - β ^ 2 * x1)
            = x2 ^ 3 - x2 ^ 2 * x1 * (1 + β + β ^ 2) +
                x2 * x1 ^ 2 * (β + β ^ 2 + β ^ 3) -
                x1 ^ 3 * β ^ 3 := by ring
        _ = x2 ^ 3 - x1 ^ 3 := by rw [hsum, hpair, hβ3]; ring
    have hprod0 : (x2 - x1) * (x2 - β * x1) * (x2 - β ^ 2 * x1) = 0 := by
      rw [hfactor]
      rw [← hcube, sub_self]
    have hxorbit : x2 = x1 ∨ x2 = β * x1 ∨ x2 = β ^ 2 * x1 := by
      rcases mul_eq_zero.mp hprod0 with hA | hC
      · rcases mul_eq_zero.mp hA with hx | hx
        · left; exact sub_eq_zero.mp hx
        · right; left; exact sub_eq_zero.mp hx
      · right; right; exact sub_eq_zero.mp hC
    have hy2eq : y2 ^ 2 = y1 ^ 2 := by
      rw [h2, h1, hcube]
    have hyprod : (y2 - y1) * (y2 + y1) = 0 := by
      have : (y2 - y1) * (y2 + y1) = y2 ^ 2 - y1 ^ 2 := by ring
      rw [this, hy2eq, sub_self]
    have hyorbit : y2 = y1 ∨ y2 = -y1 := by
      rcases mul_eq_zero.mp hyprod with hy | hy
      · left
        have : y2 - y1 = 0 := hy
        exact sub_eq_zero.mp this
      · right
        have : y2 + y1 = 0 := hy
        exact eq_neg_of_add_eq_zero_left this
    exact ⟨hxorbit, hyorbit⟩
  · -- Backward direction: any β^k multiple has the same cube, since β^3=1.
    rintro ⟨hxorbit, _hyorbit⟩
    rcases hxorbit with hx | hx | hx
    · rw [← hx]
    · rw [hx]
      have hβ3' : (β * x1) ^ 3 = x1 ^ 3 := by
        calc
          (β * x1) ^ 3 = β ^ 3 * x1 ^ 3 := by ring
          _ = x1 ^ 3 := by rw [hβ3, one_mul]
      exact hβ3'.symm
    · rw [hx]
      have hβ6 : (β ^ 2) ^ 3 = 1 := by
        calc
          (β ^ 2) ^ 3 = (β ^ 3) ^ 2 := by ring
          _ = 1 := by rw [hβ3, one_pow]
      calc
        x1 ^ 3 = 1 * x1 ^ 3 := by ring
        _ = (β ^ 2) ^ 3 * x1 ^ 3 := by rw [hβ6]
        _ = (β ^ 2 * x1) ^ 3 := by ring

end OrbitFiber

/-- Collision scalar relation in the cyclic prime-order subgroup (identified
with `ZMod r` via `P ↔ 1`): from `X2 = s X1` where
`s` is one of the six `G6` unit scalars `±1, ±λ, ±λ^2` and
`X_i = [a_i]P + [b_i]Q`, `Q=[n]P`, derive
`(a2 - s*a1) + (b2 - s*b1)*n = 0 mod r`. -/
theorem collision_relation (r : ℕ) [Fact (Nat.Prime r)]
    (a1 b1 a2 b2 n s lam : ZMod r)
    (_hlam : lam ^ 2 + lam + 1 = 0)
    (_hs : s = 1 ∨ s = -1 ∨ s = lam ∨ s = -lam ∨
      s = lam ^ 2 ∨ s = -lam ^ 2)
    (horbit : a2 + b2 * n = s * (a1 + b1 * n)) :
    (a2 - s * a1) + (b2 - s * b1) * n = 0 := by
  linear_combination horbit

/-- `main` package theorem bundling the orbit fiber and collision relation. -/
theorem main (p : ℕ) [Fact p.Prime]
    (β b x1 y1 x2 y2 : ZMod p)
    (hβ : β ^ 2 + β + 1 = 0)
    (h1 : y1 ^ 2 = x1 ^ 3 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + b)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) :
    x1 ^ 3 = x2 ^ 3 ↔ InG6Orbit β x1 y1 x2 y2 :=
  orbit_fiber_theorem β b x1 y1 x2 y2 hβ h1 h2 hx1 hx2

end R10714
end ECDLP
