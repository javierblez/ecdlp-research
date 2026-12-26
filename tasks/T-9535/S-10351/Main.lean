import Mathlib.Tactic

section
variable {K : Type} [Field K]

/-- OnWeier (a, b, x, y) is the affine Weierstrass equation y^2 = x^3 + a*x + b. -/
def OnWeier (a b x y : K) : Prop := y^2 = x^3 + a*x + b

/-- disc (a, b) = -16 * (4 * a^3 + 27 * b^2), the discriminant of y^2 = x^3 + a*x + b. -/
def disc (a b : K) : K := -16 * (4 * a^3 + 27 * b^2)

theorem onWeier_scale (a b x y u : K) (h : OnWeier a b x y) :
    OnWeier (u^4*a) (u^6*b) (u^2*x) (u^3*y) := by
  unfold OnWeier at h
  unfold OnWeier
  calc
    (u^3*y)^2 = u^6 * y^2 := by ring
    _ = u^6 * (x^3 + a*x + b) := by rw [h]
    _ = (u^2*x)^3 + (u^4*a)*(u^2*x) + (u^6*b) := by ring

theorem disc_scale (a b u : K) : disc (u^4*a) (u^6*b) = u^12 * disc (a) (b) := by
  unfold disc
  ring

theorem H1 (a b x y u : K) (h : OnWeier a b x y) :
    (u^3*y)^2 = (u^2*x)^3 + (u^4*a)*(u^2*x) + (u^6*b) ∧
    disc (u^4*a) (u^6*b) = u^12 * disc (a) (b) := by
  have h' := onWeier_scale a b x y u h
  unfold OnWeier at h'
  constructor
  · exact h'
  · exact disc_scale a b u

end
