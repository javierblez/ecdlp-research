import Mathlib

namespace ECDLP.R326

theorem H2 (m1 m2 x y : Int) (h : IsCoprime m1 m2)
    (h1 : m1 ∣ x - y) (h2 : m2 ∣ x - y) : (m1 * m2) ∣ x - y := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  exact ⟨a * v + b * u, by linear_combination (a * m1) * hv + (b * m2) * hu - (x - y) * hab⟩

end ECDLP.R326
