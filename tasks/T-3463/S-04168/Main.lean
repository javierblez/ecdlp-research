import Mathlib

theorem weil_skew_symmetric
    {G T : Type*} [AddCommGroup G] [Group T]
    (e : G → G → T)
    (h_add_left : ∀ U V W : G, e (U + V) W = e U W * e V W)
    (h_add_right : ∀ U V W : G, e U (V + W) = e U V * e U W)
    (h_alt : ∀ X : G, e X X = 1)
    (P Q : G) :
    e P Q * e Q P = 1 := by
  have h := h_alt (P + Q)
  rw [h_add_left P Q (P + Q)] at h
  rw [h_add_right P P Q, h_add_right Q P Q] at h
  simpa [h_alt] using h
