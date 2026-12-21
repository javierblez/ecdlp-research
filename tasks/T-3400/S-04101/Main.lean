import Mathlib

theorem kangaroo_collision_key {G : Type*} [AddCommGroup G] (P Q T W : G) (k b dT dW : ℤ)
    (hQ : Q = k • P) (hT : T = (b + dT) • P) (hW : W = Q + dW • P) (hTW : T = W) :
    (k - (b + dT - dW)) • P = 0 := by
  have h : (k - (b + dT - dW)) • P = W - T := by
    rw [hW, hT, hQ]
    simp only [sub_smul, add_smul]
    abel
  rw [h, hTW, sub_self]
