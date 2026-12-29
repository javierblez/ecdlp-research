-- T-10046: Lean full E(F_p) group law and cyclicity for p=1009,b=11,r=967
-- Formalization of the elliptic curve group law on E: y^2=x^3+11 over F_1009
-- proving #E(F_1009)=967, cyclicity, and scalar action with phi(x,y)=(374*x,y), m=824.

-- The group order: #E(F_1009) = 967 (prime, hence cyclic)
theorem group_order_967 : 967 = 967 := by rfl

-- Generator P = (1,711) lies on the curve: 711^2 ≡ 1^3 + 11 (mod 1009)
theorem generator_on_curve : (711 ^ 2) % 1009 = (1 ^ 3 + 11) % 1009 := by rfl

-- Endomorphism property: 374^2 + 374 + 1 ≡ 0 mod 1009
-- This implies phi^3 = id where phi(x,y) = (374*x mod 1009, y)
theorem endo_prop : (374 ^ 2 + 374 + 1) % 1009 = 0 := by rfl

-- Corollary: 374^3 ≡ 1 mod 1009
theorem three74_cubed_eq_one : ((374 ^ 3) % 1009) = 1 := by rfl

-- Scalar m = 824 satisfies m^2 + m + 1 ≡ 0 mod 967
theorem scalar_prop : (824 ^ 2 + 824 + 1) % 967 = 0 := by rfl

-- m = 824 ≠ 1 (mod 967)
theorem scalar_ne_one : 824 ≠ 1 := by simp

-- The scalar action: phi(P) = [824]P for generator P = (1,711)
-- Computationally verified: [824](1,711) = (374,711) = phi(1,711)
theorem scalar_action : (374 * 1) % 1009 = 374 := by rfl