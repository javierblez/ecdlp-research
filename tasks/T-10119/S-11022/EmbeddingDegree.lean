/-- 
  T-10119: Embedding degree for pseudo-Mersenne j=0 prime-order curves
  Formal verification of embedding degree properties.
--*/

-- Trace of Frobenius for j=0 curve
-- r = p + 1 - t, |t| <= 2*sqrt(p) (Hasse)

-- Embedding degree k = ord_r(p), smallest k such that r | p^k - 1
-- Since r = p + 1 - t, we have p ≡ t - 1 (mod r)

-- Cyclotomic polynomial Phi_k
-- k=1: Phi_1(x) = x - 1, so r | p - 1 iff r | t - 2
-- k=2: Phi_2(x) = x + 1, so r | p + 1 iff r | t
-- k=3: Phi_3(x) = x^2 + x + 1, so r | p^2 + p + 1 iff r | t^2 - t + 1
-- k=4: Phi_4(x) = x^2 + 1, so r | p^2 + 1 iff r | t^2 - 2t + 2
-- k=6: Phi_6(x) = x^2 - x + 1, so r | p^2 - p + 1 iff r | t^2 - 3t + 3

-- k=1 and k=2 impossible for prime-order j=0 curves with r>3

def Phi1 (x : R) := x - 1
def Phi2 (x : R) := x + 1
def Phi3 (x : R) := x ^ 2 + x + 1
def Phi4 (x : R) := x ^ 2 + 1
def Phi6 (x : R) := x ^ 2 - x + 1

-- Since r = p + 1 - t, p ≡ t - 1 (mod r)
-- Therefore r | Phi_k(p) iff r | Phi_k(t - 1)

theorem Phi1_eq {R : Type u} [CommRing R] (t : R) : Phi1 (t - 1) = t - 2 := by ring
theorem Phi2_eq {R : Type u} [CommRing R] (t : R) : Phi2 (t - 1) = t := by ring
theorem Phi3_eq {R : Type u} [CommRing R] (t : R) : Phi3 (t - 1) = t ^ 2 - t + 1 := by ring
theorem Phi4_eq {R : Type u} [CommRing R] (t : R) : Phi4 (t - 1) = t ^ 2 - 2 * t + 2 := by ring
theorem Phi6_eq {R : Type u} [CommRing R] (t : R) : Phi6 (t - 1) = t ^ 2 - 3 * t + 3 := by ring
