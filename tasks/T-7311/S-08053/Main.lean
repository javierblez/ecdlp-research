import Mathlib

namespace ECDLP
namespace R322

theorem H1 (p x y dx dy : Int) (e : Nat) :
    (x^e + p*dx)*(y^e + p*dy) =
      (x*y)^e + p*(x^e*dy + y^e*dx + p*dx*dy) ∧
    (p * dx = x - x^e → p * dy = y - y^e →
      x*y - (x*y)^e = p*(x^e*dy + y^e*dx + p*dx*dy)) := by
  constructor
  · rw [mul_pow]
    ring
  · intro hx hy
    have h1 : (x^e + p*dx)*(y^e + p*dy) =
        (x*y)^e + p*(x^e*dy + y^e*dx + p*dx*dy) := by
      rw [mul_pow]
      ring
    have hx' : x^e + p*dx = x := by rw [hx]; ring
    have hy' : y^e + p*dy = y := by rw [hy]; ring
    have h2 : x*y = (x*y)^e + p*(x^e*dy + y^e*dx + p*dx*dy) := by
      rw [← h1, hx', hy']
    nth_rewrite 1 [h2]
    ring

theorem H2 (p r x : Int) (m : Nat) (hcop : IsCoprime p r)
    (hdiv : p^m ∣ r * x) : p^m ∣ x := by
  have hcopm : IsCoprime (p^m) r := hcop.pow_left
  exact hcopm.dvd_of_dvd_mul_left hdiv

theorem H3 (p r c d aP bP aQ bQ k : Int) (m : Nat)
    (hcop : IsCoprime p r) (hbez : c * p^m + d * r = 1)
    (haP : p^m ∣ r * aP) (haQ : p^m ∣ r * aQ) :
    (c * p^m) * aP + (d * r) * aP = aP ∧
    p^m ∣ (((aQ + bQ) - k * (aP + bP)) - (bQ - k * bP)) := by
  constructor
  · calc
      (c * p^m) * aP + (d * r) * aP = (c * p^m + d * r) * aP := by ring
      _ = aP := by rw [hbez]; ring
  · have hmul : p^m ∣ r * (aQ - k * aP) := by
      rcases haQ with ⟨u, hu⟩
      rcases haP with ⟨v, hv⟩
      refine ⟨u - k * v, ?_⟩
      calc
        r * (aQ - k * aP) = r * aQ - k * (r * aP) := by ring
        _ = p^m * u - k * (p^m * v) := by rw [hu, hv]
        _ = p^m * (u - k * v) := by ring
    have hdiff : p^m ∣ aQ - k * aP := H2 p r (aQ - k * aP) m hcop hmul
    have heq : (((aQ + bQ) - k * (aP + bP)) - (bQ - k * bP)) =
        aQ - k * aP := by ring
    rw [heq]
    exact hdiff

theorem main (p r x y dx dy c d aP bP aQ bQ k : Int) (m e : Nat) :
    ((x^e + p*dx)*(y^e + p*dy) =
        (x*y)^e + p*(x^e*dy + y^e*dx + p*dx*dy) ∧
      (p * dx = x - x^e → p * dy = y - y^e →
        x*y - (x*y)^e = p*(x^e*dy + y^e*dx + p*dx*dy))) ∧
    (IsCoprime p r → p^m ∣ r * x → p^m ∣ x) ∧
    (IsCoprime p r → c * p^m + d * r = 1 →
      p^m ∣ r * aP → p^m ∣ r * aQ →
      ((c * p^m) * aP + (d * r) * aP = aP ∧
        p^m ∣ (((aQ + bQ) - k * (aP + bP)) - (bQ - k * bP)))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact H1 p x y dx dy e
  · intro hcop hdiv
    exact H2 p r x m hcop hdiv
  · intro hcop hbez haP haQ
    exact H3 p r c d aP bP aQ bQ k m hcop hbez haP haQ

end R322
end ECDLP
