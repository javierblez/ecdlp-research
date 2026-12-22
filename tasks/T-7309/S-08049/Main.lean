import Mathlib

namespace ECDLP
namespace R322

theorem product_law (p x y dx dy : Int) (e : Nat) :
    (x^e + p*dx)*(y^e + p*dy) =
      (x*y)^e + p*(x^e*dy + y^e*dx + p*dx*dy) := by
  rw [mul_pow]
  ring

theorem delta_law (p x y dx dy : Int) (e : Nat)
    (hx : p * dx = x - x^e) (hy : p * dy = y - y^e) :
    x*y - (x*y)^e = p*(x^e*dy + y^e*dx + p*dx*dy) := by
  have h1 : (x^e + p*dx)*(y^e + p*dy) =
      (x*y)^e + p*(x^e*dy + y^e*dx + p*dx*dy) :=
    product_law p x y dx dy e
  have hx' : x^e + p*dx = x := by rw [hx]; ring
  have hy' : y^e + p*dy = y := by rw [hy]; ring
  have h2 : x*y = (x*y)^e + p*(x^e*dy + y^e*dx + p*dx*dy) := by
    rw [← h1, hx', hy']
  nth_rewrite 1 [h2]
  ring

theorem H1 (p x y dx dy : Int) (e : Nat) :
    (x^e + p*dx)*(y^e + p*dy) =
      (x*y)^e + p*(x^e*dy + y^e*dx + p*dx*dy) ∧
    (p * dx = x - x^e → p * dy = y - y^e →
      x*y - (x*y)^e = p*(x^e*dy + y^e*dx + p*dx*dy)) := by
  constructor
  · exact product_law p x y dx dy e
  · intro hx hy
    exact delta_law p x y dx dy e hx hy

end R322
end ECDLP
