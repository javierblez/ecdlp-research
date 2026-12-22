import Mathlib.Tactic.NormNum

namespace B44C_1

def twEdCheck (p a d x1 y1 x2 y2 x3 y3 : ℤ) : Prop :=
  let t := d * x1 * x2 * y1 * y2
  (x3 * (1 + t)) % p = (x1 * y2 + y1 * x2) % p ∧
  (y3 * (1 - t)) % p = (y1 * y2 - a * x1 * x2) % p ∧
  (a * x3 ^ 2 + y3 ^ 2) % p = (1 + d * x3 ^ 2 * y3 ^ 2) % p

def pBand : ℤ := 52435875175126190479447740508185965837690552500527637822603658699938581184513
def aBand : ℤ := -5
def dBand : ℤ := 45022363124591815672509500913686876175488063829319466900776701791074614335719
def gxBand : ℤ := 18886178867200960497001835917649091219057080094937609519140440539760939937304
def gyBand : ℤ := 19188667384257783945677642223292697773471335439753913231509108946878080696678
def x2Band : ℤ := 21829743261194590194992413705867576097158323059182896808782966767024601242412
def y2Band : ℤ := 19075870567762384361343718229920461045746972450262741916171739040424605531019
def x3Band : ℤ := 19213755708763254619264831853746015614457568707574289360541474768076689519718
def y3Band : ℤ := 17364390373284516257285034247139577682165868767001357086426373468799918686336
def x4Band : ℤ := 9750030165270825669804718340526217750714550471942743324567662196134356926171
def y4Band : ℤ := 17374475068068392136182018513238520664896609417860070833886908001325858074001

/-- Concrete Ethereum Verkle-Tree `Bandersnatch` (`-5*x^2 + y^2 = 1 + d*x^2*y^2`) `[2]G..[4]G` Cert. -/
theorem bandersnatch_twisted_edwards_234g_cert :
    (171449701953573178309673572579671231137 * dBand) % pBand =
      138827208126141220649022263972958607803 % pBand ∧
    (aBand * gxBand ^ 2 + gyBand ^ 2) % pBand = (1 + dBand * gxBand ^ 2 * gyBand ^ 2) % pBand ∧
    twEdCheck pBand aBand dBand gxBand gyBand gxBand gyBand x2Band y2Band ∧
    twEdCheck pBand aBand dBand gxBand gyBand x2Band y2Band x3Band y3Band ∧
    twEdCheck pBand aBand dBand x2Band y2Band x2Band y2Band x4Band y4Band ∧
    twEdCheck pBand aBand dBand gxBand gyBand x3Band y3Band x4Band y4Band := by
  unfold twEdCheck pBand aBand dBand gxBand gyBand x2Band y2Band x3Band y3Band x4Band y4Band
  norm_num

end B44C_1
