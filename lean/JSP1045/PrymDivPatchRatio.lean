import JSP1045.PrymDivSquare
import JSP1045.PrymNode

/-! The regular ratios on the overlap where the original section
is nonzero. They use the same discontinuous local frames as the
double-cover construction. -/
noncomputable section
set_option maxHeartbeats 210000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function
open OAI.NumberTheory.Transcendence LineBundle

variable {X Y : Scheme.{0}} {L : X.Line} {s h t v : X.Raw} {p : Y ⟶ X} {y : Y.Raw}

def recip (s : X.Raw) : X.Raw := ((LineBundle.unitize s)⁻¹).val
def ratio (s h : X.Raw) : X.Raw := (recip s)^2 * h
def rootRatio (p : Y ⟶ X) (s : X.Raw) (y : Y.Raw) : Y.Raw := p.rawMap (recip s) * y

theorem recip_eq {x : X} (hs : IsUnit (s x)) : s x * recip s x = 1 := by
  have a := congrFun (Units.mul_inv (LineBundle.unitize s)) x
  rw [Pi.mul_apply,LineBundle.unitize_apply hs] at a
  exact a

theorem ratio_regular (hs : L.Reg s) (hh : (L^2).Reg h)
    {x : X} (u : IsUnit (s x)) : X.𝒪.RegAt x (ratio s h) := by
  have hi : (L⁻¹).RegAt x (recip s) := ((hs x).unitize u).inv
  have q := (hi.pow 2).mul (hh x)
  rw [inv_pow,inv_mul_cancel] at q
  exact q

theorem root_regular (hs : L.Reg s) (hy : (p.lineMap L).Reg y)
    {z : Y} (u : IsUnit (s (p z))) : Y.𝒪.RegAt z (rootRatio p s y) := by
  have hi : (L⁻¹).RegAt (p z) (recip s) := ((hs _).unitize u).inv
  have q := (p.map𝒪.regAt_lineMap (x := z) hi).mul (hy z)
  change (p.lineMap (L⁻¹) * p.lineMap L).RegAt z (rootRatio p s y) at q
  rw [map_inv,inv_mul_cancel] at q
  exact q

theorem root_ratio_eq (r : Root L (Node.disc s h t v) p y) {z : Y}
    (u : IsUnit (s (p z))) :
    p.mapOs z (1 - t (p z) * ratio s h (p z) - (t (p z))^2 * ratio s v (p z)) =
        (rootRatio p s y z)^2 ∧ y z = p.mapOs z (s (p z)) * rootRatio p s y z := by
  let x := p z
  let φ := p.mapOs z
  have ey : y z ^ 2 = φ (s x ^ 2 - t x * h x - t x ^ 2 * v x) := congrFun r.sq z
  have ex : s x * recip s x = 1 := recip_eq u
  change φ (1 - t x * (recip s x ^ 2 * h x) - t x ^ 2 * (recip s x ^ 2 * v x)) =
      (φ (recip s x) * y z)^2 ∧ y z = φ (s x) * (φ (recip s x) * y z)
  constructor
  · rw [mul_pow,ey,← map_pow,← map_mul]
    apply congrArg φ
    linear_combination -(s x * recip s x + 1) * ex
  · rw [← mul_assoc,← map_mul,ex,map_one,one_mul]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.ratio_regular
#print axioms JSP1045.Prym.Graph.root_regular
#print axioms JSP1045.Prym.Graph.root_ratio_eq
