import JSP1045.PinkPolarOrigin
import JSP1045.PinkPolarSiegel

/-! The actual affine action in rationally split middle and central
coordinates. Its cross-term is the difference of the two polarizations. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PolarOrigin
variable {m : PointedDomain} (O : PolarOrigin m) (p : Middle m)

def translation (g : m.P) := p.π (O.Δ g)
def centralShift (g : m.P) := (depth O.θ (O.Δ g)).val

theorem rational {g : m.P} (hg : g ∈ m.P.pts ℚ) :
    IsRationalPoint ℚ (O.translation p g) ∧ IsRationalPoint ℚ (O.centralShift g) := by
  have eq (σ) : m.P.lieGal σ (O.Δ g) = O.Δ g := by
    rw [Δ,map_sub,lieGal_ad,O.rat,mem_pts_iff.mp hg σ (.rat _)]
  constructor
  · intro σ _
    exact (p.π_gal σ _).symm.trans (congrArg p.π (eq σ))
  · intro σ _
    exact (congrArg Subtype.val (depth_gal σ (O.rat σ) (O.Δ g))).symm.trans
      (congrArg (fun X => (depth O.θ X).val) (eq σ))

theorem move_middle {g} (hg : g ∈ m.moves) (x : m.dom) :
    O.middle p (m.act g x) = O.translation p g + (p.rep.rep g).val *ᵥ O.middle p x := by
  rw [middle,O.move_t hg,map_add,p.π_ad _ (O.gap x),stdOp_eq]; rfl

variable {p} (A : PolarFamily p)

theorem move_center {g} (hg : g ∈ polarMoves m) (x : m.dom) :
    O.center (m.act g x) = O.centralShift g + O.center x +
      A.pairing (O.translation p g) ((p.rep.rep g).val *ᵥ O.middle p x) := by
  have gt : depth (m.P.ad g O.θ) (m.P.ad g (O.t x)) = depth O.θ (O.t x) := by
    rw [depth_eq,← ad_bracket,← map_add,← map_neg]
    exact hg.2.2 _ (O.euler.depth_w (O.gap x))
  have eq : depth O.θ (O.t (m.act g x)) =
      depth O.θ (O.Δ g) + depth O.θ (O.t x) + ⁅O.Δ g,m.P.ad g (O.t x)⁆ := by
    rw [O.move_t hg.1,map_add,depth_shift O.θ (m.P.ad g O.θ) (m.P.ad g (O.t x)),gt]
    rw [add_comm ⁅_,_⁆,← add_assoc]
  have gh : (p.rep.rep g).val *ᵥ O.middle p x = p.π (m.P.ad g (O.t x)) := by
    rw [p.π_ad _ (O.gap x),stdOp_eq]; rfl
  rw [gh,translation,A.pairing_eq (O.Δ_mem _) ((p.normal.ad_skin ..).mpr (O.gap x))]
  exact congrArg Subtype.val eq

theorem move_cell {g} (hg : g ∈ polarMoves m) (x : m.dom) (i j : m.P.n) :
    O.center (m.act g x) i j =
      O.centralShift g i j + O.center x i j +
      (riff (A.form (some (i,j))) (O.translation p g) ((p.rep.rep g).val *ᵥ O.middle p x) -
        riff (A.form none) (O.translation p g) ((p.rep.rep g).val *ᵥ O.middle p x)) := by
  rw [O.move_center A hg]; rfl

variable (p) in
theorem finite_over_reductive {R : QGrp} {q : m.P.Hom R} (hq : q.RQ)
    (z : Hodge R × p.V × m.P.Mat) :
    {x : m.dom | ((m.h x).map q, O.middle p x, O.center x) = z}.Finite := by
  let S := {x : m.dom | ((m.h x).map q, O.middle p x, O.center x) = z}
  change S.Finite
  rcases S.eq_empty_or_nonempty with e | ⟨y,hy⟩
  · exact e.symm ▸ Set.finite_empty
  refine ((m.D.finite (m.h y)).preimage
    (Subtype.val_injective (p := fun x => x ∈ connectedComponent m.p)).injOn).subset ?_
  intro x hx
  have e := Prod.mk.inj (Eq.trans hx (Eq.symm hy))
  exact O.separates p hq e.1 (Prod.mk.inj e.2).1 (Prod.mk.inj e.2).2

end PolarOrigin
#print axioms PolarOrigin.move_cell
#print axioms PolarOrigin.rational
#print axioms PolarOrigin.finite_over_reductive
end JSP1045.PinkBridge
