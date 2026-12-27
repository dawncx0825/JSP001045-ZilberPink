import JSP1045.PinkGrowthReal
import OAI.AlgebraicGeometry.ZilberPink.Pink.RealApproximation

/-! The subgroup acting by a common scalar on a set of rational Lie
vectors. The defining equations compare entries of conjugation. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups Set Matrix
open JSP1045.PinkGrowth

variable {G : QGrp} (V : Set (RealLie G))

def scalarGroup : Subgroup (GL G.n ℂ) where
  carrier := {u | ∃ g : G, g.val = u ∧ ∃ r : ℂ, r ≠ 0 ∧ ∀ v ∈ V, G.ad g v.val = r • v.val}
  one_mem' := ⟨1,rfl,1,one_ne_zero,fun _ _ => by rw [map_one,Module.End.one_apply,one_smul]⟩
  mul_mem' := by
    rintro _ _ ⟨g,rfl,r,n,h⟩ ⟨k,rfl,t,q,s⟩
    refine ⟨g*k,rfl,t*r,mul_ne_zero q n,fun v hv => ?_⟩
    rw [map_mul,Module.End.mul_apply,s v hv,map_smul,h v hv,mul_smul]
  inv_mem' := by
    rintro _ ⟨g,rfl,r,n,h⟩
    refine ⟨g⁻¹,rfl,r⁻¹,inv_ne_zero n,fun v hv => ?_⟩
    calc
      _ = r⁻¹ • G.ad g⁻¹ (r • v.val) := by rw [map_smul,inv_smul_smul₀ n]
      _ = _ := by rw [← h v hv,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,
        Module.End.one_apply]

def actionEntry (v : RealLie G) (g : GL G.n ℂ) := g.val * v.val.val * (g⁻¹).val

lemma action_reg (v : RealLie G) : Regular (actionEntry v) :=
  (regular_units_val.mul regular_const).mul regular_id.inv.units_val

def factorEntry (x : RealLie G) (i j : G.n) (g : GL G.n ℂ) :=
  actionEntry x g i j * (x.val.val i j)⁻¹

lemma factor_value {x : RealLie G} {i j : G.n} (n : x.val.val i j ≠ 0)
    {g : G} {r : ℂ} (h : G.ad g x.val = r • x.val) : factorEntry x i j g.val = r := by
  have e := congrArg Subtype.val h
  rw [G.ad_val] at e
  change G.mat g * x.val.val * G.mat g⁻¹ = r • x.val.val at e
  change (G.mat g * x.val.val * G.mat g⁻¹) i j * _ = _
  rw [e,Matrix.smul_apply,smul_eq_mul,mul_inv_cancel_right₀ n]

lemma scalar_closed {x : RealLie G} (hx : x ∈ V) {i j : G.n} (n : x.val.val i j ≠ 0) :
    ZClosed (scalarGroup V : Set (GL G.n ℂ)) := by
  let f := factorEntry x i j
  have r : Regular f := ((action_reg x).matrix_apply i j).mul regular_const
  let E := ⋂ v : V, ⋂ k, ⋂ l, {g : GL G.n ℂ |
    actionEntry v.val g k l = f g * v.val.val.val k l}
  have c : ZClosed E := zClosed_iInter fun v => zClosed_iInter fun k => zClosed_iInter fun l =>
    ((action_reg v.val).matrix_apply k l).zClosed_eq (r.mul regular_const)
  suffices (scalarGroup V : Set (GL G.n ℂ)) = (G.sub : Set _) ∩ E by
    rw [this]; exact G.closed.inter c
  ext u
  constructor
  · rintro ⟨g,rfl,a,_,h⟩
    refine ⟨g.property,mem_iInter.mpr fun v => mem_iInter.mpr fun k =>
      mem_iInter.mpr fun l => ?_⟩
    change actionEntry v.val g.val k l = factorEntry x i j g.val * _
    rw [factor_value n (h x hx)]
    have e := congrArg Subtype.val (h _ v.property)
    rw [G.ad_val] at e
    exact congrArg (fun X : G.Mat => X k l) e
  rintro ⟨hu,e⟩
  let g : G := ⟨u,hu⟩
  have h (v) (hv : v ∈ V) : G.ad g v.val = f u • v.val := by
    apply Subtype.ext
    rw [G.ad_val]
    exact Matrix.ext fun k l => mem_iInter.mp (mem_iInter.mp (mem_iInter.mp e ⟨v,hv⟩) k) l
  refine ⟨g,rfl,f u,fun z => ?_,h⟩
  have a := congrArg (G.ad g⁻¹) (h x hx)
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,z,zero_smul,
    map_zero] at a
  exact n (congrArg (fun X : G.lie => X.val i j) a)

def scalarSub {x : RealLie G} (hx : x ∈ V) {i j : G.n} (n : x.val.val i j ≠ 0)
    (rat : ∀ v ∈ V, ∀ σ, G.lieGal σ v.val = v.val) : G.QSub where
  sub := scalarGroup V
  le := by rintro _ ⟨g,rfl,-⟩; exact g.property
  closed := scalar_closed V hx n
  rational := by
    rintro σ _ _ ⟨g,rfl,r,ne,e⟩
    refine ⟨G.gal σ g,rfl,σ r,by simpa,fun v hv => ?_⟩
    have t := congrArg (G.lieGal σ) (e v hv)
    rw [G.lieGal_ad,map_smulₛₗ,rat v hv] at t
    exact t
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.scalarSub
