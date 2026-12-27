import JSP1045.PinkPolarCompact
import JSP1045.PinkPolarImmersion

/-! The horizontal slices are intrinsic and functorial. Descent of a
morphism to the two reductive quotients uses strictness of the weights. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Filter Set Topology
open scoped RealApproximation Matrix.Norms.Operator PointedDomain
attribute [local instance 100] LieRing.ofAssociativeRing
variable {m n r s : PointedDomain}

namespace PolarOrigin
variable (O : PolarOrigin m)

theorem same_T_iff {x y : m.dom} :
    O.T x = O.T y ↔ ∀ a : ℂˣ, m.h x (a,a) = m.h y (a,a) := by
  constructor
  · intro e a
    apply mul_inv_eq_one.mp
    apply O.no_radical_stabilizer x
    · obtain ⟨g,hg,rfl⟩ := warm_transitive x y
      rw [h_act (m.warm_moves hg),_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← mul_assoc,
        ← mul_assoc]
      exact (m.D.varnish x.val).central g a
    · have hy : m.P.ad (m.h y (a,a))⁻¹ (O.T y) = O.T y := by
        calc
          _ = m.P.ad (m.h y (a,a))⁻¹ (m.P.ad (m.h y (a,a)) (O.T y)) := by rw [O.fixed]
          _ = _ := by rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl
      rw [map_mul,Module.End.mul_apply,e,hy,← e,O.fixed]
  · intro e
    apply sub_eq_zero.mp
    have w := sub_mem (O.gap x) (O.gap y)
    rw [sub_sub_sub_cancel_right,← (m.D.varnish x.val).middle] at w
    apply Submodule.disjoint_def.mp ((m.h x).adj.band_disjoint 0) _ _ w
    apply ((m.h x).adj.mem_band ..).mpr
    intro a
    change m.P.ad (m.h x (a,a)) (O.T x - O.T y) = _
    rw [map_sub,O.fixed,e,O.fixed,neg_zero,zpow_zero,one_smul]

theorem same_T_map (R : PolarOrigin r) (f : m.Hom r) {x y : m.dom}
    (e : O.T x = O.T y) : R.T (f.onDom x) = R.T (f.onDom y) := by
  apply R.same_T_iff.mpr
  intro a
  rw [f.hue,f.hue,O.same_T_iff.mp e a]

end PolarOrigin

theorem descend_pure {q : m.Hom n} {t : r.Hom s} (hq : q.φ.RQ) (ht : t.φ.RQ)
    (inj : Function.Injective s.D.h) (f : m.Hom r) :
    ∃ g : n.Hom s, g.φ.comp q.φ = t.φ.comp f.φ ∧
      ∀ x, g.onDom (q.onDom x) = t.onDom (f.onDom x) := by
  have le : f.φ.push m.P.unipRad ≤ r.P.unipRad := by
    rw [(m.D.varnish m.pt.val).strict_W (r.D.varnish (f.onDom m.pt).val) f.φ (f.hue m.pt)]
    exact inf_le_right
  obtain ⟨a,ha⟩ := hq.red_factor (t.φ.comp f.φ) (by
    intro x hx
    exact ((t.φ.comp f.φ).mem_kernel x).mpr ((ht.2 _).mpr (le ((f.φ.mem_push ..).mpr ⟨x,hx,rfl⟩))))
  have hue (x u) : a (n.h (q.onDom x) u) = s.h (t.onDom (f.onDom x)) u := by
    rw [q.hue,t.hue,f.hue]
    exact congrArg (fun b : m.P.Hom s.P => b (m.h x u)) ha
  obtain ⟨g,rfl,-⟩ := PointedDomain.Hom.of_injective a _ _ (hue m.pt) inj
  refine ⟨g,ha,fun x => Subtype.ext (inj (Hodge.ext_fun fun u => ?_))⟩
  exact (g.hue _ _).trans (hue x u)

#print axioms PolarOrigin.same_T_map
#print axioms descend_pure
end JSP1045.PinkBridge
