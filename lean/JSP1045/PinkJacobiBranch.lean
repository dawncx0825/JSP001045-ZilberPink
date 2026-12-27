import JSP1045.PinkJacobiData
import JSP1045.PinkPolarRepresentatives

/-! Extend a branch on the reductive quotient over all mixed fibres. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink AG Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups QGrp Hodge Analytic
open Exponential.Siegel ThetaSpace Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets

namespace JacobiData
variable {m : PointedDomain} (a : JacobiData m) (B : Branch a.base)
local instance : BasisBounds.{0} := Jacobi.reductionBases

theorem compact (K : m.Level)
    (inv : ∀ g ∈ m.Gamma K, ∀ x, a.eval B (m.act g x) = a.eval B x)
    (C : Set (a.target B)) (hc : IsCompact C) :
    ∃ L : Set m.dom, IsCompact L ∧ ∀ x, a.eval B x ∈ C →
      ∃ g ∈ m.Gamma K, m.act g x ∈ L := by
  obtain ⟨S,hs,b⟩ := B.lift_base a.pure K (hc.image continuous_fst)
  let T := {x : m.dom | a.q.onDom x ∈ S ∧ a.eval B x ∈ C}
  have e (g) (hg : g ∈ m.Gamma K) (x) (hx : x ∈ T)
      (u : a.q.onDom (m.act g x) = a.q.onDom x) : m.act g x ∈ T :=
    ⟨u.symm ▸ hx.1,(inv g hg x).symm ▸ hx.2⟩
  have d (W : Set a.p.V) (hw : IsCompact W) : ∃ R : ℝ, ∀ x ∈ T, a.O.middle a.p x ∈ W →
      ∀ i j, |(a.O.center x i j).im| ≤ R := by
    obtain ⟨R,r⟩ := a.O.center_bound a.D a.G a.pure hs hw (hc.image continuous_snd)
    exact ⟨R,fun x hx h => r _ hx.1 h ⟨_,hx.2,rfl⟩⟩
  obtain ⟨L,hl,w⟩ := a.O.vertical_representatives a.p a.pure K hs T (fun _ h => h.1) e d
  refine ⟨L,hl,fun x hx => ?_⟩
  obtain ⟨g,hg,u⟩ := b x ⟨_,hx,rfl⟩
  obtain ⟨h,hh,-,v⟩ := w (m.act g x) ⟨u,(inv g hg x).symm ▸ hx⟩
  exact ⟨h*g,mul_mem hh hg,by rwa [act_mul (m.Gamma_moves K hh) (m.Gamma_moves K hg)]⟩

def branch : Branch m where
  level := (a.level B).choose
  Y := a.target B
  smooth := a.smooth B
  qp := a.qp B
  f := a.eval B
  imm := a.imm B
  inv := (a.level B).choose_spec
  compact := a.compact B _ (a.level B).choose_spec

end JacobiData

abbrev PureBranches := ∀ m : PointedDomain, m.P.Red → Branch m

def extendBranches (a : ∀ m, JacobiData m) (P : PureBranches) : Branches :=
  fun m => (a m).branch (P _ (a m).red)

theorem branches_iff_pure : Nonempty Branches ↔ Nonempty PureBranches :=
  ⟨fun ⟨B⟩ => ⟨fun m _ => B m⟩,fun ⟨P⟩ =>
    ⟨extendBranches (fun m => (jacobi_data m).some) P⟩⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.JacobiData.compact
#print axioms JSP1045.PinkBridge.JacobiData.branch
#print axioms JSP1045.PinkBridge.branches_iff_pure
