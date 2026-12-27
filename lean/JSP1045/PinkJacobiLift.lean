import JSP1045.PinkBranches
import JSP1045.PinkPureAction
import OAI.AlgebraicGeometry.ZilberPink.Pink.Levi
import OAI.NumberTheory.Transcendence.Groups.Arith.Bounded

/-! A Levi splitting lifts a finite-index subgroup of the arithmetic
stabilizer of the pure quotient at any prescribed level. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink AG Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Analytic Set
variable {m n : PointedDomain} {q : m.Hom n}

theorem virtual_lift (σ : n.P.Hom m.P) (J : n.Level) (K : m.Level) :
    VLe (n.Gamma J) ((m.Gamma K).comap σ.hom) :=
  (VLe.map_iff σ.hom).mp (((n.peak_arithmetic J).vle_map n.P.rational σ.regular
    σ.rationalOn_rep).trans (m.peak_arithmetic K).commensurable.vle')

theorem Branch.lift_base (B : Branch n) (hq : q.φ.RQ) (K : m.Level)
    {C : Set B.Y} (hc : IsCompact C) :
    ∃ S : Set n.dom, IsCompact S ∧ ∀ x, B.f (q.onDom x) ∈ C →
      ∃ g ∈ m.Gamma K, q.onDom (m.act g x) ∈ S := by
  obtain ⟨L,l⟩ := m.P.levi
  obtain ⟨k,-,e⟩ := (q.φ.comp L.inc).inverse (QGrp.QSub.Levi.iso l hq)
  let σ := L.inc.comp k
  have right (a : n.P) : q.φ (σ a) = a := e a
  let H := n.Gamma B.level
  let I := H ⧸ ((m.Gamma K).comap σ.hom).subgroupOf H
  have : Finite I := (virtual_lift σ B.level K).finite
  obtain ⟨T,ht,t⟩ := B.compact C hc
  refine ⟨⋃ i : I, n.act i.out.val⁻¹ '' T, isCompact_iUnion fun i =>
    ht.image (continuous_iff_continuousAt.mpr fun y => (n.hol_act _ y).continuousAt),?_⟩
  intro x hx
  obtain ⟨a,ha,h⟩ := t _ hx
  let i : I := (⟨a,ha⟩ : H)
  have hg : σ (i.out.val⁻¹ * a) ∈ m.Gamma K :=
    show i.out⁻¹ * (⟨a,ha⟩ : H) ∈ ((m.Gamma K).comap σ.hom).subgroupOf H from
      QuotientGroup.eq.mp i.out_eq
  refine ⟨_,hg, mem_iUnion.mpr ⟨i,_,h,?_⟩⟩
  rw [q.act (m.Gamma_moves K hg),right,
    act_mul (inv_mem (n.Gamma_moves B.level i.out.property)) (n.Gamma_moves B.level ha)]

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.Branch.lift_base
