import JSP1045.PrymNearActual
import JSP1045.PrymNearWholeChart
import JSP1045.PrymNearSelection
import JSP1045.PrymDivConnected
import JSP1045.PrymActualNodal

/-! The retained nodes form a closed subset of the central locus of
the full double cover. The remaining central boundary consists of nodes. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme Function Set
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Central Near

namespace WholeCover
variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι} (F : WholeCover W u C)

lemma separated : F.curve.X.IsSeparated := by
  rw [Scheme.isSeparated_iff,← Limits.terminal.comp_from F.curve.π]
  infer_instance

lemma flip_inv : Involutive (F.flip.hom.pt (A := ℂ)) := by
  intro x
  rw [← pt.pt_comp,show F.flip.hom ≫ F.flip.hom = 𝟙 _ from F.D.universal.deck_sq,pt.pt_id]

lemma node_fixed {x : F.curve.X.pt ℂ} (hx : Near.time C (F.curve.π.pt x) = 0)
    (df : F.flip.hom.pt x = x) : F.nodalPoint x := by
  have h : (F.flip.hom.pt x).eval F.D.y = -x.eval F.D.y := (F.D.universal.pt_deck x).2
  rw [df,eq_neg_iff_add_eq_zero,← two_mul] at h
  have n := (x.eval_eq_zero_iff F.D.y).mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)
  exact fun hu => n ((F.D.universal.toRoot.unit_iff _).mpr
    ((Node.unit_iff (F.time_zero (F.node_time hx))).mpr hu))

theorem whole_good [AnalyticMoves] [Smooth π] (hd : ∀ x, π.rdim x = 1) :
    Windows.GoodAt F.curve.π.pt C.forget.pt (Near.time C) F.flip.hom.pt := by
  intro x hx
  by_cases h : F.nodalPoint x
  · exact .inr (F.whole_chart hd hx h)
  exact .inl (F.off_node (F.node_time hx) (Classical.byContradiction h)).canMove
end WholeCover

namespace MarkedSmoothing
variable {K : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)

def retained := (F.D.p ≫ F.q).pt ⁻¹' range (Z.Z.j.hom.pt (A := ℂ))

lemma retained_open : IsOpen (Z.retained F) :=
  Z.Z.j.hom.isOpenEmbedding_pt.isOpen_range.preimage (F.D.p ≫ F.q).continuous_pt

lemma retained_iff (x : F.curve.X.pt ℂ) :
    x ∈ Z.retained F ↔ F.q (F.D.p x.support) ∈ range Z.Z.j.hom := by
  rw [retained,Z.Z.j.hom.range_pt_support]
  rfl

lemma omitted_node {x : F.curve.X.pt ℂ} (n : x ∉ Z.retained F) : F.nodalPoint x :=
  fun h => Z.m.boundary _ (mt (Z.retained_iff F x).mpr n) ((F.q.isUnit_rawMap _ _).mp h)

lemma retained_closed (E : Z.Split) (dim : ∀ x, X.U.π.rdim x = 1) :
    IsClosed {x | x ∈ Z.retained F ∧ Near.time Z.C (F.curve.π.pt x) = 0 ∧ F.flip.hom.pt x = x} := by
  obtain ⟨_,_⟩ := Z.projective_nodes dim E
  have proper : IsProper (nodes (X := Z.Z.U) E Z.reg).π := IsProjective.isProper _
  have cl := closed_meet Z.Z.j E Z.m.transverse
    (two_raw (K := Z.B) _ (node E Z.reg ≫ Z.Z.U.π)) proper
  have ct : Continuous (Near.time Z.C) := continuous_iff_continuousAt.mpr fun y =>
    (axis_time Z.C y).holAt.snd.continuousAt
  convert (cl.preimage (F.D.p ≫ F.q).continuous_pt).inter
    (isClosed_eq (ct.comp F.curve.π.continuous_pt) (continuous_const (y := (0 : ℂ)))) using 1
  ext x
  change _ ↔ (x ∈ Z.retained F ∧ ¬ IsUnit (Z.m.s (F.q (F.D.p x.support)))) ∧ _
  rw [← F.q.isUnit_rawMap]
  exact ⟨fun h => ⟨⟨h.1,F.node_fixed h.2.1 h.2.2⟩,h.2.1⟩,
    fun h => ⟨h.1.1,h.2,F.fixed_node h.2 h.1.2⟩⟩

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.retained_closed
