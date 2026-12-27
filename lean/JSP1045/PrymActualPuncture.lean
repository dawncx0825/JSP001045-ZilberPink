import JSP1045.PrymCenterOver
import JSP1045.PrymPunctureView
import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange

/-! The complement of the open central curve is a subset of the nodes.
Cutting out exactly that subset gives the prescribed nonproper model. -/
noncomputable section
set_option maxHeartbeats 430000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Set Near Central WholeCover

variable {K : Hall} {X : SNC K.A} {I : Type} {z : I → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    {b : (Sp (MvPolynomial Z.C.ι Z.J.E)).pt ℂ}
    {y : Z.C.forget.An b} (a : SectionAt (W := Z.W) y)

abbrev pointAt (y : Z.C.forget.An b) :=
  facePt (W := Z.W) (u := Z.u) (C := Z.C) y.val

theorem open_center (E : Z.Split) :
    ∃ D ⊆ F.singular a, ∃ g : (total (X := Z.Z.U) E Z.reg).pt (Z.pointAt y) ≃ₜ
      punct (F.proj a) D, ∀ v,
        (g ((switch E Z.reg).an _ v)).val = F.exchange a (g v).val := by
  obtain ⟨B⟩ := Z.compact_split
  obtain ⟨j,op,co⟩ := Z.split_open B E
  obtain ⟨k,hk⟩ := F.center_over a Z.m.transverse.sr B
  let f := k ∘ (j.an (Z.pointAt y))
  have emb : Topology.IsEmbedding f := k.isEmbedding.comp (j.isOpenEmbedding_pt _).isEmbedding
  have hs : ∀ v : fiber (F.proj a) 0, v ∉ range f → v.val ∈ F.singular a := by
    intro v
    obtain ⟨w,rfl⟩ := k.surjective v
    intro no
    have n : w ∉ range (j.pt (s := Z.pointAt y)) :=
      fun ⟨x,hx⟩ => no ⟨x,congrArg k hx⟩
    have nn := mt (j.mem_range_analytic_pt w).mpr n
    erw [SnPair.range_pullback co.pb.flip] at nn
    refine ⟨(k w).prop,fun hu => ?_⟩
    have q := (F.q.isUnit_rawMap Z.m.s _).mp hu
    rw [(hk w).2] at q
    exact Z.m.boundary _ nn q
  obtain ⟨D,sub,g,h⟩ := as_puncture f emb hs
  refine ⟨D,sub,g,fun v => ?_⟩
  have e : j.an (Z.pointAt y) ((switch E Z.reg).an _ v) =
      (switch B Z.m.transverse.sr).an _ (j.an _ v) := by
    apply Subtype.ext
    change j.hom.pt (E.universal.deck.pt v.val) = B.universal.deck.pt (j.hom.pt v.val)
    erw [← pt.pt_comp,co.deck,pt.pt_comp]
  rw [h,h]
  unfold f
  rw [Function.comp_apply,Function.comp_apply,e,(hk _).1]
  rfl

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.open_center
