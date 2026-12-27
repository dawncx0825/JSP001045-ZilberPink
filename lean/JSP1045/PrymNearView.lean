import JSP1045.PrymNearCenterPair
import JSP1045.PrymNearReflect
import JSP1045.PrymActualPuncture

/-! Canonical comparison of the open central fiber, now with deletion
set specified intrinsically and with both coordinates retained. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Central Near WholeCover

variable {K : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    {b : (Sp (MvPolynomial Z.C.ι Z.J.E)).pt ℂ}
    {y : Z.C.forget.An b} (a : SectionAt (W := Z.W) y)

def deleted := {w : F.disk a | F.proj a w = 0 ∧ w.val.1.val ∉ Z.retained F}

lemma deleted_sub : Z.deleted F a ⊆ F.singular a :=
  fun _ h => ⟨h.1,Z.omitted_node F h.2⟩

private lemma view_eval {L M : Scheme.{0}} {f : L ⟶ M} {r : M.Raw} {s : L.Raw}
    (h : f.rawMap r = s) (x : L.pt ℂ) : (f.pt x).eval r = x.eval s := by rw [pt.eval_pt,h]

theorem reflected_view (E : Z.Split) :
    ∃ g : (total (X := Z.Z.U) E Z.reg).pt (Z.pointAt y) ≃ₜ
      punct (F.proj a) (Z.deleted F a), ∀ v,
        (g ((switch E Z.reg).an _ v)).val = F.exchange a (g v).val ∧
        Z.Reflects F E (g v).val.val.1.val v.val := by
  obtain ⟨B⟩ := Z.compact_split
  obtain ⟨j,op,co⟩ := Z.split_open B E
  obtain ⟨k,hk⟩ := F.center_pair a Z.m.transverse.sr B
  let f := Subtype.val ∘ k ∘ (j.an (Z.pointAt y))
  have emb : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp
    (k.isEmbedding.comp (j.isOpenEmbedding_pt _).isEmbedding)
  have eq (w) : (k w).val.val.1.val ∈ Z.retained F ↔ w ∈ range (j.an (Z.pointAt y)) := by
    change (F.D.p ≫ F.q).pt (k w).val.val.1.val ∈ range Z.Z.j.hom.pt ↔ w ∈ range (j.pt (s := Z.pointAt y))
    erw [(hk w).2.1,Z.Z.j.hom.range_pt_support]
    erw [j.mem_range_analytic_pt,SnPair.range_pullback co.pb.flip]
    rfl
  have im : range f = punct (F.proj a) (Z.deleted F a) := by
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨(k _).prop,fun t => t.2 ((eq _).mpr ⟨v,rfl⟩)⟩
    intro h
    obtain ⟨v,hv⟩ := k.surjective ⟨w,h.1⟩
    have m : (k v).val.val.1.val ∈ Z.retained F := by
      rw [hv]
      exact Classical.byContradiction fun n => h.2 ⟨h.1,n⟩
    obtain ⟨u,rfl⟩ := (eq _).mp m
    exact ⟨u,congrArg Subtype.val hv⟩
  refine ⟨emb.toHomeomorph.trans (Homeomorph.setCongr im),fun v => ⟨?_,?_,?_⟩⟩
  · have e : j.an (Z.pointAt y) ((switch E Z.reg).an _ v) =
        (switch B Z.m.transverse.sr).an _ (j.an _ v) := by
      apply Subtype.ext
      change j.hom.pt (E.universal.deck.pt v.val) = B.universal.deck.pt (j.hom.pt v.val)
      erw [← pt.pt_comp,co.deck,pt.pt_comp]
    change (k (j.an _ ((switch E Z.reg).an _ v))).val = _
    rw [e,(hk _).1]
    rfl
  · apply Eq.trans _ (hk (j.an _ v)).2.1.symm
    change Z.Z.j.hom.pt (E.p.pt v.val) = B.p.pt (j.hom.pt v.val)
    erw [← pt.pt_comp E.p,← co.pb.w,pt.pt_comp j.hom] <;> rfl
  · apply Eq.trans _ (hk (j.an _ v)).2.2.symm
    change v.val.eval E.y = (j.hom.pt v.val).eval B.y
    exact (view_eval co.value v.val).symm

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.reflected_view
