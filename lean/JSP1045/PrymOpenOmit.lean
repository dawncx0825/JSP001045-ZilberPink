import JSP1045.PrymOpenSpace
import JSP1045.PrymNearOpenFace

/-! Excluding nodes detected by a fixed compact model sameBase a smaller base. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.OpenBundle
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {D : Type} [TopologicalSpace D] {R S : Scheme.{0}}
    {X : SFT R} {Y U : SFT S} {a : C(D,R.pt ℂ)} {b : C(D,S.pt ℂ)}
    (h : Space X a ≃ₜ Space Y b) (j : U ⟶ Y) [IsOpenImmersion j.hom]
    {d : X ⟶ X} {r : Y ⟶ Y}
    (sameBase : ∀ v, (h v).val.1 = v.val.1)
    (comm : ∀ (v w : Space X a), w.val.1 = v.val.1 → w.val.2 = d.hom.pt v.val.2 →
      (h w).val.2 = r.hom.pt (h v).val.2)

lemma closed_family [T2Space (R.pt ℂ)] {P : D × X.X.pt ℂ → Prop}
    (hp : IsClosed {v : Space X a | P v.val}) :
    IsClosed {v : D × X.X.pt ℂ | X.π.pt v.2 = a v.1 ∧ P v} := by
  have cl := isClosed_eq (X.π.continuous_pt.comp (continuous_snd (X := D)))
    (a.continuous.comp continuous_fst)
  have e := cl.isClosedMap_subtype_val _ hp
  convert e using 1
  ext v
  exact ⟨fun ⟨q,p⟩ => ⟨⟨v,q⟩,p,rfl⟩,by rintro ⟨w,p,rfl⟩;exact ⟨w.prop,p⟩⟩

theorem omitted [T2Space (R.pt ℂ)] :
    IsClosed {v : D × X.X.pt ℂ | X.π.pt v.2 = a v.1 ∧ v ∉ keep h j} := by
  apply closed_family (a := a) (X := X)
  simp only [keep_iff]
  exact j.hom.isOpenEmbedding_pt.isOpen_range.isClosed_compl.preimage
    (h.continuous.subtype_val.snd)

include sameBase comm in
lemma fixed_iff (v : Space X a) :
    d.hom.pt v.val.2 = v.val.2 ↔ r.hom.pt (h v).val.2 = (h v).val.2 := by
  refine ⟨fun e => (comm v v rfl e.symm).symm,?_⟩
  intro e
  let w : Space X a := ⟨(v.val.1,d.hom.pt v.val.2),by
    change X.π.pt (d.hom.pt v.val.2) = _
    rw [← pt.pt_comp,d.over,v.prop]⟩
  have E : w = v := h.injective (Subtype.ext (Prod.ext ((sameBase w).trans (sameBase v).symm)
    ((comm v w rfl rfl).trans e)))
  exact congrArg (fun z => z.val.2) E

include sameBase comm in
theorem kept [T2Space (R.pt ℂ)] (cl : IsClosed {v : Y.X.pt ℂ |
      v ∈ range j.hom.pt ∧ r.hom.pt v = v}) :
    IsClosed {v : D × X.X.pt ℂ | X.π.pt v.2 = a v.1 ∧ v ∈ keep h j ∧ d.hom.pt v.2 = v.2} := by
  apply closed_family (a := a) (X := X)
  simp only [keep_iff,fixed_iff h sameBase comm]
  exact cl.preimage (h.continuous.subtype_val.snd)

include sameBase comm in
theorem fix (dead : ∀ v : Y.X.pt ℂ, v ∉ range j.hom.pt → r.hom.pt v = v)
    (x : D) (z : X.X.pt ℂ) (hz : X.π.pt z = a x) (out : (x,z) ∉ keep h j) :
    d.hom.pt z = z := by
  let v : Space X a := ⟨(x,z),hz⟩
  exact (fixed_iff h sameBase comm v).mpr (dead _ fun e => out ((keep_iff h j v).mpr e))

end JSP1045.Prym.OpenBundle
#print axioms JSP1045.Prym.OpenBundle.kept
