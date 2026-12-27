import JSP1045.PrymOpenBundle

/-! Removing the boundary upstairs. Equivariance and the location of the
deleted points are inherited from the compact family. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.OpenBundle
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {D : Type} [TopologicalSpace D] {R S : Scheme.{0}}
    {X : SFT R} {Y U : SFT S} {a : C(D,R.pt ℂ)} {b : C(D,S.pt ℂ)}
    (h : Space X a ≃ₜ Space Y b) (j : U ⟶ Y) [IsOpenImmersion j.hom]

def keep : Set (D × X.X.pt ℂ) := {v | ∃ e : X.π.pt v.2 = a v.1,
  (h ⟨v,e⟩).val.2 ∈ range j.hom.pt}

lemma keep_iff (v : Space X a) : v.val ∈ keep h j ↔ (h v).val.2 ∈ range j.hom.pt :=
  ⟨fun ⟨_,x⟩ => x,fun x => ⟨v.prop,x⟩⟩

abbrev Pick := {v : D × X.X.pt ℂ | X.π.pt v.2 = a v.1 ∧ v ∈ keep h j}

def lift (v : Pick h j) : Space X a := ⟨v.val,v.prop.1⟩

def emit (v : Space U b) : Space Y b :=
  ⟨(v.val.1,j.hom.pt v.val.2),by
    change Y.π.pt (j.hom.pt v.val.2) = b v.val.1
    rw [← pt.pt_comp,j.over,v.prop]⟩

def included : Space U b → D × X.X.pt ℂ := Subtype.val ∘ h.symm ∘ emit j

lemma included_embedding : IsEmbedding (included h j) := by
  have e : IsEmbedding (emit (b := b) j) :=
    (IsEmbedding.of_comp_iff .subtypeVal).mp
      ((IsEmbedding.id.prodMap j.hom.isEmbedding_pt).comp .subtypeVal)
  exact .comp .subtypeVal (h.symm.isEmbedding.comp e)

lemma included_range : range (included h j) =
    {v : D × X.X.pt ℂ | X.π.pt v.2 = a v.1 ∧ v ∈ keep h j} := by
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨(h.symm (emit j z)).prop,(keep_iff h j (h.symm (emit j z))).mpr ?_⟩
    rw [Homeomorph.apply_symm_apply]
    exact ⟨z.val.2,rfl⟩
  rintro ⟨e,c⟩
  let w : Space X a := ⟨v,e⟩
  obtain ⟨z,hz⟩ := (keep_iff h j w).mp c
  have uz : U.π.pt z = b (h w).val.1 := by rw [← j.over,pt.pt_comp,hz,(h w).prop]
  let q : Space U b := ⟨((h w).val.1,z),uz⟩
  have E : emit j q = h w := Subtype.ext (Prod.ext rfl hz)
  exact ⟨q,by change (h.symm (emit j q)).val = _;rw [E,Homeomorph.symm_apply_apply]⟩

def read : Pick h j ≃ₜ Space U b :=
  ((included_embedding h j).toHomeomorph.trans (.setCongr (included_range h j))).symm

lemma read_formula (v : Pick h j) : emit j (read h j v) = h (lift h j v) := by
  apply h.symm.injective
  rw [Homeomorph.symm_apply_apply]
  exact Subtype.ext (congrArg (fun z : Pick h j => z.val) ((read h j).symm_apply_apply v))

lemma read_first (sameBase : ∀ v, (h v).val.1 = v.val.1) (v : Pick h j) :
    (read h j v).val.1 = v.val.1 :=
  (congrArg (fun w => w.val.1) (read_formula h j v)).trans (sameBase _)

lemma read_second (v : Pick h j) : j.hom.pt (read h j v).val.2 = (h (lift h j v)).val.2 :=
  congrArg (fun w => w.val.2) (read_formula h j v)

lemma read_comm {d : X ⟶ X} {i : U ⟶ U} {r : Y ⟶ Y}
    (co : i.hom ≫ j.hom = j.hom ≫ r.hom)
    (comm : ∀ (v w : Space X a), w.val.1 = v.val.1 → w.val.2 = d.hom.pt v.val.2 →
      (h w).val.2 = r.hom.pt (h v).val.2)
    (v w : Pick h j) (s : w.val.1 = v.val.1) (k : w.val.2 = d.hom.pt v.val.2) :
    (read h j w).val.2 = i.hom.pt (read h j v).val.2 := by
  apply j.hom.isEmbedding_pt.injective
  rw [read_second,← pt.pt_comp,co,pt.pt_comp,read_second]
  exact comm _ _ s k

end JSP1045.Prym.OpenBundle
#print axioms JSP1045.Prym.OpenBundle.read_comm
