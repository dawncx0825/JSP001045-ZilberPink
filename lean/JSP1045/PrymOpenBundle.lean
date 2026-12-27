import JSP1045.PrymNearBasis

/-! A Cartesian map gives a homeomorphism of families over an arbitrary
continuous parameter, including the case where it is a closed immersion. -/
noncomputable section
set_option maxHeartbeats 315000
namespace JSP1045.Prym.OpenBundle
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {D : Type} [TopologicalSpace D] {R S : Scheme.{0}} {u : R ⟶ S}
    {X : SFT R} {Y : SFT S} {a : C(D,R.pt ℂ)} {b : C(D,S.pt ℂ)}

abbrev Space (X : SFT R) (a : C(D,R.pt ℂ)) :=
  {v : D × X.X.pt ℂ | X.π.pt v.2 = a v.1}

variable (c : Cart u X Y) (h : ∀ x, u.pt (a x) = b x)

def down (v : Space X a) : Space Y b :=
  ⟨(v.val.1,c.hom.pt v.val.2),by
    change Y.π.pt (c.hom.pt v.val.2) = _
    rw [← pt.pt_comp,c.pb.w,pt.pt_comp,v.prop,h]⟩

def up (v : Space Y b) : Space X a :=
  ⟨(v.val.1,c.pb.ptHomeomorph.symm ⟨(v.val.2,a v.val.1),v.prop.trans (h _).symm⟩),by
    let t : Function.Pullback (Y.π.pt (A := ℂ)) u.pt :=
      ⟨(v.val.2,a v.val.1),v.prop.trans (h _).symm⟩
    exact congrArg (fun z => z.val.2) (c.pb.ptHomeomorph.apply_symm_apply t)⟩

def along : Space X a ≃ₜ Space Y b where
  toFun := down c h
  invFun := up c h
  left_inv v := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply c.pb.ptHomeomorph.injective
    change c.pb.ptHomeomorph (c.pb.ptHomeomorph.symm _) = _
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (Prod.ext rfl v.prop.symm)
  right_inv v := by
    apply Subtype.ext
    let t : Function.Pullback (Y.π.pt (A := ℂ)) u.pt :=
      ⟨(v.val.2,a v.val.1),v.prop.trans (h _).symm⟩
    exact Prod.ext rfl (congrArg (fun z => z.val.1) (c.pb.ptHomeomorph.apply_symm_apply t))
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (c.hom.continuous_pt.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
    refine c.pb.ptHomeomorph.symm.continuous.comp ?_
    exact ((continuous_snd.comp continuous_subtype_val).prodMk
      (a.continuous.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _

lemma along_first (v : Space X a) : (along c h v).val.1 = v.val.1 := rfl

lemma along_second (v : Space X a) : (along c h v).val.2 = c.hom.pt v.val.2 := rfl

lemma along_symm_first (v : Space Y b) : ((along c h).symm v).val.1 = v.val.1 := rfl

lemma along_symm_second (v : Space Y b) :
    c.hom.pt ((along c h).symm v).val.2 = v.val.2 :=
  congrArg (fun z => z.val.2) ((along c h).apply_symm_apply v)

lemma along_comm {i : X ⟶ X} {j : Y ⟶ Y} (co : c.Comm c i j)
    (v w : Space X a) (k : w.val.2 = i.hom.pt v.val.2) :
    (along c h w).val.2 = j.hom.pt (along c h v).val.2 := by
  rw [along_second,along_second,k,← pt.pt_comp,co.eq,pt.pt_comp]

lemma along_symm_comm {i : X ⟶ X} {j : Y ⟶ Y} (co : c.Comm c i j)
    (v w : Space Y b) (s : w.val.1 = v.val.1) (k : w.val.2 = j.hom.pt v.val.2) :
    ((along c h).symm w).val.2 = i.hom.pt ((along c h).symm v).val.2 := by
  apply c.pb.ptHomeomorph.injective
  apply Subtype.ext
  rw [c.pb.ptHomeomorph_val,c.pb.ptHomeomorph_val]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [along_symm_second,k,← pt.pt_comp,co.eq,pt.pt_comp,along_symm_second]
  dsimp only
  rw [← pt.pt_comp,i.over,((along c h).symm w).prop,((along c h).symm v).prop,
    along_symm_first,along_symm_first,s]

end JSP1045.Prym.OpenBundle
#print axioms JSP1045.Prym.OpenBundle.along_symm_comm
