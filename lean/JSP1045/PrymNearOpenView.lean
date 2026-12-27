import JSP1045.PrymNearOpenFace

/-! The central comparison for any set of punctures on the selected face. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.MarkedSmoothing.OpenFace
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover
open scoped unitInterval

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C}
    {o : Hom D Z.C.Y.H}
    {S : Scheme.{0}} {Y : SFT S} {L : Y.X.Line} {a : Y.X.Raw}
    {E : DoubleCover L (a^2)} {ha : L.Reg a} {f : C(D.Pt,S.pt ℂ)}
    (H : Z.OpenFace F o (Y := Y) E ha f)
    {x : D.Pt} {A : Z.TimeAxis} (center : A.y.val = Z.C.Y.H.seat (o.pt x))

abbrev OpenTrace :=
  {v : D.Pt × F.curve.X.pt ℂ | F.curve.π.pt v.2 = Z.C.Y.H.seat (o.pt v.1) ∧ v ∈ H.keep}

abbrev FaceTrace (E : DoubleCover L (a^2)) (ha : L.Reg a) (f : C(D.Pt,S.pt ℂ)) :=
  {v : D.Pt × (total (X := Y) E ha).X.pt ℂ | (total (X := Y) E ha).π.pt v.2 = f v.1}

abbrev CentralFiber (x : D.Pt) (E : DoubleCover L (a^2)) (ha : L.Reg a) (f : C(D.Pt,S.pt ℂ)) :=
  (total (X := Y) E ha).pt (f x)

def deleted (x : D.Pt) (A : Z.TimeAxis) :=
  {w : F.disk A.a | F.proj A.a w = 0 ∧ (x,F.above A.a w) ∉ H.keep}

lemma onFace (v : F.disk A.a) (h : F.proj A.a v = 0) :
    F.curve.π.pt (F.above A.a v) = A.y.val := by
  rw [F.above_eq,h,A.a.center]

include center in
lemma deleted_sub : H.deleted x A ⊆ F.singular A.a := by
  intro z h
  have e := (onFace (A := A) (F := F) z h.1).trans center
  have t := A.a.right
  have q : Near.time Z.C A.y.val = 0 := by
    rw [← A.a.center]
    exact t.self_of_nhds
  exact ⟨h.1,F.node_fixed ((congrArg (Near.time Z.C) (onFace (F := F) (A := A) z h.1)).trans q) (H.fix _ _ e h.2)⟩

def placed (v : CentralFiber (Y := Y) x E ha f) : FaceTrace (Y := Y) E ha f :=
  ⟨(x,v.val),v.prop⟩

lemma back_over (v : FaceTrace (Y := Y) E ha f) : (H.home.symm v).val.1 = v.val.1 :=
  (H.over (H.home.symm v)).symm.trans (congrArg (fun u => u.val.1) (H.home.apply_symm_apply v))

def seen (v : punct (F.proj A.a) (H.deleted x A)) : H.OpenTrace :=
  ⟨(x,F.above A.a v.val),(onFace (F := F) (A := A) _ v.prop.1).trans center,
    Classical.byContradiction fun e => v.prop.2 ⟨v.prop.1,e⟩⟩

def toView (v : CentralFiber (Y := Y) x E ha f) : punct (F.proj A.a) (H.deleted x A) :=
  let u := H.home.symm (placed v)
  have eq : u.val.1 = x := H.back_over (placed v)
  let w := F.axisFiber A.a 0 ⟨u.val.2,by rw [u.prop.1,eq,A.a.center,center]⟩
  ⟨w.val,w.prop,fun e => e.2 (show (x,u.val.2) ∈ H.keep from
    eq ▸ (show (u.val.1,u.val.2) ∈ H.keep from u.prop.2))⟩

def back (v : punct (F.proj A.a) (H.deleted x A)) : CentralFiber (Y := Y) x E ha f :=
  let u := H.home (H.seen center v)
  ⟨u.val.2,u.prop.trans (congrArg f (H.over _))⟩

lemma seen_toView (v : CentralFiber (Y := Y) x E ha f) :
    H.seen center (H.toView center v) = H.home.symm (placed v) :=
  Subtype.ext (Prod.ext (H.back_over (placed v)).symm rfl)

lemma placed_back (v : punct (F.proj A.a) (H.deleted x A)) :
    placed (H.back center v) = H.home (H.seen center v) :=
  Subtype.ext (Prod.ext (H.over (H.seen center v)).symm rfl)

lemma seen_inj : Injective (H.seen center) := by
  intro u v e
  have q : F.above A.a u.val = F.above A.a v.val := congrArg (fun x => x.val.2) e
  exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext q)
    ((show F.proj A.a u.val = 0 from u.prop.1).trans (show F.proj A.a v.val = 0 from v.prop.1).symm)))

def view : CentralFiber (Y := Y) x E ha f ≃ₜ punct (F.proj A.a) (H.deleted x A) where
  toFun := H.toView center
  invFun := H.back center
  left_inv v := by
    have e := H.placed_back center (H.toView center v)
    rw [H.seen_toView,H.home.apply_symm_apply] at e
    exact Subtype.ext (congrArg (fun t => t.val.2) e)
  right_inv v := by
    apply H.seen_inj center
    rw [H.seen_toView,H.placed_back,H.home.symm_apply_apply]
  continuous_toFun := by
    have m : Continuous (fun v : CentralFiber (Y := Y) x E ha f => placed v) :=
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    exact ((F.axisFiber A.a 0).continuous.comp
      ((H.home.symm.continuous.comp m).subtype_val.snd.subtype_mk _)).subtype_val.subtype_mk _
  continuous_invFun := by
    have m : Continuous (H.seen center) :=
      (continuous_const.prodMk ((F.above A.a).continuous.comp continuous_subtype_val)).subtype_mk _
    exact (H.home.continuous.comp m).subtype_val.snd.subtype_mk _

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.view
