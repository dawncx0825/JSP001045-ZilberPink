import JSP1045.PrymOpenLanding
import JSP1045.PrymNearOpenView
import JSP1045.PrymNearSheets
import JSP1045.PrymCompactCut

/-! The full compact fiber on the smaller parameter locus,
before removing any nodes. Its comparison both respects the
involution and induces the open trace comparison. -/
noncomputable section
set_option maxHeartbeats 460000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central OpenBundle MarkedSmoothing Near

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {D : F.CompleteSplit} {E : F.Split}
    {L T : Hall} {Y : SNC L.A} {ι : Type} {y : ι → (base (Sp L.A) ⟶ Y.U)}
    {n : ℕ} {Z : MarkedSmoothing Y y n} {A : WholeCover Z.W Z.u Z.C}
    {o : Hom T Z.C.Y.H} {q : Pass T F.a.J}
    {D' : Z.CompactSplit} {B : A.Face Z.m.transverse.sr D' o.ψ}
    {k : Cart (Sp.map q.ψ) B.Z F.Z.bar}
    {c : Common k D F.m.transverse.sr B.E (Z.m.transverse.sr.pull B.b.hom)}
    (R : F.Landing D E Z A o q B k c)
    {x : T.Pt} {ax : Z.TimeAxis} (center : ax.y.val = Z.C.Y.H.seat (o.pt x))

namespace Landing

def full (R : F.Landing D E Z A o q B k c)
    (center : ax.y.val = Z.C.Y.H.seat (o.pt x)) :
    (F.fullTotal D).pt (F.targetMap q x) ≃ₜ fiber (A.proj ax.a) 0 :=
  (c.q.ptHomeo (q.toHom.seat x)).symm.trans ((B.a.ptHomeo ((o.seat x).trans
    (center.symm.trans (congrArg Subtype.val ax.a.center).symm))).trans (A.axisFiber ax.a 0))

lemma image (v : (F.fullTotal D).pt (F.targetMap q x)) :
    A.above ax.a (R.full center v).val =
      ((F.faceHome D Z A o q B k c).symm ⟨(x,v.val),v.prop⟩).val.2 := by
  obtain ⟨w,rfl⟩ := (c.q.ptHomeo (q.toHom.seat x)).surjective v
  let t := along c.q (a := T.seat) (b := F.targetMap q) q.toHom.seat
  let u := along B.a (a := T.seat) (b := sourceMap Z o) o.seat
  let p : Space (total (X := B.Z) B.E (Z.m.transverse.sr.pull B.b.hom)) T.seat := ⟨(x,w.val),w.prop⟩
  change A.above ax.a (R.full center (c.q.ptHomeo (q.toHom.seat x) w)).val =
    (u (t.symm (t p))).val.2
  rw [t.symm_apply_apply]
  simp only [full,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rfl

lemma full_deck (v : (F.fullTotal D).pt (F.targetMap q x)) :
    R.full center ((F.fullDeck D).an _ v) = A.flipAt ax.a 0 (R.full center v) := by
  obtain ⟨w,rfl⟩ := (c.q.ptHomeo (q.toHom.seat x)).surjective v
  have e := DFunLike.congr_fun (c.deck.an (q.toHom.seat x)) w
  change c.q.ptHomeo (q.toHom.seat x) ((switch B.E _).an _ w) =
    (F.fullDeck D).an (F.targetMap q x) (c.q.ptHomeo (q.toHom.seat x) w) at e
  rw [← e]
  simp only [full,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rw [← A.fiber_flip]
  apply congrArg (A.axisFiber ax.a 0)
  exact DFunLike.congr_fun (B.flip.an ((o.seat x).trans
    (center.symm.trans (congrArg Subtype.val ax.a.center).symm))) w

lemma opens (v : (F.openTotal E).pt (F.targetMap q x)) :
    (R.face.view center v).val =
      (R.full center (R.j.an (F.targetMap q x) v)).val := by
  let a := R.face.home.symm (OpenFace.placed v)
  have eq : F.faceHome D Z A o q B k c ⟨a.val,a.prop.1⟩ =
      ⟨(x,R.j.hom.pt v.val),(R.j.an _ v).prop⟩ := by
    have val := R.value a
    rw [show R.face.home a = OpenFace.placed v from R.face.home.apply_symm_apply _] at val
    exact Subtype.ext (Prod.ext (R.face.back_over (OpenFace.placed v)) val.symm)
  have s := (F.faceHome D Z A o q B k c).symm_apply_apply ⟨a.val,a.prop.1⟩
  rw [eq] at s
  have y := R.image center (R.j.an (F.targetMap q x) v)
  have e : A.above ax.a (R.full center (R.j.an (F.targetMap q x) v)).val = a.val.2 :=
    y.trans (congrArg (fun t => t.val.2) s)
  exact Subtype.ext (Prod.ext (Subtype.ext e.symm) rfl)

private lemma eval_map {L M : Scheme.{0}} {f : L ⟶ M} {r : M.Raw} {s : L.Raw}
    (h : f.rawMap r = s) (x : L.pt ℂ) : (f.pt x).eval r = x.eval s := by rw [pt.eval_pt,h]

private lemma right_eq {w : (total (X := B.Z) B.E (Z.m.transverse.sr.pull B.b.hom)).pt (T.seat x)}
    (e : (B.a.hom.pt w.val).eval A.D.y =
      ((A.D.p ≫ A.q).pt (B.a.hom.pt w.val)).eval Z.m.s) :
    w ∈ range ((right B.E (Z.m.transverse.sr.pull B.b.hom)).an (T.seat x)) := by
  have u : B.a.hom ≫ A.D.p ≫ A.q = B.E.p ≫ B.b.hom := by
    erw [← Category.assoc,B.root.w,Category.assoc,B.iq]
    rfl
  rw [on_right]
  have t : (A.D.p ≫ A.q).pt (B.a.hom.pt w.val) = B.b.hom.pt (B.E.p.pt w.val) := by
    erw [← pt.pt_comp B.a.hom,u,pt.pt_comp B.E.p]
  rw [t] at e
  exact (eval_map B.value w.val).symm.trans (e.trans (pt.eval_pt _ _ _))

lemma rightward (w : (F.fullTotal D).pt (F.targetMap q x))
    (e : (A.above ax.a (R.full center w).val).eval A.D.y =
      ((A.D.p ≫ A.q).pt (A.above ax.a (R.full center w).val)).eval Z.m.s) :
    w ∈ range ((right D F.m.transverse.sr).an (F.targetMap q x)) := by
  obtain ⟨u,rfl⟩ := (c.q.ptHomeo (q.toHom.seat x)).surjective w
  simp only [full,Homeomorph.trans_apply,Homeomorph.symm_apply_apply] at e
  obtain ⟨v,rfl⟩ := right_eq (B := B) (w := u) e
  exact ⟨k.ptHomeo (q.toHom.seat x) v,(DFunLike.congr_fun (c.right.an (q.toHom.seat x)) v).symm⟩

variable {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)} (U : Z.Scope A E₀ o f₀ x)

lemma right_transfer (empty : Z.deleted A U.axis.a = ∅) (w : Z.Z.U.pt (f₀ x)) :
    (R.full U.center).symm ((U.g.trans (Corners.unpunctured _ empty))
      ((right E₀ Z.reg).an (f₀ x) w)) ∈ range ((right D F.m.transverse.sr).an (F.targetMap q x)) := by
  apply R.rightward U.center
  rw [Homeomorph.apply_symm_apply]
  let v := (right E₀ Z.reg).an (f₀ x) w
  have h := U.ref v
  have m := (on_right E₀ Z.reg v).mp ⟨w,rfl⟩
  have g : v.val.eval E₀.y = (Z.Z.j.hom.pt (E₀.p.pt v.val)).eval Z.m.s := by
    rw [pt.eval_pt];exact m
  exact h.2.symm.trans (g.trans (congrArg (fun z => z.eval Z.m.s) h.1))

end Landing
end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.opens
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.right_transfer
