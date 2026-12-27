import JSP1045.PrymDivSeen
import JSP1045.PrymLoopLanding

/-! Identify signs on the analytic normalization using the root
coordinates of the two Cartesian squares of the central cover. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 480000
namespace JSP1045.Prym.Near.Vary
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set Central
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems

variable {T : Scheme.{0}} {W : SFT T} {L : W.X.Line} {v : W.X.Raw}
    (D : DoubleCover L (v^2)) (h : L.Reg v) (b : T.pt ℂ)
    {A : Type} {i : (total (X := W) D h).pt b → A}
    {O : A → W.X.pt ℂ} {y s : A → ℂ}

lemma SheetMap.by_root
    (base : ∀ z, O (i z) = D.p.pt z.val)
    (root : ∀ z, y (i z) = z.val.eval D.y)
    (value : ∀ z, s (i z) = (D.p.pt z.val).eval v) :
    SheetMap i O (fun w : W.pt b => w.val) y s ((right D h).an b) ((left D h).an b) := by
  constructor
  · intro z x e m
    rw [base] at e
    rw [root,value] at m
    obtain ⟨w,rfl⟩ := (on_right D h z).mpr m
    change D.p.pt ((top D h).pt w.val) = x.val at e
    rw [← pt.pt_comp,top_p,pt.pt_id] at e
    exact congrArg ((right D h).an b) (Subtype.ext e)
  · intro z x e m
    rw [base] at e
    rw [root,value] at m
    obtain ⟨w,rfl⟩ := (on_left D h z).mpr m
    change D.p.pt ((bottom D h).pt w.val) = x.val at e
    rw [← pt.pt_comp,bottom_p,pt.pt_id] at e
    exact congrArg ((left D h).an b) (Subtype.ext e)

end JSP1045.Prym.Near.Vary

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
open OAI.NumberTheory.Transcendence Analytic
open Vary Filter _root_.Topology
open scoped unitInterval
variable {q₀ : ℂ × unitInterval → (Sp Z.C.Y.A).pt ℂ}
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), q₀ (t,0) = (ax.a.j t).val)


local notation "target" => F.targetMap q x
local notation "projA" => A.D.p ≫ A.q
local notation "view" => fun z => (R.movingCenter center origin z).val

private lemma eval_match {A B C : Scheme.{0}} {a : C ⟶ A} {b : C ⟶ B}
    {x : A.pt ℂ} {y : B.pt ℂ} {z : C.pt ℂ} {u : A.Raw} {v : B.Raw}
    (hx : x = a.pt z) (hy : b.pt z = y)
    (e : a.rawMap u = b.rawMap v) : x.eval u = y.eval v := by
  rw [hx,← hy,pt.eval_pt,pt.eval_pt,e]

private lemma eval_project {A B C D E G : Scheme.{0}} {a : C ⟶ A} {b : C ⟶ B}
    {x : A.pt ℂ} {y : B.pt ℂ} {z : C.pt ℂ} {u : D.Raw} {v : E.Raw}
    {p : A ⟶ D} {q : B ⟶ E} {f : C ⟶ G} {i : G ⟶ D} {j : G ⟶ E}
    (hx : x = a.pt z) (hy : b.pt z = y)
    (e : a ≫ p = f ≫ i) (e' : b ≫ q = f ≫ j)
    (h : j.rawMap v = i.rawMap u) : (p.pt x).eval u = (q.pt y).eval v := by
  rw [hx,← hy,← pt.pt_comp,← pt.pt_comp,e,e',pt.pt_comp,pt.pt_comp,
    pt.eval_pt i,pt.eval_pt j,h]

lemma moving_root (v : (F.fullTotal D).pt target) :
    ((R.movingCenter center origin v).val).eval A.D.y = v.val.eval D.y := by
  let w := (c.q.ptHomeo (q.toHom.seat x)).symm v
  have hw : c.q.hom.pt w.val = v.val :=
    congrArg Subtype.val ((c.q.ptHomeo (q.toHom.seat x)).apply_symm_apply v)
  have hv : (R.movingCenter center origin v).val = B.a.hom.pt w.val := rfl
  exact eval_match (a := B.a.hom) (b := c.q.hom) (z := w.val)
    hv hw (B.value.trans c.value.symm)

variable (r : Z.Z.bar.X ⟶ F.Z.bar.X) (matchBase : k.hom = B.b.hom ≫ r)
    (matchS : k.hom.rawMap F.m.s = B.b.hom.rawMap Z.m.s)

include matchS in
lemma moving_section (v : (F.fullTotal D).pt target) :
    ((projA).pt (R.movingCenter center origin v).val).eval Z.m.s =
      (D.p.pt v.val).eval F.m.s := by
  let w := (c.q.ptHomeo (q.toHom.seat x)).symm v
  have hw : c.q.hom.pt w.val = v.val :=
    congrArg Subtype.val ((c.q.ptHomeo (q.toHom.seat x)).apply_symm_apply v)
  have hv : (R.movingCenter center origin v).val = B.a.hom.pt w.val := rfl
  have square : B.a.hom ≫ A.D.p ≫ A.q = B.E.p ≫ B.b.hom := by
    erw [← Category.assoc,B.root.w,Category.assoc,B.iq] <;> rfl
  exact eval_project (a := B.a.hom) (b := c.q.hom) (z := w.val)
    (p := projA) (q := D.p) (f := B.E.p) (i := B.b.hom) (j := k.hom)
    hv hw square c.pb.w matchS

include matchS matchBase in
theorem moving_sheet :
    SheetMap (view) (A.D.p ≫ A.q ≫ r).pt (fun w : F.Z.bar.pt target => w.val)
      (fun z => z.eval A.D.y) (fun z => ((projA).pt z).eval Z.m.s)
      ((right D F.m.transverse.sr).an target) ((left D F.m.transverse.sr).an target) :=
  SheetMap.by_root D F.m.transverse.sr target
    (R.project_full center r matchBase) (R.moving_root center origin)
      (R.moving_section center origin matchS)

include matchS matchBase in
theorem retained_sheet :
    SheetMap (fun z => (R.movingCenter center origin (R.j.an target z)).val)
      (A.D.p ≫ A.q ≫ r).pt (fun w : F.Z.U.pt target => F.Z.j.hom.pt w.val)
      (fun z => z.eval A.D.y) (fun z => ((projA).pt z).eval Z.m.s)
      ((right E F.regular).an target) ((left E F.regular).an target) := by
  letI := R.immersion
  have he : Injective (R.j.an target) :=
    fun _ _ e => Subtype.ext (R.j.hom.pt_injective (congrArg Subtype.val e))
  have hr : F.Z.j ≫ right D F.m.transverse.sr = right E F.regular ≫ R.j :=
    by apply SFT.Hom.ext'; exact R.co.plus.symm
  have hl : F.Z.j ≫ left D F.m.transverse.sr = left E F.regular ≫ R.j :=
    by apply SFT.Hom.ext'; exact R.co.minus.symm
  exact (R.moving_sheet center origin r matchBase matchS).restrict
    (F.Z.j.an target) (R.j.an target) he ((right E F.regular).an target) ((left E F.regular).an target)
    (fun z => DFunLike.congr_fun (SFT.Hom.anSquare target hr) z)
    (fun z => DFunLike.congr_fun (SFT.Hom.anSquare target hl) z)

end Landing
end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.retained_sheet


