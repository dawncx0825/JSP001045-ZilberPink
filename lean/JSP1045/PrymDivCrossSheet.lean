import JSP1045.PrymDivSheet
import JSP1045.PrymDivGluePeriod
/-! The two values of the transition cochain on each sheet.
We use only the pullback of the normalization to the coefficient point. -/
noncomputable section
set_option maxHeartbeats 390000
set_option quotPrecheck false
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


lemma moving_project (v : (F.fullTotal D).pt target) (u : B.Z.pt (T.seat x))
    (eq : D.p.pt v.val = k.hom.pt u.val) :
    (projA).pt (view v) = B.b.hom.pt u.val := by
  let w := (c.q.ptHomeo (q.toHom.seat x)).symm v
  have hw : c.q.hom.pt w.val = v.val :=
    congrArg Subtype.val ((c.q.ptHomeo (q.toHom.seat x)).apply_symm_apply v)
  have eq' : k.hom.pt (B.E.p.pt w.val) = k.hom.pt u.val := by
    have et := (congrArg D.p.pt hw).trans eq
    erw [← pt.pt_comp c.q.hom,c.pb.w,pt.pt_comp B.E.p] at et
    exact et
  have e : B.E.p.pt w.val = u.val := k.pb.pt_ext eq' (by
    erw [← pt.pt_comp B.E.p]
    exact w.prop.trans u.prop.symm)
  have square : B.a.hom ≫ A.D.p ≫ A.q = B.E.p ≫ B.b.hom := by
    erw [← Category.assoc,B.root.w,Category.assoc,B.iq] <;> rfl
  change (projA).pt (B.a.hom.pt w.val) = _
  erw [← pt.pt_comp B.a.hom,square,pt.pt_comp B.E.p,e]

variable {K₀ : Type} [Field K₀] {P : SchFT K₀} {m : Sp K₀ ⟶ Sp T.A}
    (b : Cart m P B.Z) {σ₁ : Sp K₀ ⟶ Sp Z.B.A}
    (a : Cart σ₁ P Z.Z.bar) (hh : a.hom = b.hom ≫ B.b.hom)
    {ξ : (Sp K₀).pt ℂ} (e : m.pt ξ = T.seat x)
local notation "r" => (right D F.m.transverse.sr).an target
local notation "l" => (left D F.m.transverse.sr).an target
local notation "H" => (b.ptHomeo e).trans (k.ptHomeo (q.toHom.seat x))

include hh in
lemma moving_sides (u : P.pt ξ) :
    (projA).pt (view (r (H u))) = a.hom.pt u.val ∧
    (projA).pt (view (l (H u))) = a.hom.pt u.val := by
  rw [hh,pt.pt_comp]
  constructor
  · apply R.moving_project center origin _ (b.ptHomeo e u)
    change D.p.pt ((top D F.m.transverse.sr).pt (H u).val) = _
    rw [← pt.pt_comp,top_p,pt.pt_id]
    rfl
  · apply R.moving_project center origin _ (b.ptHomeo e u)
    change D.p.pt ((bottom D F.m.transverse.sr).pt (H u).val) = _
    rw [← pt.pt_comp,bottom_p,pt.pt_id]
    rfl

variable (matchS : k.hom.rawMap F.m.s = B.b.hom.rawMap Z.m.s)
include matchS in
lemma moving_signs (u : F.Z.bar.pt target) :
    (view (r u)).eval A.D.y = ((projA).pt (view (r u))).eval Z.m.s ∧
    (view (l u)).eval A.D.y = -((projA).pt (view (l u))).eval Z.m.s := by
  rw [R.moving_root center origin,R.moving_root center origin,
    R.moving_section center origin matchS,R.moving_section center origin matchS]
  exact ⟨(on_right D F.m.transverse.sr _).mp ⟨u,rfl⟩,
    (on_left D F.m.transverse.sr _).mp ⟨u,rfl⟩⟩

end Landing
end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.moving_sides
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.moving_signs
end

noncomputable section
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme SFT Function
open OAI.NumberTheory.Transcendence
variable {S : Scheme.{0}} {A : SFT S} {Y : Scheme.{0}} {K : Type} [Field K]
    {P : SchFT K} {σ₁ : Sp K ⟶ S}
    (a : Cart σ₁ P A) (d : Y ⟶ A.X) (w : (Sp K).pt ℂ)
    {s : A.X.Raw} {y : Y.Raw} {f : P.X.Raw}

lemma crossing_sheet (f : P.X.Raw) (x : Y.pt ℂ) (z : P.pt w)
    (e : d.pt x = a.hom.pt z.val) (hu : IsUnit ((a.hom.rawMap s) z.val.support))
    {ζ : ℂ} (h : x.eval y = ζ * (d.pt x).eval s) :
    crossingValue a d w s y f x = 2 * ζ * z.val.eval f := by
  have hx : x ∈ fixedPart (A := A) d (σ₁.pt w) := by
    change A.π.pt (d.pt x) = _
    rw [e,← pt.pt_comp,a.over,pt.pt_comp,z.prop]
  have eq : projectPart a d w ⟨x,hx⟩ = z := by
    apply Subtype.ext
    exact a.pb.pt_ext ((projectPart_eq a d w ⟨x,hx⟩).trans e)
      ((projectPart a d w ⟨x,hx⟩).prop.trans z.prop.symm)
  have u : IsUnit (s (d x.support)) := by
    have he := congrArg pt.support e
    change d x.support = a.hom z.val.support at he
    rw [he]
    exact (isUnit_map_iff (a.hom.mapOs _) _).mp hu
  have v : x.eval (rootRatio d s y) = ζ := by
    apply ((u.map (d.mapOs _)).map x.evalOs).mul_left_cancel
    change x.eval (d.rawMap s) * _ = x.eval (d.rawMap s) * _
    rw [ratio_at d s y _ u,h,pt.eval_pt,mul_comm]
  exact (crossingValue_at a d w s y f ⟨x,hx⟩).trans
    (by simp only [eq,v])
end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.crossing_sheet

