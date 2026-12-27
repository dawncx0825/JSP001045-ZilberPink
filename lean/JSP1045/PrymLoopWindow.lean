import JSP1045.PrymNodeChart
import JSP1045.PrymOpenFiber

/-! The generic windows on the coefficient curve need only extend
topologically away from the chosen coefficient fiber. Their common
trace on that fiber suffices along every axis on which the projection
to the coefficient curve remains over that same point. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.Near.Vary
open AlgebraicGeometry CategoryTheory Scheme Function Set Topology
open OAI.NumberTheory.Transcendence Analytic

variable {S T : Scheme.{0}} {X : SFT S} {Y : SFT T}
    {v : T ⟶ S} {s : S.pt ℂ} {t : T.pt ℂ}
    (a : SFT.Cart v Y X) (h : v.pt t = s) (U : Set Y.X)
    (V : Set X.X)

def window : Set (X.pt s) :=
  {z | ((a.ptHomeo h).symm z).val.support ∈ U}

theorem window_extend (o : IsOpen U) :
    ∃ A : Set (X.X.pt ℂ), IsOpen A ∧ ∀ z : X.pt s, z.val ∈ A ↔ z ∈ window a h U := by
  have e : IsOpen (window a h U) :=
    o.preimage (pt.continuous_support.comp
      (continuous_subtype_val.comp (a.ptHomeo h).symm.continuous))
  obtain ⟨A,u,eq⟩ := IsInducing.subtypeVal.isOpen_iff.mp e
  exact ⟨A,u,fun z => Set.ext_iff.mp eq z⟩

theorem window_large [CManifold (X.pt s)] [ConnectedSpace (X.pt s)]
    (o : IsOpen U) (ov : IsOpen V)
    (ne : ∃ z, z ∈ window a h U ∧ z.val.support ∈ V) :
    IsOpen {z : X.pt s | z ∈ window a h U ∧ z.val.support ∈ V} ∧
    HolLarge {z : X.pt s | z ∈ window a h U ∧ z.val.support ∈ V} := by
  let f (z : X.pt s) := ((a.ptHomeo h).symm z).val
  let B := U ∩ (a.hom ⁻¹' V)
  have ob : IsOpen B := o.inter (ov.preimage a.hom.continuous)
  have eq : {z : X.pt s | z ∈ window a h U ∧ z.val.support ∈ V} =
      {z : X.pt s | (f z).support ∈ B} := by
    ext z
    change (_ ∧ z.val.support ∈ V) ↔ (_ ∧ a.hom (f z).support ∈ V)
    have e : a.hom.pt (f z) = z.val := congrArg Subtype.val ((a.ptHomeo h).apply_symm_apply z)
    have k : a.hom (f z).support = z.val.support := congrArg pt.support e
    rw [k]
    rfl
  have hol (z : X.pt s) : HolAt f z :=
    regAt_subtype_val.comp (a.pb.regAt_anHomeomorph_symm h z)
  rw [eq]
  refine ⟨ob.preimage (pt.continuous_support.comp
    (continuous_iff_continuousAt.mpr fun z => (hol z).continuousAt)),
    HolLarge.scheme_preimage hol ob (pt.dense_hol_preimage hol ob ?_)⟩
  rw [← eq]
  exact ne

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.window_large

end

noncomputable section
set_option maxHeartbeats 300000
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

variable (r : Z.Z.bar.X ⟶ F.Z.bar.X) (matchBase : k.hom = B.b.hom ≫ r)

include matchBase in
lemma project_full (v : (F.fullTotal D).pt (F.targetMap q x)) :
    (A.D.p ≫ A.q ≫ r).pt (A.above ax.a (R.full center v).val) = D.p.pt v.val := by
  obtain ⟨w,rfl⟩ := (c.q.ptHomeo (q.toHom.seat x)).surjective v
  simp only [full,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  change (A.D.p ≫ A.q ≫ r).pt (B.a.hom.pt w.val) = D.p.pt (c.q.hom.pt w.val)
  have left : B.a.hom ≫ A.D.p ≫ A.q ≫ r = B.E.p ≫ B.b.hom ≫ r := by
    erw [← Category.assoc,B.root.w,Category.assoc,← Category.assoc B.i,B.iq]
    rfl
  erw [← pt.pt_comp B.a.hom,left,← pt.pt_comp c.q.hom,c.pb.w,matchBase]
  rfl

include matchBase in
lemma project_right (y : F.Z.bar.pt (F.targetMap q x)) :
    (A.D.p ≫ A.q ≫ r).pt (A.above ax.a
      (R.full center ((right D F.m.transverse.sr).an _ y)).val) = y.val := by
  rw [R.project_full center r matchBase]
  change D.p.pt ((top D F.m.transverse.sr).pt y.val) = y.val
  rw [← pt.pt_comp,top_p]
  rfl

end Landing
end JSP1045.Prym.NodeOrbit.Family

namespace JSP1045.Prym.Near.Vary
open AlgebraicGeometry CategoryTheory Scheme Function Set Topology
open OAI.NumberTheory.Transcendence Analytic PeriodBounds.MarkedSystems

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {b c : X.X.Raw}
    {W : BranchSystem L b c X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C)
    {S T : Scheme.{0}} {Y : SFT S} {A : SFT T}
    {v : T ⟶ S} {s : S.pt ℂ} {t : T.pt ℂ}
    (a : SFT.Cart v A Y) (h : v.pt t = s) (U : Set A.X)
    (V : Set Y.X) (r : X.X ⟶ Y.X)

def outer (r : X.X ⟶ Y.X) : C(F.curve.X.pt ℂ,Y.X.pt ℂ) :=
  ⟨(F.D.p ≫ F.q ≫ r).pt,by fun_prop⟩

lemma outer_flip (x : F.curve.X.pt ℂ) :
    outer F r (F.flip.hom.pt x) = outer F r x := by
  have h : F.D.p.pt (F.flip.hom.pt x) = F.D.p.pt x := (F.D.universal.pt_deck x).1
  unfold outer
  change (F.D.p ≫ F.q ≫ r).pt _ = (F.D.p ≫ F.q ≫ r).pt _
  erw [pt.pt_comp F.D.p,pt.pt_comp F.D.p,h] <;> rfl

lemma outer_over {m : Sp K.A ⟶ S} (hr : r ≫ Y.π = X.π ≫ m)
    (z : F.curve.X.pt ℂ) :
    Y.π.pt (outer F r z) =
      m.pt ((Sp.map u.ψ).pt ((Sp.map C.x.ψ).pt (F.curve.π.pt z))) := by
  change Y.π.pt ((F.D.p ≫ F.q ≫ r).pt z) = _
  have h : (F.D.p ≫ F.q ≫ r) ≫ Y.π = F.curve.π ≫ Sp.map C.x.ψ ≫ Sp.map u.ψ ≫ m := by
    change _ = (F.D.p ≫ F.p) ≫ _
    rw [Category.assoc,Category.assoc,hr,← Category.assoc F.q,F.pb.w,Sp.map_comp]
    simp only [Category.assoc]
  erw [← pt.pt_comp (F.D.p ≫ F.q ≫ r),h,pt.pt_comp F.curve.π,pt.pt_comp (Sp.map C.x.ψ),pt.pt_comp (Sp.map u.ψ)] <;> rfl

lemma outer_same_over {m : Sp K.A ⟶ S} (hr : r ≫ Y.π = X.π ≫ m)
    (z w : F.curve.X.pt ℂ)
    (e : (Sp.map C.x.ψ).pt (F.curve.π.pt z) = (Sp.map C.x.ψ).pt (F.curve.π.pt w)) :
    Y.π.pt (outer F r z) = Y.π.pt (outer F r w) := by
  rw [outer_over F r hr,outer_over F r hr,e]

theorem outer_window (o : IsOpen U) :
    ∃ D : Set (F.curve.X.pt ℂ), IsOpen D ∧ (∀ x ∈ D, F.flip.hom.pt x ∈ D) ∧
      ∀ x (z : Y.pt s), outer F r x = z.val → (x ∈ D ↔ z ∈ window a h U) := by
  obtain ⟨D,op,e⟩ := window_extend a h U o
  refine ⟨outer F r ⁻¹' D,op.preimage (outer F r).continuous,?_,?_⟩
  · intro x hx
    rw [mem_preimage,outer_flip]
    exact hx
  · intro x z same
    rw [mem_preimage,same,e]

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.project_right
#print axioms JSP1045.Prym.Near.Vary.outer_window
