import JSP1045.PrymStarFace
import JSP1045.PrymOpenBundle
import JSP1045.PrymDivCentralCart

/-! Cartesian comparison of split covering models over different bases.
We record the involution and the two orderings of the normalization. -/
noncomputable section
set_option maxHeartbeats 380000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems

variable {R S : Scheme.{0}} {f : R ⟶ S} {X : SFT R} {Y : SFT S}
    {L : Y.X.Line} {s : Y.X.Raw} {A : X.X.Line} {a : X.X.Raw}
    (p : Cart f X Y) (D : DoubleCover L (s^2)) (hs : L.Reg s)
    (E : DoubleCover A (a^2)) (ha : A.Reg a)

structure Common where
  q : Cart f (total (X := X) E ha) (total (X := Y) D hs)
  pb : IsPullback q.hom E.p D.p p.hom
  value : q.hom.rawMap D.y = E.y
  deck : q.Comm q (switch E ha) (switch D hs)
  left : p.Comm q (Central.left E ha) (Central.left D hs)
  right : p.Comm q (Central.right E ha) (Central.right D hs)

theorem common_of_eq (hL : p.hom.lineMap L = A) (hz : p.hom.rawMap s = a) :
    Nonempty (Common p D hs E ha) := by
  subst A a
  obtain ⟨j,m⟩ := over_exists D hs p.hom E
  exact ⟨⟨⟨j,m.pb.paste_vert p.pb⟩,m.pb,m.value,m.deck,m.minus,m.plus⟩⟩

variable {T : Type} [TopologicalSpace T] (u : C(T,R.pt ℂ)) (v : C(T,S.pt ℂ))
    (eq : ∀ x, f.pt (u x) = v x) (c : Common p D hs E ha)

lemma Common.project (w : OpenBundle.Space (total (X := X) E ha) u) :
    D.p.pt (OpenBundle.along c.q eq w).val.2 = p.hom.pt (E.p.pt w.val.2) := by
  change D.p.pt (c.q.hom.pt w.val.2) = _
  erw [← pt.pt_comp,c.pb.w,pt.pt_comp]

lemma Common.root (w : OpenBundle.Space (total (X := X) E ha) u) :
    (OpenBundle.along c.q eq w).val.2.eval D.y = w.val.2.eval E.y := by
  change (c.q.hom.pt w.val.2).eval D.y = _
  erw [pt.eval_pt,c.value]

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.common_of_eq

/-! At the prescribed small section the compact model has the original
line bundle and the original branch section, pulled along the same
Cartesian map. -/
noncomputable section
set_option maxHeartbeats 940000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems

variable {K T V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (q : Pass T F.a.J)
    (eq : (e.comp A.p).comp g = G.a.zero.comp q)

abbrev narrow := A.o.comp g.toHom

lemma narrow_zero : (A.narrow g).ψ (A.smoothing he).C.t = 0 := by
  change g.ψ (A.o.ψ A.C.t) = 0
  rw [A.zero,map_zero]

lemma narrow_base :
    (A.narrow g).ψ.comp ((A.smoothing he).C.x.ψ.comp (A.smoothing he).u.ψ) =
      (A.p.comp g).ψ := by
  change (A.p.toHom.comp (A.C.x.comp (A.o.comp g.toHom))).ψ = _
  rw [← Hom.comp_assoc A.C.x,A.retract]
  rfl

variable (hm : M'.m = forgetMarks F.m) (hl : G.b.bar.hom.lineMap M'.m.L = G.m.L)

include eq hm hl in
theorem recover_line {Y : SchFT T.A}
    (c : Cart (Sp.map ((A.narrow g).ψ.comp
      ((A.smoothing he).C.x.ψ.comp (A.smoothing he).u.ψ))) Y (A.smoothing he).Z.bar) :
    ∃ k : Cart (Sp.map q.ψ) Y F.Z.bar,
      k.hom = c.hom ≫ (G.liftBar e).hom ≫ G.b.bar.hom ∧
      k.hom.lineMap F.m.L = c.hom.lineMap (A.smoothing he).m.L ∧
      k.hom.rawMap F.m.s = c.hom.rawMap (A.smoothing he).m.s := by
  let l : Cart (Sp.map (A.p.comp g).ψ) Y (A.smoothing he).Z.bar :=
    c.cast (congrArg Sp.map (A.narrow_base he g))
  let u : Cart (Sp.map e.ψ) (A.smoothing he).Z.bar G.Z.bar := G.liftBar e
  let r := (l.comp u).cast (Sp.map_comp ..).symm
  have proj : G.a.proj.comp ((e.comp A.p).comp g) = q := by
    rw [eq,← Pass.comp_assoc,G.a.retract,Pass.id_comp]
  have z (i) : ((e.comp A.p).comp g).ψ (G.a.coord i) = 0 := by
    rw [eq]
    change q.ψ (G.a.zero.ψ (G.a.coord i)) = 0
    rw [G.a.zero_coord,map_zero]
  have f : Sp.map ((A.p.comp g).ψ.comp e.ψ) ≫ Sp.map G.a.proj.ψ = Sp.map q.ψ := by
    rw [← Sp.map_comp]
    exact congrArg (fun j : Pass T F.a.J => Sp.map j.ψ) proj
  let k : Cart (Sp.map q.ψ) Y F.Z.bar := (r.comp G.b.bar).cast f
  have rk : k.hom = r.hom ≫ G.b.bar.hom := rfl
  have rl : r.hom = c.hom ≫ u.hom := rfl
  have a : M'.m.L = F.m.L := by rw [hm];rfl
  have b : M'.m.s = F.m.s := by rw [hm];rfl
  refine ⟨k,by rw [rk,rl,Category.assoc] <;> rfl,?_,?_⟩
  · have h : u.hom.lineMap G.m.L = (A.smoothing he).m.L := Repoint.line G.m e
    rw [rk,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,← a,hl,rl,
      Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,h]
  · have h : u.hom.rawMap G.m.s = (A.smoothing he).m.s := Repoint.main G.m e
    have s := (G.recover _ z r.hom Y.π r.pb.w).1
    rw [rk,← b,← s,rl,Scheme.Hom.comp_rawMap,RingHom.comp_apply,h]

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.recover_line

namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems

variable {R S : Scheme.{0}} {f : R ⟶ S} {X : SFT R} {Y : SFT S}
    {L : Y.X.Line} {s : Y.X.Raw} {A : X.X.Line} {a : X.X.Raw}
    {p : Cart f X Y} {D : DoubleCover L (s^2)} {hs : L.Reg s}
    {E : DoubleCover A (a^2)} {ha : A.Reg a}
    (c : Common p D hs E ha)

include c in
theorem Common.nodeCart :
    ∃ t : Cart f (nodes (X := X) E ha) (nodes (X := Y) D hs),
      t.Comm p (glue E ha) (glue D hs) := by
  have le : bottom E ha ≫ c.q.hom = p.hom ≫ bottom D hs := c.left
  have ri : top E ha ≫ c.q.hom = p.hom ≫ top D hs := c.right
  have ep : IsPullback p.hom (bottom E ha) (bottom D hs) c.q.hom := c.left.pb
  have eq : (node E ha ≫ p.hom) ≫ bottom D hs = (node E ha ≫ p.hom) ≫ top D hs := by
    erw [Category.assoc,← le,← Category.assoc,(square E ha).w,Category.assoc,ri,Category.assoc]
  let t := (square D hs).lift _ _ eq
  have h : t ≫ node D hs = node E ha ≫ p.hom := (square D hs).lift_fst ..
  have w : IsPullback t (node E ha) (node D hs) p.hom := by
    apply IsPullback.of_right _ h (square D hs)
    rw [h,← ri]
    exact (square E ha).paste_horiz ep
  exact ⟨⟨t,w.paste_vert p.pb⟩,h.symm⟩

include c in
theorem Common.pairCart {U V : SFT R} {u : V ⟶ U}
    {r : Cart f U Y} {t : Cart f V (nodes (X := Y) D hs)}
    (ht : t.Comm r u (glue D hs)) :
    ∃ (l : Cart (𝟙 R) (nodes (X := X) E ha) V)
      (k : Cart (𝟙 R) X U), l.Comm k (glue E ha) u := by
  obtain ⟨z,w⟩ := c.nodeCart
  exact ⟨Cart.ofIso (z.iso t),Cart.ofIso (p.iso r),
    congrArg SFT.Hom.hom (w.iso_natural ht)⟩

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.Common.pairCart
