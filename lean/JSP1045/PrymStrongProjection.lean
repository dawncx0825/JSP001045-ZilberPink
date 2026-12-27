import JSP1045.PrymFixedCoords
import JSP1045.PrymStrongSeed
import JSP1045.PrymRelayRows
import JSP1045.PrymOpenStar
import JSP1045.PrymStarSmoothing
/-! Specialization to the inner family on the originally specified
section. The same total smoothing supports both central comparisons. -/
noncomputable section
set_option maxHeartbeats 105000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
variable {K J : Hall} {A : SchFT K.A} {M : A.X.Line} {b r : A.X.Raw}
    {W : BranchSystem M b r A.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) (P : InteriorCover W u C)

theorem star_properties :
    ∃ a : SFT.Cart (Sp.map C.star.loc.ψ) P.curve F.curve,
      a.Comm a P.flip F.flip ∧ a.hom.rawMap F.D.y = P.D.y ∧
      a.hom ≫ F.D.p ≫ F.q = P.D.p ≫ P.q := by
  obtain ⟨i,a,_,eq,t,y,co⟩ := F.star_full P
  refine ⟨a,co,y,?_⟩
  erw [← Category.assoc,t.w,Category.assoc,eq] <;> rfl

end JSP1045.Prym.WholeCover

namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central Near

variable {K T V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (q : Pass T F.a.J)
    (eq : (e.comp A.p).comp g = G.a.zero.comp q)
    (hm : M'.m = forgetMarks F.m) (hl : G.b.bar.hom.lineMap M'.m.L = G.m.L)
    (E : F.Split)
    {Z : MarkedSmoothing (K := A.genericGround) G.Z (unmarked G.Z) N}

variable [StiffGeometry]


private theorem generic_projection {L : Hall} {Y : SNC L.A} {ι : Type}
    {y : ι → (base (Sp L.A) ⟶ Y.U)} {n : ℕ} (J : MarkedSmoothing Y y n)
    (o₀ : Hom T J.C.Y.H) (hz : o₀.ψ J.C.t = 0)
    (r : J.Z.bar.X ⟶ F.Z.bar.X)
    (recov : ∀ {Y₀ : SchFT T.A}
      (b : Cart (Sp.map (o₀.ψ.comp (J.C.x.ψ.comp J.u.ψ))) Y₀ J.Z.bar),
      ∃ k : Cart (Sp.map q.ψ) Y₀ F.Z.bar,
        k.hom = b.hom ≫ r ∧ k.hom.lineMap F.m.L = b.hom.lineMap J.m.L ∧
        k.hom.rawMap F.m.s = b.hom.rawMap J.m.s)
    (dim : ∀ x, X.U.π.rdim x = 1)
    {m₀ : ℕ} {B₀ : ArithmeticSystem 2 J.C.star.U.H (Fin m₀)}
    (system : AntiMarking J.cov.curve J.cov.flip B₀)
    {C : Prop} (goal : ∀
    {D₀ : F.CompleteSplit}
    {P : WholeCover J.W J.u J.C}
    {D' : J.CompactSplit}
    {Y₀ : P.Face J.m.transverse.sr D' o₀.ψ}
    {j : Cart (Sp.map q.ψ) Y₀.Z F.Z.bar}
    {o : Common j D₀ F.m.transverse.sr Y₀.E (J.m.transverse.sr.pull Y₀.b.hom)}
    (R : F.Landing D₀ E J P o₀ q Y₀ j o)
    (E₀ : J.Split)
    (c : SFT.Cart (Sp.map J.C.star.loc.ψ) J.cov.curve P.curve)
    (hc : c.Comm c J.cov.flip P.flip)
    (root : c.hom.rawMap P.D.y = J.cov.D.y)
    (projection : c.hom ≫ P.D.p ≫ P.q = J.cov.D.p ≫ J.cov.q)
    (aligned : j.hom = Y₀.b.hom ≫ r)
    (line : j.hom.lineMap F.m.L = Y₀.b.hom.lineMap J.m.L)
    (sectionEq : j.hom.rawMap F.m.s = Y₀.b.hom.rawMap J.m.s)
    {m : ℕ} {B : ArithmeticSystem 2 J.C.star.U.H (Fin m)}
    (M₀ : AntiMarking J.cov.curve J.cov.flip B)
    , C) : C := by
  let D := Classical.choice F.complete_split
  let P := Classical.choice J.whole
  let D₂ := Classical.choice J.compact_split
  let E₀ := Classical.choice J.split_exists
  obtain ⟨c,h,y,pr⟩ := P.star_properties (A := J.Z.bar) J.cov
  let B := Classical.choice (P.face_cart J.m.transverse.sr D₂ o₀.ψ hz)
  obtain ⟨k,al,le,se⟩ := recov B.b
  obtain ⟨a⟩ := common_of_eq k D F.m.transverse.sr B.E (J.m.transverse.sr.pull B.b.hom) le se
  let R := Classical.choice (F.open_landing D E J P o₀ q B k a dim)
  exact @goal D P D₂ B k a R E₀ c h y pr al le se m₀ B₀ system

include hm hl eq in
theorem withProjection (dim : ∀ x, X.U.π.rdim x = 1)
    {C : Prop} (goal : ∀
    {D₀ : F.CompleteSplit}
    {P : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    {D' : (A.smoothing he).CompactSplit}
    {Y₀ : P.Face (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ}
    {j : Cart (Sp.map q.ψ) Y₀.Z F.Z.bar}
    {o : Common j D₀ F.m.transverse.sr Y₀.E ((A.smoothing he).m.transverse.sr.pull Y₀.b.hom)}
    (R : F.Landing D₀ E (A.smoothing he) P (A.narrow g) q Y₀ j o)
    (E₀ : (A.smoothing he).Split)
    (c : SFT.Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve P.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip P.flip)
    (root : c.hom.rawMap P.D.y = (A.smoothing he).cov.D.y)
    (projection : c.hom ≫ P.D.p ≫ P.q = (A.smoothing he).cov.D.p ≫ (A.smoothing he).cov.q)
    (aligned : j.hom = Y₀.b.hom ≫ (G.liftBar e).hom ≫ G.b.bar.hom)
    (line : j.hom.lineMap F.m.L = Y₀.b.hom.lineMap (A.smoothing he).m.L)
    (sectionEq : j.hom.rawMap F.m.s = Y₀.b.hom.rawMap (A.smoothing he).m.s)
    {m : ℕ} {B : ArithmeticSystem 2 A.C.star.U.H (Fin m)}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    , C) : C := by
  have sys := A.smoothing_system he
  exact generic_projection q E (A.smoothing he) (A.narrow g) (A.narrow_zero he g)
    ((G.liftBar e).hom ≫ G.b.bar.hom) (fun b => A.recover_line he g q eq hm hl b)
    dim (B₀ := sys.choose_spec.choose) (Classical.choice sys.choose_spec.choose_spec.1) goal

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.withProjection

end
