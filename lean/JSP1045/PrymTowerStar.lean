import JSP1045.PrymRayProbe
import JSP1045.PrymRayTransport
import JSP1045.PrymTowerUniversal

/-! Choose the smoothing only after framing the compact node system.
The base of the zero-section test is consequently a pointed principal
open both for the panel and for the original moving family. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    (e : Pass V F.a.J)

abbrev Family.liftBar (F : Family (K := K) M) (e : Pass V F.a.J) :=
  F.Z.bar.cart (Sp.map e.ψ)

structure Star (F : Family (K := K) M) (e : Pass V F.a.J) where
  W : BranchSystem ((F.liftBar e).hom.lineMap F.m.L)
    ((F.liftBar e).hom.rawMap F.m.s) ((F.liftBar e).hom.rawMap F.m.h)
    (F.Z.bar.baseChange (Sp.map e.ψ)).π
  S : Hall
  p : Pass S V
  pp : p.Pointed
  hp : p.Principal
  C : FreeBase (hallChart S) W.ι
  tm : IsUnit (C.time^2-1)
  cov : InteriorCover W p C
  o : Hom S C.Y.H
  retract : C.x.comp o = Hom.id S
  zero : o.ψ C.t = 0
  s : S.Mark
  inj : Injective (S.eval s)

theorem star_exists : Nonempty (Star F e) := by
  let r := F.liftBar e
  let Y := F.Z.bar.baseChange (Sp.map e.ψ)
  have : Smooth Y.π := MorphismProperty.of_isPullback (P := @Smooth) r.pb inferInstance
  have : IsProjective Y.π := IsProjective.of_isPullback r.pb inferInstance
  have : IsProper Y.π := IsProjective.isProper _
  have t := F.m.transverse.pull r.pb
  obtain ⟨W⟩ := t.linear
  obtain ⟨S,p,C,hp,pp,tm,⟨cov⟩⟩ := common_interior (K := V) W t
  obtain ⟨o,h,z,_⟩ := C.reach 1 one_ne_zero
  obtain ⟨s,inj⟩ := S.dense_loc_injective.nonempty
  exact ⟨⟨W,S,p,pp,hp,C,tm,cov,o,h,z,s,inj⟩⟩

theorem Star.return_over (A : Star F e) (he : e.Principal) (pe : e.Pointed)
    {J : Hall} (j : Pass J K) (pj : j.Pointed) :
    ∃ (H : Hall) (p : Pass H J) (g : Pass H A.S),
      p.Pointed ∧ p.Principal ∧ g.Pointed ∧
      (e.comp A.p).comp g = F.a.zero.comp (j.comp p) ∧
      F.a.proj.comp ((e.comp A.p).comp g) = j.comp p ∧
      ∀ i, ((e.comp A.p).comp g).ψ (F.a.coord i) = 0 :=
  F.landing_over (e.comp A.p) (he.comp A.hp) (pe.comp A.pp) j pj

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.star_exists
#print axioms JSP1045.Prym.NodeOrbit.Star.return_over
