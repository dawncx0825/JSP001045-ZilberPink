import JSP1045.PrymLinear

/-! Smoothness of the pulled back cover is intrinsic to its defining
equation. No choice of projective realization enters the conclusion. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink Jacobi

theorem smooth_transfer {X T X' T' : Scheme.{0}} {π : X ⟶ T} {π' : X' ⟶ T'}
    {i : X' ⟶ X} {j : T' ⟶ T} (sq : IsPullback i π' π j)
    {L : X.Line} {d : X.Raw} (D : DoubleCover L d)
    (smooth : ∀ (U : Scheme.{0}) (q : U ⟶ D.Y) (f : U ⟶ T'),
      IsPullback q f (D.p ≫ π) j → Smooth f)
    {d' : X'.Raw} (eq : i.rawMap d = d') (D' : DoubleCover (i.lineMap L) d') :
    Smooth (D'.p ≫ π') := by
  subst d'
  have p := IsPullback.of_hasPullback D.p i
  have := smooth _ _ _ (p.paste_vert sq)
  have rt := D.universal.baseChange p
  let e := rt.equiv D'.universal
  have g : e.hom ≫ pullback.snd D.p i = D'.p := rt.map_p D'.universal.toRoot
  rw [← g,Category.assoc]
  infer_instance

namespace FreeBase
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S : AffineChart E} {α : Type} [Fintype α] (B : FreeBase S α)
    {X : Scheme.{0}} (π : X ⟶ Sp B.Y.A)

def interior (s h : X.Raw) (w : α → X.Raw) {Y : Scheme.{0}}
    (a : Y ⟶ X) (p : Y ⟶ Sp B.star.U.A) : Y.Raw :=
  Node.disc (a.rawMap s) (a.rawMap h) (p.spCoord (B.star.loc.ψ B.t))
    (∑ j, p.spCoord (B.star.loc.ψ (B.k j)) * a.rawMap (w j))

theorem interior_eq (s h : X.Raw) (w : α → X.Raw)
    {C : FreeBase S α} {l : PeriodBounds.MarkedSystems.Hom C.Y.H B.Y.H}
    (ct : C.t = l.ψ B.t) (ck : C.k = l.ψ ∘ B.k) {Y : Scheme.{0}}
    {a : Y ⟶ X} {p : Y ⟶ Sp C.star.U.A}
    (sq : IsPullback a p π (Sp.map (C.star.loc.ψ.comp l.ψ))) :
    a.rawMap (B.family π s h w) = C.interior s h w a p := by
  have e (r : B.Y.A) : a.rawMap (π.spCoord r) = p.spCoord (C.star.loc.ψ (l.ψ r)) := by
    rw [← Scheme.Hom.comp_spCoord,sq.w,Scheme.Hom.spCoord_comp_map]
    rfl
  simp only [family,Node.pull,interior,combine,map_sum,map_mul,e,ct,ck,Function.comp_apply]

include π in
lemma two_unit (x : X) : IsUnit (2 : X.Os x) := by
  let f : E →+* X.Os x := (π.mapOs x).comp
    ((((Sp B.Y.A).ptOs (π x)).toRingHom).comp (algebraMap E B.Y.A))
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : E) ≠ 0)).map f

end FreeBase
end JSP1045.Prym
#print axioms JSP1045.Prym.smooth_transfer
#print axioms JSP1045.Prym.FreeBase.interior_eq
