import JSP1045.PrymComparisonPass
import JSP1045.PrymComparisonFrame
import JSP1045.PrymDivLevel

/-! Adapt the target of a comparison. Successive changes of base
give a single free chart and a single pulled-back change of coordinates. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.CurveDetection
open PeriodRelations.FinitePlaces.PolynomialModel Tangent HallTile

variable {S T U : Hall} {α : Type} [Fintype α]
    {B : FreeBase (hallChart S) α} {C : FreeBase (hallChart T) α} {Z : FreeBase (hallChart U) α}
    {f : Pass T S} {d : Hom C.Y.H B.Y.H} {a : Pass C.star.U.H B.star.U.H}
    {g : Pass U T} {u : Hom Z.Y.H C.Y.H} {i : Pass Z.star.U.H C.star.U.H}
    {m : FI} {n : Type} [DecidableEq n] [Fintype n]

theorem FreeBase.Cartesian.comp (h : B.Cartesian f.toHom C d a)
    (j : C.Cartesian g.toHom Z u i) :
    B.Cartesian (f.comp g).toHom Z (d.comp u) (a.comp i) := by
  have k : RSq (f.comp g).ψ B.x.ψ Z.x.ψ (d.comp u).ψ := h.total.trans j.total
  refine ⟨⟨⟨Z.x.comm,(d.comp u).comm,k.sq⟩,?_⟩,
    (congrArg u.ψ h.time).trans j.time,
    fun r => (congrArg u.ψ (h.free r)).trans (j.free r),?_⟩
  · intro R _ _ x y s
    obtain ⟨p,l,r⟩ := k.lift x y s.comm
    have cp (z : U.E) : p (algebraMap U.E Z.Y.A z) = algebraMap U.E R z := by
      have b := RingHom.congr_fun l (algebraMap U.E U.A z)
      rw [RingHom.comp_apply,Z.x.comm] at b
      exact b.trans (s.left z)
    refine ⟨⟨p,cp⟩,⟨l,r⟩,fun q hq => ?_⟩
    exact AlgHom.ext (RingHom.congr_fun (k.uniq (hq.1.trans l.symm) (hq.2.trans r.symm)))
  change B.star.loc.comp (a.toHom.comp i.toHom) = _
  rw [← Hom.comp_assoc,h.onOpen,Hom.comp_assoc,j.onOpen,Hom.comp_assoc]

variable [Current] {X : Coeff B.star.U.H n} {V : Panel 2 T m}

theorem Comparison.change (D : GL n C.star.U.A)
    (cmp : Comparison V C.toCurveInduction ((X.pull a).basisChange D))
    (ca : C.Cartesian g.toHom Z u i) :
    Comparison (V.pull g) Z.toCurveInduction
      ((X.pull (a.comp i)).basisChange (GeneralLinearGroup.map i.ψ D)) := by
  refine (cmp.pull ca).copy (X.toArithmeticSystem.pull_comp a i).symm rfl ?_
  funext s
  rw [Coeff.pull_P,Coeff.basisChange_P,Coeff.basisChange_P,Coeff.pull_P,Coeff.pull_P]
  congr 1
  exact Units.ext (i.eval_matrix _ _).symm

theorem Comparison.frame {L : Coeff C.star.U.H n}
    (cmp : Comparison V C.toCurveInduction L) (snd : V.Sound) (gr : Moderate V.P)
    (un : HasUnit V) :
    ∃ (U : Hall) (g : Pass U T) (Z : FreeBase (hallChart U) α)
      (u : Hom Z.Y.H C.Y.H) (i : Pass Z.star.U.H C.star.U.H)
      (Y : Panel 2 U m) (h : (V.pull g).Map Y),
      DenseFinite g ∧ g.Pointed ∧ g.ψ.Etale ∧ C.Cartesian g.toHom Z u i ∧
      h.Mono ∧ h.Epi ∧ Framed Y ∧ Comparison Y Z.toCurveInduction (L.pull i) := by
  obtain ⟨U,g,Y,h,df,pt,et,mono,epi,prep⟩ := auto_prepare snd gr
  obtain ⟨Z,u,i,ca⟩ := C.cartesian g.toHom et
  exact ⟨U,g,Z,u,i,Y,h,df,pt,et,ca,mono,epi,(un.pull g).framed h mono prep,
    (cmp.pull ca).epi h epi⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.Comparison.frame
#print axioms JSP1045.Prym.FreeBase.Cartesian.comp
#print axioms JSP1045.Prym.Comparison.change
