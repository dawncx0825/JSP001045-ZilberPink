import JSP1045.PrymDivCartesian
import JSP1045.PrymDivAvoid
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Squares

/-! Scheme-theoretic base change of the chart and its punctured open.
Although the fields of constants can differ, the pushout is the full
ring pushout. The new base already contains all the new constants. -/
noncomputable section
set_option maxHeartbeats 140000
namespace JSP1045.Prym.FreeBase.Cartesian
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open PeriodRelations.FinitePlaces.PolynomialModel

variable {S T : Hall} {α : Type} [Finite α]
    {B : FreeBase (hallChart S) α} {C : FreeBase (hallChart T) α}
    {f : Hom T S} {d : Hom C.Y.H B.Y.H} {a : Pass C.star.U.H B.star.U.H}
    (h : B.Cartesian f C d a)
include h

lemma base : f.comp C.x = B.x.comp d := Hom.ext h.square.square.comm

lemma punctured (r : B.Y.A) :
    a.ψ (B.star.loc.ψ r) = C.star.loc.ψ (d.ψ r) :=
  RingHom.congr_fun (congrArg Hom.ψ h.onOpen) r

omit h in
lemma slide {u : Pass T S} (g : B.Cartesian u.toHom C d a) :
    B.Slide C u a := by
  refine ⟨Hom.ext (RingHom.ext fun r => ?_),?_,fun i => ?_⟩
  · exact (g.punctured (B.x.ψ r)).trans
      (congrArg C.star.loc.ψ (RingHom.congr_fun g.square.square.comm.symm r))
  · exact (g.punctured B.t).trans (congrArg C.star.loc.ψ g.time)
  · exact (g.punctured (B.k i)).trans (congrArg C.star.loc.ψ (g.free i))

theorem total : RSq f.ψ B.x.ψ C.x.ψ d.ψ := by
  refine ⟨h.square.square.comm,?_,?_⟩
  · intro R _ q r eq
    let := (q.comp (algebraMap T.E T.A)).toAlgebra
    have right (e : S.E) :
        r (algebraMap S.E B.Y.A e) = q (algebraMap T.E T.A (IntermediateField.inclusion f.le e)) := by
      have ev := RingHom.congr_fun eq (algebraMap S.E S.A e)
      rw [RingHom.comp_apply,RingHom.comp_apply,f.comm,B.x.comm] at ev
      exact ev.symm
    obtain ⟨t,ht⟩ := (h.square.universal q r ⟨fun _ => rfl,right,eq⟩).exists
    exact ⟨t.toRingHom,ht⟩
  · intro R _ p q lp lq
    apply RingHom.ext
    refine h.square.generates (p.eqLocus q) ?_ (RingHom.congr_fun lp) (RingHom.congr_fun lq)
    intro c
    have h0 := RingHom.congr_fun lp (algebraMap T.E T.A c)
    rw [RingHom.comp_apply,RingHom.comp_apply,C.x.comm] at h0
    exact h0

theorem puncture : RSq d.ψ B.star.loc.ψ C.star.loc.ψ a.ψ := by
  refine ⟨(congrArg Hom.ψ h.onOpen).symm,?_,?_⟩
  · intro R _ p q eq
    let := C.star.loc.ψ.toAlgebra
    have := C.star.inlet.away
    have z : IsUnit (p C.t) := by
      rw [← h.time,← RingHom.comp_apply,eq]
      exact B.star.inlet.unit.map q
    let k := IsLocalization.Away.lift C.t z (S := C.star.U.A)
    have ex : k.comp C.star.loc.ψ = p := RingHom.ext fun r => IsLocalization.Away.lift_eq C.t z r
    refine ⟨k,ex,B.star.surj _ _ ?_⟩
    have hp : a.ψ.comp B.star.loc.ψ = C.star.loc.ψ.comp d.ψ := congrArg Hom.ψ h.onOpen
    rw [RingHom.comp_assoc,hp,← RingHom.comp_assoc,ex,eq]
  · intro R _ p q lp _
    exact C.star.surj p q lp

theorem interior : RSq f.ψ (B.x.comp B.star.loc).ψ (C.x.comp C.star.loc).ψ a.ψ :=
  (h.total.flip.trans h.puncture.flip).flip

theorem etale (hf : f.ψ.Etale) : d.ψ.Etale ∧ a.ψ.Etale :=
  ⟨h.total.etale hf,h.interior.etale hf⟩

theorem finite (hf : f.ψ.Finite) : d.ψ.Finite ∧ a.ψ.Finite :=
  ⟨h.total.property RingHom.finite_isStableUnderBaseChange hf,
    h.interior.property RingHom.finite_isStableUnderBaseChange hf⟩

open AlgebraicGeometry CategoryTheory

theorem pullback : IsPullback (Sp.map C.x.ψ) (Sp.map d.ψ) (Sp.map f.ψ) (Sp.map B.x.ψ) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ h.total.isPushout

theorem pullback_open :
    IsPullback (Sp.map (C.x.comp C.star.loc).ψ) (Sp.map a.ψ)
      (Sp.map f.ψ) (Sp.map (B.x.comp B.star.loc).ψ) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ h.interior.isPushout

end JSP1045.Prym.FreeBase.Cartesian
#print axioms JSP1045.Prym.FreeBase.Cartesian.pullback
#print axioms JSP1045.Prym.FreeBase.Cartesian.pullback_open
#print axioms JSP1045.Prym.FreeBase.Cartesian.slide
#print axioms JSP1045.Prym.FreeBase.Cartesian.finite
