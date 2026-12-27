import JSP1045.PrymModelFrame
import JSP1045.PrymSlideSpan
import JSP1045.PrymFitted

/-! Clear exactly one denominator on the full chart. The matrix formula
then holds after every further pullback. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Matrix
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open Lattice.Chart

variable {S : Hall} {α : Type} [Fintype α] {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}

structure LogChange (B : FreeBase (hallChart S) α) (V : Coeff B.star.U.H n)
    (M : Model B.toCurveInduction V) where
  J : Hall
  u : Pass J S
  C : FreeBase (hallChart J) α
  d : Hom C.Y.H B.Y.H
  a : Pass C.star.U.H B.star.U.H
  op : u.Principal
  pt : u.Pointed
  change : B.Radial C u d
  slide : B.Slide C u a
  eq : B.star.loc.comp a.toHom = d.comp C.star.loc
  unit : IsUnit (d.ψ M.L.a)

theorem clear_model (ft : B.Adjustable) (M : Model B.toCurveInduction V) :
    Nonempty (LogChange B V M) := by
  obtain ⟨J,u,C,d,op,pt,h,unit⟩ := ft _ M.σ M.zero M.L.nz
  obtain ⟨a,s,eq⟩ := h.onStar
  exact ⟨⟨J,u,C,d,a,op,pt,h,s,eq,unit⟩⟩

namespace LogChange
variable {M : Model B.toCurveInduction V} (L : LogChange B V M)

theorem frame {T : Hall} (f : Pass T L.C.star.U.H) :
    ∃ D : GL n T.A, ShiftGE V.grade V.grade 0 D.val ∧
      ∀ x, ((((V.pull L.a).pull f).basisChange D).P x).val = M.period (L.a.lift (f.lift x)) := by
  have u : IsUnit ((L.a.comp f).ψ (B.star.loc.ψ M.L.a)) := by
    have he : L.a.ψ (B.star.loc.ψ M.L.a) = L.C.star.loc.ψ (L.d.ψ M.L.a) :=
      RingHom.congr_fun (congrArg Hom.ψ L.eq) _
    exact (show IsUnit (L.a.ψ (B.star.loc.ψ M.L.a)) from he.symm ▸
      L.unit.map L.C.star.loc.ψ).map f.ψ
  obtain ⟨D,h,w⟩ := M.frame (L.a.comp f) u
  exact ⟨D,h,w⟩

end LogChange
end JSP1045.Prym
#print axioms JSP1045.Prym.clear_model
#print axioms JSP1045.Prym.LogChange.frame
