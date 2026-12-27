import JSP1045.PrymComparisonPrepare
import JSP1045.PrymComparisonAdapt

/-! One comparison and an ordinary subquotient diagram suffice to
obtain the complete framed limit cut. A further étale base change
and a quotient of the comparison panel are allowed beforehand. -/
noncomputable section
set_option maxHeartbeats 400000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open Tangent HallTile
attribute [local instance] Tangent.Edge.current
variable {S T U H : Hall} {α : Type} [Fintype α]
    {B : FreeBase (hallChart S) α} {C : FreeBase (hallChart T) α}
    {f : Pass T S} {d : Hom C.Y.H B.Y.H} {a : Pass C.star.U.H B.star.U.H}
    {g : Pass U T} {v : Pass S H}
    {m k : FI} {n l r : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
    [DecidableEq r] [Fintype r] {X : Coeff B.star.U.H n} {M : Panel 2 H l}
    {Y : Panel 2 T r} {R : Panel 2 U m} {P : Panel 2 U k}
    {D : GL n C.star.U.A}

theorem RawExtract.of_maps (snd : R.Sound)
    {b : FI} {Q : Panel 2 U b} {e t : TensorExpr}
    (m : Q.Map (pan R e)) (h : Q.Map P) (inj : m.Mono) (sur : h.Epi)
    (u : (Panel.tate _ _ 1).Map (pan R t)) (one : u.Mono) : RawExtract R P := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.of_prerequisites
  let : Clarity := Clarity.of_prerequisites
  let : HorizontalClosure := HorizontalClosure.of_prerequisites
  have qs := Panel.Sound.mono m inj (sound_pan e snd)
  exact ⟨Panel.Sound.epi h sur qs,⟨b,Q,qs,e,m,h,inj,sur⟩,⟨t,u,one⟩⟩

theorem Comparison.limit
    (cmp : Comparison Y C.toCurveInduction ((X.pull a).basisChange D))
    (ca : B.Cartesian f.toHom C d a) (df : DenseFinite f)
    (filter : ShiftGE X.grade X.grade 0 D.val)
    (dg : DenseFinite g) (et : g.ψ.Etale) (w : (Y.pull g).Map R) (epi : w.Epi)
    (snd : R.Sound) (gr : Moderate R.P) (unit : HasUnit R)
    (raw : RawExtract R P) (q : (M.pull ((v.comp f).comp g)).Map P) (mono : q.Mono) :
    LimitCut B X M v := by
  obtain ⟨A,h,Z,P',p,q',dh,_,eh,mp,ep,fr,ext,inj⟩ := raw.adapt snd gr unit q mono
  obtain ⟨C',j,i,sq⟩ := C.cartesian (g.comp h).toHom (PeriodBounds.ReturnBounds.etale_comp et eh)
  have move : ∃ b : (Y.pull (g.comp h)).Map Z, b.Epi := by
    rw [Panel.pull_comp]
    exact ⟨p.comp (w.pull h),Panel.Map.epi_comp ep epi⟩
  obtain ⟨b,hb⟩ := move
  have ct := (Comparison.change (m := FI.of r) (X := X) (C := C) (a := a)
    (g := g.comp h) D cmp sq).epi b hb
  exact ⟨A,f.comp (g.comp h),C',d.comp j,a.comp i,GeneralLinearGroup.map i.ψ D,
    m,k,Z,P',q',df.comp (dg.comp dh),ca.comp sq,filter.map' i.ψ (map_zero _),ct,fr,ext,inj⟩

theorem Comparison.limit_of_maps
    (cmp : Comparison Y C.toCurveInduction ((X.pull a).basisChange D))
    (ca : B.Cartesian f.toHom C d a) (df : DenseFinite f)
    (filter : ShiftGE X.grade X.grade 0 D.val)
    (dg : DenseFinite g) (et : g.ψ.Etale) (w : (Y.pull g).Map R) (epi : w.Epi)
    (snd : Y.Sound) (gr : Moderate Y.P) (unit : HasUnit R)
    {b : FI} {Q : Panel 2 U b} {e t : TensorExpr}
    (p : Q.Map (pan R e)) (h : Q.Map P) (inj : p.Mono) (sur : h.Epi)
    (u : (Panel.tate _ _ 1).Map (pan R t)) (one : u.Mono)
    (q : (M.pull ((v.comp f).comp g)).Map P) (mono : q.Mono) :
    LimitCut B X M v := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.of_prerequisites
  let : Clarity := Clarity.of_prerequisites
  let : HorizontalClosure := HorizontalClosure.of_prerequisites
  have sound := Panel.Sound.epi w epi (snd.pull g)
  exact cmp.limit ca df filter dg et w epi sound (moderate_quot w epi (gr.pull g)) unit
    (RawExtract.of_maps sound p h inj sur u one) q mono

end JSP1045.Prym
#print axioms JSP1045.Prym.Comparison.limit_of_maps
#print axioms JSP1045.Prym.Comparison.limit
