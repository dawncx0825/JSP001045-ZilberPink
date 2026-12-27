import JSP1045.PrymComparisonRaw

/-! Normalize the middle and quotient of a subquotient diagram.
Their polynomial growth follows from the ambient one, even if the
middle and quotient bases are not adapted to either filtration. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients HallTile
variable {H J K : Hall} {m n k : FI} {Y : Panel 2 H m} {P : Panel 2 H k}

theorem RawExtract.prepare (a : RawExtract Y P) (gr : Moderate Y.P) :
    ∃ (U : Hall) (r : Pass U H) (P' : Panel 2 U k) (j : (P.pull r).Map P'),
      DenseFinite r ∧ r.Pointed ∧ r.ψ.Etale ∧ j.Mono ∧ j.Epi ∧ Extract (Y.pull r) P' := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.of_prerequisites
  let : Clarity := Clarity.of_prerequisites
  obtain ⟨n,Q,s,e,f,h,inj,sur⟩ := a.cut
  obtain ⟨t,u,z⟩ := a.tate
  have growth : Moderate Q.P := moderate_sub f inj (moderate_pan (Y := Y) e gr)
  have pg : Moderate P.P := moderate_quot h sur growth
  obtain ⟨J,g,R,i,dg,ptg,eg,mi,ei,prep⟩ := auto_prepare s growth
  obtain ⟨b,_,_,mb,eb⟩ := i.exists_inverse mi ei
  obtain ⟨U,w,D,j,dw,ptw,ew,mj,ej,pr⟩ := auto_prepare (a.target.pull g) (pg.pull g)
  refine ⟨U,g.comp w,D,?_⟩
  rw [Panel.pull_comp]
  refine ⟨j,dg.comp dw,ptg.comp ptw,PeriodBounds.ReturnBounds.etale_comp eg ew,mj,ej,pr,
    ⟨n,R.pull w,prep.pull w,e,?_⟩,⟨t,?_⟩⟩
  · rw [← pull_pan,Panel.pull_comp]
    have xi : ((f.pull g).comp b).Mono := Panel.Map.mono_comp inj mb
    have ye : ((h.pull g).comp b).Epi := Panel.Map.epi_comp sur eb
    exact ⟨((f.pull g).comp b).pull w,j.comp (((h.pull g).comp b).pull w),
      xi,Panel.Map.epi_comp ej ye⟩
  · rw [Panel.tate,← Panel.pull_powers (g.comp w),← pull_pan]
    exact ⟨u.pull (g.comp w),z⟩

variable {l : Type} [Fintype l] [DecidableEq l] {M : Panel 2 K l} {v : Pass H K}

theorem RawExtract.adapt (a : RawExtract Y P)
    (snd : Y.Sound) (gr : Moderate Y.P) (unit : HasUnit Y)
    (q : (M.pull v).Map P) (mono : q.Mono) :
    ∃ (U : Hall) (f : Pass U H) (Z : Panel 2 U m) (P' : Panel 2 U k)
      (h : (Y.pull f).Map Z) (q' : (M.pull (v.comp f)).Map P'),
      DenseFinite f ∧ f.Pointed ∧ f.ψ.Etale ∧ h.Mono ∧ h.Epi ∧ Framed Z ∧
      Extract Z P' ∧ q'.Mono := by
  obtain ⟨J,g,R,i,dg,ptg,eg,mi,ei,prep⟩ := auto_prepare snd gr
  have frame := (unit.pull g).framed i mi prep
  obtain ⟨U,w,D,j,dw,ptw,ew,mj,_,ex⟩ := ((a.pull g).change i mi ei).prepare frame.moderate
  refine ⟨U,g.comp w,R.pull w,D,?_⟩
  rw [Panel.pull_comp,← Pass.comp_assoc,Panel.pull_comp,Panel.pull_comp]
  exact ⟨i.pull w,j.comp ((q.pull g).pull w),dg.comp dw,ptg.comp ptw,
    PeriodBounds.ReturnBounds.etale_comp eg ew,mi,ei,frame.pull w,ex,Panel.Map.mono_comp mj mono⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.RawExtract.prepare
#print axioms JSP1045.Prym.RawExtract.adapt
