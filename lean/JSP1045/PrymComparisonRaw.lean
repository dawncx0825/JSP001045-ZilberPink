import JSP1045.PrymComparisonFrame
import JSP1045.PrymPull

/-! A subquotient diagram in arbitrary bases. Only the two maps into
tensor expressions and the quotient map are needed before framing. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients HallTile

variable {H J K : Hall} {m n k : FI} {Y Z : Panel 2 H m} {Q : Panel 2 H n} {P : Panel 2 H k}

structure RawExtract (Y : Panel 2 H m) (P : Panel 2 H k) : Prop where
  target : P.Sound
  cut : ∃ (n : FI) (Q : Panel 2 H n), Q.Sound ∧
    ∃ (e : TensorExpr) (f : Q.Map (pan Y e)) (h : Q.Map P), f.Mono ∧ h.Epi
  tate : ∃ (e : TensorExpr) (u : (Panel.tate _ _ 1).Map (pan Y e)), u.Mono

theorem RawExtract.pull (a : RawExtract Y P) (g : Pass J H) :
    RawExtract (Y.pull g) (P.pull g) := by
  obtain ⟨n,Q,s,e,f,h,inj,sur⟩ := a.cut
  obtain ⟨t,u,z⟩ := a.tate
  refine ⟨a.target.pull g,⟨n,Q.pull g,s.pull g,e,?_⟩,⟨t,?_⟩⟩
  · rw [← pull_pan]
    exact ⟨f.pull g,h.pull g,inj,sur⟩
  · rw [Panel.tate,← Panel.pull_powers g,← pull_pan]
    exact ⟨u.pull g,z⟩

theorem pan_move (a : Y.Map Z) (mon : a.Mono) (epi : a.Epi) (e : TensorExpr) :
    ∃ b : (pan Y e).Map (pan Z e), b.Mono ∧ b.Epi := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.of_prerequisites
  let : Clarity := Clarity.of_prerequisites
  induction e with
  | x => exact ⟨a,mon,epi⟩
  | one => exact ⟨.id _,Panel.Map.mono_id,Panel.Map.epi_id⟩
  | plus _ _ h j =>
    obtain ⟨u,hu,ku⟩ := h
    obtain ⟨v,hv,kv⟩ := j
    exact ⟨u.sum v,Panel.Map.mono_sum hu hv,Panel.Map.epi_sum ku kv⟩
  | tens _ _ h j =>
    obtain ⟨u,hu,ku⟩ := h
    obtain ⟨v,hv,kv⟩ := j
    exact ⟨u.tensor v,Panel.Map.mono_tensor hu hv,Panel.Map.epi_tensor ku kv⟩
  | dual _ h =>
    obtain ⟨u,hu,ku⟩ := h
    obtain ⟨v,_,_,hv,kv⟩ := u.exists_inverse hu ku
    exact ⟨v.dual,Panel.Map.mono_dual.mpr kv,Panel.Map.epi_dual.mpr hv⟩

theorem RawExtract.change (a : RawExtract Y P) (q : Y.Map Z) (mon : q.Mono) (epi : q.Epi) :
    RawExtract Z P := by
  obtain ⟨n,Q,s,e,f,h,inj,sur⟩ := a.cut
  obtain ⟨t,u,z⟩ := a.tate
  obtain ⟨v,hv,_⟩ := pan_move q mon epi e
  obtain ⟨w,hw,_⟩ := pan_move q mon epi t
  exact ⟨a.target,⟨n,Q,s,e,v.comp f,h,Panel.Map.mono_comp hv inj,sur⟩,
    ⟨t,w.comp u,Panel.Map.mono_comp hw z⟩⟩

theorem Framed.pull (a : Framed Y) (g : Pass J H) : Framed (Y.pull g) := by
  have p : Prepared Y := ⟨a.sound,a.moderate,a.four,a.weight,a.grade⟩
  exact (HasUnit.pull a.unit g).framed (.id _) Panel.Map.mono_id (p.pull g)

end JSP1045.Prym
#print axioms JSP1045.Prym.RawExtract.change
#print axioms JSP1045.Prym.RawExtract.pull
