import JSP1045.SliceBase
import JSP1045.PanelGauge
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-! Move the injection to the curve across the two independent changes
of basis. Both finite covers remain arbitrary. -/
noncomputable section
namespace JSP1045.Prym

open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period PanelGauge

variable {L H J K : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {l : FI} {V : Panel 2 L n} {M : Panel 2 K l}

theorem through_gauge (u : Pass H L) (C : GL n ℚ) (D : GL n H.A)
    (f : Pass J H) (g : Pass K J)
    (q : (V.pull (u.comp (f.comp g))).Map M) (hi : q.Mono) :
    ∃ h : (((panel (V.dual.pull u) C D).pull f).dual.pull g).Map M, h.Mono := by
  have onto : (toPanel (V.dual.pull u) C D).Epi := mulVec_surjective_iff_isUnit.mpr C.isUnit
  have mono := Panel.Map.mono_dual.mpr onto
  have middle : ∃ a : ((panel (V.dual.pull u) C D).dual).Map (V.pull u), a.Mono := by
    have h : ∃ a : ((panel (V.dual.pull u) C D).dual).Map (V.dual.pull u).dual, a.Mono :=
      ⟨_,mono⟩
    rw [Panel.pull_dual,bidual (k := FI.of n)] at h
    exact h
  obtain ⟨a,ma⟩ := middle
  have e : ∃ t : ((V.pull u).pull (f.comp g)).Map M, t.Mono := by
    rw [← Panel.pull_comp]
    exact ⟨q,hi⟩
  obtain ⟨t,mt⟩ := e
  rw [← Panel.pull_dual,← Panel.pull_comp]
  exact ⟨t.comp (a.pull (f.comp g)),Panel.Map.mono_comp mt ma⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.through_gauge
