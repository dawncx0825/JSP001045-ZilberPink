import JSP1045.PanelAffine
import JSP1045.PrymTransport
import JSP1045.HallDominance
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-! Adapted frames obtained through a specified point. The actual
change-of-frame morphism is retained for later subquotients. -/
noncomputable section
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients HallTile
variable {H J : Hall} {m n : FI} {V : Panel 2 H m}

theorem auto_prepare (sound : V.Sound) (modr : Moderate V.P) :
    ∃ (J : Hall) (g : Pass J H) (Y : Panel 2 J m) (h : (V.pull g).Map Y),
      DenseFinite g ∧ g.Pointed ∧ g.ψ.Etale ∧ h.Mono ∧ h.Epi ∧ Prepared Y := by
  obtain ⟨K,u,r,C,D,J,f,i,b,hu,hs,et,fin,eq,surj,hb,_⟩ := panel_affine sound modr H.zero
  have pu : u.Principal := ⟨r,hu⟩
  let Y := PanelGauge.panel (V.pull u) C D
  let h := PanelGauge.toPanel (V.pull u) C D
  have hi : h.Mono := mulVec_injective_of_isUnit C.isUnit
  have he : h.Epi := mulVec_surjective_iff_isUnit.mpr C.isUnit
  have step : ∃ w : (V.pull (u.comp f)).Map (Y.pull f), w.Mono ∧ w.Epi := by
    rw [Panel.pull_comp]
    exact ⟨h.pull f,hi,he⟩
  obtain ⟨w,wi,we⟩ := step
  refine ⟨J,u.comp f,Y.pull f,w,(DenseFinite.principal pu).comp (DenseFinite.cover fin surj),
    Pass.Pointed.comp hs eq, PeriodBounds.ReturnBounds.etale_comp pu.etale et,wi,we,?_⟩
  exact prepared_of_box (k := m) b hb (moderate_quot w we (modr.pull _))

def HasUnit (V : Panel 2 H m) : Prop := ∃ u : (Panel.tate _ _ 0).Map V, u.Mono

theorem HasUnit.pull (hu : HasUnit V) (g : Pass J H) : HasUnit (V.pull g) := by
  obtain ⟨u,h⟩ := hu
  unfold HasUnit
  rw [Panel.tate,← Panel.pull_powers g]
  exact ⟨u.pull g,h⟩

theorem HasUnit.framed (hu : HasUnit V) {W : Panel 2 H n}
    (f : V.Map W) (inj : f.Mono) (p : Prepared W) : Framed W := by
  obtain ⟨u,h⟩ := hu
  exact ⟨p.sound,p.moderate,p.four,p.weight,p.grade,⟨f.comp u,Panel.Map.mono_comp inj h⟩⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.auto_prepare
#print axioms JSP1045.Prym.HasUnit.framed
