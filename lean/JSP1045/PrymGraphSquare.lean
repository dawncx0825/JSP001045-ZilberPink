import JSP1045.HallDominance
import OAI.NumberTheory.Transcendence.MixedTate.BG.Ring
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleLocalization

/-! Refine a principal chart and an arithmetic cover simultaneously. -/
noncomputable section
namespace JSP1045.Prym.Graph
open Set HallTile OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
variable {H T W U : Hall} {f : Pass T H} {g : Pass U T}

theorem cancel (hf : f.Principal) (h : DenseFinite (f.comp g)) : DenseFinite g := by
  constructor
  · intro s hs
    exact (h.finite _ (hs.image f.toHom.pt)).subset (fun t ht =>
      ⟨g.toHom.pt t,ht,rfl⟩)
  intro a ha
  obtain ⟨b,hb,k⟩ := h.dense a ha
  refine ⟨f.ψ b,(map_ne_zero_iff _ hf.injective).mpr hb,?_⟩
  intro t ht
  obtain ⟨w,hw,e⟩ := k (show f.toHom.pt t ∈ {s : H.Pt | s b ≠ 0} from ht)
  exact ⟨w,hw,hf.pt_injective e⟩

theorem square [GeometricPeriods.Tin] (pf : f.Pointed) (op : f.Principal) {d : Pass W H} (pd : d.Pointed)
    (et : d.ψ.Etale) (fin : d.ψ.Finite) (sur : Function.Surjective d.lift) :
    ∃ (U : Hall) (g : Pass U T) (p : Pass U W), g.Pointed ∧ p.Pointed ∧
      f.comp g = d.comp p ∧ DenseFinite g ∧ g.ψ.Etale := by
  obtain ⟨U,p,pp,po,g,pg,e⟩ := Around.factor pf op d pd
  refine ⟨U,g,p,pg,pp,e,cancel op ?_,MixedTate.BG.et_cancel op.etale ?_⟩
  · rw [e]
    exact (DenseFinite.cover fin sur).comp (.principal po)
  change (f.comp g).ψ.Etale
  rw [e]
  exact PeriodBounds.ReturnBounds.etale_comp et po.etale

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.square
