import JSP1045.PrymVanPacket
import JSP1045.PrymDivClock

/-! Nodes of the pulled-back pencil are the points over critical values
at which the root coordinate vanishes. -/
noncomputable section
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Scheme Set Filter Topology
open OAI.NumberTheory.Transcendence Analytic Betti MumfordTate.M
open DoubleCover

variable {R : Type} [CommRing R] {X : SchFT R} {Y : SchFT ℂ}
    {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)
    {σ : R →+* ℂ} (b : SFT.Cart (Sp.map σ) Y X)
    (D : W.system) (u v : W.ι → ℂ) {i : W.ι} (hi : v i ≠ 0)

abbrev family := W.projected D (split i u v hi) σ

abbrev P := MumfordTate.M.Pencil.PB (W.family D u v hi (σ := σ)) 0

abbrev q (z : W.P D u v hi (σ := σ)) := curve X.π (Sp.pt σ) D z.val.1

abbrev τ (z : W.P D u v hi (σ := σ)) := z.val.2

def nodes : Set (W.P D u v hi (σ := σ)) :=
  {z | ∃ x ∈ (W.pull b.pb).critical u v,
    W.q D u v hi z = W.view b v x ∧ z.val.2 = (W.pull b.pb).time u v x}

lemma parameters_on (z : W.P D u v hi (σ := σ)) :
    params X.π (Sp.pt σ) D z.val.1 = u + z.val.2 • v := by
  rw [← split_line i u v hi]
  apply (split i u v hi).injective
  rw [Homeomorph.apply_symm_apply]
  exact z.prop

lemma value_zero (z : W.P D u v hi (σ := σ)) {x : ((W.pull b.pb).away v).ratPt}
    (hx : W.q D u v hi z = W.view b v x)
    (ht : z.val.2 = (W.pull b.pb).time u v x) :
    root X.π (Sp.pt σ) D z.val.1 = 0 := by
  apply sq_eq_zero_iff.mp
  rw [equation,eval_delta,W.parameters_on D u v hi z]
  change coef W.w _ _ _ (W.q D u v hi z) = _
  rw [hx,view,← W.eval_section]
  exact ((W.pull b.pb).eval_line_zero_iff u v x z.val.2).mpr ht

def criticalPoint (z : W.nodes b D u v hi) : ((W.pull b.pb).away v).ratPt :=
  z.prop.choose

lemma critical_spec (z : W.nodes b D u v hi) :
    W.criticalPoint b D u v hi z ∈ (W.pull b.pb).critical u v ∧
    W.q D u v hi z.val = W.view b v (W.criticalPoint b D u v hi z) ∧
    z.val.val.2 = (W.pull b.pb).time u v (W.criticalPoint b D u v hi z) :=
  z.prop.choose_spec

lemma critical_inj : Function.Injective (W.criticalPoint b D u v hi) := by
  intro a c h
  obtain ⟨-,ea,ta⟩ := W.critical_spec b D u v hi a
  obtain ⟨-,ec,tc⟩ := W.critical_spec b D u v hi c
  rw [h] at ea ta
  have et := ta.trans tc.symm
  refine Subtype.ext (Subtype.ext (Prod.ext (recognize X.π (Sp.pt σ) D _ _ ?_ ?_ ?_) et))
  · exact ea.trans ec.symm
  · rw [W.parameters_on D u v hi a.val,W.parameters_on D u v hi c.val,et]
  · rw [W.value_zero b D u v hi a.val ea ta,W.value_zero b D u v hi c.val ec tc]

variable [Smooth X.π] [IsLocallyNoetherian X.X]

lemma move (p : (W.pull b.pb).Pencil u v) (z : W.P D u v hi (σ := σ))
    (hz : z ∉ W.nodes b D u v hi) :
    CanMove (MumfordTate.M.Pencil.proj (W.family D u v hi) 0) ∅ z := by
  have : Smooth Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  refine CanMove.pullback_subtype (j := MumfordTate.M.Pencil.line (0 : Side i))
    (W.can_move D (split i u v hi) z.val.1 ?_) (ContinuousMap.continuous _)
  obtain ⟨x,hx⟩ := (points b).surjective (W.q D u v hi z)
  refine W.smooth_fiber b D _ x hx.symm ?_
  rw [W.parameters_on D u v hi z]
  intro n
  have hzero := (pt.eval_eq_zero_iff x.val _).mpr n
  have ne : coef W.w X.π (Sp.pt σ) v (points b x) ≠ 0 := by
    rw [← W.eval_section,pt.eval_ne_zero_iff]
    by_contra bad
    have hu := p.disjoint _ bad
    rw [W.eval_section,coef_linear,← W.eval_section,← W.eval_section,
      (pt.eval_eq_zero_iff ..).mpr bad,mul_zero,add_zero] at hzero
    exact (pt.eval_eq_zero_iff ..).mp hzero hu
  obtain ⟨y,hy⟩ := (W.range_view b v _).mpr ne
  have e : ((W.pull b.pb).inc v).pt y = x := (points b).injective hy
  subst x
  have t := ((W.pull b.pb).eval_line_zero_iff u v y z.val.2).mp hzero
  exact (W.pull b.pb).coord_time t (fun m => hz ⟨y,m,hx.symm,t⟩)

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.move
