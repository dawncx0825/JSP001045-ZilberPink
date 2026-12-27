import JSP1045.PinkJacobiHeight
import JSP1045.PinkPolarImmersion

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open AlgebraicGeometry.PSpace Exponential.Siegel ThetaSpace Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets
open JSP1045.Jacobi
namespace PolarOrigin

variable {m n : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    (D : ∀ i, DarbouxChart (A.form i)) [BasisBounds.{0}] (G : Grid (D none).g)
    {q : m.Hom n}

theorem descend_period (hq : q.φ.RQ) (i : Option (PairIndex m)) :
    ∃ t : n.dom → Mat (D none).g, Continuous t ∧ ∀ x, t (q.onDom x) = (D i).tau x := by
  choose s e using q.surj hq.1
  let t := (D i).tau ∘ s
  have r (x) : t (q.onDom x) = (D i).tau x := (D i).tau_eq_of_pure q hq (e _)
  refine ⟨t,continuous_iff_continuousAt.mpr ?_,r⟩
  intro y
  obtain ⟨x,rfl⟩ := q.surj hq.1 y
  obtain ⟨u,_,hu,j⟩ := q.local_section hq.1 x
  refine (((D i).hol_tau (u (q.onDom x))).continuousAt.comp hu.continuousAt).congr ?_
  filter_upwards [j] with z hz
  exact (r (u z)).symm.trans (congrArg t hz)

theorem center_bound (hq : q.φ.RQ) {S : Set n.dom} (hs : IsCompact S)
    {W : Set p.V} (hw : IsCompact W) {C : Set (fibreOpen (PairIndex m) G.I)} (hc : IsCompact C) :
    ∃ B : ℝ, ∀ x, q.onDom x ∈ S → O.middle p x ∈ W → O.fibre D G x ∈ C →
      ∀ j k, |(O.center x j k).im| ≤ B := by
  choose t ct et using descend_period D hq
  let X := n.dom × p.V × fibreOpen (PairIndex m) G.I
  let a (i) (y : X) : State (D none).g := (t i y.1,(D i).right *ᵥ y.2.1)
  have ca (i) : Continuous (a i) := ((ct i).comp continuous_fst).prodMk
    ((D i).right.mulVecLin.toContinuousLinearMap.continuous.comp continuous_snd.fst)
  have va (i) (y : X) : IsSiegel (a i y).1 := by
    obtain ⟨x,e⟩ := q.surj hq.1 y.1
    change IsSiegel (t i y.1)
    rw [← e,et]
    exact (D i).siegel (A.pos i x)
  let r (y : X) (l : PairIndex m) : ℝ :=
    (logRatio G (a none y) (a (some l) y) -
      Real.log (balance (y.2.2.val.2 l))) / Real.pi
  have cr : Continuous r := by
    refine continuous_pi fun l => Continuous.div_const (Continuous.sub ?_ ?_) _
    · exact continuous_iff_continuousAt.mpr fun y =>
        logRatio_cont G (ca none).continuousAt (ca _).continuousAt (va _ y) (va _ y)
    · exact ((balance_fibre l).comp continuous_snd.snd).log
        (fun y => (balance_pos y.2.2 l).ne')
  obtain ⟨B,b⟩ := (hs.prod (hw.prod hc)).exists_bound_of_continuousOn cr.continuousOn
  refine ⟨B,fun x sx wx cx j k => ?_⟩
  let y : X := (q.onDom x,O.middle p x,O.fibre D G x)
  have e : (O.center x j k).im = r y (j,k) := by
    rw [O.center_im D G (j,k) x]
    simp only [r,a,y,et,normalSize,dataAt]
    rfl
  rw [e,← Real.norm_eq_abs]
  exact (norm_le_pi_norm (r y) (j,k)).trans (b y ⟨sx,wx,cx⟩)

end PolarOrigin
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.PolarOrigin.center_bound
