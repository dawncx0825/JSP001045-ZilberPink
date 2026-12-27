import JSP1045.PrymDivChartLog

/-! Lift an axis with semialgebraic germs to the punctured marked chart. -/
noncomputable section
set_option maxHeartbeats 195000
namespace JSP1045.Prym.Lattice.Chart
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice Jacobi Geo
open scoped Matrix.Norms.Operator

variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {σ : b.Y.A →+* ℂ} {p : ℂ → b.Y.Pt}
    {a : ℂ → (H b).Mark} {V : Coeff (H b) n}

structure Probe (b : CurveInduction S) (σ : b.Y.A →+* ℂ) (p : ℂ → b.Y.Pt) : Prop where
  axis : Axis b.t σ (fun z => (p z).toRingHom)
  cont : ∀ᶠ z in high, ContinuousAt p z
  step : ∀ z, p (z+1) = p z
  fixed : ∀ z i, p z (b.ξ i) = σ (b.ξ i)
  simple : ∀ r, ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ SA Set.univ f ∧
    ∀ᶠ z in high, p z r = f (q z)

def Rides (b : CurveInduction S) (p : ℂ → b.Y.Pt) (a : ℂ → (H b).Mark) :=
  ∀ᶠ z in high, b.star.loc.pt ((H b).loc (a z)) = p z

lemma Rides.eq (r : Rides b p a) :
    ∀ᶠ z in high, along b a z = (p z).toRingHom :=
  r.mono fun _ hz => congrArg Sol.toRingHom hz

lemma Probe.meridian (d : Probe b σ p) (V : Coeff (H b) n) :
    ∃ (a : ℂ → (H b).Mark) (T : GL n ℂ), Rides b p a ∧ Meridian V.toArithmeticSystem a T := by
  classical
  let g := Function.invFun b.star.loc.pt ∘ p
  have eq : p =ᶠ[high] b.star.loc.pt ∘ g := by
    filter_upwards [d.axis.time] with z hz
    refine (Function.invFun_eq ?_).symm
    change p z ∈ Set.range b.star.loc.pt
    rw [b.star.range_pt]
    exact hz.trans_ne (q_ne z)
  have cg : ∀ᶠ z in high, ContinuousAt g z := by
    filter_upwards [d.cont,high_nhds eq] with z hz he
    exact b.star.openImm.isOpenEmbedding.isEmbedding.continuousAt_iff.mpr (hz.congr he)
  obtain ⟨a,ca,la⟩ := high_lift (H := H b) cg
  have r : Rides b p a := by
    filter_upwards [eq,la] with z ez lz
    exact (congrArg b.star.loc.pt lz).trans ez.symm
  have pe : ∀ᶠ z in high, (H b).loc (a z) = (H b).loc (a (z+1)) := by
    filter_upwards [r,high_step.eventually r] with z l h
    exact b.star.inj (l.trans ((d.step z).symm.trans h.symm))
  obtain ⟨T,m⟩ := exists_meridian V.toArithmeticSystem ca pe
  exact ⟨a,T,r,m⟩

lemma Probe.line (d : Probe b σ p) (r : Rides b p a) (c : ∀ᶠ z in high, ContinuousAt a z) :
    Line b a := by
  filter_upwards [c,d.axis.time,high_nhds r.eq] with z cz tz hz
  refine ⟨cz,?_,fun i => ?_⟩
  · change along b a z b.t = q z
    rw [hz.self_of_nhds,tz]
  filter_upwards [hz] with w hw
  change along b a w (b.ξ i) = along b a z (b.ξ i)
  rw [hw,hz.self_of_nhds]
  exact (d.fixed w i).trans (d.fixed z i).symm

lemma Probe.along_axis (d : Probe b σ p) (r : Rides b p a) : Axis b.t σ (along b a) :=
  ⟨d.axis.zero, (r.eq.and d.axis.time).mono fun _ h => by rw [h.1,h.2],
    fun x => (d.axis.regular x).congr (r.eq.mono fun _ e => DFunLike.congr_fun e.symm x)⟩

lemma Probe.simple_star (d : Probe b σ p) (r : Rides b p a) : Simple a := by
  intro x
  let := b.star.loc.ψ.toAlgebra
  have := b.star.inlet.away
  obtain ⟨k,u,hu⟩ := IsLocalization.Away.surj b.t x
  obtain ⟨f,hf,sf,ef⟩ := d.simple u
  obtain ⟨g,hg,sg,eg⟩ := d.simple (b.t^k)
  refine ⟨_,hf.meromorphicAt.div hg.meromorphicAt,sf.div sg,?_⟩
  filter_upwards [ef,eg,r.eq] with z h k' e
  change (H b).eval (a z) x = f (q z) / g (q z)
  rw [← h,← k']
  change _ = (p z).toRingHom u / (p z).toRingHom (b.t ^ k)
  rw [← e]
  change _ = (H b).eval (a z) (b.star.loc.ψ u) /
    (H b).eval (a z) (b.star.loc.ψ (b.t ^ k))
  have unit : IsUnit (b.star.loc.ψ (b.t ^ k)) := by rw [map_pow];exact b.star.inlet.unit.pow _
  rw [eq_div_iff (unit.map _).ne_zero,← map_mul]
  exact congrArg ((H b).eval (a z)) (by rw [map_pow];exact hu)

end JSP1045.Prym.Lattice.Chart
#print axioms JSP1045.Prym.Lattice.Chart.Probe.meridian
#print axioms JSP1045.Prym.Lattice.Chart.Probe.simple_star
