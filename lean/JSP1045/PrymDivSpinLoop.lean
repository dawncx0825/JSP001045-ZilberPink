import JSP1045.PrymDivChartAxis
import JSP1045.PrymNearSquare
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport

/-! Comparison of the deck translation z ↦ z+1 with the small positive
circle in the smoothing parameter. The Betti transport matrix acts in
the inverse direction to the change of marking. -/
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.Lattice.Chart
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice Jacobi
open MumfordTate.M Milnor
open scoped unitInterval

variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {V : Coeff (H b) n}

def startLog (ε : ℝ) := iq (ε : ℂ)
def lineLog (ε : ℝ) (i : I) := startLog ε + (i : ℝ)

lemma startLog_high : Tendsto startLog (𝓝[>] 0) high := by
  have h : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (x := 0) (s := Set.Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  exact (show Tendsto iq (𝓝[≠] 0) high from turn_le_high).comp h

lemma lineLog_high {P : ℂ → Prop} (h : ∀ᶠ z in high, P z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i : I, P (lineLog ε i) := by
  obtain ⟨r,_,hr⟩ := high_basis.eventually_iff.mp h
  filter_upwards [startLog_high.eventually (high_im.eventually (eventually_gt_atTop r))]
    with ε he
  intro i
  exact hr (by simpa [lineLog] using he)

lemma lineLog_q {ε : ℝ} (he : 0 < ε) (t : I) : q (lineLog ε t) = spin ε t := by
  have e : q (startLog ε) = ε := q_iq (Complex.ofReal_ne_zero.mpr he.ne')
  rw [spin,← e,q_eq_exp,q_eq_exp]
  simp only [lineLog,phase,ContinuousMap.coe_mk,sq,← Complex.exp_add]
  congr 1
  ring

theorem small_circle {p : ℂ → b.Y.Pt} {a : ℂ → (H b).Mark} {T : GL n ℂ}
    (r : Rides b (p ∘ q) a) (m : Meridian V.toArithmeticSystem a T) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ (x : (H b).Mark) (γ : Path ((H b).loc x) ((H b).loc x)),
      (∀ i : I, b.star.loc.pt (γ i) = p (spin ε i)) ∧
      GeneralLinearGroup.map (algebraMap ℚ ℂ) (V.betti x x (.mk γ)) = T⁻¹ := by
  filter_upwards [self_mem_nhdsWithin,lineLog_high r,lineLog_high m.cont,
    startLog_high.eventually m.period] with ε he hr hc hp
  obtain ⟨e,et⟩ := hp
  let x := a (startLog ε)
  let y := a (startLog ε + 1)
  have c : Continuous (a ∘ lineLog ε) := by
    have cl : Continuous (lineLog ε) := by unfold lineLog;fun_prop
    exact continuous_iff_continuousAt.mpr fun z => (hc z).comp cl.continuousAt
  let g : Path x y := ⟨⟨a ∘ lineLog ε,c⟩,by simp [lineLog,x],by simp [lineLog,y]⟩
  let γ := (g.map (H b).loc.continuous).cast rfl e
  refine ⟨x,γ,fun i => ?_,?_⟩
  · exact (hr i).trans (congrArg p (lineLog_q he i))
  have eq : V.betti x x (.mk γ) = V.shift y x e.symm := by
    refine V.toArithmeticSystem.betti_lift x y x (.mk g) (.mk γ) e.symm ?_
    unfold γ
    rw [Path.Homotopic.Quotient.mk_cast,Path.Homotopic.Quotient.mk_map]
    exact (Path.Homotopic.Quotient.cast_heq ..).symm
  rw [eq,V.toArithmeticSystem.shift_symm x y e,map_inv,← et]

end JSP1045.Prym.Lattice.Chart
#print axioms JSP1045.Prym.Lattice.Chart.small_circle
