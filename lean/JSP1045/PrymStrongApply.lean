import JSP1045.PrymRelayGather
import JSP1045.PrymStrongPlan
import JSP1045.PrymStrongUpper
import JSP1045.PrymGraphGenerate
noncomputable section
set_option maxHeartbeats 590000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients Jacobi Tangent FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence Betti
open Filter _root_.Topology
open HallTile BettiFrame BettiFrame.Family Central


theorem geometry : Betti.StiffGeometry :=
  @Betti.StiffGeometry.assemblyStep
    Betti.AnalyticMoves.assemblyStep Betti.StiffTopology.assemblyStep

theorem AnalysisPlan.seed [Current] [StiffGeometry] {N : ℕ} (test : AnalysisPlan N) :
    GeometricSeed N := by
  intro H K J T S V I fi ni X z M F M' G e A he g u p j₀ a d W E Y D i r t ht l Q k b π
    D₀ P D₂ Y₀ j o R E₀ c hc root projection aligned line sectionEq m B M₀ I₁ X₁ z₁ Z₁ Y₁ k₁ V₁ sound integral
    bet gr aff dim pc hm hl heq pu pt hp pj zero inj iz da pa is' epi nt la frame so it be
    hd hpc trace center fixed good wt minus src good' wt' anchors outer
  let := inputMixed
  let := GeometricPeriods.Tin.of_prerequisites
  have : Smooth Y₁.cov.curve.π := Y₁.cov.smooth
  have := Y₁.cov.proj_curve
  let w := trace.choose
  let d₁ := trace.choose_spec.choose
  let v := trace.choose_spec.choose_spec.choose
  let cr := trace.choose_spec.choose_spec.choose_spec.choose
  have tr := trace.choose_spec.choose_spec.choose_spec.choose_spec
  have op := tr.1
  have act := tr.2.2.1
  have time := tr.2.2.2.1
  have comm := tr.2.2.2.2.1
  have data := @test H K J T S V I fi ni X z M F M' G e A he g u p j₀ a d W E Y D i r t ht l Q k b π
    D₀ P D₂ Y₀ j o R E₀ c hc root projection aligned line sectionEq m B M₀ I₁ X₁ z₁ Z₁ Y₁ k₁ V₁ sound integral
    bet gr aff dim pc hm hl heq pu pt hp pj zero inj iz da pa is' epi nt la frame so it be
    hd hpc trace center fixed good wt minus src good' wt' anchors outer
    w d₁ v cr op tr.2.1 act time comm tr.2.2.2.2.2.1 tr.2.2.2.2.2.2
  obtain ⟨M₁,model,L,o',focus,base,n₀,f₀,A₀,A₁,tests⟩ := data
  have check := A.collect_tests (F := F) (G := G) he g u p dim pc R E₀ c hc M₀ ht frame
    focus (j₀.comp w) M₁ d₁ v cr time comm base A₀ A₁
    (fun s r' => Star.at_every_mark (b := Y₁.C.toCurveInduction)
      L.u A he g p (j₀.comp w) Q.toArithmeticSystem M₀ M₁
      d₁ v cr act time comm base focus.1
      (A.open_observation he g u p R E₀ c M₀ ht (k := k)) (anchors _) s r') tests
  obtain ⟨a₁,G₁,P₁,q,i₁,p₁,read,ac,sur,col,graph,unit⟩ :=
    L.collect focus Q (p.comp (j₀.comp w)) A₀ A₁ Y₁.injective_anchor check
  have down : ∃ e : (Q.pull (p.comp (j₀.comp w))).Map (W.pull (a.comp w)), e.Epi := by
    rw [← Pass.comp_assoc,Panel.pull_comp,Panel.pull_comp W]
    exact ⟨π.pull w,(π.pull_epi _).mpr epi⟩
  obtain ⟨ep,hep⟩ := down
  exact Y₁.generate_samples (Z := Z₁) L focus good src wt hd hpc minus
    (da.comp (.principal op)) ep hep so a₁ P₁ G₁ read ac i₁ p₁ sur col
    Y₁.injective_anchor A₀ A₁ graph unit

theorem AnalysisPlan.generated [Current] [StiffGeometry] {N : ℕ} (test : AnalysisPlan N)
    (high : 2 < N) : GeneratedCurves :=
  GeometricSeed.generated (N := N) (AnalysisPlan.seed (N := N) test) high

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.AnalysisPlan.generated
#print axioms JSP1045.Prym.NodeOrbit.geometry
