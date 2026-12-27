import JSP1045.PinkPolarProper
import JSP1045.PinkGrowthIsogeny

/-! A proper product of prime form systems for a reductive pointed datum. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Set Filter Topology
open scoped PointedDomain
variable {m : PointedDomain}

private theorem lower_level {I : Type} [Fintype I] (r : I → PrimeForms m) :
    ∃ K : m.Level, ∀ i, (r i).AtLevel K := by
  have h : (⋂ i, (r i).a.f.φ.af ⁻¹' ((r i).level.val : Set (r i).a.target.P.af)) ∈ 𝓝 1 := by
    apply iInter_mem.mpr
    intro i
    apply (r i).a.f.φ.continuous_af.continuousAt.preimage_mem_nhds
    rw [QGrp.Hom.af_one]
    exact QGrp.Level.nhds _
  obtain ⟨K,_,sub⟩ := QGrp.exists_small_neat h
  refine ⟨K,fun i g hg => ?_⟩
  obtain ⟨a,b,c⟩ := (mem_Gamma _).mp hg
  have d : (r i).a.f.φ.af (m.P.diag ⟨g,b⟩) ∈ (r i).level.val := mem_iInter.mp (sub c) i
  rw [(r i).a.f.φ.af_diag] at d
  exact (mem_Gamma _).mpr ⟨(r i).a.f.moves a,((r i).a.f.φ.pts ℚ ⟨_,b⟩).property,d⟩

theorem pure_model (supply : PrimeSupply) (red : m.P.Red) : Nonempty (PureModel m) := by
  obtain ⟨G,a,ha⟩ := m.P.exists_adjoint
  obtain ⟨I,fi,u,sep,test⟩ := proper_charts red ha
  choose L n F le p using fun i => supply _ (u i).a.prime (u i).data (u i).line
    (u i).peak (u i).level (u i).neat
  let r (i : I) : PrimeForms m := { u i with level := L i, neat := (u i).neat.mono (le i) }
  obtain ⟨K,h⟩ := lower_level r
  refine ⟨⟨K,I,r,h,n,F,p,fun x => ?_,fun C k => ?_⟩⟩
  · exact sep.compose x (Y := fun i => ↥(F i).good) (fun i => (p i).eval)
      (fun i => (p i).eval_imm _)
  let X := {x : m.dom // (fun i => (p i).eval ((r i).atPt x)) ∈ C}
  choose v hv e using fun x : X => m.spring_transitive m.pt x.val
  have g (x) := m.spring_moves (hv x)
  have t (i : I) : IntegralRange ((r i).a.f.φ ∘ v) := by
    apply (r i).integral (p i) v g (k.image (continuous_apply i))
    intro x
    rw [show m.act (v x) m.pt = x.val from e x]
    exact ⟨_,x.property,rfl⟩
  obtain ⟨W,w,d⟩ := test X v t
  obtain ⟨B,b,rep⟩ := PinkGrowth.adjoint_cover red ha K v (fun x => (hv x).2) w d
  have c : IsCompact ((Subtype.val : m.moves → m.P) ⁻¹' B) :=
    m.closed_moves.isClosedEmbedding_subtypeVal.isCompact_preimage b
  have := m.continuous_act
  refine ⟨_,c.image (show Continuous (fun u : m.moves => u • m.pt) from
    continuous_id.smul continuous_const),fun x hx => ?_⟩
  let y : X := ⟨x,hx⟩
  obtain ⟨u,hu,_,z⟩ := rep y
  have eq : m.act (v y) m.pt = x := e y
  exact ⟨u,hu,⟨_,mul_mem (m.Gamma_moves K hu) (g y)⟩,z,
    (act_mul (m.Gamma_moves K hu) (g y) m.pt).trans (congrArg (m.act u) eq)⟩

theorem pure_branch (supply : PrimeSupply) (red : m.P.Red) : Nonempty (Branch m) := by
  obtain ⟨P⟩ := pure_model supply red
  exact ⟨P.branch⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.pure_model
#print axioms JSP1045.PinkBridge.pure_branch
