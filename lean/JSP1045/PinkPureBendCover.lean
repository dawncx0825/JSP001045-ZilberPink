import JSP1045.PinkPureBendHit
import JSP1045.PinkPureBendLift
import JSP1045.PinkCuspAdapt

/-! Construct an actual covering plane near each possible foot, for each
fixed flag of rational inner abelian subspaces. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology
open JSP1045.PinkGrowth PolarPlane
attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 500000 in
theorem local_planes : LocalPlanes := by
  intro m p l L K ι _ b A T line inner nv rat g
  classical
  have : Nonempty m.P.n := l.nonempty
  let W : ↥T → Plane m.P := Subtype.val
  obtain ⟨ρ,hρ,adj⟩ := small_adjust A
  let δ := ρ / ((Fintype.card ↥T : ℝ) + 1)
  have dp : 0 < δ := by unfold δ; positivity
  have err : Fintype.card ↥T * δ < ρ := by
    have e : ((Fintype.card ↥T : ℝ) + 1) * δ = ρ :=
      mul_div_cancel₀ _ (by positivity)
    linarith
  choose d hd using fun i : ↥T =>
    block_near (b := b) A p K (inner i) (rat i) (nv i) dp g
  let F : Fan b K W := ⟨line,inner,d⟩
  let U : Set m.moves := {v | ∀ i, Fits A p (F.inner i) (F.block i) δ v}
  have hU : U ∈ 𝓝 g := eventually_all.mpr hd
  obtain ⟨α,_,S,_,sub,v⟩ := side_exists g hU

  obtain ⟨ε,ep,G,realized⟩ := F.lift A p S adj dp err sub
  obtain ⟨H,pos⟩ := F.common A
  have ar (i : F.Idx) : m.P.ex (F.n i).val ∈ m.Gamma K := (F.block i.1).period i.2
  obtain ⟨P,cover⟩ := polar_to_plane l L p K S ep realized F.n_comm H pos ar F.n_ne
  refine ⟨P,?_⟩
  filter_upwards [hU,v] with u hu hw
  obtain ⟨w,hw,e⟩ := hw
  intro y z tr gen
  refine F.hit p S l L ep realized P cover w hw e tr ?_
  exact gen (F.positive : Set _) F.positive.zero_mem
    (fun _ hx _ hy => F.positive.add_mem hx hy) F.scale_mem (F.axis_positive A p (g := u) (δ := δ) hu)

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.local_planes

