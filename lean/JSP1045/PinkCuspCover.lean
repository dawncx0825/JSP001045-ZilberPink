import JSP1045.PinkCuspLocal
import JSP1045.PinkPureBendCone
import JSP1045.PinkCuspPatches

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology
open JSP1045.PinkGrowth
attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 820000 in
theorem LocalPlanes.cover (h : LocalPlanes) : PrimePlanes := by
  classical
  intro m p l L _ N _
  obtain ⟨ι,_,⟨b⟩⟩ := make_frame m.P
  obtain ⟨A⟩ := pure_metric (p.seed m.pt)
  obtain ⟨C,τ,K,hc,ht,k,mv⟩ := prime_positions p N b A
  obtain ⟨U,st⟩ := finite_stacks A b (k.image (primeReal_continuous p)) hc ht
  let good (T : Finset (Submodule ℝ (RealLie m.P))) :=
    (∀ i j : ↥T, i.val ≤ j.val ∨ j.val ≤ i.val) ∧
    (∀ i : ↥T, InnerAbelian i.val) ∧ (∀ i : ↥T, i.val ≠ ⊥) ∧
    (∀ i : ↥T, i.val ≤ Submodule.span ℝ ((i.val : Set _) ∩ (b.grid : Set _)))
  let B := ↥(U.powerset.filter good)
  have a (t : B) : good t.val := (Finset.mem_filter.mp t.property).2
  choose P r using fun (t : B) => h m p l L N ι b A t.val
    (a t).1 (a t).2.1 (a t).2.2.1 (a t).2.2.2
  let O (t : B) (g : m.moves) := {u : m.moves | ∀ (y : m.moves) (z : RealLie m.P),
    Travel (m.h m.pt) (PrimeReal p y) (PrimeReal p u) z →
    Generated (place A (PrimeReal p u)) z t.val →
    y • m.pt ∈ (P t g).p '' Disk.strip (P t g).b}
  choose D _ cov using fun t => k.elim_nhds_subcover (O t) (fun g _ => r t g)
  refine ⟨(Σ t : B, ↥(D t)),inferInstance,fun i => P i.1 i.2.val,fun x => ?_⟩
  obtain ⟨y,_,rfl⟩ := PointedDomain.transitive m.pt x
  obtain ⟨d,hd,g,hg,V,z,yz,s⟩ := mv y
  obtain ⟨T,sub,line,inner,ne,rat,gen⟩ := st _ ⟨g,hg,rfl⟩ _ _ s
  let t : B := ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,line,inner,ne,rat⟩⟩
  obtain ⟨f,hf,u⟩ := mem_iUnion₂.mp (cov t hg)
  exact ⟨⟨t,⟨f,hf⟩⟩,d,hd,by rw [← mul_smul]; exact u _ z yz gen⟩

theorem LocalPlanes.supply (h : LocalPlanes) : PrimeSupply :=
  h.cover.supply

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.LocalPlanes.cover
#print axioms JSP1045.PinkBridge.LocalPlanes.supply
