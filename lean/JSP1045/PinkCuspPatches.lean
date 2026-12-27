import JSP1045.PinkPureStrip
import JSP1045.PinkCuspControl
import JSP1045.PinkPureExclude

noncomputable section
namespace JSP1045.PinkBridge.CuspPlane
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower Disk

variable {m : PointedDomain} {l : m.PureDomainData} {L : FlagLine l.directStage}
    {K J : m.Level} {P : CuspPlane L K} {d : ℝ} {n : ℕ}

lemma compact_control (F : FormSystem (high L n) (m.deck J))
    (nz : ∀ x, ∃ i, (F.f i).val x ≠ 0) {U : Set m.dom} (k : IsCompact U) :
    LocalControl L J U := by
  classical
  refine ⟨{1},fun g hg => ?_,fun N h x => ?_⟩
  · rw [Finset.mem_singleton.mp hg]
    exact one_mem _
  obtain ⟨i,u⟩ := nz x
  let b : (high L n).formSpace (m.deck N) :=
    ⟨_,slash_form ((high L n).form (F.f i)) (h 1 (Finset.mem_singleton_self _))⟩
  refine ⟨n,b,⟨Unit,inferInstance,fun _ => b,fun _ =>
    ⟨U,k,fun y hy _ _ => ⟨1,one_mem _,by simpa using hy⟩⟩⟩,?_⟩
  change slash (high L n) 1 (F.f i).val x ≠ 0
  rwa [slash,one_smul,inv_one,travel_one]

theorem local_cover (P : CuspPlane L K) (w : m.IntegralNeat K) (sub : J.val ≤ K.val)
    (sep : ∀ x y, (∀ g ∈ m.deck J, g • x ≠ y) → (high L n).Sep (m.deck J) x y)
    (F : FormSystem (high L n) (m.deck J)) (nz : ∀ x, ∃ i, (F.f i).val x ≠ 0)
    (ex : ∀ i ∈ P.b, P.d (Pi.single i 1) ∉ m.deck J) :
    ∃ U : Option ↥P.b → Set m.dom, (∀ i, LocalControl L J (U i)) ∧
      ∀ z ∈ strip P.b, ∃ i, P.p z ∈ U i := by
  obtain ⟨D,hd,per⟩ := P.unit_period J
  let C := {z | z ∈ strip P.b ∧ 1 ≤ Rotation.radius P.b (q P.b z)}
  let U : Option ↥P.b → Set m.dom
    | none => P.p '' C
    | some i => (P.p ∘ Disk.scale P.b D) '' wall P.b i.val
  refine ⟨U,?_,fun z hz => ?_⟩
  · rintro (_|i)
    · exact compact_control F nz ((compact_strip P.b 1 zero_lt_one).image_of_continuousOn
        (P.cont.mono (fun _ h => core_zone P.b P.pos h.1.1)))
    exact wall_control w sub sep F nz hd per _ i.property (ex _ i.property)
  rcases P.b.eq_empty_or_nonempty with h|h
  · exact ⟨none,z,⟨hz,by simp [Rotation.radius,h]⟩,rfl⟩
  obtain ⟨i,hi,t⟩ := strip_cover P.b h _ (scale_strip P.b (inv_pos.mpr hd) hz)
  exact ⟨some ⟨i,hi⟩,_,t,congrArg P.p (reset P.b hd z)⟩

end JSP1045.PinkBridge.CuspPlane

namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower Disk

theorem PrimePlanes.patches (a : PrimePlanes) : PrimePatches := by
  intro m p l L q K w
  obtain ⟨I,fi,P,c⟩ := a m p l L q K w
  let B := Σ i, ↥(P i).b
  let g (z : B) := (P z.1).d (Pi.single z.2.val 1)
  obtain ⟨J,h,ex⟩ := exclude_level m K (fun z => (g z).val)
    (fun z => ((P z.1).step _ z.2.property).1)
    (fun z e => ((P z.1).step _ z.2.property).2 (Subtype.ext e))
  obtain ⟨n,sep,F,nz⟩ := (a.tubes.tests p q (w.mono h)).exists
  choose U v s using fun i => (P i).local_cover w h sep F nz (fun j hj => ex ⟨i,⟨j,hj⟩⟩)
  refine ⟨J,(Σ i, Option ↥(P i).b),inferInstance,fun z => U z.1 z.2,fun z => v z.1 z.2,fun y => ?_⟩
  obtain ⟨i,k,hk,z,hz,e⟩ := c y
  obtain ⟨j,u⟩ := s i z hz
  exact ⟨⟨i,j⟩,k,hk,e ▸ u⟩

theorem PrimePlanes.supply (a : PrimePlanes) : PrimeSupply :=
  supply_of_patches a.tubes a.patches

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.CuspPlane.local_cover
#print axioms JSP1045.PinkBridge.PrimePlanes.supply
