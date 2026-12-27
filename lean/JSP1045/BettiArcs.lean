import JSP1045.MarkedTransport
import JSP1045.ArcDetection
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.Betti.FinType

/-! Finitely many semialgebraic paths suffice to detect relative degree-one
classes on a connected semialgebraic space. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Betti Curves

variable {X : Type} [TopologicalSpace X] [SACoord X]

lemma sa_join {x y z : X} {p : Path x y} {q : Path y z}
    (hp : SA univ p) (hq : SA univ q) : SA univ (p.trans q) := by
  change SA univ (fun t => (p.trans q) t)
  simp only [Path.trans_apply]
  sadef

variable [SASpace univ X]

theorem path_sa [SATopology] {x y : X} (p : Path x y) :
    ∃ q : Path x y, p.Homotopic q ∧ SA univ q := by
  have all := path_induction (fun (x y : X) a => ∃ q : Path x y,
      Path.Homotopic.Quotient.mk q = a ∧ SA univ q)
    (by
      rintro x y z _ _ ⟨p,rfl,hp⟩ ⟨q,rfl,hq⟩
      exact ⟨p.trans q,rfl,sa_join hp hq⟩)
    (fun x => by
      obtain ⟨S,hx,_,ho,_,hc⟩ := SA.contractible_basis univ (x := x) Filter.univ_mem
      have := hc.space
      have sc : IsSimplyConnected S := by exact inferInstanceAs (SimplyConnectedSpace S)
      obtain ⟨a,F,_,sf,cf,h0,h1⟩ := hc
      let g (y : S) : Path y a := ⟨⟨fun t => F (t,y),by fun_prop⟩,h0 y,h1 y⟩
      refine ⟨S,ho.mem_nhds hx,fun y z p hp => ?_⟩
      let b : S := ⟨y,hp p.source_mem_range⟩
      let c : S := ⟨z,hp p.target_mem_range⟩
      let q := (g b).trans (g c).symm
      have sb : SA univ (g b) := sf.comp (show SA univ (fun t : I => (t,b)) by sadef)
      have sz : SA univ (g c).symm := by
        change SA univ (fun t : I => F (unitInterval.symm t,c))
        apply sf.comp
        apply SA.prod_mk _ SA.const_univ
        apply SA.subtype_iff.mpr
        change SA univ (fun t : I => 1 - t.val)
        sadef
      exact ⟨q.map continuous_subtype_val,
        path_class_eq sc (range_subset_iff.mpr fun t => (q t).prop) hp,(sa_join sb sz).val⟩)
  obtain ⟨q,e,hq⟩ := all _ _ (.mk p)
  exact ⟨q,Path.Homotopic.Quotient.eq.mp e.symm,hq⟩

variable {B : Type} [TopologicalSpace B] [Finite B] [DiscreteTopology B]

theorem rel_tests [PathConnectedSpace X] (u : C(B,X)) (b : B) :
    ∃ (m : ℕ) (l : Fin m → B) (p : ∀ i, Path (u b) (u (l i))),
      (∀ i, SA univ (p i)) ∧
      Function.Injective (fun v : relCohom ℂ u 1 => fun i => relValue u (p i) v) := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  have := MVFinite.finite_rel ℂ ℂ u (SASpace.mvFinite univ _) MVFinite.discrete 1
  let T := Σ c : B, {p : Path (u b) (u c) // SA univ p}
  have : Nonempty T := ⟨b,.refl _,SA.const_univ⟩
  let f (t : T) : Module.Dual ℂ (relCohom ℂ u 1) :=
    { toFun := relValue u t.2.val
      map_add' := map_add _
      map_smul' := fun k v => relValue_smul u k t.2.val v }
  have h (v : relCohom ℂ u 1) (hv : v ≠ 0) : ∃ t, f t v ≠ 0 := by
    by_contra! hn
    apply hv
    apply relValue_ext_based (x := b) u
    intro c p
    obtain ⟨q,e,sq⟩ := path_sa p
    rw [relValue_homotopic u e,map_zero]
    exact hn ⟨c,q,sq⟩
  obtain ⟨a,ha⟩ := detect_subfamily f h le_rfl
  exact ⟨_,fun i => (a i).1,fun i => (a i).2.val,fun i => (a i).2.prop,ha⟩

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.rel_tests
