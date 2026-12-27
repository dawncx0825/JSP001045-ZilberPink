import JSP1045.BettiArcs
import JSP1045.JointPieces
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Eff.QE

/-! Finite families of jointly continuous semialgebraic paths between
the designated endpoints whenever they can be joined inside the fiber. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo

variable {X : Type} [TopologicalSpace X] [SACoord X] [SASpace univ X]
    {T : Type} [TopologicalSpace T] [SACoord T] [SASpace univ T]

lemma sa_path {x y : X} (p : Path x y) : ∃ q : Path x y, SA univ q := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  obtain ⟨q,_,hq⟩ := path_sa p
  exact ⟨q,hq⟩

set_option maxHeartbeats 780000 in
theorem connecting_arcs (s : T → Set X) (hs : SA univ (fun z : T × X => z.2 ∈ s z.1))
    (x y : ∀ t, s t) (hx : SA univ (fun t => (x t).val)) (hy : SA univ (fun t => (y t).val)) :
    ∃ (A : Type) (_ : Finite A) (P : A → Set T), (∀ a, SA univ (· ∈ P a)) ∧
      (∀ t, Joined (x t) (y t) → ∃ a, t ∈ P a) ∧
      ∀ a, ∃ p : ∀ z : P a, Path (x z.val) (y z.val),
        SA univ (fun z : (P a) × I => (p z.1 z.2).val) ∧
        Continuous (fun z : (P a) × I => (p z.1 z.2).val) := by
  let marks (b : Bool) (t : T) := cond b (x t) (y t)
  obtain ⟨A,_,c,r,hc,cr,h⟩ := marked_transport s hs marks (by rintro (_|_); exact hy; exact hx)
  let B := {a // Joined (x (r a)) (y (r a))}
  let L (b : B) := {t // c t = b.val}
  have sl (b) : SASpace univ (L b) := SASpace.subtype (hc b.val)
  have conn (b : B) : ∃ q : ∀ t : L b, Path (x t.val) (y t.val),
      SA univ (fun z : L b × I => (q z.1 z.2).val) := by
    obtain ⟨F,sF,e⟩ := h b.val
    have : SASpace univ (s (r b.val)) := SASpace.subtype
      (hs.comp (show SA univ (fun x : X => (r b.val,x)) from by sadef))
    obtain ⟨w,sw⟩ := sa_path b.prop.some
    exact ⟨fun z => (w.map (F z).continuous).cast (e z true).symm (e z false).symm,
      sF.comp (SA.self.fst.prod_mk (sw.comp SA.self.snd))⟩
  choose q sq using conn
  choose D fd Q sQ cQ cov using fun b => joint_pieces (sq b)
    (fun z => continuous_subtype_val.comp (q b z).continuous)
  let P (d : Σ b, D b) : Set T := {t | ∃ h : c t = d.1.val, (⟨t,h⟩ : L d.1) ∈ Q d.1 d.2}
  have hp (d) : SA univ (· ∈ P d) := SA.exists_proof (hc d.1.val) (sQ d.1 d.2)
  refine ⟨_,inferInstance,P,hp,fun t ht => ?_,?_⟩
  · obtain ⟨F,_,e⟩ := h (c t)
    let z : {u // c u = c t} := ⟨t,rfl⟩
    have hb : Joined (x (r (c t))) (y (r (c t))) := by
      obtain ⟨w⟩ := ht
      exact ⟨(w.map (F z).symm.continuous).cast ((F z).eq_symm_apply.mpr (e z true))
        ((F z).eq_symm_apply.mpr (e z false))⟩
    let b : B := ⟨c t,hb⟩
    obtain ⟨d,hd⟩ := cov b z
    exact ⟨⟨b,d⟩,rfl,hd⟩
  rintro ⟨b,d⟩
  let j : P ⟨b,d⟩ → L b := fun t => ⟨t.val,t.prop.choose⟩
  let w : P ⟨b,d⟩ → Q b d := fun t => ⟨j t,t.prop.choose_spec⟩
  have sj : SA univ j := SA.self.val.subtype_mk _
  have cw : Continuous w := by unfold w j; fun_prop
  exact ⟨fun t => q b (j t),(sq b).comp ((sj.comp SA.self.fst).prod_mk SA.self.snd),
    (cQ b d).comp ((cw.comp continuous_fst).prodMk continuous_snd)⟩

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.connecting_arcs
