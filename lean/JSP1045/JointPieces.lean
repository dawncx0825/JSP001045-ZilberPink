module
public import JSP1045.TameStrata
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Uniformly semialgebraic families of continuous maps from a compact
space become jointly continuous on finitely many parameter pieces. -/
@[expose] public noncomputable section
namespace JSP1045.PanelGrowth

open Set Topology Filter Metric
open OAI.NumberTheory.Transcendence Geo

variable {T X K : Type} [SACoord T] [TopologicalSpace T] [SASpace univ T]
    [SACoord X] [TopologicalSpace X] [SASpace univ X]
    [SACoord K] [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K]
    [T2Space K] [Nonempty K] [SAObject univ K]

set_option maxHeartbeats 550000 in
theorem joint_pieces {f : T × K → X} (sf : SA univ f)
    (cf : ∀ t, Continuous (fun y => f (t,y))) :
    ∃ (A : Type) (_ : Finite A) (P : A → Set T), (∀ i, SA univ (· ∈ P i)) ∧
      (∀ i, Continuous (fun z : (P i) × K => f (z.1.val,z.2))) ∧ (∀ t, ∃ i, t ∈ P i) := by
  classical
  obtain ⟨m,s,e,hs,se,si⟩ := SASpace.exists_homeomorph (k := univ) (X := T)
  obtain ⟨n,j,sj,ej⟩ := SASpace.exists_embedding univ X
  let F (t : Fin m → ℝ) : C(K,Fin n → ℝ) :=
    if h : t ∈ s then ⟨fun y => j (f (e.symm ⟨t,h⟩,y)),ej.continuous.comp (cf _)⟩ else 0
  have ev (t : T) (y : K) : F (e t).val y = j (f (t,y)) := by
    simp [F,(e t).prop]
  have sp : SA univ (fun z : (Fin m → ℝ) × K => F z.1 z.2) := by
    apply SA.split (p := fun z : (Fin m → ℝ) × K => z.1 ∈ s) (hs.comp (f := Prod.fst) SA.self.fst)
    · change SA univ (fun z : {w : (Fin m → ℝ) × K // w.1 ∈ s} => F z.val.1 z.val.2)
      have h : SA univ (fun z : {w : (Fin m → ℝ) × K // w.1 ∈ s} =>
          j (f (e.symm ⟨z.val.1,z.prop⟩,z.val.2))) := by sadef
      exact h.congr fun z => by unfold F; rw [dite_eq_left z.prop]; rfl
    · exact SA.zero.congr fun z => by simp [F,z.prop]
  have td : TameDist F := by
    unfold TameDist
    simp only [ContinuousMap.dist_lt_iff_of_nonempty (α := K)]
    sadef
  obtain ⟨A,hA,P,hp,c,cover⟩ := td.pieces univ isClosed_univ SA.prop_const
  let Q (i) := {t | (e t).val ∈ P i}
  refine ⟨A,hA,Q,fun i => (hp i).comp se.val,fun i => ?_,fun t => cover _ (mem_univ _)⟩
  have h : Continuous (fun u : Q i => F (e u.val).val) :=
    (continuousOn_iff_continuous_domRestrict.mp (c i)).comp
      (show Continuous (fun u : Q i => (⟨(e u.val).val,u.prop⟩ : P i)) from by fun_prop)
  apply ej.continuous_iff.mpr
  have g : Continuous (fun z : (Q i) × K => F (e z.1.val).val z.2) :=
    (h.comp continuous_fst).eval continuous_snd
  exact g.congr fun z => ev z.1.val z.2

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.joint_pieces
