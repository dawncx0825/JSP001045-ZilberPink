/-
SPDX-License-Identifier: Apache-2.0
The inverse-restriction proof adapts NormalCoord.split by OpenAI and contributors,
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/Betti/Normal.lean
Changes for JSP1045: retain the second coordinate as a specified analytic
chart on a central component, to compute its intersection with the other.
-/
import JSP1045.PrymNearGysin

noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti Analytic

variable {X : Type} [TopologicalSpace X] [Plots X] {A B : Set X}

lemma branch_chart {x : A} {u v : X → Cn 1}
    (h : HolIsoAt (fun y => (u y,v y)) x.val)
    (eqn : ∀ᶠ y in 𝓝 x.val, y ∈ A ↔ u y = 0) :
    HolIsoAt (v ∘ (subVal A)) x := by
  classical
  obtain ⟨g,hg,l,rg⟩ := h.exists_inverse
  have he : ((0 : Cn 1), v x) = (u x,v x) :=
    Prod.ext (eqn.self_of_nhds.mp x.prop).symm rfl
  have tt : Tendsto (fun b => ((0 : Cn 1), b)) (𝓝 (v x)) (𝓝 (u x,v x)) :=
    he ▸ (continuous_const.prodMk continuous_id).continuousAt
  have tt' : Tendsto g (𝓝 (u x,v x)) (𝓝 x.val) := by
    simpa only [show g (u x,v x) = x.val from l.self_of_nhds] using hg.continuousAt.tendsto
  let k (b) := if hb : g (0,b) ∈ A then (⟨_,hb⟩ : A) else x
  have eq : ∀ᶠ b in 𝓝 (v x), (k b).val = g (0,b) := by
    filter_upwards [tt.eventually rg,(tt'.comp tt).eventually eqn] with _ e q
    dsimp at e q
    simp [k,q.mpr (Prod.ext_iff.mp e).1]
  have hreg : HolAt (fun y : A => v y) x := h.holAt.snd.comp regAt_subtype_val
  refine ⟨hreg,k,regAt_subtype.mpr ?_,?_,?_⟩
  · have hd : HolAt (fun b => ((0 : Cn 1), b)) (v x) := regAt_const.prodMk regAt_id
    rw [← he] at hg
    exact (hg.comp (f := fun b => (0,b)) hd).congr (eq.mono fun _ => Eq.symm)
  · have w : Tendsto Subtype.val (𝓝 x) (𝓝 x.val) := continuous_subtype_val.continuousAt
    filter_upwards [w.eventually l,w.eventually eqn,hreg.continuousAt.eventually eq]
      with y e q hy
    exact Subtype.ext (hy.trans (by rw [← q.mp y.property]; exact e))
  · filter_upwards [eq,tt.eventually rg] with b hb e
    exact (congrArg v hb).trans (Prod.ext_iff.mp e).2

def BranchChart (A B : Set X) (x : X) : Prop :=
  ∃ u v : X → Cn 1, HolIsoAt (fun y => (u y,v y)) x ∧
    ∀ᶠ y in 𝓝 x, (y ∈ A ↔ u y = 0) ∧ (y ∈ B ↔ v y = 0)

lemma BranchChart.symm {x : X} (h : BranchChart A B x) : BranchChart B A x := by
  obtain ⟨u,v,e,r⟩ := h
  have k : HolIsoAt Prod.swap (u x,v x) :=
    ⟨regAt_snd.prodMk regAt_fst,Prod.swap,regAt_snd.prodMk regAt_fst,.rfl,.rfl⟩
  exact ⟨v,u,k.comp (f := fun y => (u y,v y)) e,r.mono fun _ h => h.symm⟩

lemma BranchChart.coord {x : X} (h : BranchChart A B x) :
    ∃ u : X → Cn 1, NormalCoord A x u := by
  obtain ⟨u,v,e,r⟩ := h
  exact ⟨u,.mk e (r.mono fun _ h => h.1)⟩

lemma BranchChart.dim {x : A} (h : BranchChart A B x.val) : HasDim x 1 := by
  obtain ⟨u,v,e,r⟩ := h
  obtain ⟨c,hc,_⟩ := (branch_chart (x := x) e (r.mono fun _ h => h.1)).exists_chart
  exact ⟨c,hc⟩

lemma BranchChart.cross (h : ∀ x ∈ A ∩ B, BranchChart A B x) :
    Transverse 1 (subVal A ⁻¹' B) B (subVal A) := by
  refine ⟨rfl,fun x hx => ?_⟩
  have b := h _ ⟨x.prop,hx⟩
  obtain ⟨u,v,e,r⟩ := b
  have k : HolIsoAt Prod.swap (u x,v x) :=
    ⟨regAt_snd.prodMk regAt_fst,Prod.swap,regAt_snd.prodMk regAt_fst,.rfl,.rfl⟩
  refine ⟨v,.mk (k.comp (f := fun y => (u y,v y)) e) (r.mono fun _ h => h.2),?_⟩
  have g := branch_chart (x := x) e (r.mono fun _ h => h.1)
  have aux : HolIsoAt (fun w => (w,(0 : Cn 0))) (v x) :=
    ⟨regAt_id.prodMk regAt_const,Prod.fst,regAt_fst,.rfl,
      .of_forall fun _ => Prod.ext rfl (Subsingleton.elim ..)⟩
  exact .mk (aux.comp (f := v ∘ subVal A) g) (continuous_subtype_val.continuousAt.eventually
    (r.mono fun _ h => h.2))

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.BranchChart.cross
