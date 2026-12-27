module
public import JSP1045.UniformFibers

/-! Semialgebraic transport of finitely marked fibers with no condition
on coincidences of markings. The homeomorphism assertion is fiberwise. -/
@[expose] public noncomputable section
namespace JSP1045.PanelGrowth

open Set Topology
open scoped unitInterval
open OAI.NumberTheory.Transcendence.Geo

variable {T X : Type} [SACoord T] [SACoord X] [TopologicalSpace X]
    [SASpace univ X] {B : Type}

set_option maxHeartbeats 600000 in
theorem marked_transport [Finite B] (s : T → Set X)
    (hs : SA univ (fun z : T × X => z.2 ∈ s z.1))
    (y : B → (t : T) → s t) (hy : ∀ b, SA univ (fun t => (y b t).val)) :
    ∃ (A : Type) (_ : Finite A) (c : T → A) (r : A → T),
      (∀ a, SA univ (fun t => c t = a)) ∧ (∀ a, c (r a) = a) ∧
      ∀ a, ∃ F : (u : {t // c t = a}) → s (r a) ≃ₜ s u.val,
        SA univ (fun z : {t // c t = a} × s (r a) => (F z.1 z.2).val) ∧
        ∀ u b, F u (y b (r a)) = y b u.val := by
  let p (i : Option B) (t : T) := i.elim (s t) (fun b => {(y b t).val})
  have hp (i) : SA univ (fun z : T × X => z.2 ∈ p i z.1) := by
    cases i with
    | none => exact hs
    | some b => exact SA.self.snd.eq ((hy b).comp SA.self.fst)
  obtain ⟨ι,_,f,sf,hf,fin,sa⟩ := finite_patterns p hp
  let V (t : T) (i : Option B) := (fun x => f (t,x)) '' p i t
  let A := range V
  have : Finite A := fin
  let c : T → A := Set.rangeFactorization V
  choose r hr using fun a : A => a.prop
  have cr (a) : c (r a) = a := Subtype.ext (hr a)
  have he (a) (u : {t // c t = a}) : V (r a) = V u.val :=
    congrArg Subtype.val ((cr a).trans u.prop.symm)
  refine ⟨A,inferInstance,c,r,fun a => ?_,cr,fun a => ?_⟩
  · apply (sa (r a)).congr'
    intro t
    change (∀ i, V t i = V (r a) i) ↔ _
    rw [hr]
    exact ⟨fun h => Subtype.ext (funext h),fun h => congrFun (congrArg Subtype.val h)⟩
  · let J (t : T) := (hf t).homeomorphImage (s t)
    let F (u : {t // c t = a}) : s (r a) ≃ₜ s u.val :=
      ((J (r a)).trans (Homeomorph.setCongr (congrFun (he a u) none))).trans (J u.val).symm
    have eq (u) (x) : f (u.val,(F u x).val) = f (r a,x.val) := by
      exact congrArg Subtype.val ((J u.val).apply_symm_apply
        (Homeomorph.setCongr (congrFun (he a u) none) (J (r a) x)))
    refine ⟨F,?_,fun u b => ?_⟩
    · rw [SA.graph_iff]
      have h : SA univ (fun z : ({t // c t = a} × s (r a)) × X =>
          f (r a,z.1.2.val) = f (z.1.1.val,z.2)) := by sadef
      exact h.congr' fun z => by
        rw [← eq z.1.1 z.1.2]
        exact (hf _).injective.eq_iff
    · apply Subtype.ext
      apply (hf u.val).injective
      change f (u.val,(F u (y b (r a))).val) = _
      rw [eq]
      have h := congrFun (he a u) (some b)
      change (fun x => f (r a,x)) '' {(y b (r a)).val} =
        (fun x => f (u.val,x)) '' {(y b u.val).val} at h
      simpa only [image_singleton,singleton_eq_singleton_iff] using h

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.marked_transport
