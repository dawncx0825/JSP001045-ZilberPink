import JSP1045.BettiArcs

/-! Finite semialgebraic partitions support uniformly semialgebraic
families of paths detecting each marked fiber. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Betti

variable {B : Type} [TopologicalSpace B] {X : Type} [TopologicalSpace X]

theorem test_transport {Y : Type} [TopologicalSpace Y] (u : C(B,X)) (v : C(B,Y))
    (F : X ≃ₜ Y) (e : ∀ b, F (u b) = v b) {m : ℕ} {b : B} {l : Fin m → B}
    (p : ∀ i, Path (u b) (u (l i)))
    (q : ∀ i, Path (v b) (v (l i))) (h : ∀ i t, F (p i t) = q i t)
    (inj : Function.Injective (fun x : relCohom ℂ u 1 => fun i => relValue u (p i) x)) :
    Function.Injective (fun x : relCohom ℂ v 1 => fun i => relValue v (q i) x) := by
  let f : C(X,Y) := ⟨F,F.continuous⟩
  let g := ContinuousMap.id B
  have w : f.comp u = v.comp g := ContinuousMap.ext e
  have hf : IsHomeomorph f := F.isHomeomorph
  have hg : IsHomeomorph g := (Homeomorph.refl B).isHomeomorph
  intro x y he
  apply (relPull_qiso (A := ℂ) u v f g w
    (pull_qiso_of_homeo f hf) (pull_qiso_of_homeo g hg) 1).injective
  apply inj
  funext i
  exact (relValue_pull u v f g w (p i) (q i) (h i) x).trans
    ((congrFun he i).trans (relValue_pull u v f g w (p i) (q i) (h i) y).symm)

variable [SACoord X] [SASpace univ X] {T : Type} [SACoord T]
    [Finite B] [DiscreteTopology B]

set_option maxHeartbeats 600000 in
theorem uniform_arcs (s : T → Set X)
    (hs : SA univ (fun z : T × X => z.2 ∈ s z.1))
    (u : (t : T) → C(B,s t)) (hu : ∀ b, SA univ (fun t => (u t b).val))
    (pc : ∀ t, PathConnectedSpace (s t)) (b : B) :
    ∃ (A : Type) (_ : Finite A) (c : T → A), (∀ a, SA univ (fun t => c t = a)) ∧
      ∀ a, ∃ (m : ℕ) (l : Fin m → B)
        (p : ∀ (z : {t // c t = a}) (i : Fin m), Path (u z.val b) (u z.val (l i))),
        (∀ i, SA univ (fun z : {t // c t = a} × I => (p z.1 i z.2).val)) ∧
        ∀ z, Function.Injective
          (fun x : relCohom ℂ (u z.val) 1 => fun i => relValue (u z.val) (p z i) x) := by
  obtain ⟨A,_,c,r,hc,_,lift⟩ := marked_transport s hs (fun b t => u t b) hu
  refine ⟨A,inferInstance,c,hc,fun a => ?_⟩
  obtain ⟨F,sF,e⟩ := lift a
  have : SASpace univ (s (r a)) := SASpace.subtype
    (hs.comp (show SA univ (fun x : X => (r a,x)) from by sadef))
  have := pc (r a)
  obtain ⟨m,l,p,hp,inj⟩ := rel_tests (u (r a)) b
  let q (z : {t // c t = a}) (i : Fin m) : Path (u z.val b) (u z.val (l i)) :=
    ((p i).map (F z).continuous).cast (e z b).symm (e z (l i)).symm
  exact ⟨m,l,q,fun i => sF.comp (SA.self.fst.prod_mk ((hp i).comp SA.self.snd)),
    fun z => test_transport (u (r a)) (u z.val) (F z) (e z) p (q z) (fun _ _ => rfl) inj⟩

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.uniform_arcs
