import JSP1045.TotalSpace

/-! Uniform relative paths on the actual fibers of any marked family
with connected fibers. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix AlgebraicGeometry CategoryTheory Module SFT
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Cell Betti
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData

variable {B : Type} [Finite B]

omit [Finite B] in
theorem detection_reindex [TopologicalSpace B] {D X Y : Type} [TopologicalSpace D]
    [TopologicalSpace X] [TopologicalSpace Y] (u : C(B,X)) (v : C(D,Y))
    (F : X ≃ₜ Y) (G : B ≃ₜ D) (e : ∀ b, F (u b) = v (G b))
    {m : ℕ} {b : B} {l : Fin m → B}
    (p : ∀ i, Path (u b) (u (l i))) (q : ∀ i, Path (v (G b)) (v (G (l i))))
    (h : ∀ i t, F (p i t) = q i t)
    (inj : Function.Injective (fun x : relCohom ℂ u 1 => fun i => relValue u (p i) x)) :
    Function.Injective (fun x : relCohom ℂ v 1 => fun i => relValue v (q i) x) := by
  let f : C(X,Y) := ⟨F,F.continuous⟩
  let g : C(B,D) := ⟨G,G.continuous⟩
  have w : f.comp u = v.comp g := ContinuousMap.ext e
  intro x y he
  apply (relPull_qiso (A := ℂ) u v f g w
    (pull_qiso_of_homeo f F.isHomeomorph) (pull_qiso_of_homeo g G.isHomeomorph) 1).injective
  apply inj
  funext i
  exact (relValue_pull u v f g w (p i) (q i) (h i) x).trans
    ((congrFun he i).trans (relValue_pull u v f g w (p i) (q i) (h i) y).symm)

variable {H : Hall} {X : SchFT H.A} (y : B → (base (Sp H.A) ⟶ X))

def markImage (t : H.Pt) (i : B) : X.pt (H.seat t) :=
  (markMap y).an (H.seat t) (markPt (H.seat t) B i)

theorem mark_arcs (pc : ∀ t, PathConnectedSpace (X.pt (H.seat t))) (b : B) :
    ∃ (A : Type) (_ : Finite A) (P : A → Set H.Pt), (∀ a, SA univ (· ∈ P a)) ∧
      (∀ t, ∃ a, t ∈ P a) ∧
      ∀ a, ∃ (m : ℕ) (l : Fin m → B)
        (p : ∀ (z : P a) (i : Fin m), Path (markImage y z.val b) (markImage y z.val (l i))),
        (∀ i, SA univ (fun z : (P a) × I => (p z.1 i z.2).val)) ∧
        (∀ i, Continuous (fun z : (P a) × I => (p z.1 i z.2).val)) ∧
        ∀ z : P a, Function.Injective (fun c : relCohom ℂ ((markMap y).an (H.seat z.val)) 1 =>
          fun i => relValue (x := markPt (H.seat z.val) B b) (y := markPt (H.seat z.val) B (l i)) ((markMap y).an (H.seat z.val)) (p z i) c) := by
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have := total_space H X
  have : SASpace univ H.Pt := SASpace.of_embedding (bar_sa H) (bar_emb H).isEmbedding
  let u (t : H.Pt) : C(B,totalFiber H X t) :=
    ⟨fun i => totalEquiv H X t (markImage y t i),continuous_of_discreteTopology⟩
  have su (i : B) : SA univ (fun t => (u t i).val) := by
    apply (section_sa (y i)).congr
    intro t
    exact congrArg (fun v => (totalEquiv H X t v).val) (markMap_pt _ y i).symm
  have hc (t) : PathConnectedSpace (totalFiber H X t) := by
    have := pc t
    exact (totalEquiv H X t).pathConnectedSpace
  obtain ⟨A,_,P,sp,cov,hp⟩ := joint_arcs _ (totalFiber_sa H X) u su hc b
  refine ⟨A,inferInstance,P,sp,cov,fun a => ?_⟩
  obtain ⟨m,l,p,sp,cp,inj⟩ := hp a
  let q (z : P a) (i : Fin m) : Path (markImage y z.val b) (markImage y z.val (l i)) :=
    (p z i).map (totalEquiv H X z.val).symm.continuous
  refine ⟨m,l,q,fun i => (sp i).val,fun i => continuous_subtype_val.comp (cp i),fun z => ?_⟩
  let G : B ≃ₜ (markObj (Sp H.A) B).pt (H.seat z.val) :=
    ⟨markPt (H.seat z.val) B,continuous_of_discreteTopology,continuous_of_discreteTopology⟩
  exact detection_reindex (u z.val) ((markMap y).an (H.seat z.val))
    (totalEquiv H X z.val).symm G (fun _ => rfl) (p z) (q z) (fun _ _ => rfl) (inj z)

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.mark_arcs
