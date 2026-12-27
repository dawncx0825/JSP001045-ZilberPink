import JSP1045.JointArcs

/-! Finite moving tests in absolute degree one. Neither a section nor
connectedness of the fibers is required. -/
noncomputable section
namespace JSP1045.PanelGrowth
open Set _root_.Topology
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Betti

variable {X : Type} [TopologicalSpace X] [SACoord X] [SASpace univ X]
    {T : Type} [SACoord T]

theorem loop_tests (X : Type) [TopologicalSpace X] [SACoord X] [SASpace univ X] :
    ∃ (m : ℕ) (x : Fin m → X) (p : ∀ i, Path (x i) (x i)),
      (∀ i, SA univ (p i)) ∧
      Function.Injective (fun v : cohom ℂ X 1 => fun i => loopValue (p i) v) := by
  rcases isEmpty_or_nonempty X with e|hn
  · exact ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun _ _ _ => loopValue_ext fun x => isEmptyElim x⟩
  let x : X := Classical.choice hn
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  have := MVFinite.finite ℂ ℂ (SASpace.mvFinite univ X) 1
  let U := Σ x : X, {p : Path x x // SA univ p}
  have : Nonempty U := ⟨x,.refl _,SA.const_univ⟩
  let f (t : U) : Module.Dual ℂ (cohom ℂ X 1) :=
    { toFun := loopValue t.2.val
      map_add' := map_add _
      map_smul' := fun k v => loopValue_smul k t.2.val v }
  have h (v : cohom ℂ X 1) (hv : v ≠ 0) : ∃ t, f t v ≠ 0 := by
    by_contra! hn
    apply hv
    apply loopValue_ext
    intro y p
    obtain ⟨q,e,sq⟩ := path_sa p
    rw [loopValue_homotopic e,map_zero]
    exact hn ⟨y,q,sq⟩
  obtain ⟨a,ha⟩ := detect_subfamily f h le_rfl
  exact ⟨_,fun i => (a i).1,fun i => (a i).2.val,fun i => (a i).2.prop,ha⟩

omit [SACoord X] [SASpace univ X] in
theorem loop_transport {Y : Type} [TopologicalSpace Y] (F : X ≃ₜ Y)
    {m : ℕ} {x : Fin m → X} (p : ∀ i, Path (x i) (x i))
    (h : Function.Injective (fun v : cohom ℂ X 1 => fun i => loopValue (p i) v)) :
    Function.Injective (fun v : cohom ℂ Y 1 => fun i =>
      loopValue ((p i).map F.continuous) v) := by
  let f : C(X,Y) := ⟨F,F.continuous⟩
  intro u v e
  apply (pull_qiso_of_homeo (A := ℂ) f F.isHomeomorph 1).injective
  apply h
  funext i
  dsimp only
  rw [loopValue_pull,loopValue_pull]
  exact congrFun e i

set_option maxHeartbeats 500000 in
theorem uniform_loops (s : T → Set X)
    (hs : SA univ (fun z : T × X => z.2 ∈ s z.1)) :
    ∃ (A : Type) (_ : Finite A) (c : T → A), (∀ a, SA univ (fun t => c t = a)) ∧
      ∀ a, ∃ (m : ℕ) (x : ∀ z : {t // c t = a}, Fin m → s z.val)
        (p : ∀ z i, Path (x z i) (x z i)),
        (∀ i, SA univ (fun z : {t // c t = a} × I => (p z.1 i z.2).val)) ∧
        ∀ z, Function.Injective
          (fun v : cohom ℂ (s z.val) 1 => fun i => loopValue (p z i) v) := by
  obtain ⟨A,_,c,r,hc,_,lift⟩ := marked_transport s hs (B := Empty)
    (fun b => nomatch b) (fun b => nomatch b)
  refine ⟨A,inferInstance,c,hc,fun a => ?_⟩
  obtain ⟨F,sF,_⟩ := lift a
  have : SASpace univ (s (r a)) := SASpace.subtype
    (hs.comp (show SA univ (fun x : X => (r a,x)) from by sadef))
  obtain ⟨m,x,p,hp,inj⟩ := loop_tests (s (r a))
  exact ⟨m,fun z i => F z (x i),fun z i => (p i).map (F z).continuous,
    fun i => sF.comp (SA.self.fst.prod_mk ((hp i).comp SA.self.snd)),
    fun z => loop_transport (F z) p inj⟩

variable [TopologicalSpace T] [SASpace univ T]

set_option maxHeartbeats 700000 in
theorem joint_loops (s : T → Set X) (hs : SA univ (fun z : T × X => z.2 ∈ s z.1)) :
    ∃ (A : Type) (_ : Finite A) (P : A → Set T), (∀ a, SA univ (· ∈ P a)) ∧
      (∀ t, ∃ a, t ∈ P a) ∧
      ∀ a, ∃ (m : ℕ) (x : ∀ z : P a, Fin m → s z.val)
        (p : ∀ z i, Path (x z i) (x z i)),
        (∀ i, SA univ (fun z : (P a) × I => (p z.1 i z.2).val)) ∧
        (∀ i, Continuous (fun z : (P a) × I => (p z.1 i z.2).val)) ∧
        ∀ z, Function.Injective
          (fun v : cohom ℂ (s z.val) 1 => fun i => loopValue (p z i) v) := by
  obtain ⟨A,_,c,hc,h⟩ := uniform_loops s hs
  choose m x p sp inj using h
  let L (a) := {t // c t = a}
  have sl (a) : SASpace univ (L a) := SASpace.subtype (hc a)
  let f (a) (z : L a × I) (i : Fin (m a)) := (p a z.1 i z.2).val
  have sf (a) : SA univ (f a) := SA.pi (sp a)
  have cf (a) (z : L a) : Continuous (fun t => f a (z,t)) := continuous_pi
    fun i => continuous_subtype_val.comp (p a z i).continuous
  choose D fd Q sq cq cov using fun a => joint_pieces (sf a) (cf a)
  let P (d : Σ a, D a) : Set T := {t | ∃ h : c t = d.1, (⟨t,h⟩ : L d.1) ∈ Q d.1 d.2}
  have hp (d) : SA univ (· ∈ P d) := SA.exists_proof (hc d.1) (sq d.1 d.2)
  refine ⟨_,inferInstance,P,hp,fun t => ?_,?_⟩
  · obtain ⟨d,hd⟩ := cov (c t) ⟨t,rfl⟩
    exact ⟨⟨c t,d⟩,rfl,hd⟩
  rintro ⟨a,d⟩
  let r : P ⟨a,d⟩ → L a := fun t => ⟨t.val,t.prop.choose⟩
  let w : P ⟨a,d⟩ → Q a d := fun t => ⟨r t,t.prop.choose_spec⟩
  have sr : SA univ r := SA.self.val.subtype_mk _
  have cw : Continuous w := by unfold w r; fun_prop
  exact ⟨m a,fun t => x a (r t),fun t i => p a (r t) i,fun i =>
    (sp a i).comp ((sr.comp SA.self.fst).prod_mk SA.self.snd),fun i =>
    ((continuous_apply i).comp (cq a d)).comp
      ((cw.comp continuous_fst).prodMk continuous_snd),fun t => inj a (r t)⟩

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.joint_loops
