import JSP1045.MarkHodge
import JSP1045.ExpBound
import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.GenericGroup
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
import OAI.AlgebraicGeometry.ZilberPink.AG.AnTopology
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! Connected logarithm lifts and locally marked Hodge filtrations. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open GeometricPeriods GeometricPeriods.Swell Groups
open scoped unitInterval

namespace LogLift

variable {Y E D : Type} [TopologicalSpace Y] [Plots Y] [TopologicalSpace E] [Plots E]
  [TopologicalSpace D] [Plots D] {p : E → D} {f : Y → D}

/-- Analytic coordinate neighborhoods supply path connected neighborhoods. -/
theorem locallyPath (Y : Type) [TopologicalSpace Y] [Plots Y] [CManifold Y] :
    LocallyPathConnectedSpace Y := by
  constructor
  intro y
  rw [hasBasis_self]
  intro V hv
  obtain ⟨n,e,he⟩ := CManifold.exists_dim y
  have eq : map e.symm (𝓝 (e y)) = 𝓝 y := by rw [e.symm.map_nhds_eq (e.map_source he),e.left_inv he]
  obtain ⟨U,⟨hu,hc,ht⟩,hs⟩ := (pathConnected_subset_basis e.open_target
    (e.map_source he)).mem_iff.mp (show e.symm ⁻¹' V ∈ 𝓝 (e y) from
      (show V ∈ map e.symm (𝓝 (e y)) from eq.symm ▸ hv))
  refine ⟨e.symm '' U,?_,hc.image' ?_,image_subset_iff.mpr hs⟩
  · rw [← eq]
    exact image_mem_map hu
  · exact fun x hx => (e.symm_regAt (ht hx)).continuousAt.continuousWithinAt

abbrev Fibre (p : E → D) (f : Y → D) := {a : Y × E // p a.2 = f a.1}

def proj (a : Fibre p f) : Y := a.val.1
def lift (a : Fibre p f) : E := a.val.2

omit [TopologicalSpace D] [Plots D] in
lemma hol_lift (a : Fibre p f) : HolAt lift a := regAt_subtype_val.snd

/-- Pullback of a local biholomorphism, with the induced plots on the fibre product. -/
theorem hol_proj (hp : ∀ v, HolIsoAt p v) (hf : ∀ y, HolAt f y) (a : Fibre p f) :
    HolIsoAt proj a := by
  classical
  obtain ⟨g,hg,hleft,hright⟩ := (hp (lift a)).exists_inverse
  have ha : p (lift a) = f (proj a) := a.property
  rw [ha] at hg hright
  let b : Y → Fibre p f := fun y =>
    if h : p (g (f y)) = f y then ⟨(y,g (f y)),h⟩ else a
  have right : ∀ᶠ y in 𝓝 (proj a), p (g (f y)) = f y :=
    (hf _).continuousAt.tendsto.eventually hright
  refine ⟨regAt_subtype_val.fst,b,regAt_subtype.mpr ?_,?_,?_⟩
  · apply (regAt_id.prodMk (hg.comp (hf (proj a)))).congr
    exact right.mono fun y hy => by simp [b,hy]
  · have ht : HolAt proj a := regAt_subtype_val.fst
    filter_upwards [ht.continuousAt.tendsto.eventually right,
      (hol_lift a).continuousAt.tendsto.eventually hleft] with z hz he
    have e : g (f (proj z)) = lift z := by
      rw [← show p (lift z) = f (proj z) from z.property]
      exact he
    apply Subtype.ext
    simp only [Function.comp_apply,id_eq,b,dite_eq_left hz]
    exact Prod.ext rfl e
  · exact right.mono fun y hy => by simp [b,hy,proj]

omit [Plots Y] [Plots E] [Plots D] in
/-- Path lifting gives surjectivity on the particular component containing a. -/
theorem surjective_component [PathConnectedSpace Y] (hp : IsCoveringMap p)
    (hf : Continuous f) (a : Fibre p f) :
    Function.Surjective (fun z : connectedComponent a => proj z.val) := by
  intro y
  let γ := PathConnectedSpace.somePath (proj a) y
  let δ : C(I,D) := ⟨fun t => f (γ t),hf.comp γ.continuous⟩
  obtain ⟨v,hv,h0⟩ := hp.exists_path_lifts δ (lift a)
    (show f (γ 0) = p (lift a) by rw [γ.source]; exact a.property.symm)
  let z : I → Fibre p f := fun t => ⟨(γ t,v t),congrFun hv t⟩
  have hz : Continuous z := (γ.continuous.prodMk v.continuous).subtype_mk _
  have ha : z 0 = a := Subtype.ext (Prod.ext γ.source h0)
  have sub := (isPreconnected_range hz).subset_connectedComponent
    (show a ∈ range z from ⟨0,ha⟩)
  exact ⟨⟨z 1,sub (mem_range_self _)⟩,γ.target⟩

/-- A connected sheet of the fibre product. The two projections encode
the prescribed point and its chosen lift. -/
theorem exists_component [CManifold Y] [ConnectedSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [LocallyCompactSpace E] [T2Space E] [T2Space D]
    (hp : IsCoveringMap p) (he : ∀ v, HolIsoAt p v) (hf : ∀ y, HolAt f y)
    (w : Y) (u : E) (hw : p u = f w) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Plots X) (_ : CManifold X)
      (_ : ConnectedSpace X) (_ : LocallyCompactSpace X) (_ : T2Space X)
      (q : X → Y) (v : X → E) (x : X),
      Function.Surjective q ∧ (∀ t, HolIsoAt q t) ∧ (∀ t, HolAt v t) ∧
        (∀ t, p (v t) = f (q t)) ∧ q x = w ∧ v x = u := by
  let a : Fibre p f := ⟨(w,u),hw⟩
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  have cl : IsClosed {z : Y × E | p z.2 = f z.1} :=
    isClosed_eq (hp.continuous.comp continuous_snd) (cf.comp continuous_fst)
  have lc : LocallyCompactSpace (Fibre p f) := cl.locallyCompactSpace
  have cm : CManifold (Fibre p f) :=
    ⟨fun z => ⟨_,(hol_proj he hf z).hasDim_iff.mpr (hasDim_cdim _)⟩⟩
  have := locallyPath (Fibre p f)
  have op : IsOpen (connectedComponent a) := by
    rw [← pathComponent_eq_connectedComponent]
    exact IsOpen.pathComponent _
  have := locallyPath Y
  have := (show PathConnectedSpace Y from pathConnectedSpace_iff_connectedSpace.mpr inferInstance)
  refine ⟨connectedComponent a,inferInstance,inferInstance,cManifold_subtype op,
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent,
    isClosed_connectedComponent.locallyCompactSpace,inferInstance,
    fun z => proj z.val,fun z => lift z.val,⟨a,mem_connectedComponent⟩,
    surjective_component hp cf a,?_,?_,fun z => z.val.property,rfl,rfl⟩
  · intro z
    exact (hol_proj he hf z.val).comp (HolIsoAt.subtype_val (op.mem_nhds z.property))
  · intro z
    exact (hol_lift z.val).comp regAt_subtype_val

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A holomorphic plot test on ordinary coordinate disks supplies all the
weak charts required by the generic Mumford--Tate theorem. -/
theorem charts [CManifold Y] {M : Y → MHS n}
    (h : ∀ (m : ℕ) (q : Cn m → Y) (x : Cn m), HolAt q x → FilteredAt (M ∘ q) x) :
    Charts FilteredAt M := by
  intro y
  obtain ⟨m,e,he⟩ := CManifold.exists_dim y
  have hq := e.symm_regAt (e.map_source he)
  exact ⟨Fin m,inferInstance,e.symm,e y,e.left_inv he,
    (e.symm.map_nhds_eq (e.map_source he)).trans (by rw [e.left_inv he]),
    hq.eventually.mono (fun _ a => a.continuousAt), h m _ _ hq⟩

theorem breeze [GenericGroup] [CManifold Y] [PreconnectedSpace Y] {M : Y → MHS n}
    (h : ∀ (m : ℕ) (q : Cn m → Y) (x : Cn m), HolAt q x → FilteredAt (M ∘ q) x) :
    Breeze M := GenericGroup.breeze (charts h)

/-- One actual fibre realizes the group generated by all the fibres. -/
theorem attains [GenericGroup] [CManifold Y] [ConnectedSpace Y] [LocallyCompactSpace Y]
    [T2Space Y] {M : Y → MHS n}
    (h : ∀ (m : ℕ) (q : Cn m → Y) (x : Cn m), HolAt q x → FilteredAt (M ∘ q) x) :
    ∃ y, (M y).mt = Swell.group M :=
  (dense_of_mem_residual (breeze h).eventually_mt).nonempty

end LogLift

attribute [local instance] expTheory

/-- The connected component of the logarithm pullback through (w,u).
Its projection is surjective even when there is no global logarithm on Y. -/
theorem exists_logLift {G : AGp (Sp ℂ)} (d : G.SemiData) {Y : Type} [Var Y]
    [ConnectedSpace Y] (hy : Smooth (model Y).π) {f : Y → Points d} (hf : Morph f)
    (w : Y) (u : LieG G) (hw : expG d u = f w) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Plots X) (_ : CManifold X)
      (_ : ConnectedSpace X) (_ : LocallyCompactSpace X) (_ : T2Space X)
      (q : X → Y) (v : X → LieG G) (x : X),
      Function.Surjective q ∧ (∀ t, HolIsoAt q t) ∧ (∀ t, HolAt v t) ∧
        (∀ t, expG d (v t) = f (q t)) ∧ q x = w ∧ v x = u := by
  have := AG.cManifold hy
  have cov : IsCoveringMap (expG d) := (good d).covering (Sp.pt (.id ℂ))
  refine LogLift.exists_component cov ?_ hf.holAt w u hw
  intro v
  obtain ⟨e,he,eq⟩ := AGp.exp_chart (G := G) (s := Sp.pt (.id ℂ)) v
  exact (e.holIsoAt he).congr (.of_forall fun z => congrFun eq z)

namespace HomologyPeriods
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Unipotent change of frame fixing every vector with zero mark coordinate. -/
def shear (w : n → ℂ) : (Option n → ℂ) →ₗ[ℂ] (Option n → ℂ) :=
  LinearMap.id + pr.smulRight (incl w)

omit [Fintype n] [DecidableEq n] in
lemma shear_apply (w : n → ℂ) (e : Option n → ℂ) :
    shear w e = e + pr e • incl w := rfl

omit [Fintype n] [DecidableEq n] in
lemma shear_pr (w : n → ℂ) (e : Option n → ℂ) : pr (shear w e) = pr e := by
  rw [shear_apply, map_add, map_smul, show pr (incl w) = 0 from rfl,smul_zero,add_zero]

omit [Fintype n] [DecidableEq n] in
lemma shear_neg (w : n → ℂ) (e : Option n → ℂ) : shear (-w) (shear w e) = e := by
  rw [shear_apply, shear_pr, shear_apply, map_neg, smul_neg, add_neg_cancel_right]

def shearGL (w : n → ℂ) : GL (Option n) ℂ where
  val := LinearMap.toMatrix' (shear w)
  inv := LinearMap.toMatrix' (shear (-w))
  val_inv := by
    rw [ext_iff_mulVec]
    intro e
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
    simpa only [neg_neg] using shear_neg (-w) e
  inv_val := by
    rw [ext_iff_mulVec]
    intro e
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
    exact shear_neg w e

lemma shearGL_apply (w : n → ℂ) (e : Option n → ℂ) :
    (shearGL w).val *ᵥ e = shear w e :=
  LinearMap.toMatrix'_mulVec _ _

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (P : HomologyPeriods n V)

omit [FiniteDimensional ℂ V] in
theorem marked_transport (u v : V) (w : n → ℂ) (h : P.period w = v - u)
    (i : ℤ) (e : Option n → ℂ) :
    (shearGL w).val *ᵥ e ∈ (P.markedMHS v).F i ↔ e ∈ (P.markedMHS u).F i := by
  rw [shearGL_apply]
  change shear w e ∈ twoStepF _ i ↔ e ∈ twoStepF _ i
  unfold twoStepF
  split_ifs
  · simp
  · rw [LinearMap.mem_ker, LinearMap.mem_ker, markedTheta_apply, markedTheta_apply,
      shear_pr,shear_apply, map_add, map_smul, show P.projPeriod (incl w) = P.period w from rfl,
      h, smul_sub]
    abel_nf
  · simp only [Submodule.mem_bot]
    exact ⟨fun a => by rw [← shear_neg w e,a,map_zero],fun a => by rw [a,map_zero]⟩

/-- A fixed linear section of the period map yields a holomorphic family
of unipotent frames translating every level of the Hodge filtration. -/
theorem marked_filteredAt {B : Type} [Fintype B] {x : B → ℂ} {u : (B → ℂ) → V}
    (hu : AnalyticAt ℂ u x) : FilteredAt (P.markedMHS ∘ u) x := by
  obtain ⟨s,hs⟩ := P.period.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr P.surj)
  let w := fun y => s (u y - u x)
  refine ⟨.of_forall (fun _ => rfl), fun y => shearGL (w y),?_,.of_forall ?_⟩
  · intro i j
    let a : Option n → ℂ := Pi.single j 1
    let L := (LinearMap.proj i).comp (incl.comp s)
    have hl : AnalyticAt ℂ (fun y => L (u y - u x)) x :=
      (L.toContinuousLinearMap.analyticAt _).comp (hu.sub analyticAt_const)
    change AnalyticAt ℂ (fun y => (LinearMap.toMatrix' (shear (w y))) i j) x
    simp only [LinearMap.toMatrix'_apply, shear_apply, Pi.add_apply,Pi.smul_apply]
    exact analyticAt_const.add (hl.const_smul (c := pr a))
  · intro y i e
    exact P.marked_transport _ _ (w y) (LinearMap.congr_fun hs _) i e

variable [NormedSpace ℝ V] [Plots V] [IsHolModel V] [CompleteSpace V]
  {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] {u : X → V}

theorem marked_charts (hu : ∀ x, HolAt u x) : Charts FilteredAt (P.markedMHS ∘ u) :=
  LogLift.charts fun _ q _ h => P.marked_filteredAt (u := u ∘ q) (holAt_iff.mp ((hu _).comp h))

theorem marked_attains [GenericGroup] [ConnectedSpace X] [LocallyCompactSpace X]
    [T2Space X] (hu : ∀ x, HolAt u x) :
    ∃ x, (P.markedMHS (u x)).mt = Swell.group (P.markedMHS ∘ u) :=
  (dense_of_mem_residual (GenericGroup.breeze (P.marked_charts hu)).eventually_mt).nonempty

end HomologyPeriods
/-- A connected family of marked Hodge structures above the whole smooth
parameter variety. The specified logarithm is attained along with a possibly
different logarithm realizing the common Mumford--Tate group. -/
theorem exists_logLift_generic {G : AGp (Sp ℂ)} (d : G.SemiData) {Y : Type} [Var Y]
    [ConnectedSpace Y] (hy : Smooth (model Y).π) {f : Y → Points d} (hf : Morph f)
    (w : Y) (u : LieG G) (hw : expG d u = f w)
    {n : Type} [Fintype n] [DecidableEq n] (P : HomologyPeriods n (LieG G)) [GenericGroup] :
    ∃ (X : Type) (v : X → LieG G) (x z : X),
      Set.range (expG d ∘ v) = Set.range f ∧ v x = u ∧
      ∀ t, (P.markedMHS (v t)).mt ≤ (P.markedMHS (v z)).mt := by
  obtain ⟨X, _, _, _, _, _, _, q, v, x, hq, _, hv, he, _, hx⟩ := exists_logLift d hy hf w u hw
  obtain ⟨z, hz⟩ := P.marked_attains hv
  refine ⟨X,v,x,z,?_,hx,fun t => hz.symm ▸ Swell.fiber_le (P.markedMHS ∘ v) t⟩
  rw [show expG d ∘ v = f ∘ q from funext he, Set.range_comp, hq.range_eq, Set.image_univ]

end JSP1045
