import OAI.AlgebraicGeometry.ZilberPink.AG.Normal
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
import OAI.AlgebraicGeometry.ZilberPink.AG.RawEval
import OAI.NumberTheory.Transcendence.Geo.An.StalkSmooth
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.RET.Normal

/-! The stalk condition at an unramified analytic parametrization.
It suffices to lift germs of holomorphic functions. We recover injectivity
by the normal branch principle on the component through the point. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence Analytic

variable {M Y : Type} [TopologicalSpace M] [Plots M] [Var Y]
  {m : M} {d : ℕ} {g : M → Y}

private def Detects (g : M → Y) (m : M) : Prop :=
  ∀ v w : Tg m, (∀ r : (model Y).X.Raw, (model Y).X.RegAt (supp (g m)) r →
    v.eval (fun z => rawVal (g z) r) = w.eval (fun z => rawVal (g z) r)) → v = w

private theorem detects_of_surj (hg : HolAt (points Y ∘ g) m)
    (hs : Function.Surjective ((HolOs.pull _ hg).comp ((model Y).π.anHolOs _))) :
    Detects g m := by
  let π := (model Y).π
  let y := (points Y ∘ g) m
  let p := (HolOs.pull _ hg).comp (π.anHolOs _)
  intro v w eq
  have a (r : (model Y).X.Os (supp (g m))) :
      (p.tangent v) (π.anOs y r) = (p.tangent w) (π.anOs y r) := by
    obtain ⟨r,hr,rfl⟩ := (model Y).X.exists_regAt r
    change v (HolOs.pull _ hg (π.anHolOs y (π.anRaw _ r y))) =
      w (HolOs.pull _ hg (π.anHolOs y (π.anRaw _ r y)))
    rw [π.anHolOs_anRaw (x := y) hr, HolOs.pull_holGerm _ hg (π.regAt_eval (x := (points Y ∘ g) m) hr)]
    exact eq r hr
  apply RingHom.Tangent.ext
  intro b
  obtain ⟨c,rfl⟩ := hs b
  change p.tangent v c = p.tangent w c
  obtain ⟨ι,_,u,F,hF,hc⟩ := HolRing.Free.exists_op c
  let r := π.anOs y ∘ u
  have h : AnalyticAt ℂ F (HolRing.value ∘ r) := by
    simpa only [r, Function.comp_def, Scheme.Hom.value_anOs] using! hF
  change HolRing.op F r = c at hc
  rw [← hc, HolRing.tangent_op _ h, HolRing.tangent_op _ h]
  exact congrArg (fderiv ℂ F (HolRing.value ∘ r)) (funext fun i => a (u i))

private theorem branching (hn : NormalVar Y) (hi : ZI (univ : Set Y))
    (hm : HasDim m d) (hg : HolAt g m) (ho : map g (𝓝 m) = 𝓝 (g m))
    (hd : dimZ (univ : Set Y) ≤ d) (hs : Detects g m) :
    SmoothPt (g m) ∧ HolIsoAt g m := by
  let π := (model Y).π
  let G := points Y ∘ g
  have hG : HolAt G m := (regAt_points _).comp hg
  have hmap : map G (𝓝 m) = 𝓝 (G m) := by
    change map (pointsHomeo Y ∘ g) (𝓝 m) = 𝓝 (pointsHomeo Y (g m))
    rw [← map_map,ho,(pointsHomeo Y).map_nhds_eq]
  have dim := (dimZ_le_dim_iff _).mp hd
  rw [← zc_univ.sch_eq, sch_univ,
    (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq] at dim
  have := zi_univ_iff.mp hi
  have inj : Function.Injective (π.tgToTangent (G m) ∘ dHol G m) := by
    intro v w e
    apply hs v w
    intro r hr
    have a := congrArg (fun t : π.Tangent (G m).val => t.raw r) e
    dsimp only [Function.comp_apply] at a
    rw [π.tgToTangent_raw (x := G m) _ hr, π.tgToTangent_raw (x := G m) _ hr, dHol_eval hG _ (π.regAt_eval (x := G m) hr),
      dHol_eval hG _ (π.regAt_eval (x := G m) hr)] at a
    exact a
  have dom (U : (model Y).X.Opens) (h : (U : Set (model Y).X).Nonempty) :
      ∃ᶠ z in 𝓝 m, (G z).val.support ∈ U := by
    have t := π.dense_anSupport_open (Sp.pt (.id ℂ)) U.isOpen (U.isOpen.dense h)
    have a := mem_closure_iff_frequently.mp (t (G m))
    rw [← hmap] at a
    exact a
  obtain ⟨h,h'⟩ := π.normal_branch hn dim hm G hG inj dom
  exact ⟨h, ((holIsoAt_points_symm _).comp h').congr
    (.of_forall (fun _ => (points Y).symm_apply_apply _))⟩

private theorem normal_component (hn : NormalVar Y) (hm : HasDim m d)
    (hg : HolAt g m) (ho : map g (𝓝 m) = 𝓝 (g m))
    (hd : dimZ (connectedComponent (g m)) ≤ d) (hs : Detects g m) :
    SmoothPt (g m) ∧ HolIsoAt g m := by
  classical
  let W := connectedComponent (g m)
  have op : ZO W := zo_connectedComponent _
  let a : W := ⟨g m,mem_connectedComponent⟩
  let h : M → W := fun z => if e : g z ∈ W then ⟨g z,e⟩ else a
  have e : Subtype.val ∘ h =ᶠ[𝓝 m] g := by
    filter_upwards [hg.continuousAt (op.isOpen.mem_nhds mem_connectedComponent)] with z hz
    dsimp only [Function.comp, h]
    rw [dite_eq_left (show g z ∈ W from hz)]
  have em : (h m).val = g m := e.eq_of_nhds
  have hh : HolAt h m := regAt_subtype.mpr (hg.congr e.symm)
  have hom : map h (𝓝 m) = 𝓝 (h m) := by
    apply Filter.map_injective Subtype.val_injective
    rw [map_map,Filter.map_congr e,ho,op.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq,em]
  have inj : Detects h m := by
    intro v w eq
    apply hs v w
    intro r hr
    let j := morph_val (s := W)
    have hr' : (model Y).X.RegAt (j.arrow.hom (supp (h m))) r := by
      rw [j.hom_supp, em]
      exact hr
    have ev : (fun z => rawVal (h z) (j.arrow.hom.rawMap r)) =ᶠ[𝓝 m]
        (fun z => rawVal (g z) r) := by
      filter_upwards [e] with z hz
      exact (j.rawVal_map (h z) r).trans (congrArg (fun y => rawVal y r) hz)
    exact (v.eval_congr ev).symm.trans ((eq _ (hr'.map _ _)).trans (w.eval_congr ev))
  have hi : ZI (univ : Set W) := by
    rw [← imm_val.zi_image_iff, image_univ, Subtype.range_val]
    exact zi_connectedComponent_of_domain (fun x => (hn x).1) _
  have dim : dimZ (univ : Set W) ≤ d := by rwa [dimZ_subtype]
  obtain ⟨sm,iso⟩ := branching (op.openImm_val.normalVar hn) hi hm hh hom dim inj
  exact ⟨em ▸ op.openImm_val.smoothPt_iff.mp sm, ((op.openImm_val.holIsoAt _).comp iso).congr e⟩

/-- Stalk bijectivity at a locally homeomorphic parametrization of a normal variety,
from surjectivity and the dimension bound for just the component it meets. -/
theorem normal_stalk (hn : NormalVar Y) (hm : HasDim m d)
    (hg : HolAt (points Y ∘ g) m) (ho : IsLocalHomeomorphOn g ({m} : Set M))
    (hd : dimZ (connectedComponent (g m)) ≤ d)
    (hs : Function.Surjective ((HolOs.pull _ hg).comp ((model Y).π.anHolOs _))) :
    Function.Bijective ((HolOs.pull _ hg).comp ((model Y).π.anHolOs _)) := by
  have hg' : HolAt g m := ((Var.hol_points_symm _).comp hg).congr
    (.of_forall fun _ => (points Y).symm_apply_apply _)
  have eq : map g (𝓝 m) = 𝓝 (g m) := by
    obtain ⟨e,he,h⟩ := ho m (mem_singleton _)
    rw [h]
    exact e.map_nhds_eq he
  obtain ⟨sm,iso⟩ := normal_component hn hm hg' eq hd (detects_of_surj hg hs)
  exact ((holIsoAt_points _).comp iso).bijective_pull.comp
    (smoothPt_iff.mp sm).bijective_anHolOs

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.normal_stalk
