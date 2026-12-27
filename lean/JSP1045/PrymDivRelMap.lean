import OAI.NumberTheory.Transcendence.Geo.Analytic.FormPoincare
import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
import JSP1045.PrymNodeEval
import OAI.NumberTheory.Transcendence.Geo.Analytic.PlotEval
import JSP1045.PrymDivPrimitive
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmp
import JSP1045.PrymDivTwinPull
import OAI.NumberTheory.Transcendence.Geo.Along.An

/-! The cochain computing a de Rham period is locally the endpoint
difference of an actual smooth primitive, even on continuous paths. -/
noncomputable section
namespace JSP1045.Prym.Graph
open Filter Topology Function Set
open TopologicalSpace (Opens)
open OAI.NumberTheory.Transcendence Analytic Betti Analytic.Form
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] [Plots X]
    {α : Form X} {c : (cochain ℂ X).E 1} {U : Opens X} {x : X}

variable [CManifold X]

lemma smooth_increment (e : (restrictSmooth ℂ X).f 1 c = integralCochain 1 α)
    {β : Form X U} (hb : β.HasDeg 0) (hd : d β = restr le_top α)
    {y z : X} (p : Path y z) (F : ℝ → X)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, Tests U F t) (hp : ∀ t : I, F t = p t) :
    pathEval p c = β.value z - β.value y := by
  rw [pathEval_of_integral e p (F := F) (fun _ ht => (hf _ ht).smoothAt) hp]
  have h (u : ℝ) (hu : u ∈ Icc 0 1) :
      HasDerivAt (β.value ∘ F) (Ext.eval (fun _ : Fin 1 => (1 : ℝ)) (α.eval F u)) u := by
    have hβ := hb.eval_d_deg_zero (hf u hu)
    rw [hd,eval_restr (hf u hu)] at hβ
    rw [hβ,Ext.eval_ι]
    exact ((β.smoothOn_value (hf u hu).2).comp (hf u hu).smoothAt).differentiableAt.hasFDerivAt.hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => h u (by rwa [uIcc_of_le zero_le_one] at hu))]
  · have hy : F 0 = y := (hp 0).trans p.source
    have hz : F 1 = z := (hp 1).trans p.target
    simp only [comp_apply,hy,hz]
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact (Ext.eval _).continuous_of_finiteDimensional.comp_continuousOn
      (fun a ha => (α.contDiffAt_eval (Tests.top (hf a ha).smoothAt)).continuousAt.continuousWithinAt)

attribute [local instance] contractible_interval

private lemma on_square (hc : (cochain ℂ X).Cycle c) (f : C(I × I,X)) :
    ∃ v : I × I → ℂ, ∀ ⦃y z⦄ (p : Path y z) (q : I → I × I), Continuous q →
      (∀ t, f (q t) = p t) → pathEval p c = v (q 1) - v (q 0) := by
  obtain ⟨b,hb⟩ := (Cx.exact_iff.mp (cohom_subsingleton_contractible (by decide)) _
      (hc.map (Betti.pull ℂ f))).exists_d_eq (i := 0) (by decide)
  refine ⟨evalZero b, fun y z p q hq e => ?_⟩
  let q' : Path (q 0) (q 1) := ⟨⟨q,hq⟩,rfl,rfl⟩
  rw [← pathEval_d q' b, hb, pathEval_pull,
    pathEval_congr (p := q'.map f.continuous) (q := p) e]

lemma increment (hc : (cochain ℂ X).Cycle c)
    (e : (restrictSmooth ℂ X).f 1 c = integralCochain 1 α)
    {β : Form X U} (hb : β.HasDeg 0) (hd : d β = restr le_top α)
    (hu : SmoothContractible U x)
    {y z : X} (p : Path y z) (hp : ∀ t, p t ∈ U) :
    pathEval p c = β.value z - β.value y := by
  obtain ⟨-,H,hH,h0,h1⟩ := hu
  have sy (t : I) (a : ℝ) (ha : a ∈ Icc 0 1) :
      Tests U (fun u => H (u,p t)) a := by
    have j := hH (show a ∈ uIcc (0:ℝ) 1 by rwa [uIcc_of_le zero_le_one]) (hp t)
    exact ⟨j.smoothAt.comp (f := fun u : ℝ => (u,p t)) (regAt_id.prodMk regAt_const), j.2⟩
  let f : C(I × I,X) := ⟨fun a => H (a.1.val,p a.2), continuous_iff_continuousAt.mpr fun a =>
    (hH (show a.1.val ∈ uIcc (0:ℝ) 1 by rw [uIcc_of_le zero_le_one];exact a.1.property)
      (hp a.2)).smoothAt.continuousAt.comp (f := fun b : I × I => (b.1.val,p b.2))
        (by fun_prop)⟩
  obtain ⟨v,hv⟩ := on_square hc f
  have vert (t : I) : v (1,t) - v (0,t) = β.value (p t) - β.value x := by
    let r : Path x (p t) := ⟨⟨fun a => f (a,t), by fun_prop⟩, h0 (hp t), h1 (hp t)⟩
    exact (hv r (fun a => (a,t)) (by fun_prop) (fun _ => rfl)).symm.trans
      (smooth_increment e hb hd r _ (sy t) (fun _ => rfl))
  have q := hv (Path.refl x) (fun a => (0,a)) (by fun_prop) (fun t => h0 (hp t))
  rw [pathEval_refl hc] at q
  have r := vert 1
  have l := vert 0
  rw [p.source] at l
  rw [p.target] at r
  rw [hv p (fun a => (1,a)) (by fun_prop) (fun t => h1 (hp t))]
  linear_combination r - l - q

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.increment
end

/-! A primitive of a regular algebraic form is holomorphic along
holomorphic discs, with derivative given by the algebraic tangent. -/
noncomputable section
set_option maxHeartbeats 235000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Function Opposite
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Geo Analytic.Form
variable {K : Type} [CommRing K] {X : SchFT K} (s : K →+* ℂ)
    {w : ℂ → X.pt (Sp.pt s)} {t : ℂ}

theorem plot_omega (hw : HolAt w t) (m : omega X (w t).val.support) (u : ℂ) :
    Ext.eval (fun _ : Fin 1 => u)
        (plotEval s hw.smoothAt rfl ((algDiffStalk (X := X) (w t).val.support).ι m)) =
      u * applyForm (X := X) (X.π.tgToTangent _ (holVelocity w t)) m := by
  let D := algDiffStalk (X := X) (w t).val.support
  have span (p : D.Omega → Prop) (m : D.Omega) (dx : ∀ a, p (D.dx a))
      (add : ∀ v w, p v → p w → p (v+w))
      (smul : ∀ (a : X.X.𝒪 (w t).val.support) v, p v → p (a • v)) : p m := by
    refine Diff.omega_induction (D := D) m dx ?_ add smul
    intro a
    change (X.X.𝒪 (w t).val.support)ˣ at a
    have ha : D.dx a.val = a.val • D.dlog a := D.dx_α a
    have h := smul a⁻¹.val _ (dx a.val)
    rwa [ha, ← mul_smul, Units.inv_mul, one_smul] at h
  refine span (fun m => Ext.eval (fun _ : Fin 1 => u) (plotEval s hw.smoothAt rfl (D.ι m)) = u * applyForm (X := X) (X.π.tgToTangent _ (holVelocity w t)) m) m ?_ ?_ ?_
  · intro a
    obtain ⟨f,hf,rfl⟩ := X.X.exists_regAt a
    have h : HolAt (fun z : X.pt (Sp.pt s) => z.val.eval f) (w t) := X.π.regAt_eval hf
    have hh := (h.comp hw).analyticAt.differentiableAt
    erw [Diff.ι_dx,plotEval_Dx s _ _ hf,Ext.eval_ι,applyForm_dx]
    change _ = u * (X.π.tgToTangent _ (holVelocity w t)).raw f
    rw [Scheme.Hom.tgToTangent_raw _ _ hf,holVelocity_eval hw h]
    change fderiv ℝ ((fun z : X.pt (Sp.pt s) => z.val.eval f) ∘ w) t u = _
    rw [(hh.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  · intro a b ha hb
    rw [map_add,map_add,map_add,map_add,ha,hb,mul_add]
  · intro a b hb
    rw [map_smul,plotEval_smul,map_smul,hb,map_smulₛₗ]
    exact mul_left_comm _ _ _

variable [CManifold (X.pt (Sp.pt s))] {a : ((NΓ K).obj (op X)).E 1} {m : (omega X).Raw}
  {U : TopologicalSpace.Opens (X.pt (Sp.pt s))} {β : Form (X.pt (Sp.pt s)) U}
  (hg : ∀ p, algFormGerm a p = (algDiffStalk p).ι (m p))
  (hb : β.HasDeg 0) (hd : d β = restr le_top (asForm s a))

include hg hb hd in
theorem plot_deriv (hw : HolAt w t) (hx : w t ∈ U) :
    HasDerivAt (β.value ∘ w) (analyticValue (X := X) (holVelocity w t) m) t := by
  have hp : Tests U w t := ⟨hw.smoothAt,hx⟩
  have hβ := hb.eval_d_deg_zero hp
  rw [hd,eval_restr hp,eval_asForm s hw.smoothAt rfl,hg] at hβ
  have h := ((β.smoothOn_value hx).comp hw.smoothAt).differentiableAt.hasFDerivAt
  apply hasFDerivAt_of_restrictScalars ℝ h
  ext u
  have e := plot_omega s hw (m _) u
  rw [hβ,Ext.eval_ι] at e
  exact e.symm

include hg hb hd in
theorem plot_calculus (hw : HolAt w t) (hx : w t ∈ U) :
    HolAt (β.value ∘ w) t ∧
      deriv (β.value ∘ w) t = analyticValue (X := X) (holVelocity w t) m := by
  refine ⟨holAt_iff.mpr (Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_),
    (plot_deriv s hg hb hd hw hx).deriv⟩
  filter_upwards [hw.eventually,hw.continuousAt (U.isOpen.mem_nhds hx)] with y hy hu
  exact (plot_deriv s hg hb hd hy hu).differentiableAt

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.plot_calculus
end

/-! Integral representatives have the prescribed local derivatives. -/
noncomputable section
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Function Opposite
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Geo Analytic.Form Betti
variable {K : Type} [CommRing K] {X : SchFT K} (s : K →+* ℂ) [CManifold (X.pt (Sp.pt s))]
    {a : ((NΓ K).obj (op X)).E 1} {m : (omega X).Raw}
    {c : (cochain ℂ (X.pt (Sp.pt s))).E 1}

theorem local_calculus (hg : ∀ p, algFormGerm a p = (algDiffStalk p).ι (m p))
    (ha : ((NΓ K).obj (op X)).Cycle a)
    (hc : (cochain ℂ (X.pt (Sp.pt s))).Cycle c)
    (e : (restrictSmooth ℂ _).f 1 c = integralCochain 1 (asForm s a))
    (x : X.pt (Sp.pt s)) : LocalPrimitive X (Sp.pt s) c m x := by
  obtain ⟨U,le,hU⟩ := exists_smoothContractible
    (show x ∈ (⊤ : TopologicalSpace.Opens (X.pt (Sp.pt s))) from trivial)
  obtain ⟨β,hb,hd⟩ := hU.poincare ((asForm_deg s a).restr le)
    (by rw [d_restr,asForm_closed s ha,map_zero]) (by decide)
  refine ⟨U,U.isOpen.mem_nhds hU.1,β.value,fun p hp => increment hc e hb hd hU p hp,?_⟩
  exact fun _ => plot_calculus s hg hb hd

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.local_calculus
end

/-! Smooth restriction determines a closed singular one-cochain,
including its values on paths with unequal endpoints. -/
noncomputable section
namespace JSP1045.Prym.Graph
open Function
open OAI.NumberTheory.Transcendence Analytic Betti Analytic.Form
variable {X : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace.MetrizableSpace X] [CManifold X]
    {c : (cochain ℂ X).E 1}

theorem zero_smooth (hc : (cochain ℂ X).Cycle c)
    (h : (restrictSmooth ℂ X).f 1 c = 0) : c = 0 := by
  let f := restrictSmooth ℂ X
  have b : (cochain ℂ X).Bdry c := by
    apply (Cx.cl_eq_zero hc).mp
    apply (qiso_restrictSmooth ℂ X 1).1
    rw [Cx.Hom.H_cl _ hc,h,Cx.cl_zero,map_zero]
  obtain ⟨z,rfl⟩ := b.exists_d_eq (i := 0) (by decide)
  have hz : (smoothCochain ℂ X).Cycle (f.f 0 z) := by
    rw [Cx.Cycle,f.comm]
    exact h
  obtain ⟨a,ha⟩ := (qiso_restrictSmooth ℂ X 0).2 ((smoothCochain ℂ X).cl (f.f 0 z))
  obtain ⟨v,hv,-,e⟩ := Cx.Hom.exists_rep_with_image f (restrictSmooth_surjective ℂ X) hz ha
  have eq : v = z := by
    apply sub_eq_zero.mp
    apply evalZero.injective
    ext x
    have ez : (restrictSmooth ℂ X).f 0 (v-z) = integralCochain 0 (0 : Form X) := by
      change f.f 0 (v-z) = _
      rw [map_sub,e,sub_self,map_zero]
    rw [evalZero_of_integral ez,map_zero]
    simp
  rw [← eq]
  exact hv

theorem exact_increment (hc : (cochain ℂ X).Cycle c) (F : Form X)
    (h : (restrictSmooth ℂ X).f 1 c = integralCochain 1 (d F))
    {x y : X} (p : Path x y) : pathEval p c = F.value y - F.value x := by
  obtain ⟨v,hv⟩ := restrictSmooth_surjective ℂ X 0 (integralCochain 0 F)
  have e := zero_smooth (hc.sub (Cx.cycle_d (show (0:ℤ)+1=1 from rfl) v)) (by
    rw [map_sub,h,← Cx.Hom.comm,hv,d_integralCochain,sub_self])
  rw [sub_eq_zero.mp e,pathEval_d,evalZero_of_integral hv,evalZero_of_integral hv]

variable {Y Z : Type} [TopologicalSpace Y] [Plots Y] [TopologicalSpace Z] [Plots Z]
    {u : (cochain ℂ Y).E 1} {v : (cochain ℂ Z).E 1} {α : Form Y} {β : Form Z}

theorem transition_increment (hu : (cochain ℂ Y).Cycle u) (hv : (cochain ℂ Z).Cycle v)
    (eu : (restrictSmooth ℂ Y).f 1 u = integralCochain 1 α)
    (ev : (restrictSmooth ℂ Z).f 1 v = integralCochain 1 β)
    (i : C(X,Y)) (j : C(X,Z)) (hi : ∀ x, SmoothAt i x) (hj : ∀ x, SmoothAt j x)
    (F : Form X) (h : pullGlobal i hi α - pullGlobal j hj β = d F)
    {x y : X} (p : Path x y) :
    pathEval (p.map i.continuous) u - pathEval (p.map j.continuous) v =
      F.value y - F.value x := by
  rw [← pathEval_pull,← pathEval_pull,← map_sub]
  apply exact_increment ((hu.map _).sub (hv.map _)) F
  have step {T : Type} [TopologicalSpace T] [Plots T] (k : C(X,T)) (hk : ∀ x, SmoothAt k x)
      {w : (cochain ℂ T).E 1} {γ : Form T}
      (e : (restrictSmooth ℂ T).f 1 w = integralCochain 1 γ) :
      (restrictSmooth ℂ X).f 1 ((Betti.pull ℂ k).f 1 w) =
        integralCochain 1 (pullGlobal k hk γ) := by
    have r := congrArg (fun g => Cx.Hom.f g 1 w) (restrictSmooth_pull ℂ k hk)
    exact r.trans ((congrArg ((smoothPull ℂ k hk).f 1) e).trans
      (smoothPull_integralCochain k hk 1 γ))
  rw [map_sub,step i hi eu,step j hj ev,← map_sub,h]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.transition_increment
end

/-! Pullback of a local primitive along a holomorphic chart and
the corresponding equality of derivatives in tangent directions. -/
noncomputable section
set_option maxHeartbeats 210000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Function
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti

variable {S T : Scheme.{0}} {X : SFT S} {Y : SFT T}
    {b : S.pt ℂ} {a : T.pt ℂ} {q : Y.X ⟶ X.X} {φ : T ⟶ S}
    {m : (omega X).Raw} {n : (omega Y).Raw}

theorem lift_velocity (e : q ≫ X.π = Y.π ≫ φ)
    {w : ℂ → X.π.An b} {v : ℂ → Y.π.An a}
    (hw : HolAt w 0) (hv : HolAt v 0)
    (h : ∀ᶠ z in 𝓝 (0:ℂ), q.pt (v z).val = (w z).val)
    (hm : n = (du e).rawMap m) :
    analyticValue (X := Y) (holVelocity v 0) n =
      analyticValue (X := X) (holVelocity w 0) m := by
  let z := v 0
  have hx : q.pt z.val = (w 0).val := h.self_of_nhds
  let u := Y.π.tgToTangent _ (holVelocity v 0)
  let r := X.π.tgToTangent _ (holVelocity w 0)
  let D := (od X).stalk (q z.val.support)
  let d := LogFam.Map.allows (ordinaryMap e) z.val.support
  have aux (y : X.X.pt ℂ) (r : X.π.Tangent y) (hy : q.pt z.val = y)
      (eq : ∀ (f : X.X.Raw), X.X.RegAt y.support f → u.raw (q.rawMap f) = r.raw f)
      (l : (omega X).Raw) :
      applyForm (X := Y) u (d.omegaMap (l (q z.val.support))) =
        applyForm (X := X) r (l y.support) := by
    subst y
    let A := applyForm (X := Y) u
    let B := applyForm (X := X) r
    have dx (a) : A (d.omegaMap (D.dx a)) = B (D.dx a) := by
      obtain ⟨f,hf,rfl⟩ := X.X.exists_regAt a
      erw [d.omegaMap_dx,applyForm_dx,applyForm_dx]
      exact eq f hf
    have sm (a : X.X.𝒪 (q z.val.support)) (l : D.Omega)
        (hl : A (d.omegaMap l) = B l) :
        A (d.omegaMap (a • l)) = B (a • l) := by
      erw [map_smulₛₗ d.omegaMap,map_smulₛₗ A,map_smulₛₗ B,hl]
      exact congrArg (fun t : ℂ => t • B l) (DFunLike.congr_fun (pt.evalOs_pt q z.val).symm a)
    refine Diff.omega_induction (D := D) (p := fun l => A (d.omegaMap l) = B l)
      (l (q z.val.support)) dx ?_ ?_ sm
    · intro a
      change (X.X.𝒪 (q z.val.support))ˣ at a
      have ha : D.dx a.val = a.val • D.dlog a := D.dx_α a
      have j := sm a⁻¹.val _ (dx a.val)
      rwa [ha, ← mul_smul, Units.inv_mul, one_smul] at j
    · intro x y i j
      erw [map_add d.omegaMap,map_add A,map_add B,i,j]
  have eq (f : X.X.Raw) (hf : X.X.RegAt (w 0).val.support f) :
      u.raw (q.rawMap f) = r.raw f := by
    have hq : Y.X.RegAt z.val.support (q.rawMap f) :=
      (show X.X.RegAt (q.pt z.val).support f by rw [hx]; exact hf).map q _
    refine (Y.π.tgToTangent_raw (holVelocity v 0) hq).trans ?_
    refine Eq.trans ?_ (X.π.tgToTangent_raw (holVelocity w 0) hf).symm
    rw [holVelocity_eval hv (Y.π.regAt_eval hq),holVelocity_eval hw (X.π.regAt_eval hf)]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [h] with t ht
    exact (pt.eval_pt q (v t).val f).symm.trans (congrArg (fun x => x.eval f) ht)
  rw [hm]
  exact aux _ r hx eq m

theorem LocalPrimitive.through (e : q ≫ X.π = Y.π ≫ φ)
    (f : C(Y.π.An a,X.π.An b)) (hf : ∀ y, q.pt y.val = (f y).val)
    (c : (cochain ℂ (X.π.An b)).E 1) {x : Y.π.An a} (iso : HolIsoAt f x)
    (h : LocalPrimitive Y a ((Betti.pull ℂ f).f 1 c) ((du e).rawMap m) x) :
    LocalPrimitive X b c m (f x) := by
  obtain ⟨U,hU,g,hg,dg⟩ := h
  obtain ⟨l,hl,lf,sub⟩ := iso.exists_chart_subset hU
  refine ⟨l.target,l.open_target.mem_nhds (lf ▸ l.map_source hl),g ∘ l.symm,?_,?_⟩
  · intro y z p hp
    let u : Path (l.symm y) (l.symm z) := ⟨⟨l.symm ∘ p,continuous_iff_continuousAt.mpr
      (fun t => (l.symm.continuousAt (hp t)).comp p.continuous.continuousAt)⟩,
      congrArg l.symm p.source,congrArg l.symm p.target⟩
    have a := hg u (fun t => sub (l.map_target (hp t)))
    rw [pathEval_pull,pathEval_congr (q := p) (p := u.map f.continuous) (fun t => by
      change f (l.symm (p t)) = p t
      rw [← lf,l.right_inv (hp t)])] at a
    exact a
  · intro w hw hx
    let v := l.symm ∘ w
    have hv : HolAt v 0 := (l.symm_regAt hx).comp hw
    refine ⟨(dg v hv (sub (l.map_target hx))).1,
      (dg v hv (sub (l.map_target hx))).2.trans (lift_velocity e hw hv ?_ rfl)⟩
    filter_upwards [hw.continuousAt (l.open_target.mem_nhds hx)] with t ht
    rw [hf,← lf,show v t = l.symm (w t) from rfl,l.right_inv ht]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.LocalPrimitive.through
end
