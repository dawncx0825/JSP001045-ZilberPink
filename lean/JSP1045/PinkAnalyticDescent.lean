import JSP1045.PinkAlgebraicOrbit
import JSP1045.PinkInvariant
import OAI.NumberTheory.Transcendence.Geo.Proj.CommonAffine
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineOpen
import OAI.NumberTheory.Transcendence.Geo.An.Weierstrass
import OAI.NumberTheory.Transcendence.Geo.An.StalkSmooth
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleExist
import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineLocal

/-! Analytic functions on a finite orbit space. The trace argument uses
Weierstrass division at the whole fibre, including ramification points. -/
noncomputable section
namespace JSP1045.PinkBridge
open Filter Topology Set CategoryTheory _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence Analytic

variable {X Y : Type} [Var X] [Var Y] {x : X} {q : X → Y}

private lemma raw_of_regular {f : X → ℂ} (hf : MorphAt f x) :
    ∃ r : (model X).X.Raw, (model X).X.RegAt (supp x) r ∧
      (fun z => rawVal z r) =ᶠ[𝓝 x] f := by
  obtain ⟨s,ho,hx,h⟩ := hf
  let : Fact (ZLC s) := ⟨ho.zlc⟩
  let a : s := ⟨x,hx⟩
  let j := (morph_val (s := s))
  let : IsOpenImmersion j.arrow.hom := ho.openImm_val.prop
  let t := (model s).X.rawOf ⊤ (show Morph _ from h).section
  obtain ⟨b,hb⟩ := (j.arrow.hom.bijective_mapOs (supp a)).2 (t (supp a))
  obtain ⟨r,hr,er⟩ := (model X).X.exists_regAt b
  have hr' : (model X).X.RegAt (supp x) r := by rwa [j.hom_supp] at hr
  have hh := (hr.map j.arrow.hom (supp a)).eventuallyEq
    ((model s).X.regOn_rawOf ⊤ (show Morph _ from h).section (supp a) trivial)
    (by rw [Scheme.Hom.rawMap_apply, er]; exact hb)
  refine ⟨r,hr',?_⟩
  have hi : (fun y : s => rawVal y.val r) =ᶠ[𝓝 a] (fun y => f y.val) := by
    filter_upwards [(tendsto_supp.eventually hh).filter_mono nhds_le_znhds] with y hy
    change rawVal y.val r = s.domRestrict f y
    rw [← j.rawVal_map y, ← (show Morph _ from h).valΓ_section y, valΓ,
      ← Scheme.pt.evalOs_germOs_top]
    exact congrArg (points s y).val.evalOs (hy.trans ((model s).X.rawOf_apply (U := ⊤) (x := supp y) _ trivial))
  rw [← (ho.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq a)]
  exact hi

private def Desc (q : X → Y) (x : X) (f : X → ℂ) : Prop :=
  ∃ r, (((model Y).π.anHolOs (points Y (q x)) r).rep ∘ (points Y ∘ q)) =ᶠ[𝓝 x] f

namespace Desc

variable {f g : X → ℂ}

theorem congr (h : Desc q x f) (e : f =ᶠ[𝓝 x] g) : Desc q x g := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,hr.trans e⟩

theorem regular (hq : ContinuousAt q x) {a : Y → ℂ} (h : MorphAt a (q x)) :
    Desc q x (a ∘ q) := by
  obtain ⟨r,hr,er⟩ := raw_of_regular h
  let y := points Y (q x)
  refine ⟨(model Y).π.anRaw _ r y,?_⟩
  rw [(model Y).π.anHolOs_anRaw (x := y) hr]
  exact ((rep_holGerm ((model Y).π.regAt_eval (x := y) hr)).comp_tendsto
    (((Var.hol_points _).continuousAt.comp hq).tendsto)).trans (er.comp_tendsto hq)

theorem op {I : Type} [Fintype I] (hq : ContinuousAt q x) (u : I → X → ℂ)
    (hu : ∀ i, Desc q x (u i)) (p : (I → ℂ) → ℂ)
    (hp : AnalyticAt ℂ p (fun i => u i x)) :
    Desc q x (fun z => p (fun i => u i z)) := by
  choose v hv using hu
  let H := (model Y).π.anHolOs (points Y (q x))
  have e : HolRing.value ∘ (fun i => H (v i)) = fun i => u i x := by
    ext i
    exact (HolOs.rep_self _).symm.trans (hv i).eq_of_nhds
  refine ⟨HolRing.op p v,?_⟩
  rw [HolRing.Hom.map_op]
  apply ((HolOs.rep_op (fun i => H (v i)) p (e.symm ▸ hp)).comp_tendsto
    (((Var.hol_points _).continuousAt.comp hq).tendsto)).trans
  filter_upwards [eventually_all.mpr hv] with z hz
  exact congrArg p (funext hz)


theorem continuous (hq : ContinuousAt q x) (h : Desc q x f) : ContinuousAt f x := by
  obtain ⟨r,hr⟩ := h
  exact ((HolOs.holAt_rep _).continuousAt.comp
    ((Var.hol_points _).continuousAt.comp hq)).congr hr

theorem mul (hq : ContinuousAt q x) (hf : Desc q x f) (hg : Desc q x g) :
    Desc q x (fun z => f z * g z) :=
  op hq (fun i : Bool => cond i f g) (by intro i; cases i; exact hg; exact hf)
    (fun u => u true * u false)
    ((analyticAt_pi_iff.mp analyticAt_id true).mul (analyticAt_pi_iff.mp analyticAt_id false))

theorem sub (hq : ContinuousAt q x) (hf : Desc q x f) (hg : Desc q x g) :
    Desc q x (fun z => f z - g z) :=
  op hq (fun i : Bool => cond i f g) (by intro i; cases i; exact hg; exact hf)
    (fun u => u true - u false)
    ((analyticAt_pi_iff.mp analyticAt_id true).sub (analyticAt_pi_iff.mp analyticAt_id false))

theorem div (hq : ContinuousAt q x) (hf : Desc q x f) (hg : Desc q x g) (hne : g x ≠ 0) :
    Desc q x (fun z => f z / g z) :=
  op hq (fun i : Bool => cond i f g) (by intro i; cases i; exact hg; exact hf)
    (fun u => u true / u false)
    ((analyticAt_pi_iff.mp analyticAt_id true).div (analyticAt_pi_iff.mp analyticAt_id false) hne)

theorem sum {I : Type} [Fintype I] (hq : ContinuousAt q x) (u : I → X → ℂ)
    (hu : ∀ i, Desc q x (u i)) : Desc q x (fun z => ∑ i, u i z) :=
  op hq u hu (fun w => ∑ i, w i) (Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_pi_iff.mp analyticAt_id i)
end Desc

variable {J : Type} [Fintype J] {σ : J → X → X}

private def Reg (q : X → Y) (x : X) (a : X → ℂ) : Prop :=
  ∀ z, q z = q x → MorphAt a z

private def Trace (σ : J → X → X) (a : X → ℂ) (u : X) : ℂ :=
  ∑ j, a (σ j u)

private structure Action (q : X → Y) (x : X) (σ : J → X → X) : Prop where
  cont : ContinuousAt q x
  mor : ∀ j, Morph (σ j)
  eq : ∀ j z, q (σ j z) = q z
  sym : ∀ z w, q z = q w → ∃ e : Equiv.Perm J, ∀ j, σ j z = σ (e j) w
  tr : ∀ a, Reg q x a → Desc q x (Trace σ a)

private theorem weighted (H : Action q x σ)
    {M : Type} [Fintype M] (p : X → M → ℂ)
    (hp : ∀ i, Desc q x (fun u => p u i))
    {m : ℕ} (v : Fin m → X → ℂ)
    (hv : ∀ i, Reg q x (v i))
    (hz : ∀ i j, v i (σ j x) = 0)
    (hr : ∀ i, ∃ (F : (M → ℂ) × ℂ → ℂ) (n : ℕ),
      AnalyticAt ℂ F (p x,0) ∧ analyticOrderAt (fun z => F (p x,z)) 0 = n ∧
      ∀ u j, F (p u, v i (σ j u)) = 0)
    (a : X → ℂ) (ha : Reg q x a)
    (g : (M → ℂ) × (Fin m → ℂ) → ℂ) (hg : AnalyticAt ℂ g (p x,0)) :
    Desc q x (fun u => ∑ j, a (σ j u) * g (p u, fun i => v i (σ j u))) := by
  induction m generalizing a with
  | zero =>
    have h := Desc.op H.cont (fun i u => p u i) hp (fun t => g (t,0))
      (hg.comp (f := fun t : M → ℂ => (t,(0 : Fin 0 → ℂ))) (analyticAt_id.prod analyticAt_const))
    apply (Desc.mul H.cont (H.tr a ha) h).congr
    filter_upwards with u
    simp only [Trace,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [show (fun i => v i (σ j u)) = 0 from Subsingleton.elim ..]
  | succ m ih =>
    obtain ⟨F,n,hF,o,Fz⟩ := hr 0
    let L := fun z : ((M → ℂ) × (Fin m → ℂ)) × ℂ => F (z.1.1,z.2)
    let G := fun z : ((M → ℂ) × (Fin m → ℂ)) × ℂ => g (z.1.1,Fin.cons z.2 z.1.2)
    have hl : AnalyticAt ℂ L ((p x,0),0) :=
      hF.comp (f := fun z : ((M → ℂ) × (Fin m → ℂ)) × ℂ => (z.1.1,z.2)) ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)
    have hG : AnalyticAt ℂ G ((p x,0),0) := by
      have hh : AnalyticAt ℂ (fun z : ((M → ℂ) × (Fin m → ℂ)) × ℂ =>
          (z.1.1, (Fin.cons z.2 z.1.2 : Fin (m+1) → ℂ))) ((p x,0),0) := by
        refine (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_pi_iff.mpr ?_)
        intro i
        cases i using Fin.cases with
        | zero => exact analyticAt_snd
        | succ i => exact analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_fst) i
      have eq : (Fin.cons (0 : ℂ) (0 : Fin m → ℂ) : Fin (m+1) → ℂ) = 0 := by
        ext i; cases i using Fin.cases <;> rfl
      apply AnalyticAt.comp _ hh
      dsimp
      rwa [eq]
    obtain ⟨l,r,_,ar,er⟩ := weierstrass_division (n := n) hl hG o
    have cp : ContinuousAt p x := continuousAt_pi.mpr fun i => Desc.continuous H.cont (hp i)
    have cv (i) (j : J) : Tendsto (fun u => v i (σ j u)) (𝓝 x) (𝓝 0) := by
      rw [← hz i j]
      exact ((hv i _ (H.eq j x)).comp_morph (H.mor j)).continuousAt
    have e (j : J) := (cp.tendsto.prodMk_nhds
      (tendsto_pi_nhds.mpr (fun i : Fin m => cv i.succ j)) |>.prodMk_nhds
      (cv 0 j)).eventually er
    let A (i : Fin n) (u : X) := a u * v 0 u ^ i.val
    have hA (i : Fin n) : Reg q x (A i) :=
      fun y hy => (ha _ hy).mul ((hv 0 _ hy).pow i.val)
    apply (Desc.sum H.cont _ (fun i =>
      ih (fun k => v k.succ) (fun k => hv _) (fun k => hz _) (fun k => hr _)
        (A i) (hA i) (r i) (ar i))).congr
    filter_upwards [eventually_all.mpr e] with u hu
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have e' := hu j
    dsimp only [L,G] at e'
    rw [Fz,zero_mul,zero_add] at e'
    have hc : (Fin.cons (v 0 (σ j u)) (fun i : Fin m => v i.succ (σ j u)) :
        Fin (m+1) → ℂ) = (fun i => v i (σ j u)) := by
      ext i; cases i using Fin.cases <;> rfl
    rw [hc] at e'
    rw [e',Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp [A]; ring


private theorem analytic_trace_fin [Nonempty J] (H : Action q x σ)
    {m : ℕ} (v : Fin m → X → ℂ)
    (hv : ∀ i, Reg q x (v i)) (hz : ∀ i j, v i (σ j x) = 0)
    (a : X → ℂ) (ha : Reg q x a)
    (g : (Fin m → ℂ) → ℂ) (hg : AnalyticAt ℂ g 0) :
    Desc q x (Trace σ (fun z => a z * g (fun i => v i z))) := by
  classical
  let M := Fin m × Finset J
  let A (i : M) (z : X) := ∏ j ∈ i.2, -v i.1 (σ j z)
  let p (u : X) (i : M) := Trace σ (A i) u
  have hp (i : M) : Desc q x (fun u => p u i) := by
    apply H.tr
    intro z hz
    exact MorphAt.finset_prod (f := fun j u => -v i.1 (σ j u)) i.2 fun j _ =>
      ((hv i.1 _ ((H.eq j z).trans hz)).comp_morph (H.mor j)).neg
  let F (i : Fin m) (z : (M → ℂ) × ℂ) :=
    (∑ s : Finset J, z.1 (i,s) * z.2 ^ (sᶜ.card)) / (Fintype.card J : ℂ)
  have eq (i : Fin m) (u : X) (t : ℂ) :
      F i (p u,t) = ∏ j, (-v i (σ j u) + t) := by
    have nz : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    dsimp only [F,p,Trace,A]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have e (k : J) :
        ∑ s : Finset J, (∏ j ∈ s, -v i (σ j (σ k u))) * t ^ sᶜ.card =
          ∏ j, (-v i (σ j u) + t) := by
      obtain ⟨b,hb⟩ := H.sym _ _ (H.eq k u)
      calc
        _ = ∏ j, (-v i (σ j (σ k u)) + t) := by
          rw [Fintype.prod_add (fun j => -v i (σ j (σ k u))) (fun _ => t)]
          simp only [Finset.prod_const]
        _ = _ := by
          simp_rw [hb]
          exact Equiv.prod_comp b (fun j => -v i (σ j u) + t)
    simp_rw [e,Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ nz
  have hF (i : Fin m) : AnalyticAt ℂ (F i) (p x,0) := by
    exact (Finset.analyticAt_fun_sum (f := fun s : Finset J => fun z : (M → ℂ) × ℂ =>
      z.1 (i,s) * z.2 ^ (sᶜ.card)) Finset.univ (fun s _ =>
        (analyticAt_pi_iff.mp analyticAt_fst (i,s)).mul (analyticAt_snd.pow _))).div
          analyticAt_const (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine weighted H p hp v hv hz (fun i => ⟨F i,Fintype.card J,hF i,?_,?_⟩) a ha
    (fun z => g z.2) (hg.comp (f := Prod.snd) analyticAt_snd)
  · have e : (fun t => F i (p x,t)) = (id : ℂ → ℂ) ^ Fintype.card J := by
      funext t
      simp [eq,hz]
    rw [e, analyticOrderAt_pow analyticAt_id]
    simp
  · intro u j
    rw [eq]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (neg_add_cancel _)

private theorem analytic_trace [Nonempty J] (H : Action q x σ)
    {I : Type} [Fintype I] (v : I → X → ℂ)
    (hv : ∀ i, Reg q x (v i)) (hz : ∀ i j, v i (σ j x) = 0)
    (a : X → ℂ) (ha : Reg q x a)
    (g : (I → ℂ) → ℂ) (hg : AnalyticAt ℂ g 0) :
    Desc q x (Trace σ (fun z => a z * g (fun i => v i z))) := by
  let e := Fintype.equivFin I
  have r := analytic_trace_fin H (fun i => v (e.symm i))
    (fun i => hv _) (fun i => hz _) a ha (fun z => g (fun i => z (e i)))
    (hg.comp (f := fun z : Fin (Fintype.card I) → ℂ => fun i => z (e i))
      (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id _))
  simpa only [Equiv.symm_apply_apply] using r


/-- A single system of algebraic coordinates on the whole finite orbit,
also usable for an arbitrary holomorphic germ at its distinguished point. -/
private theorem coordinates {s : Set X} [Fact (ZLC s)] [IsAffine (model ↥s).X]
    (hs : ZO s) (hqs : ∀ z, q z = q x → z ∈ s)
    (fin : {z | q z = q x}.Finite) (sm : SmoothPt x) {f : X → ℂ} (hf : HolAt f x) :
    ∃ (I : Type) (_ : Fintype I) (v : X → I → ℂ) (g : (I → ℂ) → ℂ) (b : X → ℂ),
      (∀ i, Reg q x (fun z => v z i)) ∧ AnalyticAt ℂ g (v x) ∧
      (g ∘ v) =ᶠ[𝓝 x] f ∧ Reg q x b ∧ b x = 1 ∧
      ∀ z, q z = q x → z ≠ x → b z = 0 := by
  classical
  let a : s := ⟨x,hqs x rfl⟩
  let ext (v : s → ℂ) (u : X) := if hu : u ∈ s then v ⟨u,hu⟩ else 0
  have ext_eq (v : s → ℂ) (z : s) : ext v z.val = v z := dite_eq_left z.property
  have ext_reg (v : s → ℂ) (hv : Morph v) : Reg q x (ext v) := by
    intro z hz
    exact hs.openImm_val.morphAt (g := ext v) (x := ⟨z,hqs z hz⟩)
      (hv.congr (fun t => (ext_eq v t).symm))
  have fin' : {z : s | q z.val = q x ∧ z.val ≠ x}.Finite :=
    (fin.preimage Subtype.val_injective.injOn).subset (fun _ hz => hz.1)
  obtain ⟨b,hb,bx,bs⟩ := (zc_finite fin').compl.exists_nz (x := a)
    (fun h => h.2 rfl)
  change b a ≠ 0 at bx
  let B := fun z => ext b z / b a
  have b0 : ∀ z, q z = q x → z ≠ x → B z = 0 := by
    intro z hz ne
    let u : s := ⟨z,hqs z hz⟩
    change ext b u.val / b a = 0
    rw [ext_eq, show b u = 0 from by_contra fun bad => bs bad ⟨hz,ne⟩,zero_div]
  have b1 : B x = 1 := (congrArg (· / b a) (ext_eq b a)).trans (div_self bx)
  have mb : Reg q x B := fun z hz => (ext_reg b hb _ hz).div (.const _) bx
  obtain ⟨I,_,u,hu⟩ := exists_closedImm (X := s)
  let _ := Fintype.ofFinite I
  let v (y : X) i := ext (fun t => u t i) y
  have ev (y : s) : v y.val = u y := funext fun i => ext_eq (fun t => u t i) y
  have mv (i) : Reg q x (fun z => v z i) := ext_reg _ (hu.morph.apply i)
  obtain ⟨n,w,hw⟩ := sm.exists_etaleCoord
  obtain ⟨r,ar,er⟩ := hw.holIsoAt.holImmersionAt.exists_retract
  have ag : AnalyticAt ℂ (f ∘ r) (w x) := by
    have h : HolAt f (r (w x)) := by
      rw [show r (w x) = x from er.eq_of_nhds]; exact hf
    exact holAt_iff.mp (h.comp ar)
  have lift (i : Fin n) :
      ∃ p : (I → ℂ) → ℂ, AnalyticAt ℂ p (v x) ∧
        (p ∘ v) =ᶠ[𝓝 x] fun z => w z i := by
    obtain ⟨P,Q,hQ,e⟩ := hu.imm.morphAt_iff (x := a) |>.mp
      ((hw.morphAt.apply i).comp_morph (f := Subtype.val) (morph_val (s := s)))
    let p (t : I → ℂ) := MvPolynomial.aeval t P / MvPolynomial.aeval t Q
    have ap : AnalyticAt ℂ p (u a) := holAt_iff.mp
      (((Morph.aeval (f := id) morph_apply P).morphAt _).div
        ((Morph.aeval (f := id) morph_apply Q).morphAt _) hQ).holAt
    refine ⟨p,(ev a).symm ▸ ap,?_⟩
    rw [← hs.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq a]
    apply eventually_map.mpr
    filter_upwards [(Morph.aeval hu.morph.apply Q).continuous.continuousAt.eventually_ne hQ]
      with y hy
    dsimp only [Function.comp_apply]
    rw [ev]
    exact (e y hy).symm
  choose p ap ep using lift
  have E := eventually_all.mpr ep
  refine ⟨I,inferInstance,v,(f ∘ r) ∘ (fun t i => p i t),B,mv,?_,?_,mb,b1,b0⟩
  · apply AnalyticAt.comp _ (analyticAt_pi_iff.mpr ap)
    rw [show (fun i => p i (v x)) = w x from funext E.self_of_nhds]
    exact ag
  filter_upwards [E,er] with z hz ez
  exact congrArg f ((congrArg r (show (fun i => p i (v z)) = w z from funext hz)).trans ez)


/-- Local algebraic equation distinguishing the two possible residues of b. -/
private theorem inverse_zero :
    ∃ d : ℂ → ℂ, AnalyticAt ℂ d 0 ∧ d 0 = 0 ∧ ∀ᶠ t in 𝓝 (0:ℂ), d (t * (1-t)) = t := by
  let f (t : ℂ) := t * (1-t)
  have h : AnalyticAt ℂ f 0 := analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
  have hz : f 0 = 0 := by simp [f]
  have hn : deriv f 0 ≠ 0 := by
    have hd : deriv f 0 = _ := ((hasDerivAt_id' (0:ℂ)).mul
      ((hasDerivAt_const (0:ℂ) (1:ℂ)).sub (hasDerivAt_id' (0:ℂ)))).deriv
    rw [hd]
    simp
  have e := h.hasStrictDerivAt.eventually_left_inverse hn
  have h1 := h.analyticAt_localInverse hn
  have h2 := e.self_of_nhds
  rw [hz] at h1 h2
  exact ⟨_, h1, h2,e⟩


private theorem move_back [Nonempty J] (H : Action q x σ)
    {I : Type} [Fintype I] (v : X → I → ℂ) (hv : ∀ i, Reg q x (fun z => v z i))
    (g : (I → ℂ) → ℂ) (hg : AnalyticAt ℂ g (v x)) (b : X → ℂ) (hb : Reg q x b)
    (bx : b x = 1) (bz : ∀ z, q z = q x → z ≠ x → b z = 0)
    (fix : ∃ j, σ j x = x)
    (f : Y → ℂ) (ag : g ∘ v =ᶠ[𝓝 x] f ∘ q) :
    Desc q x (f ∘ q) := by
  classical
  obtain ⟨d,ad,d0,ed⟩ := inverse_zero
  let V : Option I → X → ℂ
    | none => fun y => b y * (1-b y)
    | some i => fun y => b y * (v y i - v x i)
  have rV : ∀ i, Reg q x (V i) := by
    intro i y hy
    cases i with
    | none => exact (hb y hy).mul ((MorphAt.const _).sub (hb y hy))
    | some i => exact (hb y hy).mul ((hv i y hy).sub (.const _))
  have zV (i) (j : J) : V i (σ j x) = 0 := by
    by_cases h : σ j x = x
    · cases i <;> simp [V,h,bx]
    · cases i <;> simp [V,bz _ (H.eq j x) h]
  let δ (t : Option I → ℂ) := d (t none)
  have hδ : AnalyticAt ℂ δ 0 := ad.comp (f := fun t : Option I → ℂ => t none)
    (analyticAt_pi_iff.mp analyticAt_id none)
  let B (t : Option I → ℂ) (i : I) := v x i + t (some i) / (1 - δ t)
  have hB : AnalyticAt ℂ B 0 := analyticAt_pi_iff.mpr fun i =>
    analyticAt_const.add ((analyticAt_pi_iff.mp analyticAt_id (some i)).div
      (analyticAt_const.sub hδ) (by simp [δ,d0]))
  have hG : AnalyticAt ℂ (g ∘ B) 0 := by
    apply AnalyticAt.comp _ hB
    rwa [show B 0 = v x by ext i; simp [B]]
  let w (u : X) := b u - δ (fun i => V i u)
  have dw (k : (Option I → ℂ) → ℂ) (hk : AnalyticAt ℂ k 0) :
      Desc q x (Trace σ (fun u => w u * k (fun i => V i u))) := by
    apply (Desc.sub H.cont
      (analytic_trace H V rV zV b hb k hk)
      (analytic_trace H V rV zV (fun _ => 1) (fun _ _ => .const _) _ (hδ.mul hk))).congr
    filter_upwards with u
    simp [Trace,w,sub_mul,Finset.sum_sub_distrib]
  have den : Desc q x (Trace σ w) := by
    simpa using dw (fun _ => 1) analyticAt_const
  have ne : Trace σ w x ≠ 0 := by
    have e (j : J) : w (σ j x) = if σ j x = x then 1 else 0 := by
      dsimp only [w,δ]
      rw [zV none j,d0,sub_zero]
      split
      · rename_i h; rw [h,bx]
      · exact bz _ (H.eq j x) ‹_›
    obtain ⟨j,hj⟩ := fix
    have pos : 0 < (Finset.univ.filter (fun j => σ j x = x)).card :=
      Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    unfold Trace
    simp_rw [e]
    rw [Finset.sum_boole]
    exact Nat.cast_ne_zero.mpr pos.ne'
  have cb : ContinuousAt b x := (hb _ rfl).continuousAt
  have main : ∀ᶠ z in 𝓝 x, B (fun i => V i z) = v z := by
    have t : Tendsto (fun z => 1 - b z) (𝓝 x) (𝓝 0) := by
      have h : Tendsto (fun z => 1 - b z) (𝓝 x) (𝓝 (1 - b x)) :=
        ((continuousAt_const (y := (1:ℂ))).sub cb).tendsto
      rwa [bx,sub_self] at h
    filter_upwards [t.eventually ed,cb.eventually_ne (show b x ≠ 0 by simp [bx])] with z ez nz
    rw [sub_sub_cancel,mul_comm] at ez
    ext i
    change v x i + b z * (v z i - v x i) / (1 - d (b z * (1 - b z))) = _
    rw [ez,sub_sub_cancel,mul_div_cancel_left₀ _ nz]
    ring
  have loc (j : J) : ∀ᶠ z in 𝓝 x, w (σ j z) * (g ∘ B) (fun i => V i (σ j z)) =
      w (σ j z) * f (q z) := by
    by_cases hj : σ j x = x
    · have tj : Tendsto (σ j) (𝓝 x) (𝓝 x) := by
        have h := (H.mor j).continuous.tendsto x
        rwa [hj] at h
      filter_upwards [tj.eventually main,tj.eventually ag] with z ez he
      dsimp only [Function.comp_apply] at he ⊢
      rw [ez,he,H.eq]
    have tj : Tendsto (fun z => b (σ j z)) (𝓝 x) (𝓝 0) := by
      rw [← bz _ (H.eq j x) hj]
      exact ((hb _ (H.eq j x)).comp_morph (H.mor j)).continuousAt
    filter_upwards [tj.eventually ed] with z ez
    have e : w (σ j z) = 0 := sub_eq_zero.mpr ez.symm
    rw [e,zero_mul,zero_mul]
  apply (Desc.div H.cont (dw _ hG) den ne).congr
  filter_upwards [eventually_all.mpr loc,(Desc.continuous H.cont den).eventually_ne ne]
    with z hz nz
  unfold Trace
  simp_rw [hz]
  rw [← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ nz


private theorem make_action (hq : ProperMorph q) (sur : Function.Surjective q)
    (hn : NormalVar Y) (x : X) (mor : ∀ j, Morph (σ j))
    (eq : ∀ j z, q (σ j z) = q z)
    (sym : ∀ z w, q z = q w → ∃ e : Equiv.Perm J, ∀ j, σ j z = σ (e j) w) :
    Action q x σ := by
  refine ⟨hq.morph.continuous.continuousAt,mor,eq,sym,?_⟩
  intro a ha
  have m : Reg q x (Trace σ a) := by
    intro z hz
    exact MorphAt.finset_sum (f := fun j u => a (σ j u)) Finset.univ fun j _ =>
      (ha _ ((eq j z).trans hz)).comp_morph (mor j)
  have inv (z w) (h : q z = q w) : Trace σ a z = Trace σ a w := by
    obtain ⟨e,he⟩ := sym _ _ h
    unfold Trace
    simp_rw [he]
    exact Equiv.sum_comp e (fun j => a (σ j w))
  obtain ⟨c,hc,ec⟩ := invariant_germ hq sur hn x _ m inv
  exact (Desc.regular hq.morph.continuous.continuousAt hc).congr
    (.of_forall fun u => (ec u).symm)

/-- Descent of holomorphic functions at a finite orbit. The action may
have stabilizers. Smoothness is used only at the chosen lift. -/
theorem analytic_descent (hq : ProperMorph q) (sur : Function.Surjective q)
    (hn : NormalVar Y) (qp : IsQuasiProjective (model X).π)
    (σ : J → X → X) (mor : ∀ j, Morph (σ j)) (one : ∃ j, σ j = id)
    (eq : ∀ j z, q (σ j z) = q z)
    (sym : ∀ z w, q z = q w → ∃ e : Equiv.Perm J, ∀ j, σ j z = σ (e j) w)
    (x : X) (sm : SmoothPt x) (f : (model Y).ratPt → ℂ)
    (hf : HolAt (f ∘ (points Y ∘ q)) x) :
    ∃ r, ((model Y).π.anHolOs (points Y (q x)) r).rep =ᶠ[𝓝 (points Y (q x))] f := by
  classical
  obtain ⟨j,hj⟩ := one
  have : Nonempty J := ⟨j⟩
  have orb (u v) (e : q u = q v) : ∃ i, σ i v = u := by
    obtain ⟨b,hb⟩ := sym u v e
    exact ⟨b j,(hb j).symm.trans (congrFun hj u)⟩
  have op : IsOpenMap q := by
    intro s hs
    have quot := hq.isProperMap.isClosedMap.isQuotientMap hq.morph.continuous sur
    apply quot.isCoinducing.isOpen_preimage.mp
    have e : q ⁻¹' (q '' s) = ⋃ i, σ i ⁻¹' s := by
      ext v
      constructor
      · rintro ⟨u,hu,e⟩
        obtain ⟨i,rfl⟩ := orb u v e
        exact mem_iUnion.mpr ⟨i,hu⟩
      · intro h
        obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact ⟨_,hi,eq i v⟩
    rw [e]
    exact isOpen_iUnion fun i => hs.preimage (mor i).continuous
  have fin : {z | q z = q x}.Finite :=
    (finite_range (fun i => σ i x)).subset (fun z hz => orb z x hz)
  obtain ⟨U,hu,inc⟩ := IsQuasiProjective.commonAffine (model X).π (fin.image supp).toFinset
  let s : Set X := supp ⁻¹' (U : Set (model X).X)
  have hs : ZO s := ⟨_,U.2,rfl⟩
  have : Fact (ZLC s) := ⟨hs.zlc⟩
  have aff : IsAffine (model ↥s).X := by
    rw [hs.affine_iff,show (⟨_,hs.sch_open⟩ : (model X).X.Opens) = U from
      SetLike.coe_injective (sch_preimage_supp (constr_open U.2))]
    exact hu
  have inc' (z) (hz : q z = q x) : z ∈ s :=
    inc ((fin.image supp).mem_toFinset.mpr ⟨z,hz,rfl⟩)
  obtain ⟨I,_,v,g,b,hv,hg,ag,hb,bx,bz⟩ := coordinates hs inc' fin sm hf
  obtain ⟨r,hr⟩ := move_back (make_action hq sur hn x mor eq sym)
    v hv g hg b hb bx bz ⟨j,congrFun hj _⟩ (f ∘ points Y) ag
  refine ⟨r,?_⟩
  rw [← (holIsoAt_points (q x)).map_nhds_eq,
      ← op.map_nhds_eq (x := x) hq.morph.continuous.continuousAt]
  exact hr


/-- The analytic local functions downstairs can be detected on any
smooth lift, even when the quotient map is ramified at this lift.
Only the image of the acting group has to be finite. -/
theorem OrbitAction.analytic_iff {G : Type} [Group G] (A : OrbitAction G X)
    (hq : ProperMorph q) (sur : Function.Surjective q) (hn : NormalVar Y)
    (qp : IsQuasiProjective (model X).π)
    (ker : ∀ a b, q a = q b ↔ ∃ k, A.t k b = a)
    (x : X) (sm : SmoothPt x) (f : (model Y).ratPt → ℂ) :
    (∃ r, ((model Y).π.anHolOs (points Y (q x)) r).rep =ᶠ[𝓝 (points Y (q x))] f) ↔
      HolAt (f ∘ (points Y ∘ q)) x := by
  classical
  constructor
  · rintro ⟨r,e⟩
    have h : HolAt (points Y ∘ q) x :=
      (Var.hol_points _).comp (hq.morph.holAt _)
    have h1 : HolAt f ((points Y ∘ q) x) := (HolOs.holAt_rep _).congr e
    exact h1.comp h
  intro hf
  let I := ↥(range A.t)
  let : Fintype I := A.fin.fintype
  have mor (i : I) : Morph i.val := by
    obtain ⟨_,k,rfl⟩ := i
    exact A.alg k
  have eq (i : I) (u : X) : q (i.val u) = q u := by
    obtain ⟨_,k,rfl⟩ := i
    exact (ker _ u).mpr ⟨k,rfl⟩
  refine analytic_descent hq sur hn qp (fun i : I => i.val) mor
    ⟨⟨id,1,A.one⟩,rfl⟩ eq ?_ x sm f hf
  intro u v h
  obtain ⟨k,rfl⟩ := (ker _ _).mp h
  let R (a : G) (i : I) : I := ⟨i.val ∘ A.t a, by
    obtain ⟨b,hb⟩ := i.property
    exact ⟨a*b,by rw [← hb,A.mul]⟩⟩
  have rev (a : G) (i : I) : R a⁻¹ (R a i) = i := by
    apply Subtype.ext
    change (i.val ∘ A.t a) ∘ A.t a⁻¹ = i.val
    rw [Function.comp_assoc,A.mul,inv_mul_cancel,A.one,Function.comp_id]
  exact ⟨⟨R k,R k⁻¹,rev k,fun i => by simpa only [inv_inv] using rev k⁻¹ i⟩,fun _ => rfl⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.analytic_descent
#print axioms JSP1045.PinkBridge.OrbitAction.analytic_iff
