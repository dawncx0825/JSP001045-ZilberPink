import JSP1045.PinkPureUniform
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DepthRemoval

/-! Uniform separation at a single weight on an arbitrary finite
collection of tubes. No compactness of the quotient is assumed. -/

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open FormList FlagLinePower ZeroTests
variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}

lemma sep_mono {x y : s.D} {n d : ℕ} (h : (high L n).Sep Γ x y) (le : n ≤ d) :
    (high L d).Sep Γ x y := by
  induction d,le using Nat.le_induction with
  | base => exact h
  | succ d _ ih => exact (double _).sep ih

namespace Tube
variable (S T : Tube L Γ)

abbrev Pairs (L : FlagLine s) (Γ : Subgroup s.G) :=
  Σ n, (high L n).formSpace Γ × (high L n).formSpace Γ

def pair (i : Pairs L Γ) (z : S.κ ⊕ T.κ → ℂ) :=
  S.ext i.1 i.2.1 (z ∘ Sum.inl) * T.ext i.1 i.2.2 (z ∘ Sum.inr) -
  S.ext i.1 i.2.2 (z ∘ Sum.inl) * T.ext i.1 i.2.1 (z ∘ Sum.inr)

theorem pair_an (x : S.κ ⊕ T.κ → ℂ) (h : x ∘ Sum.inl ∈ S.C) (g : x ∘ Sum.inr ∈ T.C) :
    ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℂ (S.pair T i) y := by
  have a (y : S.κ ⊕ T.κ → ℂ) : AnalyticAt ℂ (fun z => z ∘ Sum.inl) y :=
    analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mp (show AnalyticAt ℂ id y from analyticAt_id) (Sum.inl j)
  have b (y : S.κ ⊕ T.κ → ℂ) : AnalyticAt ℂ (fun z => z ∘ Sum.inr) y :=
    analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mp (show AnalyticAt ℂ id y from analyticAt_id) (Sum.inr j)
  filter_upwards [(a x).continuousAt.eventually (S.an _ h),
    (b x).continuousAt.eventually (T.an _ g)] with y hy gy i
  exact (((hy _ i.2.1).comp (f := fun z : S.κ ⊕ T.κ → ℂ => z ∘ Sum.inl) (a y)).mul ((gy _ i.2.2).comp (f := fun z : S.κ ⊕ T.κ → ℂ => z ∘ Sum.inr) (b y))).sub
    (((hy _ i.2.2).comp (f := fun z : S.κ ⊕ T.κ → ℂ => z ∘ Sum.inl) (a y)).mul ((gy _ i.2.1).comp (f := fun z : S.κ ⊕ T.κ → ℂ => z ∘ Sum.inr) (b y)))

theorem pair_sep (x : S.κ ⊕ T.κ → ℂ) (h : x ∘ Sum.inl ∈ S.U)
    (g : x ∘ Sum.inr ∈ T.U) (i : Pairs L Γ) (nz : S.pair T i x ≠ 0) :
    (high L i.1).Sep Γ (S.atPt (x ∘ Sum.inl)) (T.atPt (x ∘ Sum.inr)) := by
  obtain ⟨v,hv,p⟩ := (S.frame _ h i.1).self_of_nhds
  obtain ⟨w,hw,q⟩ := (T.frame _ g i.1).self_of_nhds
  simp only [map_zero,add_zero] at p q
  let U := high L i.1
  let a := T.ext i.1 i.2.2 (x ∘ Sum.inr)
  let b := T.ext i.1 i.2.1 (x ∘ Sum.inr)
  refine ⟨_,((U.form i.2.1).smul a).sub ((U.form i.2.2).smul b),?_,?_⟩
  · change a • i.2.1.val _ - b • i.2.2.val _ ≠ 0
    rw [atPt,← p,← p,smul_smul,smul_smul,← sub_smul]
    exact smul_ne_zero (by rw [mul_comm a,mul_comm b]; exact nz) hv
  · change a • i.2.1.val _ - b • i.2.2.val _ = 0
    rw [atPt,← q,← q,smul_smul,smul_smul,mul_comm a]
    exact sub_self _

theorem separates [CManifold s.D] (p : Peak L) (w : SummableAction Γ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ S.U, ∀ y ∈ T.U,
      (∀ g ∈ Γ, g • S.atPt x ≠ T.atPt y) → (high L n).Sep Γ (S.atPt x) (T.atPt y) := by
  let split (q : (S.κ → ℂ) × (T.κ → ℂ)) := Sum.elim q.1 q.2
  have continuous : Continuous split := continuous_pi fun i => by
    cases i with
    | inl a => exact (continuous_apply a).comp continuous_fst
    | inr b => exact (continuous_apply b).comp continuous_snd
  let U := {z : S.κ ⊕ T.κ → ℂ | z ∘ Sum.inl ∈ S.U ∧ z ∘ Sum.inr ∈ T.U ∧
    ∀ g ∈ Γ, g • S.atPt (z ∘ Sum.inl) ≠ T.atPt (z ∘ Sum.inr)}
  have an : ∀ z ∈ split '' (S.C ×ˢ T.C), ∀ᶠ y in 𝓝 z, ∀ i, AnalyticAt ℂ (S.pair T i) y := by
    rintro _ ⟨⟨x,y⟩,⟨a,b⟩,rfl⟩
    exact S.pair_an T _ a b
  have sub : U ⊆ split '' (S.C ×ˢ T.C) := by
    rintro z ⟨a,b,_⟩
    refine ⟨⟨z ∘ Sum.inl,z ∘ Sum.inr⟩,⟨S.sub a,T.sub b⟩,funext ?_⟩
    rintro (i|i) <;> rfl
  have e : ∀ z ∈ U, ∃ i, S.pair T i z ≠ 0 := by
    rintro z ⟨a,b,c⟩
    obtain ⟨n,h⟩ := p.sep w _ _ c
    obtain ⟨m,l⟩ := p.sep w _ _ (fun g hg eq =>
      c g⁻¹ (inv_mem hg) (inv_smul_eq_iff.mpr eq.symm))
    obtain ⟨f,hf,nf,zf⟩ := sep_mono h (le_max_left n m)
    obtain ⟨r,hr,nr,zr⟩ := sep_mono l (le_max_right n m)
    let q : (high L (max n m)).formSpace Γ := ⟨f,hf⟩
    let u : (high L (max n m)).formSpace Γ := ⟨r,hr⟩
    have fz : T.ext _ q (z ∘ Sum.inr) = 0 := not_ne_iff.mp (mt
      (T.ext_nz b q).mp (not_not.mpr zf))
    refine ⟨⟨max n m,q,u⟩,?_⟩
    simp only [pair,fz,mul_zero,sub_zero]
    exact mul_ne_zero ((S.ext_nz a q).mpr nf) ((T.ext_nz b u).mpr nr)
  obtain ⟨t,h⟩ := finite_nonzero ((S.k.prod T.k).image continuous) an sub e
  filter_upwards [eventually_ge_atTop (t.sup Sigma.fst)] with n hn x a y b c
  obtain ⟨i,hi,he⟩ := h (split (x,y)) ⟨a,b,c⟩
  exact sep_mono (S.pair_sep T (split (x,y)) a b i he) ((Finset.le_sup hi).trans hn)

end Tube

theorem TubeCover.separation {J : Type} [Finite J] {T : J → Tube L Γ} (c : TubeCover T)
    [CManifold s.D] (p : Peak L) (w : SummableAction Γ) :
    ∀ᶠ n : ℕ in atTop, ∀ x y, (∀ g ∈ Γ, g • x ≠ y) → (high L n).Sep Γ x y := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (T i).separates (T j) p w] with n hn x y off
  obtain ⟨i,z,hz,g,hg,e⟩ := c x
  obtain ⟨j,t,ht,k,hk,r⟩ := c y
  have u : ∀ a ∈ Γ, a • (T i).atPt z ≠ (T j).atPt t := by
    intro a ha d
    apply off (k⁻¹ * (a*g)) (mul_mem (inv_mem hk) (mul_mem ha hg))
    rwa [mul_smul,mul_smul,inv_smul_eq_iff,e,r]
  obtain ⟨f,hf,nz,zero⟩ := hn i j z hz t ht u
  refine ⟨f,hf,fun h => nz ?_,?_⟩
  · rw [← e,hf.eqvt _ hg,h,Matrix.mulVec_zero]
  rw [← r,hf.eqvt _ hk] at zero
  exact Matrix.mulVec_injective_of_isUnit ((high L n).unit (s.runit k))
    (zero.trans (Matrix.mulVec_zero _).symm)

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.TubeCover.separation

end

/-! Pass from scalar readings of moderate growth on a punctured
polydisc to simultaneous extensions on a common neighbourhood. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open FormList FlagLinePower ZeroTests

variable {κ : Type} [Fintype κ] (b : Finset κ)

def through (f : (κ → ℂ) → ℂ) (x) := limUnder (𝓝[away b] x) f

lemma through_eq {f : (κ → ℂ) → ℂ} {x : κ → ℂ} (h : ContinuousAt f x) :
    through b f x = f x := by
  have : NeBot (𝓝[away b] x) := (diag_tendsto b x).neBot
  exact h.continuousWithinAt.tendsto.limUnder_eq

theorem through_an {f : (κ → ℂ) → ℂ} {x : κ → ℂ}
    (h : ∀ᶠ y in 𝓝[away b] x, AnalyticAt ℂ f y)
    (p : Soft (𝓝[away b] x) (depth b) f) : AnalyticAt ℂ (through b f) x := by
  obtain ⟨g,a,e⟩ := remove_depth h p
  apply a.congr
  filter_upwards [a.eventually_analyticAt,(eventually_nhdsWithin_iff.mp e).eventually_nhds]
    with y hy d
  have : NeBot (𝓝[away b] y) := (diag_tendsto b y).neBot
  exact ((hy.continuousAt.continuousWithinAt.tendsto.congr'
    (eventually_nhdsWithin_iff.mpr d)).limUnder_eq).symm

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}

structure RawTube (L : FlagLine s) (Γ : Subgroup s.G) where
  κ : Type
  α : Type
  [fk : Fintype κ]
  [fa : Fintype α]
  R : (α → ℂ) →L[ℂ] (κ → ℂ)
  C : Set (κ → ℂ)
  k : IsCompact C
  b : Finset κ
  lift : (κ → ℂ) → (α → ℂ) → s.D
  iso : ∀ z ∈ C ∩ away b, HolIsoAt (lift z) 0
  f : ∀ n, (high L n).formSpace Γ → (κ → ℂ) → ℂ
  hol : ∀ z ∈ C, ∀ᶠ y in 𝓝[away b] z, ∀ n u, AnalyticAt ℂ (f n u) y
  growth : ∀ z ∈ C, ∀ᶠ y in 𝓝 z, ∀ n u, Soft (𝓝[away b] y) (depth b) (f n u)
  frame : ∀ z ∈ C ∩ away b, ∀ n, ∀ᶠ v in 𝓝 (0 : α → ℂ), z + R v ∈ away b ∧
    ∃ a : (high L n).m → ℂ, a ≠ 0 ∧
      ∀ u : (high L n).formSpace Γ, f n u (z + R v) • a = u.val (lift z v)

attribute [instance] RawTube.fk RawTube.fa

def RawTube.extend (T : RawTube L Γ) : Tube L Γ where
  κ := T.κ
  α := T.α
  R := T.R
  C := T.C
  U := T.C ∩ away T.b
  k := T.k
  sub := inter_subset_left
  lift := T.lift
  iso := T.iso
  ext n u := through T.b (T.f n u)
  an z hz := by
    filter_upwards [(eventually_nhdsWithin_iff.mp (T.hol _ hz)).eventually_nhds,T.growth z hz]
      with y h p n u
    have a := (eventually_nhdsWithin_iff.mpr h).mono fun _ hy => hy n u
    exact through_an T.b a (p n u)
  frame z hz n := by
    have c : Tendsto (fun v => z + T.R v) (𝓝 0) (𝓝 z) := by
      simpa using (show Continuous (fun v => z + T.R v) from
        continuous_const.add T.R.continuous).tendsto 0
    filter_upwards [T.frame _ hz n,c.eventually (eventually_nhdsWithin_iff.mp
      (T.hol _ hz.1))] with v h e
    obtain ⟨a,ha,r⟩ := h.2
    refine ⟨a,ha,fun u => ?_⟩
    rw [through_eq _ (e h.1 n u).continuousAt,r]

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.RawTube.extend

end

/-! Boundary control is local on a finite cover of the source.
Cross multiplication lets us use a different denominator for every
chart, even though all ratios in the final system share one denominator. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open FormList FlagLinePower

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}
  {a b : L.formSpace Γ} {x : s.D}

namespace FormList

theorem cross_comm (a b : L.formSpace Γ) : cross a b = cross b a := by
  apply Subtype.ext
  funext x j
  change Fin 2 → L.m at j
  change ((4:ℂ)⁻¹ • (amp2 (a.val x + b.val x) - amp2 (a.val x - b.val x))) j =
    ((4:ℂ)⁻¹ • (amp2 (b.val x + a.val x) - amp2 (b.val x - a.val x))) j
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,amp2_apply,smul_eq_mul]
  ring

theorem cross_zero (h : a.val x = 0) : (cross a b).val x = 0 := by
  rw [cross_comm]
  change (4:ℂ)⁻¹ • (amp2 (b.val x + a.val x) - amp2 (b.val x - a.val x)) = 0
  simp [h]

theorem cross_ne : (cross a b).val x ≠ 0 ↔ a.val x ≠ 0 ∧ b.val x ≠ 0 := by
  constructor
  · exact fun h => ⟨fun e => h (cross_zero e),fun e => h ((congrArg
      (fun z : (sq L).formSpace Γ => z.val x) (cross_comm a b)).trans (cross_zero e))⟩
  rintro ⟨m,n⟩
  rw [cross_eq _ _ n]
  refine smul_ne_zero (fun e => m ?_) ((amp2_zero _).not.mpr n)
  rw [← ratio_smul (L.form a) (L.form b) n,e,zero_smul]

theorem cross_ratio (u : L.formSpace Γ) (h : (cross a b).val x ≠ 0) :
    ratio ((cross u b).val x) ((cross a b).val x) = ratio (u.val x) (a.val x) := by
  obtain ⟨m,n⟩ := cross_ne.mp h
  apply ratio_eq h
  have t : ratio (u.val x) (b.val x) = ratio (u.val x) (a.val x) * ratio (a.val x) (b.val x) :=
    ratio_eq n (by rw [mul_smul,ratio_smul (L.form a) (L.form b) n,ratio_smul (L.form u) (L.form a) m])
  rw [cross_eq a b n,cross_eq u b n,t]
  exact (mul_smul _ _ (amp2 (b.val x))).symm

end FormList

def Control (U : Set s.D) (b : L.formSpace Γ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (z : I → L.formSpace Γ), ∀ M : ℝ, ∃ C : Set s.D,
    IsCompact C ∧ ∀ x ∈ U, b.val x ≠ 0 → (∀ i, ‖ratio ((z i).val x) (b.val x)‖ ≤ M) →
      ∃ g ∈ Γ, g • x ∈ C

variable {U V : Set s.D}

theorem Control.combine (l : Control U a) (r : Control V b) :
    Control (U ∪ V) (cross a b) := by
  obtain ⟨I,fi,u,hu⟩ := l
  obtain ⟨J,fj,v,hv⟩ := r
  refine ⟨I ⊕ J,inferInstance,Sum.elim (fun i => cross (u i) b) (fun j => cross (v j) a),
    fun M => ?_⟩
  obtain ⟨C,hc,p⟩ := hu M
  obtain ⟨D,hd,q⟩ := hv M
  refine ⟨_,hc.union hd,fun y hy n e => ?_⟩
  rcases hy with t|t
  · have l (i : I) := e (.inl i)
    simp only [Sum.elim_inl,cross_ratio _ n] at l
    obtain ⟨g,h,z⟩ := p y t (cross_ne.mp n).1 l
    exact ⟨g,h,Or.inl z⟩
  · have l (j : J) := e (.inr j)
    rw [cross_comm a b] at n
    simp only [Sum.elim_inr,cross_comm a b,cross_ratio _ n] at l
    obtain ⟨g,h,z⟩ := q y t (cross_ne.mp n).1 l
    exact ⟨g,h,Or.inr z⟩

def Controlled (L : FlagLine s) (Γ : Subgroup s.G) (x : s.D) (U : Set s.D) :=
  ∃ (n : ℕ) (b : (high L n).formSpace Γ), Control U b ∧ b.val x ≠ 0

lemma Controlled.weight {n m : ℕ} {a : (high L n).formSpace Γ}
    (k : Control U a) (h : a.val x ≠ 0) (le : n ≤ m) :
    ∃ b : (high L m).formSpace Γ, Control U b ∧ b.val x ≠ 0 := by
  induction m,le using Nat.le_induction with
  | base => exact ⟨a,k,h⟩
  | succ d _ ih =>
    obtain ⟨b,v,p⟩ := ih
    have g := v.combine v
    rw [union_self] at g
    exact ⟨_,g,cross_ne.mpr ⟨p,p⟩⟩

lemma Controlled.union (c : Controlled L Γ x U) (d : Controlled L Γ x V) :
    Controlled L Γ x (U ∪ V) := by
  obtain ⟨n,a,p,l⟩ := c
  obtain ⟨m,b,q,r⟩ := d
  obtain ⟨a',t,g⟩ := weight p l (le_max_left n m)
  obtain ⟨b',u,k⟩ := weight q r (le_max_right n m)
  exact ⟨max n m+1,_,t.combine u,cross_ne.mpr ⟨g,k⟩⟩

lemma Controlled.mono (c : Controlled L Γ x U) (h : V ⊆ U) :
    Controlled L Γ x V := by
  obtain ⟨n,a,⟨I,t,z,b⟩,l⟩ := c
  refine ⟨n,a,⟨I,t,z,fun M => ?_⟩,l⟩
  obtain ⟨C,k,g⟩ := b M
  exact ⟨C,k,fun y hy => g _ (h hy)⟩

lemma Controlled.empty [CManifold s.D] (p : Peak L) (w : SummableAction Γ) :
    Controlled L Γ x ∅ := by
  obtain ⟨n,h⟩ := (peak_cusp p w x).exists
  obtain ⟨b,m,-⟩ := h
  exact ⟨n,b,⟨Empty,inferInstance,Empty.elim,fun _ =>
    ⟨∅,isCompact_empty,fun y h => False.elim h⟩⟩,m⟩

lemma Controlled.finite [CManifold s.D] (p : Peak L) (w : SummableAction Γ)
    {I : Type} {D : I → Set s.D} (t : Finset I) (c : ∀ i ∈ t, Controlled L Γ x (D i)) :
    Controlled L Γ x (⋃ i ∈ t, D i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (Controlled.empty (x := x) p w)
  | @insert i t hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (c i (Finset.mem_insert_self ..)).union (ih fun j h => c j (Finset.mem_insert_of_mem h))

theorem Controlled.boundary (c : Controlled L Γ x U)
    (h : ∀ y, ∃ g ∈ Γ, g • y ∈ U) :
    ∃ n, BoundaryAt (high L n) Γ x := by
  obtain ⟨n,a,⟨I,t,z,b⟩,l⟩ := c
  refine ⟨n,a,⟨I,t,z,fun M => ?_⟩,l⟩
  obtain ⟨C,k,u⟩ := b M
  refine ⟨C,k,fun y ny e => ?_⟩
  obtain ⟨g,hg,su⟩ := h y
  let V := high L n
  have nz : a.val (g • y) ≠ 0 := by
    rw [(V.form a).eqvt _ hg]
    intro eq
    exact ny (Matrix.mulVec_injective_of_isUnit (V.unit (s.runit g))
      (eq.trans (Matrix.mulVec_zero _).symm))
  have d (i) := ratio_invariant (V.form (z i)) (V.form a) _ hg y
  obtain ⟨r,hr,hr'⟩ := u _ su nz (fun i => by rw [d i]; exact e i)
  exact ⟨r*g,mul_mem hr hg,by rwa [mul_smul]⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.Control.combine
#print axioms JSP1045.PinkBridge.Controlled.finite
#print axioms JSP1045.PinkBridge.Controlled.boundary
