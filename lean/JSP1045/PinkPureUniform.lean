import JSP1045.PinkPureTube

/-! Uniform weight and a finite projective immersion on a noncompact
quotient, given finitely many analytically extended tubes. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open FormList FlagLinePower ZeroTests
variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}

def JetsAt (L : FlagLine s) (Γ : Subgroup s.G) (I : Type) (x : s.D) : Prop :=
  ∃ u : FormList.Family L Γ I, u.Jet x

theorem JetsAt.act {I : Type} [Finite I] {g : s.G} (hg : g ∈ Γ) {x : s.D}
    (j : JetsAt L Γ I (g • x)) : JetsAt L Γ I x := by
  obtain ⟨u,n,h⟩ := j
  have a : HolImmersionAt (fun z => g • z) x :=
    ⟨s.hol g x,fun z => g⁻¹ • z,s.hol _ _,.of_forall fun _ => inv_smul_smul _ _⟩
  refine ⟨u,fun e => n ?_,(h.comp (f := fun z => g • z) a).congr ?_⟩
  · rw [(L.form u.g).eqvt _ hg,e,Matrix.mulVec_zero]
  exact .of_forall fun y => funext fun i =>
    ratio_invariant (L.form (u.f i)) (L.form u.g) g hg y

lemma JetsAt.mono {I : Type} {x : s.D} {n l : ℕ} (j : JetsAt (high L n) Γ I x) (e : n ≤ l) :
    JetsAt (high L l) Γ I x := by
  induction l,e using Nat.le_induction with
  | base => exact j
  | succ l _ ih =>
    obtain ⟨u,h⟩ := ih
    exact ⟨u.up,u.jet_up h⟩

theorem Tube.uniform [CManifold s.D] (T : Tube L Γ) (p : Peak L) (w : SummableAction Γ) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ T.U, JetsAt (high L n) Γ L.m (T.atPt z) := by
  obtain ⟨t,ht⟩ := T.finite_jet p w
  filter_upwards [eventually_ge_atTop (t.sup Sigma.fst)] with n hn z hz
  obtain ⟨i,hi,jet⟩ := ht z hz
  exact JetsAt.mono (n := i.1) ⟨i.2.1,jet⟩ ((Finset.le_sup hi).trans hn)

def TubeCover {J : Type} (T : J → Tube L Γ) : Prop :=
  ∀ x : s.D, ∃ (i : J) (z : (T i).κ → ℂ), z ∈ (T i).U ∧
    ∃ g ∈ Γ, g • x = (T i).atPt z

variable {J : Type} [Finite J] {T : J → Tube L Γ} (c : TubeCover T)

include c in
theorem TubeCover.jets [CManifold s.D] (p : Peak L) (w : SummableAction Γ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : s.D, JetsAt (high L n) Γ L.m x := by
  filter_upwards [eventually_all.mpr fun i => (T i).uniform p w] with n hn x
  obtain ⟨i,z,hz,g,hg,e⟩ := c x
  apply JetsAt.act hg
  rw [e]
  exact hn i z hz

theorem Boundary.double {b : L.formSpace Γ} (h : Boundary b) :
    Boundary (⟨_,(FlagLinePower.double L).form (L.form b)⟩ : (sq L).formSpace Γ) := by
  obtain ⟨I,fi,z,e⟩ := h
  refine ⟨I,fi,fun i => cross (z i) b,fun M => ?_⟩
  obtain ⟨C,k,a⟩ := e M
  refine ⟨C,k,fun x h t => ?_⟩
  have n : b.val x ≠ 0 := (amp2_zero _).not.mp h
  apply a x n
  intro i
  exact ((FormList.Family.eval_up (⟨z,b⟩ : FormList.Family L Γ I) n).2 ▸
    (show ∀ i, ‖(⟨z,b⟩ : FormList.Family L Γ I).up.eval x i‖ ≤ M from t)) i

def BoundaryAt (L : FlagLine s) (Γ : Subgroup s.G) (x : s.D) :=
  ∃ b : L.formSpace Γ, Boundary b ∧ b.val x ≠ 0

lemma BoundaryAt.mono {x : s.D} {n l : ℕ} (h : BoundaryAt (high L n) Γ x) (e : n ≤ l) :
    BoundaryAt (high L l) Γ x := by
  induction l,e using Nat.le_induction with
  | base => exact h
  | succ l _ ih =>
    obtain ⟨b,t,m⟩ := ih
    exact ⟨_,t.double,(amp2_zero _).not.mpr m⟩

theorem Tube.denominators (T : Tube L Γ) (b : ∀ x : s.D, ∃ n, BoundaryAt (high L n) Γ x) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ T.U, BoundaryAt (high L n) Γ (T.atPt z) := by
  let D := Σ n : ℕ, {v : (high L n).formSpace Γ // Boundary v}
  let f (v : D) := T.ext v.1 v.2.val
  have h (x) (hx : x ∈ T.C) : ∀ᶠ y in 𝓝 x, ∀ v : D, AnalyticAt ℂ (f v) y :=
    (T.an x hx).mono fun _ e v => e _ _
  have cov (z) (hz : z ∈ T.U) : ∃ v : D, f v z ≠ 0 := by
    obtain ⟨n,v,hv,ne⟩ := b (T.atPt z)
    exact ⟨⟨n,v,hv⟩,(T.ext_nz hz v).mpr ne⟩
  obtain ⟨t,ht⟩ := finite_nonzero T.k h T.sub cov
  filter_upwards [eventually_ge_atTop (t.sup Sigma.fst)] with l hl z hz
  obtain ⟨v,hv,ne⟩ := ht z hz
  exact BoundaryAt.mono (n := v.1) ⟨_,v.2.property,(T.ext_nz hz v.2.val).mp ne⟩
    ((Finset.le_sup hv).trans hl)

include c in
theorem TubeCover.proper [CManifold s.D] (p : Peak L) (w : SummableAction Γ)
    (finite : ∀ n, FiniteDimensional ℂ ((high L n).formSpace Γ))
    (b : ∀ x : s.D, ∃ n, BoundaryAt (high L n) Γ x) :
    ∀ᶠ n : ℕ in atTop, ∃ F : FormSystem (high L n) Γ, ProperSystem F := by
  filter_upwards [c.jets p w,eventually_all.mpr fun i => (T i).denominators b] with n j bd
  have : FiniteDimensional ℂ ((high L n).formSpace Γ) := finite n
  have h (x : s.D) : BoundaryAt (high L n) Γ x := by
    obtain ⟨i,z,hz,g,hg,e⟩ := c x
    obtain ⟨v,hv,nv⟩ := bd i z hz
    rw [← e] at nv
    refine ⟨v,hv,fun a => nv ?_⟩
    rw [((high L n).form v).eqvt _ hg,a,Matrix.mulVec_zero]
  obtain ⟨F,m,r⟩ := FormSystem.choose_complete (L := high L n) (Γ := Γ) Boundary
  refine ⟨F,m,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · obtain ⟨i,-,a⟩ := r x (h x)
    exact ⟨i,a⟩
  · obtain ⟨i,a,d⟩ := r x (h x)
    exact mem_iUnion.mpr ⟨⟨i,a⟩,(norm_project F.f d).1⟩
  · obtain ⟨u,hu⟩ := j x
    exact m.immersion hu

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.TubeCover.jets
#print axioms JSP1045.PinkBridge.TubeCover.proper
