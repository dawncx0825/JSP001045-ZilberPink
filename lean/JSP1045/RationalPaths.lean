import JSP1045.BettiTests
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Separation.Lemmas

/-! Flatness of rational path readings follows from continuity of the
family of integrals together with continuity of the comparison matrix.
This avoids calculating any monodromy of the paths. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Matrix Module Set _root_.Topology Filter
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Cell
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {H : Hall} {A : Type} [SACoord A] [TopologicalSpace A] {m : ℕ}
    {n : Type} [Fintype n] [DecidableEq n]
    {X : Cell (SchFT H.A)} {k : ℤ} {P : H.Mark → GL n ℂ}
    {q : Marking H n X k} {d : n → X.HN k}
local notation "pt" s:arg => H.seat (H.loc s)

theorem PathFamily.continuous_period (p : PathFamily H A m)
    {T : Type} [TopologicalSpace T] {f : T → H.Pt × A} (cf : Continuous f)
    (h : ∀ x, p.ok (f x)) (i : Fin m) : Continuous (fun x => p.period i (f x)) := by
  let g (x : T) (u : ℝ) := p.integrand i (f x, (projIcc 0 1 zero_le_one u : ℝ))
  have cg : Continuous (Function.uncurry g) := by
    have c : Continuous (fun z : T × ℝ => (f z.1,(projIcc 0 1 zero_le_one z.2 : ℝ))) :=
      (cf.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd).subtype_val
    exact continuous_iff_continuousAt.mpr (fun z =>
      (p.cont_integrand i _ (h z.1) (projIcc 0 1 zero_le_one z.2)).comp
        (f := fun z : T × ℝ => (f z.1,(projIcc 0 1 zero_le_one z.2 : ℝ))) c.continuousAt)
  have cr : Continuous (p.correction i ∘ f) :=
    continuous_iff_continuousAt.mpr fun x => (p.cont_correction i _ (h x)).comp cf.continuousAt
  refine ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := g) (μ := MeasureTheory.volume) cg 0 1).add cr).congr ?_
  intro x
  apply congrArg (· + p.correction i (f x))
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  simp only [g,projIcc_of_mem zero_le_one ht]

omit [Fintype n] [DecidableEq n] in
private lemma flat_of_rat {T : Type} [TopologicalSpace T] [LocallyConnectedSpace T]
    {L : T → Matrix (Fin m) n ℂ} (h : Continuous L)
    (hr : ∀ x i j, ∃ v : ℚ, L x i j = v) : IsLocallyConstant L := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))] with y hy
  ext i j
  let f := fun z => L z i j
  have c : Continuous f := by unfold f; fun_prop
  have hs : f '' connectedComponent x ⊆ range (Rat.cast : ℚ → ℂ) := by
    rintro _ ⟨z,_,rfl⟩
    obtain ⟨v,hv⟩ := hr z i j
    exact ⟨v,hv.symm⟩
  have ss := (countable_range _).isTotallyDisconnected _ hs
    (isPreconnected_connectedComponent.image f c.continuousOn)
  exact ss ⟨y,hy,rfl⟩ ⟨x,mem_connectedComponent,rfl⟩

structure RationalPaths (H : Hall) (A : Type) [SACoord A] [TopologicalSpace A]
    (m : ℕ) {X : Cell (SchFT H.A)} {k : ℤ} (q : Marking H n X k) (d : n → X.HN k) where
  p : n → PathFamily H A m
  same (j l z) : (p j).ok z → (p l).ok z
  read (z : H.Pt × A) : X.HB (H.seat z.1) ℂ k →ₗ[ℂ] (Fin m → ℂ)
  separates (j z) : (p j).ok z → Function.Injective (read z)
  rat (j s a) : (p j).ok (H.loc s,a) → ∀ i r, ∃ v : ℚ,
    read (H.loc s,a) (X.castB (H.seat (H.loc s)) k ℚ ℂ (q.b s r)) i = v
  integral (j s a) : (p j).ok (H.loc s,a) → ∀ i,
    read (H.loc s,a) (X.periodN (H.eval s) k (d j)) i = (p j).period i (H.loc s,a)

variable [SASpace univ A]

theorem RationalPaths.upper [HBFinite] (u : RationalPaths H A m q d)
    (hp : ∀ s, FitsPeriod (pt s) (q.b s) d (P s)) (cp : Continuous P) :
    Upper P := by
  apply upper_betti hp
  intro j
  refine ⟨A,inferInstance,inferInstance,inferInstance,m,u.p j,
    ⟨⟨u.read,u.separates j,?_,u.integral j⟩⟩⟩
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  have : LocallyConnectedSpace A := by
    apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
    intro x V hV
    obtain ⟨W,hx,hs,ho,_,hc⟩ := SA.contractible_basis univ hV
    have := hc.space
    exact ⟨W,hs,ho,hx,⟨⟨x,hx⟩,isPreconnected_iff_preconnectedSpace.mpr inferInstance⟩⟩
  let T := markedSet (u.p j).paths
  have op : IsOpen T := (u.p j).opens.preimage
    ((H.loc.continuous.comp continuous_fst).prodMk continuous_snd)
  have := op.locallyConnectedSpace
  refine flat_of_rat ?_ (fun z => u.rat j _ _ z.prop)
  let f : T → H.Pt × A := fun z => (H.loc z.val.1,z.val.2)
  have cf : Continuous f :=
    (H.loc.continuous.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd
  let M (z : T) : Matrix (Fin m) n ℂ := .of fun i r => (u.p r).period i (f z)
  have cm : Continuous M := continuous_matrix fun i r =>
    (u.p r).continuous_period cf (fun z => u.same j r _ z.prop) i
  have ci : Continuous (fun z : T => ((P z.val.1)⁻¹).val) := by fun_prop
  apply (cm.matrix_mul ci).congr
  intro z
  let L : Matrix (Fin m) n ℂ := .of fun i r =>
    u.read (f z) (X.castB (pt z.val.1) k ℚ ℂ (q.b z.val.1 r)) i
  have e : M z = L * (P z.val.1).val := by
    ext i r
    have ht := FitsPeriod.expresses (s := H.eval z.val.1) (hp z.val.1)
    have t := congrFun ((ht.map (u.read (f z))).eq r) i
    refine (u.integral r z.val.1 z.val.2 (u.same j r _ z.prop) i).symm.trans ?_
    simpa only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.mul_apply,L,Matrix.of_apply,mul_comm] using! t
  change M z * _ = L
  rw [e,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.RationalPaths.upper
