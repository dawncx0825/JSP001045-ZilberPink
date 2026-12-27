module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.GenericGroup
import all OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.Puiseux
import all OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLoci
import all OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticHodgeLoci
import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate
import OAI.NumberTheory.Transcendence.Groups.Chevalley.Theorem
import OAI.NumberTheory.Transcendence.Groups.Hodge.Growth
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.Analysis.MatrixDerivatives
import OAI.Analysis.MatrixCalculus

/-!
Adapted from OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
under Apache-2.0, in NumberTheory/Transcendence:
GeometricPeriods/HodgeVariation/{Puiseux,AnalyticLocus}.lean
and IteratedPeriods/UniformDefiningTensors.lean (weight filtration only).
This version uses ordinary Chevalley at each individual point, dispensing
with uniform bounds on defining tensors and the Sounding interface.
-/

noncomputable section
namespace JSP1045.Light
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.GeometricPeriods
open OAI.NumberTheory.Transcendence.GeometricPeriods.Swell
open OAI.NumberTheory.Transcendence.IteratedPeriods
open Groups Matrix Filter Set Topology

section
variable {n : Type} [DecidableEq n] [Fintype n]
variable {T : Type}
def liteAct (M : T → MHS n) : T → HodgeAction n := fun t => (M t).action

lemma liteAct_aug (M : T → MHS n) : liteAct (aug ∘ M) = withTateAction ∘ liteAct M := by
  funext t z
  change ((M t).sum _).action z = glSum ((M t).action z, _)
  rw [MHS.sum_action]
  congr 2
  ext ⟨⟩ ⟨⟩
  rw [MHS.step_action, ← gl1_val]
  simp [hodgeChar_apply, mul_comm]

section
variable (M : T → MHS n)

lemma vector (t : T) (b : Ballast (M t)) :
    RSys.VectorChevalley (mumfordTateGroupOfAction (liteAct M t)) := by
  have : Chevalley := assemblyStepChevalley
  apply (tateSummand_stabilizer_and_genericMumfordTateGroup (M := M t) ?_).1
  obtain ⟨i,p,hi,hp,hpi,h⟩ := b
  refine ⟨i,p,hi,hp,hpi,fun _ z => ?_⟩
  have e : ((archTate ⊤).T z).val = hodgeChar (-1,-1) z • (1 : Matrix Unit Unit ℂ) := by
    ext ⟨⟩ ⟨⟩
    rw [← gl1_val]
    simp [hodgeChar_apply,mul_comm]
  rw [e,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  exact ⟨(h z).1.symm,(h z).2⟩

lemma solveGeneric (t : T) (out : Outside (aug ∘ M) t) : (M t).mt = group M := by
  change AvoidsProperHodgeLoci (liteAct (aug ∘ M)) t at out
  rw [liteAct_aug] at out
  refine mumfordTateGroup_eq_generic_of_isHodgeGeneric (τ := liteAct M) out ?_
  have h := vector (aug ∘ M) t (ballast _)
  rw [liteAct_aug] at h
  exact h

lemma solveBallast (t : T) (b : Ballast (M t)) (out : Outside M t) :
    (M t).mt = group M :=
  le_antisymm (fiber_le M t)
    (iSup_le (mumfordTateGroup_le_of_vectorStabilizer (τ := liteAct M) out (vector M t b)))

end

lemma pullLoci {M : T → MHS n} {S} (m : S ∈ loci M) {U : Type} (q : U → T) :
    q ⁻¹' S ∈ loci (M ∘ q) := by
  obtain ⟨e,v,rfl⟩ := m
  exact ⟨e,v,rfl⟩

lemma breezy [TopologicalSpace T] [PreconnectedSpace T]
    {M : T → MHS n} (h : Charts CutsAt M) : Breeze M := by
  let L := loci M ∪ loci (aug ∘ M)
  have cnt : L.Countable := Countable.union
    (countable_hodgeLoci (liteAct M)) (countable_hodgeLoci (liteAct (aug ∘ M)))
  have closed (S) (m : S ∈ L) : IsClosed S ∧ ((interior S).Nonempty → S = univ) := by
    have a (t : T) : (t ∉ S → Sᶜ ∈ 𝓝 t) ∧
        (t ∈ closure (interior S) → t ∈ interior S) := by
      obtain ⟨B,_,q,x,rfl,nq,cq,g⟩ := h t
      obtain ⟨I,_,f,an,e⟩ := g (q ⁻¹' S) (m.imp (fun m => pullLoci m q)
        (fun m => pullLoci (M := aug ∘ M) m q))
      refine ⟨fun nt => ?_,OAI.Analysis.mem_interior_of_local_analytic_equation q nq.symm cq an e⟩
      rw [← nq, mem_map]
      have nz := e.self_of_nhds.not.mp nt
      filter_upwards [e, an.continuousAt.eventually_ne nz] with y ey ny
      exact ey.not.mpr ny
    have cl : IsClopen (interior S) := by
      have e : closure (interior S) = interior S :=
        le_antisymm (fun {t} => (a t).2) subset_closure
      exact ⟨e ▸ isClosed_closure,isOpen_interior⟩
    exact ⟨⟨isOpen_iff_mem_nhds.mpr (fun t => (a t).1)⟩, fun ne =>
      eq_univ_of_univ_subset ((cl.eq_univ ne).symm.subset.trans interior_subset)⟩
  refine ⟨cnt,closed,?_,solveGeneric M,
    fun t => solveBallast (aug ∘ M) t (ballast _), solveBallast M⟩
  have := cnt.to_subtype
  have : ∀ᶠ t in residual T, ∀ S : L, t ∈ S.val → ∀ s, s ∈ S.val := by
    apply eventually_countable_forall.mpr
    rintro ⟨S,m⟩
    rcases (interior S).eq_empty_or_nonempty with e | ne
    · have d : Dense Sᶜ := by
        intro t
        rw [closure_compl, e]
        simp
      filter_upwards [residual_of_dense_open (closed S m).1.isOpen_compl d]
        with t nt using fun p => (nt p).elim
    · obtain rfl := (closed S m).2 ne
      exact .of_forall fun _ _ _ => trivial
  exact this.mono fun _ ht => ⟨fun S m => ht ⟨S, .inl m⟩,fun S m => ht ⟨S, .inr m⟩⟩

end

open MatrixAnalytic
open scoped Matrix.Norms.Elementwise

variable {B n : Type} [Fintype B] [DecidableEq n] [Fintype n]
variable {x : B → ℂ}

def Foam (M : (B → ℂ) → MHS n) (x : B → ℂ) : Prop :=
  (∀ᶠ y in 𝓝 x, (M y).W = (M x).W) ∧
  ∀ v, ∃ f : (B → ℂ) → n → ℂ, AnalyticAt ℂ f x ∧
    ∀ᶠ y in 𝓝 x, v ∈ (M y).F 0 ↔ f y = 0

lemma foam_cut {M : (B → ℂ) → MHS n}
    (h : ∀ e : TensorExpr, Foam (fun y => (M y).eval e) x) {S} (m : S ∈ loci M) :
    ∃ (I : Type) (_ : Fintype I) (f : (B → ℂ) → I → ℂ),
      AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0 := by
  obtain ⟨e,v,rfl⟩ := m
  let w : e.idx n → ℂ := (↑) ∘ v
  have r : IsRationalPoint ℚ w := isRationalPoint_vecMap v
  have eq (y) := @MHS.isHodge_iff_action _ _ _ ((M y).eval e) w
  simp only [MHS.IsHodge, r, true_and, MHS.eval_action] at eq
  by_cases w₀ : w ∈ ((M x).eval e).W 0
  · obtain ⟨f,a,hf⟩ := (h e).2 w
    refine ⟨e.idx n, inferInstance, f, a, ?_⟩
    filter_upwards [(h e).1,hf] with y he hy
    refine (eq y).symm.trans ?_
    rw [he, hy, and_iff_right w₀]
  · refine ⟨Unit, inferInstance, fun _ _ => 1, analyticAt_const, ?_⟩
    filter_upwards [(h e).1] with y he
    refine (eq y).symm.trans ?_
    rw [he]
    exact iff_of_false (fun h => w₀ h.1) (fun z => one_ne_zero (α := ℂ) (congrFun z ()))

structure Local (X : (B → ℂ) → RSys ⊤ HT n) (x : B → ℂ) : Prop where
  mixed (y) : (X y).IsMHS id
  frame : AnalyticAt ℂ (fun y => (X y).P.val) x
  weight : ∀ᶠ y in 𝓝 x, (X y).W id = (X x).W id
  fixed : ∀ᶠ y in 𝓝 x, (X y).FdR id = (X x).FdR id

variable {M : (B → ℂ) → MHS n} {X : (B → ℂ) → RSys ⊤ HT n}

lemma Local.foam (h : Local X x) (m : ∀ y, (X y).HasMHS id (M y)) :
    Foam M x := by
  refine ⟨h.weight.mono (fun y hy => by rw [← (m y).W_eq, ← (m x).W_eq, hy]),
    fun v => ?_⟩
  let s := (X x).FdR id 0
  obtain ⟨q,c⟩ := s.exists_isCompl
  let e := (s.projection q c).toContinuousLinearMap
  have a := h.frame.matrix_mulVec (analyticAt_const (v := v))
  refine ⟨_, ((e.analyticAt _).comp a).sub a, ?_⟩
  filter_upwards [h.fixed] with y f
  rw [← (m y).F_eq, ← (X y).P_mem_dRSub, ← RSys.FdR, f,
    Pi.sub_apply, Function.comp_apply, sub_eq_zero]
  exact (Submodule.projection_eq_self_iff c _).symm

omit [Fintype B] in
lemma comparison (g : (B → ℂ) → GL n ℂ) (M : (B → ℂ) → MHS n)
    (y) : (⟨(g y)⁻¹,(M y).action⟩ : RSys ⊤ HT n).HasMHS id (M y) :=
  ⟨fun _ => rfl, fun _ => definedOver_top _⟩

lemma of_filtered (h : FilteredAt M x) :
    ∃ X, Local X x ∧ ∀ y, (X y).HasMHS id (M y) := by
  obtain ⟨w,g,a,f⟩ := h
  refine ⟨_,⟨fun y => (comparison g M y).isMHS, ?_, ?_, ?_⟩, comparison g M⟩
  · simp only [coe_units_inv]
    exact (analyticAt_matrix_iff.mpr a).matrix_inv (g x).isUnit
  · simpa only [(comparison g M _).W_eq] using w
  · filter_upwards [f] with y hy
    funext i
    ext v
    rw [RSys.mem_FdR_iff, RSys.mem_FdR_iff, (comparison g M y).F_eq,
      (comparison g M x).F_eq]
    simp only [inv_inv]
    rw [hy, f.self_of_nhds]

-- adapt W_eval
private lemma FdR_eval {X Y : RSys ⊤ HT n} (hx : X.IsMHS id) (hy : Y.IsMHS id)
    (h : X.FdR id = Y.FdR id) (e : TensorExpr) :
    (X.eval e).FdR id = (Y.eval e).FdR id := by
  induction e with
  | x => exact h
  | one => rfl
  | plus _ _ ih jh =>
    funext k
    rw [RSys.eval_plus, RSys.eval_plus, RSys.sum_FdR, RSys.sum_FdR, ih, jh]
  | tens _ _ ih jh =>
    funext k
    rw [RSys.eval_tens, RSys.eval_tens,
      (hx.eval _).exhausts.tens_FdR (hx.eval _).exhausts,
      (hy.eval _).exhausts.tens_FdR (hy.eval _).exhausts, ih, jh]
  | dual _ ih =>
    funext k
    rw [RSys.eval_dual, RSys.eval_dual,
      (hx.eval _).exhausts.dual_FdR,
      (hy.eval _).exhausts.dual_FdR, ih]

private lemma weightFiltration_eval_eq {X Y : RSys ⊤ HT n} (hx : X.IsMHS id) (hy : Y.IsMHS id)
    (h : X.W id = Y.W id) (e : TensorExpr) :
    (X.eval e).W id = (Y.eval e).W id := by
  induction e with
  | x => exact h
  | one => rfl
  | plus _ _ ih jh =>
    funext k
    rw [RSys.eval_plus, RSys.eval_plus, RSys.sum_W, RSys.sum_W, ih, jh]
  | tens _ _ ih jh =>
    funext k
    rw [RSys.eval_tens, RSys.eval_tens,
      (hx.eval _).exhausts.tens_W (hx.eval _).exhausts,
      (hy.eval _).exhausts.tens_W (hy.eval _).exhausts, ih, jh]
  | dual _ ih =>
    funext k
    rw [RSys.eval_dual, RSys.eval_dual,
      (hx.eval _).exhausts.dual_W,
      (hy.eval _).exhausts.dual_W, ih]

lemma Local.eval (h : Local X x) (e : TensorExpr) :
    Local (fun y => (X y).eval e) x where
  mixed y := (h.mixed _).eval _
  weight := h.weight.mono fun _ w => weightFiltration_eval_eq (h.mixed _) (h.mixed _) w e
  fixed := h.fixed.mono fun _ f => FdR_eval (h.mixed _) (h.mixed _) f e
  frame := by
    induction e with
    | x => exact h.frame
    | one => exact analyticAt_const
    | plus _ _ u v => exact u.fromBlocks analyticAt_const analyticAt_const v
    | tens _ _ u v => exact OAI.Analysis.AnalyticAt.matrix_kronecker u v
    | dual _ u =>
      simp only [RSys.eval_dual, RSys.dual_P, glDual_val, coe_units_inv]
      exact (u.matrix_inv (Units.isUnit _)).matrix_transpose

lemma Local.augment (h : Local X x) (t : RSys ⊤ HT Unit) (m : t.IsMHS id) :
    Local (fun y => (X y).sum t) x where
  mixed y := (h.mixed _).sum m
  frame := h.frame.fromBlocks analyticAt_const analyticAt_const
    (analyticAt_const (v := t.P.val))
  weight := by
    filter_upwards [h.weight] with y w
    funext i
    rw [RSys.sum_W, RSys.sum_W, w]
  fixed := by
    filter_upwards [h.fixed] with y f
    funext i
    rw [RSys.sum_FdR, RSys.sum_FdR, f]

lemma analytic (h : FilteredAt M x) : CutsAt M x := by
  obtain ⟨X,h,m⟩ := of_filtered h
  rintro S (s|s)
  · exact foam_cut (fun e => (h.eval e).foam fun y => (m y).eval e) s
  · have t := comparison (fun _ => 1) (fun _ => MHS.step Unit (-1)) x
    exact foam_cut (M := aug ∘ M)
      (fun e => ((h.augment _ t.isMHS).eval e).foam fun y => ((m y).sum t).eval e) s

public theorem generic : GenericGroup where
  analytic := analytic
  of_cuts := breezy

end JSP1045.Light
