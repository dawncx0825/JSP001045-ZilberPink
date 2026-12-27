import JSP1045.BettiFrame
import JSP1045.LogVelocity
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import Mathlib.Topology.Homotopy.Lifting

/-! A rational Betti local system on the logarithm covering, and its pullback
to the universal marking of a Hall. The arithmetic transport on étale paths
is a separate input. -/
noncomputable section
namespace JSP1045.BettiFrame

open AlgebraicGeometry Set Matrix Filter Topology
open OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open HomologyPeriods
attribute [local instance] expTheory

variable {G : AGp (Sp ℂ)}

/-- Rational coordinates of a period in the chosen Betti frame. -/
def displacement (l : G.lattice q) : Index G → ℂ := coord (G.incQ q l)

theorem displacement_add (l m : G.lattice q) :
    displacement (l+m) = displacement l + displacement m := by
  ext i
  simp [displacement,coord]

theorem shift_exists (l : G.lattice q) :
    ∃ g : GL (Option (Index G)) ℚ, GeneralLinearGroup.map (algebraMap ℚ ℂ) g =
      markShear (displacement l) :=
  isRationalPoint_gl_iff_range.mp (isRationalPoint_gl_iff.mpr
    (markMatrix_rational (coord_rat _)))

/-- Betti transition from the logarithm u to u+l. -/
def shift (l : G.lattice q) : GL (Option (Index G)) ℚ := (shift_exists l).choose

theorem shift_complex (l : G.lattice q) :
    GeneralLinearGroup.map (algebraMap ℚ ℂ) (shift l) = markShear (displacement l) :=
  (shift_exists l).choose_spec

theorem shear_add (x y : Index G → ℂ) : markShear (x+y) = markShear y * markShear x := by
  apply Units.ext
  change markMatrix (x+y) = markMatrix y * markMatrix x
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [← mulVec_mulVec,markMatrix_apply,markMatrix_apply,markMatrix_pr,markMatrix_apply,
    map_add,smul_add,add_assoc]

theorem shift_add (l m : G.lattice q) : shift (l + m) = shift m * shift l := by
  have inj : Function.Injective (GeneralLinearGroup.map (n := Option (Index G)) (algebraMap ℚ ℂ)) :=
    Units.map_injective (Matrix.map_injective (algebraMap ℚ ℂ).injective)
  apply inj
  rw [map_mul,shift_complex,shift_complex,shift_complex,displacement_add]
  exact shear_add _ _

theorem shift_zero : shift (0 : G.lattice q) = 1 := by
  have e := shift_add (0 : G.lattice q) 0
  rw [zero_add] at e
  exact mul_right_cancel (e.symm.trans (one_mul _).symm)

variable (d : G.SemiData)

theorem shift_hodge (l : G.lattice q) {u v : LieG G} (e : l.val = v-u) :
    ((data d).homology.markedMHS u).IsHom ((data d).homology.markedMHS v)
      ((shift l).val.map (algebraMap ℚ ℂ)) := by
  change ((data d).homology.markedMHS u).IsHom ((data d).homology.markedMHS v)
    ((GeneralLinearGroup.map (algebraMap ℚ ℂ) (shift l)).val)
  rw [shift_complex]
  exact (data d).homology.markShear_hom (coord_rat _) ((period_coord _).trans e)

/-- The transition is constant on every connected overlap of continuous
branches. No local system on arithmetic paths is required here. -/
theorem constant_displacement {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {u v : T → LieG G} (hu : Continuous u) (hv : Continuous v)
    (he : ∀ s, expG d (u s) = expG d (v s)) (x y : T) :
    v x - u x = v y - u y := by
  let p : T → G.lattice q := fun z => ⟨v z - u z, AGp.exp_eq_exp.mp (he z).symm⟩
  have hp : Continuous p := (hv.sub hu).subtype_mk _
  exact congrArg Subtype.val (PreconnectedSpace.constant inferInstance hp (x := x) (y := y))

/-- A continuous logarithm along a holomorphic motion is holomorphic. -/
theorem hol_log {E : Type*} [TopologicalSpace E] [Plots E] {a : E} {u : E → LieG G}
    {f : E → Points d} (hu : ContinuousAt u a) (hf : HolAt f a)
    (he : ∀ᶠ s in 𝓝 a, expG d (u s) = f s) :
    HolAt u a :=
  ((exp_iso d (u a)).holImmersionAt.regAt_comp_iff hu).mp (hf.congr (EventuallyEq.symm he))

variable {H : Hall}

/-- A logarithm of a continuous family, on the universal cover of its base. -/
structure LogMarking (b : H.Pt → Points d) where
  log : C(H.Mark, LieG G)
  projects : ∀ s, expG d (log s) = b (H.loc s)

theorem logMarking_exists {b : H.Pt → Points d} (hb : Continuous b)
    (u : LieG G) (hu : expG d u = b H.a) :
    ∃ L : LogMarking d b, L.log H.zero = u := by
  have cov : IsCoveringMap (expG d) := (good d).covering q
  let f : C(H.Mark, Points d) := ⟨b ∘ H.loc,hb.comp H.loc.continuous⟩
  have e : expG d u = f H.zero := by simpa [f] using hu
  obtain ⟨l,⟨h0,he⟩,_⟩ := cov.existsUnique_continuousMap_lifts f H.zero u e
  exact ⟨⟨l,fun s => congrFun he s⟩,h0⟩

theorem logMarking_nonempty {b : H.Pt → Points d} (hb : Continuous b) :
    Nonempty (LogMarking d b) := by
  obtain ⟨u,hu⟩ := (good d).exp_surjective q (b H.a)
  obtain ⟨L,_⟩ := logMarking_exists d hb u hu
  exact ⟨L⟩

namespace LogMarking
variable {d} {b : H.Pt → Points d} (L : LogMarking d b)

/-- Pullback of the logarithm through any continuous sector choice. -/
theorem hol_sector {E : Type*} [TopologicalSpace E] [Plots E] {a : E}
    {f : E → H.Mark} (hf : ContinuousAt f a)
    (hb : HolAt (fun t => b (H.loc (f t))) a) : HolAt (L.log ∘ f) a :=
  hol_log d (L.log.continuous.continuousAt.comp hf) hb (.of_forall fun t => L.projects (f t))

def delta (s t : H.Mark) (e : H.loc s = H.loc t) : G.lattice q :=
  ⟨L.log t - L.log s,AGp.exp_eq_exp.mp
    ((L.projects t).trans ((congrArg b e.symm).trans (L.projects s).symm))⟩

def transition (s t : H.Mark) (e : H.loc s = H.loc t) : GL (Option (Index G)) ℚ :=
  shift (L.delta s t e)

theorem transition_trans (s t r : H.Mark) (e : H.loc s = H.loc t) (e' : H.loc t = H.loc r) :
    L.transition s r (e.trans e') = L.transition t r e' * L.transition s t e := by
  have h : L.delta s r (e.trans e') = L.delta s t e + L.delta t r e' := by
    apply Subtype.ext
    change L.log r - L.log s = L.log t - L.log s + (L.log r - L.log t)
    abel
  rw [transition, h, shift_add]
  rfl

theorem transition_hodge (s t : H.Mark) (e : H.loc s = H.loc t) :
    ((data d).homology.markedMHS (L.log s)).IsHom
      ((data d).homology.markedMHS (L.log t))
      ((L.transition s t e).val.map (algebraMap ℚ ℂ)) :=
  shift_hodge d (L.delta s t e) rfl

/-- Compatibility of the arithmetic paths with the rational logarithm shifts. -/
def Matches (A : ArithmeticSystem 2 H (Option (Index G))) : Prop :=
  ∀ s t e, A.shift s t e = L.transition s t e

private theorem same_weight {n V : Type} [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V]
    (P : HomologyPeriods n V) (u v : V) : (P.markedMHS u).W = (P.markedMHS v).W := rfl

def hodge (A : ArithmeticSystem 2 H (Option (Index G))) (hA : L.Matches A) :
    HodgeSystem 2 H (Option (Index G)) where
  toArithmeticSystem := A
  fiber s := (data d).homology.markedMHS (L.log s)
  weight _ _ := same_weight _ _ _
  morph s t e := by rw [hA s t e]; exact L.transition_hodge s t e

theorem griff (A : ArithmeticSystem 2 H (Option (Index G))) (hA : L.Matches A) :
    (L.hodge A hA).Griff := by
  intro g i v v' hd hv
  by_cases h : i ≤ 0
  · apply ((L.hodge A hA).fiber (g.pt 0)).opposed.antiF (show i-1 ≤ -1 by omega)
    change v' ∈ ((data d).homology.markedMHS (L.log (g.pt 0))).F (-1)
    rw [markedMHS_F_low]
    trivial
  · have ev : v =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
      filter_upwards [hv] with t ht
      have h0 := ((L.hodge A hA).fiber (g.pt t)).opposed.antiF (show 1 ≤ i by omega) ht
      change v t ∈ ((data d).homology.markedMHS (L.log (g.pt t))).F 1 at h0
      rwa [markedMHS_F_high,Submodule.mem_bot] at h0
    have e := hd.unique ((hasDerivAt_const (0 : ℂ) (0 : Option (Index G) → ℂ)).congr_of_eventuallyEq ev)
    rw [e]
    exact zero_mem _

end LogMarking
end JSP1045.BettiFrame

#print axioms JSP1045.BettiFrame.logMarking_nonempty
#print axioms JSP1045.BettiFrame.LogMarking.transition_trans
#print axioms JSP1045.BettiFrame.LogMarking.griff
