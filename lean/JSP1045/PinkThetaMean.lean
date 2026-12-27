import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Family

/-! The real torus average of an entire periodic function is constant
under all complex translations. -/
noncomputable section
namespace JSP1045.Jacobi
open Topology Filter Set MeasureTheory OAI.NumberTheory.Transcendence.Exponential.Siegel
variable {g : ℕ}

abbrev V (g : ℕ) := Fin g → ℂ
abbrev U (g : ℕ) := UnitAddTorus (Fin g)
def rc (a : Fin g → ℝ) : V g := fun i => a i
def wrap (a : Fin g → ℝ) : U g := fun i => a i

lemma open_wrap : IsOpenQuotientMap (wrap (g := g)) :=
  IsOpenQuotientMap.piMap (f := fun _ : Fin g => ((↑) : ℝ → AddCircle (1 : ℝ)))
    fun _ => QuotientAddGroup.isOpenQuotientMap_mk

def rep (x : U g) := (open_wrap.surjective x).choose
lemma wrap_rep (x : U g) : wrap (rep x) = x := (open_wrap.surjective x).choose_spec

def Periods (f : V g → ℂ) : Prop := ∀ z v, f (z + iv ℂ v) = f z

variable {f : V g → ℂ}

def lift (f : V g → ℂ) (z : V g) (x : U g) := f (z + rc (rep x))
def mean (f : V g → ℂ) (z : V g) := ∫ x, lift f z x

theorem Periods.eval (p : Periods f) (z : V g) (a : Fin g → ℝ) :
    lift f z (wrap a) = f (z + rc a) := by
  have h (i : Fin g) : ∃ n : ℤ, n • (1 : ℝ) = rep (wrap a) i - a i := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
    change (wrap (rep (wrap a))) i - wrap a i = 0
    rw [wrap_rep, sub_self]
  choose v hv using h
  have e : rc (rep (wrap a)) = rc a + iv ℂ v := by
    funext i
    simp only [rc, Pi.add_apply, iv]
    have hi := hv i
    rw [zsmul_eq_mul, mul_one] at hi
    rw [show rep (wrap a) i = a i + (v i : ℝ) by rw [hi]; abel]
    push_cast
    rfl
  rw [lift,e,← add_assoc,p _ _]

theorem Periods.cont (p : Periods f) (c : Continuous f) (z : V g) :
    Continuous (lift f z) := by
  rw [← open_wrap.continuous_comp_iff]
  simp only [Function.comp_def,p.eval]
  exact c.comp (continuous_const.add (continuous_pi fun i => Complex.continuous_ofReal.comp
    (continuous_apply i)))

theorem Periods.real (p : Periods f) (z : V g) (a : Fin g → ℝ) :
    mean f (z + rc a) = mean f z := by
  unfold mean
  conv_rhs => rw [← integral_add_left_eq_self (lift f z) (wrap a)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  obtain ⟨b,rfl⟩ := open_wrap.surjective x
  change _ = lift f z (wrap a + wrap b)
  rw [show wrap a + wrap b = wrap (a+b) from rfl, p.eval, p.eval, add_assoc]
  simp [show rc (a+b) = rc a + rc b by ext; simp [rc]]

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.Periods.real
