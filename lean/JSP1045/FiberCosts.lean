import JSP1045.CartPeriod
import JSP1045.MarkedModerate
import JSP1045.TubeBound
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkMore

/-! Sufficient pointwise bounds on forms for semialgebraic control of
their integrals along arbitrary semialgebraic families of paths. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Module Opposite SFT Set
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData
open scoped unitInterval

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {H : Hall} {X D : SchFT H.A} {i : ℤ} {J : Type} [Fintype J]

local notation "s₀" => Sp.pt (RingHom.id ℂ)
local notation "bc" t:arg => Sp.map (Sol.toRingHom t)

def fiberForm (t : H.Pt) (a : ((NΓ H.A).obj (op X)).E i) :
    ((NΓ ℂ).obj (op (X.baseChange (bc t)))).E i :=
  (Along.pullObj (NΓbase t.toRingHom) (X.cart (bc t)).hom (X.cart (bc t)).over).f i a

lemma fiberForm_eq (t : H.Pt) (a : ((NΓ H.A).obj (op X)).E i) :
    fiberForm t a = ((NΓbase t.toRingHom).app (op X)).f i a := by
  rw [fiberForm, Along.pullObj_bc]

def fiberPt (t : H.Pt) (X : SchFT H.A) :
    (X.baseChange (bc t)).pt s₀ → TotalSpace H X :=
  totalLift H X t ∘ (X.cart (bc t)).an (hol_pt_comp (RingHom.id_comp t.toRingHom))

lemma fiberPt_cont (t : H.Pt) (X : SchFT H.A) : Continuous (fiberPt t X) :=
  (continuous_subtype_val.subtype_mk _).comp (ContinuousMap.continuous _)

def ChartCost (a : ((NΓ H.A).obj (op X)).E 1)
    (F : TotalSpace H X → J → ℝ) (R : TotalSpace H X × ℝ → Prop) : Prop :=
  ∀ (t : H.Pt) z K, R (fiberPt t X z,K) →
    ChartBound (F ∘ fiberPt t X) (asForm (.id ℂ) (fiberForm t a)) K z

structure FiberCost (a : ((NΓ H.A).obj (op X)).E 1)
    (F : TotalSpace H X → J → ℝ) (R : TotalSpace H X × ℝ → Prop) : Prop where
  cont : Continuous F
  sa : SA univ F
  localCost : LocalCost R
  coord (z K) : R (z,K) → ∀ j, |F z j| ≤ K
  chart : ChartCost a F R

def ValueCost (b : ((NΓ H.A).obj (op D)).E (1-1))
    (B : TotalSpace H D → ℝ) : Prop :=
  SA univ B ∧ ∀ (t : H.Pt) z,
    ‖(asForm (.id ℂ) (fiberForm t b)).value z‖ ≤ B (fiberPt t D z)

lemma mark_affine {A : Type} [CommRing A] (B : Type) [Finite B] :
    IsAffine (markObj (Sp A) B).X :=
  IsAffine.of_isIso (markIso (Sp A) B).inv

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.fiberForm_eq
#print axioms JSP1045.PanelGrowth.mark_affine
