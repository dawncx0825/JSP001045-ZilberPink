import JSP1045.AlgebraicPaths

/-! One-sided growth from separating algebraic path tests.
Paths and affine test objects need not be continuous in the parameters.
Only their integrands and endpoint corrections need such regularity. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Matrix Module Set Opposite
open OAI.NumberTheory.Transcendence Geo Cell
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {H : Hall} {n : Type} {X : Cell (SchFT H.A)}

/-- A finite family of paths in each fiber, with forms computing each of the
given de Rham classes on the test pairs. Different test pairs may be used
for different paths in the same fiber. -/
structure AlgebraicPaths (H : Hall) (A : Type) [SACoord A] [TopologicalSpace A]
    (m : ℕ) {X : Cell (SchFT H.A)} (d : n → X.HN 1) where
  p : n → PathFamily H A m
  same (j l z) : (p j).ok z → (p l).ok z
  arc (z : H.Pt × A) : (∃ j, (p j).ok z) → Fin m → Arc X z.1.toRingHom
  separates (z h) : Function.Injective (fun v i => (arc z h i).test v)
  forms (z h i j) : (arc z h i).Reads (d j)
    (fun t => (p j).integrand i (z,t)) ((p j).correction i z)

variable {A : Type} [SACoord A] [TopologicalSpace A] {m : ℕ}
  {d : n → X.HN 1}

namespace AlgebraicPaths

open scoped Classical in
def read (u : AlgebraicPaths H A m d) (z : H.Pt × A) :
    X.HB (H.seat z.1) ℂ 1 →ₗ[ℂ] (Fin m → ℂ) :=
  if h : ∃ j, (u.p j).ok z then LinearMap.pi (fun i => (u.arc z h i).test) else 0

theorem read_apply (u : AlgebraicPaths H A m d) (z : H.Pt × A) (h : ∃ j, (u.p j).ok z)
    (v : X.HB (H.seat z.1) ℂ 1) (i) : u.read z v i = (u.arc z h i).test v := by
  rw [read,dite_eq_left h]
  rfl

variable [Fintype n] [DecidableEq n] [Geo.Comparison]

set_option maxHeartbeats 600000 in
def rational (u : AlgebraicPaths H A m d) (q : Marking H n X 1) : RationalPaths H A m q d where
  p := u.p
  same := u.same
  read := u.read
  separates j z hz := by
    intro v w e
    apply u.separates z ⟨j,hz⟩
    funext i
    exact (u.read_apply z ⟨j,hz⟩ v i).symm.trans
      ((congrFun e i).trans (u.read_apply z ⟨j,hz⟩ w i))
  rat j s a h i r := by
    rw [u.read_apply _ ⟨j,h⟩]
    exact (u.arc _ ⟨j,h⟩ i).rat (q.b s r)
  integral j s a h i := by
    erw [u.read_apply _ ⟨j,h⟩]
    exact (u.arc _ ⟨j,h⟩ i).integral (u.forms _ ⟨j,h⟩ i j)

theorem upper [SASpace univ A] (u : AlgebraicPaths H A m d)
    {q : Marking H n X 1} {P : H.Mark → GL n ℂ}
    (hp : ∀ s, FitsPeriod (H.seat (H.loc s)) (q.b s) d (P s)) (cp : Continuous P) :
    Upper P :=
  (u.rational q).upper hp cp

end AlgebraicPaths
end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.AlgebraicPaths.upper
