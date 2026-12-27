import JSP1045.PrymTowerStar
import JSP1045.PrymRayRational
import JSP1045.PrymDivFactorEdge

/-! A marked ray exists at every face point of the actual smoothing.
After testing on the single vertical probe at the generic mark, the
same twisted interior coefficient works over every marked subfamily. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Function SFT Matrix Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open Lattice.Chart
open scoped unitInterval
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L

variable {K V : Hall} {Λ : Type} {X : SNC K.A}
    {z : Λ → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e)

abbrev shore := Ray.coast (b := A.C.toCurveInduction) A.o A.zero
abbrev atMark (s : A.S.Mark) := A.shore.Wave (A.S.loc s)
abbrev originToBase := A.p.toHom.comp A.C.x
abbrev toBase := A.originToBase.comp A.C.star.loc

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : Coeff A.C.star.U.H m)

theorem ray_at (s : A.S.Mark) :
    ∃ (p : ℂ → A.C.Y.Pt) (a : ℂ → A.C.star.U.H.Mark) (T : GL m ℂ)
      (r : A.atMark s), Probe A.C.toCurveInduction (A.o.pt (A.S.loc s)).toRingHom p ∧
      Rides A.C.toCurveInduction p a ∧ Meridian B.toArithmeticSystem a T ∧
      Filter.map r.ray.z (𝓝[>] (0:I)) = imray ∧ r.lift = a ∘ r.ray.z ∧
      ∀ j : I, 0 < j → A.C.star.loc.pt (A.C.star.U.H.loc (r.lift j)) = p (r.ray.z j) :=
  Ray.test_ray (W := A.W) A.C A.o A.zero (A.S.loc s) B

variable [Tangent.Current]

lemma coefficient_twist (D : Factor V) {s t : A.S.Mark} (a : A.atMark s) (b : A.atMark t)
    (r : A.S.Route (A.S.loc s) (A.S.loc t)) :
    (D.pull A.toBase).tr (a.up b r) = (D.pull A.p.toHom).tr r := by
  have face : A.shore.edge.base.comp A.originToBase.ψ = A.p.ψ := by
    change (A.originToBase.comp A.o).ψ = A.p.ψ
    rw [originToBase,Hom.comp_assoc,A.retract,Hom.comp_id]
  exact Factor.edge_up (e := A.shore.edge) A.p.toHom A.toBase A.originToBase.ψ face rfl D a b r

theorem carry (P : ArithmeticSystem 2 V n)
    (sc : Scalars L (sailAction P (A.p.lift A.s)))
    {a : A.atMark A.s} {i : Matrix m n ℚ} {R : Matrix m m ℚ}
    (h : Ray.Test B.toArithmeticSystem (P.pull A.p) A.s a i R) :
    ∃ (D : Factor V) (j : ∀ t : A.S.Mark, A.atMark t → Matrix m n L),
      j A.s a = i.map ρ ∧
      (∀ t b, j t b = (Ray.move B.toArithmeticSystem A.s t a b (Ray.track A.s t)).val * i.map ρ) ∧
      ∀ {T : Hall} (g : Pass T A.S) (s t : T.Mark)
        (b : A.atMark (g.lift s)) (c : A.atMark (g.lift t)) (r : T.Route (T.loc s) (T.loc t)),
        j (g.lift t) c * ((P.pull (A.p.comp g)).tr s t r).val =
          (((D.pull A.toBase).coeff B).tr _ _ (b.up c (g.sendLift s t r))).val * j (g.lift s) b := by
  obtain ⟨D,j,hj,eq,all⟩ := Ray.tested B.toArithmeticSystem P A.hp A.inj sc h
  refine ⟨D,j,hj,eq,?_⟩
  intro T g s t b c r
  rw [P.pull_comp,ArithmeticSystem.pull_tr]
  have id : ((D.pull A.toBase).coeff B).tr (b.lift 1) (c.lift 1) =
      ((D.pull A.toBase).system B.toArithmeticSystem).tr (b.lift 1) (c.lift 1) := rfl
  rw [id,Factor.system_val,A.coefficient_twist,Matrix.smul_mul]
  exact all _ _ b c _

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.ray_at
#print axioms JSP1045.Prym.NodeOrbit.Star.carry
