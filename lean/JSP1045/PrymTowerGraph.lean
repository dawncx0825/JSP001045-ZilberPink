import JSP1045.PrymTowerRay
import JSP1045.PrymGraphReturn
import JSP1045.PrymRayResidue

/-! The compact comparison implies pointwise fixation of every
vanishing class near the identity at every marked specialization.
No node labeling or identification of the individual vanishing
cycles with particular graph classes is required. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Function SFT Matrix Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Cell
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e) [Tangent.Current]
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : ArithmeticSystem 2 A.C.star.U.H m)

abbrev residue {s : A.S.Mark} (b : A.atMark s) :=
  (B.tr _ _ b.inertia)⁻¹.val - 1

theorem fix_columns {P : ArithmeticSystem 2 V n}
    (sc : Scalars L (sailAction P (A.p.lift A.s)))
    {a : A.atMark A.s} {i : Matrix m n ℚ} {R : Matrix m m ℚ}
    (h : Ray.Test B (P.pull A.p) A.s a i R)
    {Y W : SchFT V.A} {u : W ⟶ Y} [AlgebraicGeometry.Etale W.π] [IsProjective W.π]
    {k : Marking V n (Cell.pair u) 1} (fr : k.DefinesArithmeticTransport P)
    {k₀ : Type} {γ : Matrix n k₀ ℚ} (graph : GraphColumns k (A.p.lift A.s) γ) :
    ∃ D : Factor V, ∀ {T : Hall} (g : Pass T A.S) (s : T.Mark) (b : A.atMark (g.lift s)),
      ∀ᶠ r in 𝓝 (1 : T.Route (T.loc s) (T.loc s)),
      (((D.pull A.toBase).system B).tr _ _ (b.up b (g.sendLift s s r))).val *
        ((Ray.move B A.s (g.lift s) a b (Ray.track A.s (g.lift s))).val *
          i.map ρ * γ.map ρ) =
        (Ray.move B A.s (g.lift s) a b (Ray.track A.s (g.lift s))).val *
          i.map ρ * γ.map ρ := by
  obtain ⟨D,j,hj,eq,carry⟩ := Ray.tested B P A.hp A.inj sc h
  have inj : Injective (V.eval (A.p.lift A.s)) := by
    change Injective (V.loc (A.p.lift A.s))
    rw [A.p.loc_lift]
    exact A.inj.comp A.hp.injective
  have fix := graph_columns fr inj graph
  refine ⟨D,?_⟩
  intro T g s b
  filter_upwards [graph_specialize P fix (A.p.comp g) s] with r hr
  rw [P.pull_comp,ArithmeticSystem.pull_tr] at hr
  have tr := carry (g.lift s) (g.lift s) b b (g.sendLift s s r)
  unfold Ray.move at tr
  rw [← eq,← Matrix.mul_assoc,Factor.system_val,A.coefficient_twist,Matrix.smul_mul,
    ← tr,Matrix.mul_assoc,hr]

theorem fix_residue {P : ArithmeticSystem 2 V n}
    (sc : Scalars L (sailAction P (A.p.lift A.s)))
    {a : A.atMark A.s} {i : Matrix m n ℚ} {R : Matrix m m ℚ}
    (h : Ray.Test B (P.pull A.p) A.s a i R)
    {Y W : SchFT V.A} {u : W ⟶ Y} [AlgebraicGeometry.Etale W.π] [IsProjective W.π]
    {k : Marking V n (Cell.pair u) 1} (fr : k.DefinesArithmeticTransport P)
    {γ : Matrix n m ℚ} (graph : GraphColumns k (A.p.lift A.s) γ) (fact : R = i * γ) :
    ∃ D : Factor V, ∀ {T : Hall} (g : Pass T A.S) (s : T.Mark) (b : A.atMark (g.lift s)),
      ∀ᶠ r in 𝓝 (1 : T.Route (T.loc s) (T.loc s)),
      (((D.pull A.toBase).system B).tr _ _ (b.up b (g.sendLift s s r))).val *
        A.residue B b = A.residue B b := by
  obtain ⟨D,fix⟩ := A.fix_columns B sc h fr graph
  have nil : R.map ρ * R.map ρ = 0 := by
    rw [← Matrix.map_mul,h.nil,Matrix.map_zero _ (map_zero _)]
  have fac : R.map ρ = i.map ρ * γ.map ρ := by rw [fact,Matrix.map_mul]
  refine ⟨D,?_⟩
  intro T g s b
  filter_upwards [fix g s b] with r hr
  apply Ray.fixed_residue B a b h.inertia nil fac
  rw [Matrix.mul_assoc]
  exact hr

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.fix_residue
#print axioms JSP1045.Prym.NodeOrbit.Star.fix_columns
