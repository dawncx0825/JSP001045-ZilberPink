import JSP1045.PrymFilResidue

/-! Transfer the scalar action from the compact graph to the residue
at an arbitrary mark of a smaller parameter family. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Function SFT Matrix Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Cell
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L
local notation "Loops" => Path.Homotopic.Quotient

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e) [Tangent.Current]
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : ArithmeticSystem 2 A.C.star.U.H m)
    {T : Hall} (g : Pass T A.S) {s : T.Mark} (b : A.atMark (g.lift s))

theorem compact_scalar {P : ArithmeticSystem 2 V n}
    (sc : Scalars L (sailAction P (A.p.lift A.s)))
    {a : A.atMark A.s} {i : Matrix m n ℚ} {R : Matrix m m ℚ}
    (h : Ray.Test B (P.pull A.p) A.s a i R)
    {Y W : SchFT V.A} {u : W ⟶ Y} [AlgebraicGeometry.Etale W.π] [IsProjective W.π]
    {k : Marking V n (Cell.pair u) 1} (fr : k.DefinesArithmeticTransport P)
    {k₀ : Type} [Fintype k₀] {γ : Matrix n k₀ ℚ} (graph : GraphColumns k (A.p.lift A.s) γ)
    (sub : (A.residue B b).mulVecLin.range ≤
      ((Ray.move B A.s (g.lift s) a b (Ray.track A.s (g.lift s))).val *
        i.map ρ * γ.map ρ).mulVecLin.range)
    {D : Hall} (f : Pass D T) (v : A.atMark (g.lift (f.lift D.zero))) :
    ∀ᶠ r in 𝓝 (1 : D.Anchor), ∃ c : L,
      (B.tr _ _ (v.up v (g.sendLift _ _ (f.sendLift D.zero D.zero r)))).val *
        A.residue B v = c • A.residue B v := by
  obtain ⟨C,fix⟩ := A.fix_columns B sc h fr graph
  have nil : R.map ρ * R.map ρ = 0 := by
    rw [← Matrix.map_mul,h.nil,Matrix.map_zero _ (map_zero _)]
  have n0 := Ray.nil_at B g s b a h.inertia nil
  have eq : (B.tr _ _ b.inertia)⁻¹.val = 1 + A.residue B b := by
    unfold residue
    abel
  filter_upwards [fix (g.comp f) D.zero v] with r hr
  rw [← Pass.comp_sendLift]
  apply Ray.strip_factor B (C.pull A.toBase)
  exact Ray.fixed_image B a b v _ eq n0 sub hr

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.compact_scalar
