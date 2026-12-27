import JSP1045.PrymNearFlat
import JSP1045.PrymNearRead
import JSP1045.PrymNearRung
import JSP1045.PrymNearClip

/-! Stability of the graph at all small radii on one marked ray.
Transport on the mark trivializes the rational coordinates. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover Matrix
open scoped unitInterval

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    (E : Z.Split) {P : InteriorCover Z.W Z.u Z.C}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) P.curve F.curve)
    (o : Hom D Z.C.Y.H) (f : C(D.Pt,(Sp Z.B.A).pt ℂ))

local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂
local notation "Paths" => Path.Homotopic.Quotient

variable {Z F E o f}
    {x y : D.Pt} {zero : o.ψ Z.C.t = 0}
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B : ArithmeticSystem 2 Z.C.star.U.H m}
    (M : AntiMarking P.curve P.flip B)
    (A : Z.Scope F E o f x) (C : Z.Scope F E o f y)
    (η : (n → ℚ) → Z.relAt E (f x))
    (θ : (n → ℚ) → Z.relAt E (f y))
    {a : AtRay Z.C o zero x} {b : AtRay Z.C o zero y}
    {ε : ℝ}

variable [Current] [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)

include dim in
theorem Scope.short_test :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.Test ε) (a : AtRay Z.C o zero x) (ha : A.RunsAt ε a)
      (δ : ℝ), 0 < δ → δ ≤ ε →
      ∃ (b : AtRay Z.C o zero x) (hb : A.RunsAt δ b),
        B.tr _ _ (b.up a (.refl _)) = 1 ∧ ∀ R : A.Test δ,
          A.fiberGraph c M η R hb = A.fiberGraph c M η L ha := by
  have := F.separated
  let l := A.axis.a
  have n := A.A.nodal (F.nodal l (Z.bar_dim dim))
  obtain ⟨D,hD,move⟩ := n.movable (A.A.retained (Z.invol_section F l)
    (F.exchange_chart l (Z.bar_dim dim)))
  obtain ⟨r,hr,m⟩ := Metric.mem_nhds_iff.mp (inter_mem hD A.hv)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with ε he
  intro L a ha δ hd small
  obtain ⟨b,hb,up,p,q,e,k,bd,hover⟩ := A.shorter ha hd small
  have mem (i) : q i ∈ D ∩ A.V :=
    m (by rw [Metric.mem_ball,dist_zero_right];exact (bd i).2.trans_lt he)
  refine ⟨b,hb,?_,fun R => ?_⟩
  · rw [up,B.tr_sail]
  unfold fiberGraph
  apply congrArg spanGraph
  funext v w
  apply propext
  have g := F.vertical_read (P := P) c l A.A R L n.proper
    (U := D \ {0}) (fun t h => move t h.1 h.2) q (fun i => ⟨(mem i).1,(bd i).1⟩)
    (fun i => (mem i).2) e k (p.map Z.C.star.U.H.loc.continuous) hover
    (A.end_time hb) (A.end_time ha) (M.coord (b.lift 1) v).val (moved E Z.reg (f x) A.g (η w))
  have e : carry P (p.map Z.C.star.U.H.loc.continuous) (M.coord (b.lift 1) v).val =
      (M.coord (a.lift 1) v).val := M.marked_tr P.stiff (b.lift 1) (a.lift 1) p v
  exact g.trans (iff_of_eq (congrArg (fun u => A.Reads c L ha u (η w)) e))

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.Scope.short_test
