import JSP1045.PrymNearOpenObserved
import JSP1045.PrymNearRadius
import JSP1045.PrymNearShared
import JSP1045.PrymNearScopes

/-! Shortening the radius on one probe. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.MarkedSmoothing.OpenFace
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover Matrix
open scoped unitInterval

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C}
    {o : Hom D Z.C.Y.H}
    {S : Scheme.{0}} {Y : SFT S} {L : Y.X.Line} {sa : Y.X.Raw}
    {E : DoubleCover L (sa^2)} {hs : L.Reg sa} {f : C(D.Pt,S.pt ℂ)}
    (H : Z.OpenFace F o (Y := Y) E hs f)
    {E₀ : Z.Split} {f₀ : C(D.Pt,(Sp Z.B.A).pt ℂ)}
    {P : InteriorCover Z.W Z.u Z.C}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) P.curve F.curve)

local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂
local notation "Paths" => Path.Homotopic.Quotient

variable {H}
    {x y : D.Pt} {zero : o.ψ Z.C.t = 0}
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B : ArithmeticSystem 2 Z.C.star.U.H m}
    (M : AntiMarking P.curve P.flip B)
    (A : H.Probe E₀ f₀ x) (C : H.Probe E₀ f₀ y)
    (η : (n → ℚ) → (pair (glue (X := Y) E hs)).HB (f x) ℚ 1)
    (θ : (n → ℚ) → (pair (glue (X := Y) E hs)).HB (f y) ℚ 1)
    {a : AtRay Z.C o zero x} {b : AtRay Z.C o zero y}
    {ε : ℝ}

variable [Current] [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)

include dim in
theorem Probe.short_test :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.Test ε) (a : AtRay Z.C o zero x) (ha : A.RunsAt ε a)
      (δ : ℝ), 0 < δ → δ ≤ ε →
      ∃ (b : AtRay Z.C o zero x) (hb : A.RunsAt δ b),
        B.tr _ _ (b.up a (.refl _)) = 1 ∧ ∀ R : A.Test δ,
          A.fiberGraph c M η R hb = A.fiberGraph c M η L ha := by
  have := F.separated
  let l := A.full.axis.a
  have n := A.A.nodal (F.nodal l (Z.bar_dim dim))
  obtain ⟨D,hD,move⟩ := n.movable (A.A.retained (Z.invol_section F l)
    (F.exchange_chart l (Z.bar_dim dim)))
  obtain ⟨r,hr,m⟩ := Metric.mem_nhds_iff.mp (inter_mem hD A.hv)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with ε he
  intro L a ha δ hd small
  obtain ⟨b,hb,up,p,q,e,k,bd,hover⟩ := A.full.shorter ha hd small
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
    (A.full.end_time hb) (A.full.end_time ha) (M.coord (b.lift 1) v).val (moved E hs (f x) A.g (η w))
  have e : carry P (p.map Z.C.star.U.H.loc.continuous) (M.coord (b.lift 1) v).val =
      (M.coord (a.lift 1) v).val := M.marked_tr P.stiff (b.lift 1) (a.lift 1) p v
  exact g.trans (iff_of_eq (congrArg (fun u => A.Reads c L ha u (η w)) e))

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.short_test
