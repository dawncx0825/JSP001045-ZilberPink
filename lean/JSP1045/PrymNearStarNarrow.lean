import JSP1045.PrymStarTest
import JSP1045.PrymOpenCover
import JSP1045.PrymNearNarrow
import JSP1045.PrymNearForget
/-! Compact comparison at the section of the enlarged family, with
a fixed normalization kernel on the original marking. -/
noncomputable section
set_option maxHeartbeats 670000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Function SFT Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open MarkedSmoothing Central Near
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable {K T V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (Q : G.Split) (E : (A.smoothing he).Split)
    {Y : SNC V.A} {D : SchFT V.A} {u : D ⟶ Y.U}
    {r : Cart (Sp.map e.ψ) Y.U G.Z.U}
    {t : Cart (Sp.map e.ψ) D (nodes (X := G.Z.U) Q G.regular)}
    (ht : t.Comm r u (glue Q G.regular))
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {P : ArithmeticSystem 2 V n} {l : Marking V n (Cell.pair u) 1}
    (fr : l.DefinesArithmeticTransport P) [StiffGeometry] [Current]
    {B : ArithmeticSystem 2 A.C.star.U.H m}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    {R : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    (c : Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve R.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip R.flip)

include hc ht fr in
theorem narrow_test (g : Pass T A.S)
    (dim : ∀ x, (completed F.Z).U.π.rdim x = 1)
    (pc : PathConnectedSpace ((completed F.Z).U.pt (F.a.J.seat (F.a.J.loc F.a.J.zero)))) :
    ∃ (a : A.atMark A.s) (j : Matrix m n ℚ) (R₀ : Matrix m m ℚ)
      (η : ∀ s : T.Mark, (n → ℚ) ≃ₗ[ℚ] (A.smoothing he).relAt E ((A.faceMap.comp g.pt) (T.loc s))),
      Ray.Test B (P.pull A.p) A.s a j R₀ ∧
      (∀ (s : T.Mark) (b : AtRay (A.smoothing he).C (A.narrow g) (A.narrow_zero he g) (T.loc s)) v w,
        observed c M₀ (η s) b v w ↔
          ((Ray.move B A.s (g.lift s) a (Bank.basicPush (b := A.C.toCurveInduction) (o := A.o) (o' := A.narrow g)
            A.zero g rfl b (g.loc_lift s).symm) (Ray.track A.s (g.lift s))).val * j.map ρ) *ᵥ w = v) ∧
      (∀ s v, forgetB _ ℚ 1 (glue E (A.smoothing he).reg) (η s v) = 0 ↔
        forgetB _ ℚ 1 u ((l.b (A.p.lift A.s)).equivFun.symm v) = 0) := by
  have all : Set.range (completed F.Z).j.hom = Set.univ := by
    exact Set.eq_univ_of_forall fun x => ⟨x,rfl⟩
  obtain ⟨a,j,R₁,η,hj,read,forg⟩ := A.compact_test he Q E ht fr M₀ c hc dim pc all
  obtain ⟨et,pr,_,_⟩ := G.pull_geometry dim Q e r u t ht
  obtain ⟨st,sa⟩ := stiff_node V Y u
  let k (s : T.Mark) := pulledCoords (Z := A.smoothing he) (E := E) (f := A.faceMap) g (g.loc_lift s).symm (η (g.lift s))
  refine ⟨a,j,R₁,k,hj,fun s b v w => ?_,fun s v => ?_⟩
  · have h := observed_narrow (f := A.faceMap) (o := A.o) (o' := A.narrow g)
      (Z := A.smoothing he) (E := E) (P := (A.smoothing he).cov) (F := R)
      g (g.loc_lift s).symm (η (g.lift s)) rfl A.zero c M₀ b v w
    exact h.trans (read (g.lift s) (Bank.basicPush (b := A.C.toCurveInduction) (o := A.o) (o' := A.narrow g)
            A.zero g rfl b (g.loc_lift s).symm) v w)
  exact (forgetB_iff (Z := A.smoothing he) (E := E) (f := A.faceMap) g (g.loc_lift s).symm (η (g.lift s)) v).trans
    ((forg (g.lift s) v).trans (FaceFrame.forget_uniform l P fr st sa (A.p.lift (g.lift s)) (A.p.lift A.s) v))

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.narrow_test
