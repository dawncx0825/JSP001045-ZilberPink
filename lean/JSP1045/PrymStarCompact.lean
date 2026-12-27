import JSP1045.PrymObservedCompact
import JSP1045.PrymStarFace
import JSP1045.PrymNearBasis

/-! Match the comparison matrix at all marks of the big smoothing.
Transport is taken along ordinary paths of markings, so the compact
relative coordinate system stays fixed. -/
noncomputable section
set_option maxHeartbeats 490000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open Near WholeCover Central
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂
local notation "Paths" => Path.Homotopic.Quotient

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C} {E : Z.Split}
    {o : Hom D Z.C.Y.H} {f : C(D.Pt,(Sp Z.B.A).pt ℂ)}

variable [Current] [StiffGeometry] (s : D.Mark)
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) Z.cov.curve F.curve)
    (hc : c.Comm c Z.cov.flip F.flip)
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B : ArithmeticSystem 2 Z.C.star.U.H m}
    (M : AntiMarking Z.cov.curve Z.cov.flip B)
    (η : ∀ t : D.Mark, (n → ℚ) ≃ₗ[ℚ] Z.relAt E (f (D.loc t)))
    (Q : ArithmeticSystem 2 D n)

include hc in
theorem compact_everywhere (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (all : Set.range X.j.hom = Set.univ) (zero : o.ψ Z.C.t = 0)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f x)
    (flat : ∀ {r t : D.Mark} (p : Paths (D.loc r) (D.loc t)) w,
      (Z.split_stable E dim f).rel.tr ℚ 1 p (η r w) = η t ((Q.betti r t p).val *ᵥ w)) :
    ∃ (a : AtRay Z.C o zero (D.loc s)) (j : Matrix m n ℚ) (R : Matrix m m ℚ),
      JSP1045.Prym.Ray.Test B Q s a j R ∧
      ∀ (t : D.Mark) (b : AtRay Z.C o zero (D.loc t)) v w,
        observed c M (η t) b v w ↔
        ((Ray.move B s t a b (Ray.track s t)).val * j.map ρ) *ᵥ w = v := by
  obtain ⟨a,j,R,test,read⟩ := observed_compact c hc M (η s) Q dim pc all zero base
    (fun p => flat (r := s) (t := s) p)
  refine ⟨a,j,R,test,?_⟩
  intro t b v w
  let m := Ray.move B s t a b (Ray.track s t)
  obtain ⟨u,rfl⟩ := mulVec_surjective_iff_isUnit.mpr m.isUnit v
  let p := (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s t)).map D.loc
  have same (w) : (Z.split_stable E dim f).rel.tr ℚ 1 p (η s w) = η t w := by
    rw [flat (r := s) (t := t)]
    dsimp only [p]
    rw [Q.betti_loc,Units.val_one,one_mulVec]
  refine (observed_iff_transfer c M (η s) (η t) dim base zero p same a b u w).trans ?_
  rw [read,← mulVec_mulVec]
  exact (minj_gl m).eq_iff.symm

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.compact_everywhere
