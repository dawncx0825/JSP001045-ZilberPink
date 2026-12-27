import JSP1045.PrymScopeCompact
import JSP1045.PrymNearLift
import JSP1045.PrymNearSingle

/-! The compact relation on a generic face is represented by a
rational matrix and commutes with every geometric loop. -/
noncomputable section
set_option maxHeartbeats 530000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open Near WholeCover Central
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂
local notation "Paths" => Path.Homotopic.Quotient

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C} {E : Z.Split}
    {o : Hom D Z.C.Y.H} {f : C(D.Pt,(Sp Z.B.A).pt ℂ)} {x : D.Pt}

variable [Current] [StiffGeometry] {s : D.Mark}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) Z.cov.curve F.curve)
    (hc : c.Comm c Z.cov.flip F.flip)
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B : ArithmeticSystem 2 Z.C.star.U.H m}
    (M : AntiMarking Z.cov.curve Z.cov.flip B)
    (η : (n → ℚ) ≃ₗ[ℚ] Z.relAt E (f (D.loc s)))
    (Q : ArithmeticSystem 2 D n)

include hc in
theorem observed_compact (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (all : Set.range X.j.hom = Set.univ) (zero : o.ψ Z.C.t = 0)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f x)
    (flat : ∀ (p : Paths (D.loc s) (D.loc s)) w,
      (Z.split_stable E dim f).rel.tr ℚ 1 p (η w) = η ((Q.betti s s p).val *ᵥ w)) :
    ∃ (a : AtRay Z.C o zero (D.loc s)) (j : Matrix m n ℚ) (R : Matrix m m ℚ),
      JSP1045.Prym.Ray.Test B Q s a j R ∧
      ∀ v w, observed c M η a v w ↔ j.map ρ *ᵥ w = v := by
  obtain ⟨A⟩ := scope_exists dim base F E zero (D.loc s)
  obtain ⟨ε,⟨L⟩,⟨a,ha⟩,pos,sm,co⟩ := (A.gain.and ((A.available dim zero).and
    (eventually_mem_nhdsWithin.and ((Scope.small_iff c M A η dim base zero).and
      (Scope.compact_test c hc M A η Q dim pc all zero))))).exists
  have read (v w) : observed c M η a v w ↔ (v,w) ∈ A.fiberGraph c M η L ha := by
    have e := sm L a ha a v w
    have id : a.up a (.refl _) = .refl _ := (baseEdge Z.C o zero).up_refl a.runs
    rw [id,B.tr_refl,Units.val_one,one_mulVec] at e
    exact e
  have tr (p : Paths (D.loc s) (D.loc s)) v w (h : (v,w) ∈ A.fiberGraph c M η L ha) :=
    (read _ _).mp (observed_transport c M dim base zero _ _ p η η (Q.betti s s p).val
      (flat p) a a v w ((read _ _).mpr h))
  obtain ⟨j,R,h,e⟩ := co L a ha (fun p => radial_lift dim base zero _ _ p A A a a ha ha pos pos)
    (by intro p v w h;rw [← ArithmeticSystem.map_betti];exact tr p v w h)
  exact ⟨a,j,R,h,fun v w => (read v w).trans (e v w)⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.observed_compact
