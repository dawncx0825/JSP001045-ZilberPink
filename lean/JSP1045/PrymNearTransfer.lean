import JSP1045.PrymNearObserved
import JSP1045.PrymRayGraph

/-! Transfer of the graph along a pass and along paths in marking space.
The geometric loop acts on both factors through the given systems. -/
noncomputable section
set_option maxHeartbeats 390000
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
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f x)

include base in
theorem observed_iff_transfer (zero : o.ψ Z.C.t = 0)
    (p : Path.Homotopic.Quotient x y)
    (flat : ∀ w, (Z.split_stable E dim f).rel.tr ℚ 1 p (η w) = θ w)
    (a : AtRay Z.C o zero x) (b : AtRay Z.C o zero y) (v : m → L₂) (w : n → L₂) :
    observed c M θ b ((B.tr _ _ (a.up b (D.sail p))).val *ᵥ v) w ↔
    observed c M η a v w := by
  have rev (j : n → ℚ) : (Z.split_stable E dim f).rel.tr ℚ 1 p.symm (θ j) = η j := by
    rw [← flat,Cell.Stiff.tr_symm,LinearEquiv.symm_apply_apply]
  constructor
  · intro h
    have k := observed_transport c M dim base zero y x p.symm θ η 1
      (by intro j;rw [one_mulVec];exact rev j) b a _ w h
    have inv : (a.up b (D.sail p)).trans (b.up a (D.sail p.symm)) = .refl _ := by
      refine ((baseEdge Z.C o zero).up_trans a.runs b.runs a.runs _ _).symm.trans ?_
      refine Eq.trans (congrArg (a.up a) (D.sail_trans p p.symm).symm) ?_
      rw [Path.Homotopic.Quotient.trans_symm,D.sail_refl]
      exact (baseEdge Z.C o zero).up_refl a.runs
    rw [mulVec_mulVec,← Units.val_mul,← B.tr_trans _ (b.lift 1),inv,B.tr_refl,
      Units.val_one,one_mulVec,Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),one_mulVec] at k
    exact k
  intro h
  have k := observed_transport c M dim base zero x y p η θ 1
    (by intro j;rw [one_mulVec];exact flat j) a b v w h
  rw [Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),one_mulVec] at k
  exact k

variable {T : Hall} (g : Pass T D) {s t : T.Mark}

def project_path (p : Path.Homotopic.Quotient (T.loc s) (T.loc t)) :=
  (p.map g.pt).cast (g.loc_lift s) (g.loc_lift t)

omit [Current] [StiffGeometry] in
lemma project_sail (p : Path.Homotopic.Quotient (T.loc s) (T.loc t)) :
    g.sendLift s t (T.sail p) = D.sail (project_path g p) := by
  have eq {a b : D.Pt} (h : a = g.pt (T.loc s)) (k : b = g.pt (T.loc t)) :
      g.send h.symm k.symm (T.sail p) = D.sail ((p.map g.pt).cast h k) := by
    subst a b
    simpa using g.toHom.send_sail p
  exact eq (g.loc_lift s) (g.loc_lift t)

variable (η₀ : (n → ℚ) → Z.relAt E (f (D.loc (g.lift s))))
    (η₁ : (n → ℚ) → Z.relAt E (f (D.loc (g.lift t))))
    (a₀ : AtRay Z.C o zero (D.loc (g.lift s)))
    (a₁ : AtRay Z.C o zero (D.loc (g.lift t)))

include base in
theorem observed_track
    (flat : ∀ w, (Z.split_stable E dim f).rel.tr ℚ 1
      (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s t)).map g.lift).map D.loc)
        (η₀ w) = η₁ w)
    (v : m → L₂) (w : n → L₂) :
    observed c M η₁ a₁ ((Ray.along B g a₀ a₁ (Ray.track s t)).val *ᵥ v) w ↔
    observed c M η₀ a₀ v w := by
  unfold Ray.along Ray.move Ray.track
  rw [g.sendLift_sail]
  exact observed_iff_transfer c M η₀ η₁ dim base zero _ flat a₀ a₁ v w

include base in
theorem observed_pass (Q : ArithmeticSystem 2 T n)
    (p : Path.Homotopic.Quotient (T.loc s) (T.loc t))
    (flat : ∀ w, (Z.split_stable E dim f).rel.tr ℚ 1 (project_path g p) (η₀ w) =
      η₁ ((Q.betti s t p).val *ᵥ w))
    (v : m → L₂) (w : n → L₂) (h : observed c M η₀ a₀ v w) :
    observed c M η₁ a₁ ((B.tr _ _ (a₀.up a₁ (g.sendLift s t (T.sail p)))).val *ᵥ v)
      ((Q.tr s t (T.sail p)).val *ᵥ w) := by
  rw [project_sail,← ArithmeticSystem.map_betti]
  exact observed_transport c M dim base zero _ _ (project_path g p) η₀ η₁ (Q.betti s t p).val
    flat a₀ a₁ v w h

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.observed_pass
#print axioms JSP1045.Prym.MarkedSmoothing.observed_track
