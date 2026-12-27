import JSP1045.PrymNearSteps
import JSP1045.PrymAntiSystem
import JSP1045.PrymNearSpan

/-! Arithmetic coordinates on a cut fiber.
All radial tests agree with transport of marks. -/
noncomputable section
set_option maxHeartbeats 540000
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

def Scope.rational (L : A.Test ε) (ha : A.RunsAt ε a)
    (v : m → ℚ) (w : n → ℚ) :=
  A.Reads c L ha (M.coord (a.lift 1) v).val (η w)

def Scope.fiberGraph (L : A.Test ε) (ha : A.RunsAt ε a) :=
  spanGraph (A.rational c M η L ha)

variable [Current]

def Scope.accept (a : AtRay Z.C o zero x) (v : m → L₂) (w : n → L₂) :=
  ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.Test ε) (a' : AtRay Z.C o zero x) (ha : A.RunsAt ε a'),
    ((B.tr _ _ (a.up a' (.refl _))).val *ᵥ v,w) ∈ A.fiberGraph c M η L ha

def observed (a : AtRay Z.C o zero x) (v : m → L₂) (w : n → L₂) :=
  ∀ A : Z.Scope F E o f x, A.accept c M η a v w

variable [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f x)

include base in
theorem Scope.Step.advance {p : Path x y} (step : A.Step C p)
    (R : Matrix n n ℚ)
    (flat : ∀ w, (Z.split_stable E dim f).rel.tr ℚ 1 (.mk p) (η w) = θ (R *ᵥ w)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.Test ε) (U : C.Test ε)
      (a : AtRay Z.C o zero x) (b : AtRay Z.C o zero y)
      (ha : A.RunsAt ε a) (hb : C.RunsAt ε b) (v : m → L₂) (w : n → L₂),
      (v,w) ∈ A.fiberGraph c M η L ha →
      ((B.tr _ _ (a.up b (D.sail (.mk p)))).val *ᵥ v,R.map ρ *ᵥ w) ∈
        C.fiberGraph c M θ U hb := by
  filter_upwards [Scope.Step.read (P := P) (zero := zero) c A C dim base step] with ε move
  intro L U a b ha hb v w e
  obtain ⟨q,hq,tr⟩ := move L U a b ha hb
  rw [hq,← ArithmeticSystem.map_betti]
  refine spanGraph.move (S := (B.betti (a.lift 1) (b.lift 1) (.mk q)).val) (T := R)
    (g := A.rational c M η L ha) (h := C.rational c M θ U hb) ?_ e
  intro i j hi
  have eq := tr (M.coord (a.lift 1) i).val (η j) hi
  have path : carry P q (M.coord (a.lift 1) i).val =
      (M.coord (b.lift 1) ((B.betti (a.lift 1) (b.lift 1) (.mk q)).val *ᵥ i)).val :=
    M.coord_tr P.stiff (a.lift 1) (b.lift 1) q i
  exact Eq.mp (congrArg₂ (C.Reads c U hb) path (flat j)) eq

include base in
theorem Scope.Step.transfer {p : Path x y} (step : A.Step C p)
    (R : Matrix n n ℚ)
    (flat : ∀ w, (Z.split_stable E dim f).rel.tr ℚ 1 (.mk p) (η w) = θ (R *ᵥ w))
    (a : AtRay Z.C o zero x) (b : AtRay Z.C o zero y)
    (v : m → L₂) (w : n → L₂) (input : A.accept c M η a v w) :
    C.accept c M θ b ((B.tr _ _ (a.up b (D.sail (.mk p)))).val *ᵥ v) (R.map ρ *ᵥ w) := by
  have adv := Scope.Step.advance (zero := zero) c M A C η θ dim base step R flat
  filter_upwards [adv,A.gain,Scope.Step.available (zero := zero) A C step,input]
    with ε tr l marks read
  intro U b' hb
  obtain ⟨L⟩ := l
  obtain ⟨a',_,ha,_⟩ := marks
  have eq : (a.up b (D.sail (.mk p))).trans (b.up b' (.refl _)) =
      (a.up a' (.refl _)).trans (a'.up b' (D.sail (.mk p))) := by
    let e := baseEdge Z.C o zero
    refine (e.up_trans a.runs b.runs b'.runs _ _).symm.trans ?_
    refine Eq.trans ?_ (e.up_trans a.runs a'.runs b'.runs _ _)
    exact congrArg (e.up a.runs b'.runs) ((Site.FPath.trans_refl _).trans (Site.FPath.refl_trans _).symm)
  have m := congrArg (B.tr (a.lift 1) (b'.lift 1)) eq
  rw [B.tr_trans _ (b.lift 1),B.tr_trans _ (a'.lift 1)] at m
  rw [mulVec_mulVec,← Units.val_mul,m,Units.val_mul,← mulVec_mulVec]
  exact tr L U a' b' ha hb _ _ (read L a' ha)

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.Scope.Step.transfer
