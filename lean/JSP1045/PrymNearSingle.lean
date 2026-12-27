import JSP1045.PrymNearRadius
import JSP1045.PrymNearObserved

/-! One small radial test computes the entire graph of specialization.
The radius bound is uniform in the pair of vectors. -/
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

variable [Current] [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f x)

omit [StiffGeometry] in
private lemma tr_join (B : ArithmeticSystem 2 Z.C.star.U.H m)
    (a b c : AtRay Z.C o zero x) :
    B.tr _ _ (a.up c (.refl _)) =
      B.tr _ _ (b.up c (.refl _)) * B.tr _ _ (a.up b (.refl _)) := by
  have e : a.up c (.refl _) = (a.up b (.refl _)).trans (b.up c (.refl _)) := by
    exact Eq.trans (congrArg (a.up c) (Site.FPath.trans_refl (.refl _)).symm)
      ((baseEdge Z.C o zero).up_trans a.runs b.runs c.runs _ _)
  rw [e,B.tr_trans _ (b.lift 1)]

include dim base in
theorem Scope.relabel (zero : o.ψ Z.C.t = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L R : A.Test ε) (a b : AtRay Z.C o zero x)
      (ha : A.RunsAt ε a) (hb : A.RunsAt ε b) (v : m → L₂) (w : n → L₂),
      (v,w) ∈ A.fiberGraph c M η L ha →
      ((B.tr _ _ (a.up b (.refl _))).val *ᵥ v,w) ∈ A.fiberGraph c M η R hb := by
  have st := Scope.constant dim zero A A
  have flat (k : n → ℚ) :
      (Z.split_stable E dim f).rel.tr ℚ 1 (.mk (Path.refl x)) (η k) =
        η ((1 : Matrix n n ℚ) *ᵥ k) := by
    rw [one_mulVec]
    change (Z.split_stable E dim f).rel.tr ℚ 1 (.refl x) (η k) = _
    rw [Cell.Stiff.tr_refl] <;> rfl
  filter_upwards [Scope.Step.advance (zero := zero) c M A A η η dim base st 1 flat] with ε tr
  intro L R a b ha hb v w e
  have h := tr L R a b ha hb v w e
  have id : D.sail (.mk (Path.refl x)) = .refl _ := D.sail_refl
  rw [id,Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),one_mulVec] at h
  exact h

include dim base in
theorem Scope.small_iff (zero : o.ψ Z.C.t = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.Test ε) (a : AtRay Z.C o zero x) (ha : A.RunsAt ε a)
      (b : AtRay Z.C o zero x) (v : m → L₂) (w : n → L₂),
      observed c M η b v w ↔
        ((B.tr _ _ (b.up a (.refl _))).val *ᵥ v,w) ∈ A.fiberGraph c M η L ha := by
  filter_upwards [Scope.short_test (zero := zero) c M A η dim,self_mem_nhdsWithin]
    with ε trim positive
  intro L a ha b v w
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ε :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < ε from positive))
  rw [Scope.observed_iff c M A η dim base b v w]
  constructor
  · intro acc
    obtain ⟨δ,read,⟨R⟩,hd,lt⟩ :=
      (acc.and (A.gain.and (eventually_mem_nhdsWithin.and small))).exists
    obtain ⟨d,h,one,eq⟩ := trim L a ha δ hd lt.le
    rw [← eq R,tr_join B b d a,one,one_mul]
    exact read R d h
  intro g
  filter_upwards [Scope.relabel c M A η dim base zero,self_mem_nhdsWithin,small]
    with δ tr hd lt
  intro R e k
  obtain ⟨d,h,one,eq⟩ := trim L a ha δ hd lt.le
  rw [← eq R,tr_join B b d a,one,one_mul] at g
  rw [tr_join B b d e,Units.val_mul,← mulVec_mulVec]
  exact tr R R d e h k _ _ g

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.Scope.small_iff
