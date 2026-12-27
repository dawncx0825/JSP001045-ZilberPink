import JSP1045.PrymNearOpenRadius
import JSP1045.PrymNearOpenObserved
import JSP1045.PrymNearShared
import JSP1045.PrymNearScopes
import JSP1045.PrymNearSingle

/-! One radial test computes the whole open graph. -/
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

omit [StiffGeometry] in
private lemma tr_join (B : ArithmeticSystem 2 Z.C.star.U.H m)
    (a b c : AtRay Z.C o zero x) :
    B.tr _ _ (a.up c (.refl _)) =
      B.tr _ _ (b.up c (.refl _)) * B.tr _ _ (a.up b (.refl _)) := by
  have e : a.up c (.refl _) = (a.up b (.refl _)).trans (b.up c (.refl _)) := by
    exact Eq.trans (congrArg (a.up c) (Site.FPath.trans_refl (.refl _)).symm)
      ((baseEdge Z.C o zero).up_trans a.runs b.runs c.runs _ _)
  rw [e,B.tr_trans _ (b.lift 1)]

include dim in
theorem Probe.relabel (zero : o.ψ Z.C.t = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L R : A.Test ε) (a b : AtRay Z.C o zero x)
      (ha : A.RunsAt ε a) (hb : A.RunsAt ε b) (v : m → L₂) (w : n → L₂),
      (v,w) ∈ A.fiberGraph c M η L ha →
      ((B.tr _ _ (a.up b (.refl _))).val *ᵥ v,w) ∈ A.fiberGraph c M η R hb := by
  have st := Probe.constant dim zero A A
  have flat (k : n → ℚ) :
      H.stable.rel.tr ℚ 1 (.mk (Path.refl x)) (η k) =
        η ((1 : Matrix n n ℚ) *ᵥ k) := by
    rw [one_mulVec]
    change H.stable.rel.tr ℚ 1 (.refl x) (η k) = _
    rw [Cell.Stiff.tr_refl] <;> rfl
  filter_upwards [Probe.Step.advance (zero := zero) c M A A η η dim st 1 flat] with ε tr
  intro L R a b ha hb v w e
  have h := tr L R a b ha hb v w e
  have id : D.sail (.mk (Path.refl x)) = .refl _ := D.sail_refl
  rw [id,Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),one_mulVec] at h
  exact h

include dim in
theorem Probe.small_iff (zero : o.ψ Z.C.t = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.Test ε) (a : AtRay Z.C o zero x) (ha : A.RunsAt ε a)
      (b : AtRay Z.C o zero x) (v : m → L₂) (w : n → L₂),
      H.observed c M η E₀ f₀ b v w ↔
        ((B.tr _ _ (b.up a (.refl _))).val *ᵥ v,w) ∈ A.fiberGraph c M η L ha := by
  filter_upwards [Probe.short_test (zero := zero) c M A η dim,self_mem_nhdsWithin]
    with ε trim positive
  intro L a ha b v w
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ε :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < ε from positive))
  rw [Probe.observed_iff c M A η dim b v w]
  constructor
  · intro acc
    obtain ⟨δ,read,⟨R⟩,hd,lt⟩ :=
      (acc.and (A.gain.and (eventually_mem_nhdsWithin.and small))).exists
    obtain ⟨d,h,one,eq⟩ := trim L a ha δ hd lt.le
    rw [← eq R,tr_join B b d a,one,one_mul]
    exact read R d h
  intro g
  filter_upwards [Probe.relabel c M A η dim zero,self_mem_nhdsWithin,small]
    with δ tr hd lt
  intro R e k
  obtain ⟨d,h,one,eq⟩ := trim L a ha δ hd lt.le
  rw [← eq R,tr_join B b d a,one,one_mul] at g
  rw [tr_join B b d e,Units.val_mul,← mulVec_mulVec]
  exact tr R R d e h k _ _ g

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.small_iff
end

/-! Compact and open observations at the same prescribed radius and marking. -/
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

variable {l : Type} [Fintype l] [DecidableEq l]
    (ξ : (l → ℚ) → Z.relAt E₀ (f₀ x))
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f₀ x)

include dim base in
theorem Probe.simultaneous (zero : o.ψ Z.C.t = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.full.Test ε) (R : A.Test ε)
      (a : AtRay Z.C o zero x) (h : A.RunsAt ε a),
      L.S = R.S ∧
      (∀ v w, MarkedSmoothing.observed c M ξ a v w ↔
        (v,w) ∈ A.full.fiberGraph c M ξ L h) ∧
      ∀ v w, H.observed c M η E₀ f₀ a v w ↔ (v,w) ∈ A.fiberGraph c M η R h := by
  filter_upwards [A.shared dim,Scope.small_iff c M A.full ξ dim base zero,
    Probe.small_iff c M A η dim zero] with ε s tr k
  intro L R a h
  have id : a.up a (.refl _) = .refl _ := (baseEdge Z.C o zero).up_refl a.runs
  refine ⟨s L R,fun v w => ?_,fun v w => ?_⟩
  · have e := tr L a h a v w
    rw [id,B.tr_refl,Units.val_one,one_mulVec] at e
    exact e
  · have e := k R a h a v w
    rw [id,B.tr_refl,Units.val_one,one_mulVec] at e
    exact e

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.simultaneous
end
