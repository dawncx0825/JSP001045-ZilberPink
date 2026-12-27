module

public import JSP1045.PrymArrow
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.UniformBounds

/-! Transport a single bound to a fixed subquotient of systems with
the same base, affine coordinates, and choices of marking sectors. -/

@[expose] public section
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization GeometricDetection
open Period Availability Nonstandard Transport Function DegreeEstimates

variable [Tangent.Current] {X : SystemData} (P Q R : Companion X)

set_option maxHeartbeats 400000 in
theorem transfer_companion (good : X.X.Good) (a : P.data.X.Good) (b : Q.data.X.Good)
    (c : R.data.X.Good) (f : Q.V.Map P.V) (inj : f.Mono) (h : Q.V.Map R.V) (sur : h.Epi) :
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} [Giant S.k] (disc : DiscChoices S)
      (g : JumpContext S ☆X) {d : ℕ}, RealizableFamily (gaugeExponent S disc) g.low d (P.family g) →
       RealizableFamily (gaugeExponent S disc) g.low d (R.family g) := by
  eventually M =>
  intro _ _ S _ disc g d old
  have := ‡indexWorld
  have := disc.localComparison
  obtain ⟨p⟩ := disc.pick
  have fa := ‡finite_rank (‡(limitedSize_fixed P.data a))
  have fb := ‡finite_rank (‡(limitedSize_fixed Q.data b))
  have fc := ‡finite_rank (‡(limitedSize_fixed R.data c))
  obtain ⟨t,k⟩ := ‡(Companion.stage X good) g
  have th := ‡GeometricDetection.through k
  obtain ⟨u,eu⟩ := ‡(P.read a) g t p th
  obtain ⟨v,ev⟩ := ‡(Q.read b) g t p th
  obtain ⟨w,ew⟩ := ‡(R.read c) g t p th
  exact ‡subquotient u v w p th ((‡(Companion.arrow good f) v u ev eu k).1 inj)
    ((‡(Companion.arrow good h) v w ev ew k).2 sur) old

theorem native_subquotient (good : X.X.Good) (a : P.data.X.Good) (b : Q.data.X.Good)
    (f : Q.V.Map P.V) (inj : f.Mono) (h : Q.V.Map X.X.V) (sur : h.Epi)
    (native : Native RealizableData P.data.X) : Native RealizableData X.X := by
  unfold Native at native ⊢
  eventually M =>
  intro _ _
  have hn := ‡native
  obtain ⟨d,z⟩ := hn
  refine ⟨d,?_⟩
  intro S _ disc g
  obtain ⟨u,lo,e⟩ := ‡(P.child) g
  have hh := (z S disc u).weaken lo le_rfl
  rw [e] at hh
  have r := ‡(transfer_companion P Q (primary X) good a b good f inj h sur) disc g hh
  suffices (primary X).family g = g.root by rwa [← this]
  funext q D
  transfer +merge
  rfl

end JSP1045.Prym
#print axioms JSP1045.Prym.native_subquotient
