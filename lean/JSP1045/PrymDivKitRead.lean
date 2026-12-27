import JSP1045.PrymFilAxisTests
import JSP1045.PrymDivEventual

/-! Fix the radii *after* fixing and measuring every column. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 280000
namespace JSP1045.Prym.NodeOrbit.Family.Landing
open Matrix Module Filter _root_.Topology
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central OpenBundle MarkedSmoothing Near
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {D : F.CompleteSplit} {E : F.Split}
    {L T : Hall} {Y : SNC L.A} {ι : Type} {y : ι → (base (Sp L.A) ⟶ Y.U)}
    {n : ℕ} {Z : MarkedSmoothing Y y n} {A : WholeCover Z.W Z.u Z.C}
    {o : Hom T Z.C.Y.H} {q : Pass T F.a.J}
    {D' : Z.CompactSplit} {B : A.Face Z.m.transverse.sr D' o.ψ}
    {k : Cart (Sp.map q.ψ) B.Z F.Z.bar}
    {c : Common k D F.m.transverse.sr B.E (Z.m.transverse.sr.pull B.b.hom)}
    (R : F.Landing D E Z A o q B k c)
    {x : T.Pt} {ax : Z.TimeAxis} (center : ax.y.val = Z.C.Y.H.seat (o.pt x))


open Near.Vary WholeCover
variable {l r : Type} [Fintype l] [DecidableEq l] [Fintype r] [DecidableEq r]
    {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    (U : R.face.Probe E₀ f₀ x)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)
    {J : Hall} {W : SchFT J.A} {j : W ⟶ W} {H₁ : ArithmeticSystem 2 J r}
    (M₁ : AntiMarking W j H₁)
    {e : Sp J.A ⟶ Sp Z.C.Y.A} (a₀ : Cart e W A.curve) (y₁ : ℝ → J.Mark)
    {Q : ℂ × unitInterval → (Sp Z.C.Y.A).pt ℂ}
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), Q (t,0) = (U.full.axis.a.j t).val)
    
    (V₁ V₂ : Set (A.curve.X.pt ℂ))

local notation "target" => F.targetMap q x
local notation "sc" => U.full.axis.a
local notation "𝓕" => 𝓝[>] (0:ℝ)
local notation "η" => algebraMap ℚ ℂ
local notation "LP" => Near.Vary.Loop A.totalTime A.curve.π.pt Q
local notation "idx" => Central.TestIndex D F.m.transverse.sr target
local notation "openIdx" => Central.TestIndex E F.regular target
local notation "fc" => R.full U.full.center
local notation "nodes₀" => (nodes (X := F.Z.bar) D F.m.transverse.sr).pt target
local notation "nodes₁" => (nodes (X := F.Z.U) E F.regular).pt target
local notation "ret" => (A.singular sc \ R.face.deleted x U.full.axis : Set (A.disk sc))


theorem finite_readings {α : Type} [Finite α] (f : α → ℝ → r → ℂ)
    (w : α → l → ℂ) (unit : ℝ → r → ℂ)
    (hor : ∀ t, ∀ᶠ kit in A.smallKits Q,
      Controlled M₁ a₀ y₁ kit V₁ V₂ (f t) ∧
      R.OpenValues U θ M₁ a₀ y₁ kit V₁ (f t) (w t))
    {δ : Type} [Finite δ] (k₀ : δ → α) (β : δ → nodes₀ → ℂ)
    (gen : ∀ χ : nodes₀ → ℚ, (∀ (z : nodes₀) (w : nodes₁),
      (glue D F.m.transverse.sr).an target z =
        F.Z.j.an target ((glue E F.regular).an target w) → χ z = 0) →
      η ∘ χ ∈ Submodule.span ℂ (range β))
    (deleted : ∀ t, ∀ᶠ kit in A.smallKits Q,
      R.NodeValues U M₁ a₀ y₁ origin kit V₁ V₂ (f (k₀ t)) (β t))
    (χ : nodes₀ → ℚ) (x₁ x₂ : nodes₁)
    (diff : ∀ z w, (glue D F.m.transverse.sr).an target z =
        F.Z.j.an target ((glue E F.regular).an target x₁) →
      (glue D F.m.transverse.sr).an target w =
        F.Z.j.an target ((glue E F.regular).an target x₂) → χ w ≠ χ z)

    (node : ∀ᶠ kit in A.smallKits Q, Controlled M₁ a₀ y₁ kit V₁ V₂ unit ∧
      R.NodeValues U M₁ a₀ y₁ origin kit V₁ V₂ unit (η ∘ χ)) :
    ∀ᶠ kit in A.smallKits Q, R.Readings U θ M₁ a₀ y₁ origin kit V₁ V₂ f w unit := by
  filter_upwards [eventually_all.mpr hor,eventually_all.mpr deleted,node] with kit h d t
  exact ⟨fun i => (h i).1, fun i => (h i).2, ⟨δ,k₀,β,gen,d⟩, t.1, χ,x₁,x₂,diff,t.2⟩

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.finite_readings

