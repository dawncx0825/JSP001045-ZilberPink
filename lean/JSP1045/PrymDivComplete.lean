import JSP1045.PrymDivKitRead
import JSP1045.PrymDivTargetList
/-! Geometry requested on a single calibrated axis, before choosing any rational graph presentation. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 460000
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


open Near.Vary WholeCover Jacobi Coefficients OAI.NumberTheory.Transcendence.Analytic
variable {l r : Type} [Fintype l] [DecidableEq l] [Fintype r] [DecidableEq r]
    {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    (U : R.face.Probe E₀ f₀ x)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)
    {J : Hall} {W : SchFT J.A} {j : W ⟶ W} {V : Coeff J r}
    (M₁ : AntiMarking W j V.toArithmeticSystem)
    {e : Sp J.A ⟶ Sp Z.C.Y.A} (a₀ : Cart e W A.curve) (y₁ : ℝ → J.Mark)
    {Q : ℂ × unitInterval → (Sp Z.C.Y.A).pt ℂ}
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), Q (t,0) = (U.full.axis.a.j t).val)
    {α : Type} {J₀ : Hall} (M' : Panel 2 J₀ l) (s : J₀.Mark) (tall : Set α)
    (f : α → ℝ → r → ℂ) (unit : ℝ → r → ℂ) (W' : Matrix l α ℂ)

local notation "target" => F.targetMap q x
local notation "Φ" => sheet D F.m.transverse.sr target (R.movingCenter U.full.center origin)
local notation "𝓕" => 𝓝[>] (0:ℝ)


open Graph
variable [Smooth Z.Z.bar.π]

theorem from_common_tests
    (dim : ∀ x, Z.Z.bar.π.rdim x = 1)
    (motion : Motion (Near.time Z.C) Q U.full.axis.y.val)
    (onto : Submodule.span ℂ (range W'.col) = ⊤)
    (flags : (M'.fiber s).F 1 ≤ Submodule.span ℂ ((fun u => (M'.P s).val *ᵥ W'.col u) '' tall))
    (upper : ∀ u ∈ tall, ∀ᶠ ε in 𝓕, f u ε ∈ V.flag (y₁ ε) 1)
    (V₁ V₂ : Set (A.curve.X.pt ℂ))
    (pu : Patch Φ A.totalFlip (A.centralNodesSet Q) V₁)
    (pv : Patch Φ A.totalFlip (A.centralNodesSet Q) V₂)
    (cover : A.centralNodesSet Q ⊆ V₁ ∪ V₂)
    (run : ∀ i, (Φ i).val ∈ V₁ ↔ i ∈ range (F.Z.j.an target))
    (all : ∀ᶠ kit in A.smallKits Q,
      R.Readings U θ M₁ a₀ y₁ origin kit V₁ V₂ f (fun u => (M'.P s).val *ᵥ W'.col u) unit) :
    R.Integrals (V := V) U θ M₁ a₀ y₁ origin M' s tall f unit W' := by
  haveI := A.smallKits_neBot dim motion
  obtain ⟨kit,h⟩ := all.exists
  exact ⟨onto,flags,upper,V₁,V₂,kit,pu,pv,cover,run,h⟩

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.from_common_tests



