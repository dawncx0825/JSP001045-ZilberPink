import JSP1045.PrymFilNodeLimit
import JSP1045.PrymDivReadOpen
import JSP1045.PrymFilAxisTests
import JSP1045.PrymDivEventual

/-! Fix the radii *after* fixing and measuring every column. -/
set_option linter.unusedSectionVars false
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
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (Central.glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)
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


local notation "τ" => (switch E F.regular).an target
local notation "view" => (fun z => (R.movingCenter U.full.center origin z).val)
local notation "clockEq" => (fun z => congrArg (Near.time Z.C) (A.same_base z))
local notation "Y₀" => (F.fullTotal D).pt target
local notation "O" => (cochain ℂ Y₀)

variable {Z₀ : ℝ → Type} [∀ ε, TopologicalSpace (Z₀ ε)]
    (J₁ : ∀ ε, Z₀ ε → A.curve.X.pt ℂ)
    (C₀ : ∀ ε, (cochain ℂ (Z₀ ε)).E 1)
    (z₀ : ∀ ε, cohom ℂ (Z₀ ε) 1)
    (f : ℝ → r → ℂ) (w : l → ℂ)
    (read : ∀ (G : Near.Vary.Loop A.totalTime A.curve.π.pt Q) h, M₁.AlongLoop a₀ G y₁ f h →
      AntiReading J₁ z₀ G A.totalFlip (fun z => congrArg (Near.time Z.C) (A.same_base z)) A.same_base h)
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z₀ ε)).Cycle (C₀ ε) ∧
       (cochain ℂ (Z₀ ε)).cl (C₀ ε) = z₀ ε)


local notation "Y₁" => F.Z.bar.pt (F.targetMap q x)
local notation "gl" => (Central.glue D F.m.transverse.sr).an target
local notation "plus" => (Central.right D F.m.transverse.sr).an target
local notation "minus" => (Central.left D F.m.transverse.sr).an target
local notation "sh" => R.movingCenter U.full.center origin
variable [PathConnectedSpace (F.Z.bar.pt (F.targetMap q x))] [Nonempty ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x))]
    [DiscreteTopology ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x))] [Finite ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x))]

include read hc in
theorem node_values (g : A.curve.X.pt ℂ → ℂ)
    (c : ∀ ε, (cochain ℂ (Z₀ ε)).E 1)
    (hb : ∀ᶠ ε in 𝓕, (cochain ℂ (Z₀ ε)).Cycle (c ε) ∧
       (cochain ℂ (Z₀ ε)).cl (c ε) = z₀ ε)
    (step : Border J₁ C₀ c V₁ V₂ g)
    (hd : MapsTo A.totalFlip V₁ V₁) (hv : MapsTo A.totalFlip V₂ V₂)
    (χ : nodes₀ → ℂ) (α β : Y₁ → ℂ)
    (hα : ∀ i, α (gl i) = χ i) (hβ : ∀ i, β (gl i) = χ i)
    (hr : ∀ x, view (plus x) ∈ V₁ ∩ V₂ → g (view (plus x)) = α x - β x)
    (hl : ∀ x, view (minus x) ∈ V₁ ∩ V₂ → g (view (minus x)) = β x - α x)
    (left : ∀ a : (O).E 1, (O).Cycle a → Primitive D F.m.transverse.sr target α a →
      ∀ᶠ kit in A.smallKits Q, CentralTrace J₁ C₀ kit V₁ view a)
    (right : ∀ a : (O).E 1, (O).Cycle a → Primitive D F.m.transverse.sr target β a →
      ∀ᶠ kit in A.smallKits Q, CentralTrace J₁ c kit V₂ view a) :
    ∀ᶠ kit in A.smallKits Q, R.NodeValues U M₁ a₀ y₁ origin kit V₁ V₂ f χ := by
  obtain ⟨w,w',cw,cw',ew,ew',p,p',ju⟩ :=
    node_junction D F.m.transverse.sr target χ α β hα hβ view V₁ V₂ g hr hl
  filter_upwards [left w cw p,right w' cw' p'] with kit l r i H loc tr y hy
  exact node_limit D F.m.transverse.sr target χ (sh) cw cw' ew ew' ju step hd hv loc
    clockEq A.same_base (fun x => (R.moving_deck U.full.center origin x).symm)
    (read H y hy) hc hb l r i.2.2 tr

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.node_values



