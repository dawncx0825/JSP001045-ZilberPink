import JSP1045.PrymFilInitial
import JSP1045.PrymFilAxisTests

/-! Apply the lifted tests on a fixed pair of actual windows. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 470000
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


variable [Current] [StiffGeometry]
    {m l r : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l] [Fintype r]
    {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    {H : ArithmeticSystem 2 Z.C.star.U.H m}
    (v : SFT.Cart (Sp.map Z.C.star.loc.ψ) Z.cov.curve A.curve)
    (hv : v.Comm v Z.cov.flip A.flip)
    (M₀ : AntiMarking Z.cov.curve Z.cov.flip H)
    (U : R.face.Probe E₀ f₀ x)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)
    (D₀ : Matrix m r ℚ) (bij : Function.Bijective D₀.mulVec)
    (dim : ∀ z, X.U.π.rdim z = 1)
    (d : ∀ z, Y.U.π.rdim z = 1) (pc : PathConnectedSpace (Y.U.pt (L.seat (L.loc L.zero))))
    {zero : o.ψ Z.C.t = 0} (b : AtRay Z.C o zero x)

local notation "ρ" => algebraMap ℚ ℚ_[2]

local notation "target" => F.targetMap q x
local notation "marked" => overQ (OpenFace.coords v M₀ θ D₀ b R.face E₀ f₀)
local notation "sc" => U.full.axis.a
local notation "test" => fun ε : ℝ => U.frame v hv M₀ D₀ b (ε^2)
local notation "𝓕" => 𝓝[>] (0:ℝ)

variable [DecidableEq r]
variable (pc₀ : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (P : Matrix r r ℚ)
    (hi : D₀.map ρ * (1 + P.map ρ) = (H.tr _ _ b.inertia).val * D₀.map ρ)

open Near.Vary WholeCover
local notation "η" => algebraMap ℚ ℂ
local notation "LP" => Near.Vary.Loop A.totalTime A.curve.π.pt
local notation "idx" => Central.TestIndex D F.m.transverse.sr target
local notation "fc" => R.full U.full.center
variable {J : Hall} {W : SchFT J.A} {j : W ⟶ W} {H₁ : ArithmeticSystem 2 J r}
    (M₁ : AntiMarking W j H₁) (p : Pass J Z.C.star.U.H)
    (a : Cart (Sp.map p.ψ) W Z.cov.curve)
    {s₀ : J.Mark} (co : ∀ w, M₀.pulledCoord p a s₀ (D₀ *ᵥ w) = (M₁.coord s₀ w).val)
    [Smooth W.π] [IsProjective W.π] (hd : a.Comm a j Z.cov.flip)
    (y₁ : ℝ → J.Mark) (ca : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ContinuousAt y₁ ε)
    {Q : ℂ × unitInterval → (Sp Z.C.Y.A).pt ℂ}
    (paths : U.Paths (B := H) b p y₁ Q)
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), Q (t,0) = (U.full.axis.a.j t).val)
    (mot : Motion (Near.time Z.C) Q U.full.axis.y.val)
    (kit : LoopKit A.totalTime A.curve.π.pt Q A.totalFlip (A.centralNodesSet Q))
    {V₁ V₂ : Set (A.curve.X.pt ℂ)} (o₁ : IsOpen V₁) (o₂ : IsOpen V₂)
    (all : A.centralNodesSet Q ⊆ V₁ ∪ V₂)
    (lifts : ∀ i : Central.TestIndex D F.m.transverse.sr (F.targetMap q x), ∃ G : Near.Vary.Loop A.totalTime A.curve.π.pt Q,
      (G.Located kit V₁ V₂ ∨ G.Located kit V₂ V₁) ∧
      A.Traces U.full.axis.a origin D F.m.transverse.sr (F.targetMap q x) (R.full U.full.center) i G)
    [PathConnectedSpace (F.Z.bar.pt (F.targetMap q x))] [Nonempty ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x))]
local notation "edge" => fun G => M₁.OnEdge (a.comp v) G y₁

include hv co hd paths ca d in
lemma paired_loops (G : LP Q) (l : LiftedLoop (A.proj sc)) (le : A.FrozenEnd sc G l) :
    ∃ w : r → ℚ, (edge) G w ∧
      Measured (A.exchange_proj sc) U.A (V := U.V) (test) w l := by
  obtain ⟨h,e⟩ := le
  exact U.rows v hv M₀ D₀ b M₁ p a co hd y₁ paths d ca G l h e

include hv co hd paths ca d pc origin mot lifts o₁ o₂ all bij hi θ in
theorem actual_slow (f : ℝ → r → ℂ)
    (slow : ∀ G : LP Q, (G.Located kit V₁ V₂ ∨ G.Located kit V₂ V₁) →
      ∀ h, M₁.AlongLoop (a.comp v) G y₁ f h → Neck.Slow h) :
    ∀ i, Neck.Slow (fun ε => f ε i) := by
  have := A.separated
  have av := R.available_frames v hv M₀ U θ D₀ bij d b P hi
  have pair := R.paired_loops v hv M₀ U D₀ d b M₁ p a co hd y₁ ca paths
  exact A.slow_rows sc origin mot kit o₁ o₂ all D F.m.transverse.sr target fc
    (R.full_deck U.full.center) lifts (edge) U.A (test) pair
    (A.nodal sc (Z.bar_dim d)) (A.exchange_chart sc (Z.bar_dim d)) (Z.two_at A sc d pc U.full.center)
    U.hv (av.mono (fun _ h => ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1⟩)) f (fun G l _ h => slow G l _ (h.alongLoop f))

include hv co hd paths ca d pc origin lifts dim pc₀ bij hi in
theorem actual_unit
    (χ : (nodes (X := F.Z.bar) D F.m.transverse.sr).pt target → ℚ)
    {x₁ x₂ : (nodes (X := F.Z.U) E F.regular).pt target}
    (diff : ∀ z w, (glue D F.m.transverse.sr).an target z =
        F.Z.j.an _ ((glue E F.regular).an _ x₁) →
      (glue D F.m.transverse.sr).an target w =
        F.Z.j.an _ ((glue E F.regular).an _ x₂) → χ w ≠ χ z)
    (nil : P * P = 0) (f : ℝ → r → ℂ)
    (point : ∀ (i : idx) (G : LP Q),
      (G.Located kit V₁ V₂ ∨ G.Located kit V₂ V₁) →
      A.Traces sc origin D F.m.transverse.sr target fc i G →
      ∀ h, M₁.AlongLoop (a.comp v) G y₁ f h →
        Tendsto h 𝓕 (𝓝 (η (2 * (χ i.2.1 - χ i.1)))))
    (z : r → ℂ)
    (lim : Tendsto (fun ε => f ε + Bank.radial (ε^2) • (P.map η *ᵥ f ε)) 𝓕 (𝓝 z))
    (mer : ∀ i, ∃ h : ℂ → ℂ, MeromorphicAt h 0 ∧ ∀ᶠ ε : ℝ in 𝓕,
      (P.map η *ᵥ f ε) i = h ((ε:ℂ)^2)) :
    ∃ (x₀ : r → ℚ) (w : l → ℚ), z = η ∘ x₀ ∧ x₀ ≠ 0 ∧ P *ᵥ x₀ = 0 ∧
      x₀ ∈ P.mulVecLin.range ∧ (marked) x₀ w ∧ w ≠ 0 ∧
      forgetB _ ℚ 1 (glue E F.regular) (θ w) = 0 := by
  letI := F.full_discrete D dim target
  have := A.separated
  have pair := R.paired_loops v hv M₀ U D₀ d b M₁ p a co hd y₁ ca paths
  have ready := R.detected_frames v hv M₀ U θ D₀ bij dim d pc b pc₀ P hi χ diff
  exact A.unit_rows sc origin kit D F.m.transverse.sr target fc
    (R.full_deck U.full.center) lifts (edge) U.A (test) pair
    (A.nodal sc (Z.bar_dim d)) (A.exchange_chart sc (Z.bar_dim d)) (Z.two_at A sc d pc U.full.center)
    U.hv P nil χ z f lim mer (fun i G h t _ l => point i G h t _ (l.alongLoop f))
    marked (fun w => forgetB _ ℚ 1 (glue E F.regular) (θ w)) ready

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.actual_slow
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.actual_unit
end
