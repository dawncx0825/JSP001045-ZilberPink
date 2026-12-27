import JSP1045.PrymDivTables
import JSP1045.PrymDivKitRead
import JSP1045.PrymDivComplete
import JSP1045.PrymDivPatterns
/-! Fix the radii *after* fixing and measuring every column. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
namespace JSP1045.Prym.NodeOrbit.Family.Landing
open Matrix Module Filter _root_.Topology
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central OpenBundle MarkedSmoothing Near
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection

open OAI.AlgebraicGeometry.ZilberPink.Coefficients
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
variable {l : Type} [Fintype l] [DecidableEq l] {r : ℕ}
    {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    (U : R.face.Probe E₀ f₀ x)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (Central.glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)
    {J : Hall} {W : SchFT J.A} {j : W ⟶ W} {H₁ : Coeff J (Fin r)}
    (M₁ : AntiMarking W j H₁.toArithmeticSystem)
    {e : Sp J.A ⟶ Sp Z.C.Y.A} (a₀ : Cart e W A.curve) (y₁ : ℝ → J.Mark)
    {Q : ℂ × unitInterval → (Sp Z.C.Y.A).pt ℂ}
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), Q (t,0) = (U.full.axis.a.j t).val)
    
    (V₁ V₂ : Set (A.curve.X.pt ℂ))

local notation "target" => F.targetMap q x
local notation "𝓕" => 𝓝[>] (0:ℝ)

open Graph OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open Jacobi OAI.NumberTheory.Transcendence.Analytic

variable {k₀ S : Type} [Field k₀] [CommRing S] {P : SNC k₀}
    {D₀ : SchFT k₀} {j₁ : D₀ ⟶ P.U}
    {W₁ W₂ : SchFT S} {φ₀ : k₀ →+* S}
    {a₁ : Cart (Sp.map φ₀) W₂ P.bar}
    {ι₁ : Type} [Fintype ι₁] {t₁ : S} {c₁ : ι₁ → S}
    {p₀ : W₁ ⟶ W₂} {y' : W₁.X.Raw} {r₀ : J.A →+* S} {j₀ : Cart (Sp.map r₀) W₁ W}
    {V : TopologicalSpace.Opens P.bar.X} {s' h' : P.bar.X.Raw}
    {L' : P.bar.X.Line} {v' : ι₁ → P.bar.X.Raw}
    {I₀ G : Type} [Fintype I₀] [Fintype G] {tall : Set I₀} {z' : I₀ → (Cell.pair j₁).HD 1}
    {g : G → P.bar.X.Raw} {rg : ∀ i, P.bar.X.𝒪.RegOn V (g i)}
    {f : P.bar.X.Raw} {rf : P.bar.X.𝒪.RegOn (leftOpen P) f}
    (S₀ : Entries P a₁ t₁ c₁ p₀ y' j₀ M₁ j₁ s' h' v' L' tall z' g rg rf)

    {H : Hall} {X₁ : Cell (SchFT H.A)}
    {φ : H.A →+* k₀} {u₁ : Cell.Along (Cell.pair j₁) X₁ (Sp.map φ)}
    {m₁ : Marking H l X₁ 1} (Q₁ : Panel 2 H l) (ξ : H.Mark)
    (σ : k₀ →+* ℂ) (γ : ℂ → S →+* ℂ)
    {u : Sp k₀ ⟶ Sp F.a.J.A} (a₂ : Cart u P.bar F.Z.bar)
    (hb : u.pt (Sp.pt σ) = F.targetMap q x)
    (v : I₀ → l → k₀) (readv : ∀ i, ReadsTarget u₁ m₁ Q₁ (z' i) (v i))

local notation "beam" => (fun (x : Fin r → S) (ε : ℝ) =>
  (H₁.P (y₁ ε)).val *ᵥ (γ ((ε:ℂ)^2) ∘ x))
local notation "W'" => Matrix.of (fun i t => σ (doubled v G t i))
local notation "os" => (fun t => beam (S₀.vectors t))
local notation "beamAnchor" => beam S₀.anchor.vector
local notation "Φ" => sheet D F.m.transverse.sr target (R.movingCenter U.full.center origin)
variable [Smooth Z.Z.bar.π]

theorem entry_integrals_of_upper
    (dim : ∀ z, Z.Z.bar.π.rdim z = 1)
    (motion : Motion (Near.time Z.C) Q U.full.axis.y.val)
    (upper : ∀ i ∈ (Sum.inl '' tall : Set (I₀ ⊕ G)),
        ∀ᶠ ε in 𝓕, (os) i ε ∈ H₁.flag (y₁ ε) 1)
    (spans : Submodule.span ℂ (range (fun i => σ ∘ v i)) = ⊤ ∧
        (Q₁.fiber ξ).F 1 =
          Submodule.span ℂ ((fun i => (Q₁.P ξ).val *ᵥ (σ ∘ v i)) '' tall))
    (pu : Patch Φ A.totalFlip (A.centralNodesSet Q) V₁)
    (pv : Patch Φ A.totalFlip (A.centralNodesSet Q) V₂)
    (cover : A.centralNodesSet Q ⊆ V₁ ∪ V₂)
    (run : ∀ i, (Φ i).val ∈ V₁ ↔ i ∈ range (F.Z.j.an target))
    (all : ∀ᶠ kit in A.smallKits Q, R.Readings U θ M₁ a₀ y₁ origin kit V₁ V₂ os
      (fun t => (Q₁.P ξ).val *ᵥ (W').col t) beamAnchor) :
    R.Integrals (V := H₁) U θ M₁ a₀ y₁ origin Q₁ ξ (Sum.inl '' tall)
      os beamAnchor (W') := by
  refine R.from_common_tests (V := H₁) U θ M₁ a₀ y₁ origin Q₁ ξ _ os beamAnchor (W')
    dim motion (strong_span (D := (W')) v σ spans.1 (fun _ => rfl)) ?_ ?_ V₁ V₂ pu pv cover run all
  · rw [spans.2]
    exact strong_flag (D := (W')) v tall σ (Q₁.P ξ).val (fun _ => rfl)
  · exact upper

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.entry_integrals_of_upper

end
