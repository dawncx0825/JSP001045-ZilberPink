import JSP1045.PrymDivTable
import JSP1045.PrymDivReadOpen
import JSP1045.PrymFilAxisTests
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
local notation "η" => algebraMap ℚ ℂ
local notation "nodes₀" => (nodes (X := F.Z.bar) D F.m.transverse.sr).pt target
local notation "nodes₁" => (nodes (X := F.Z.U) E F.regular).pt target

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
local notation "ent" => (fun (w : CechPair P (leftOpen P) V) => Entry P a₁ t₁ c₁ p₀ y' j₀ M₁ w L' s' h' v')

include readv in
theorem entry_readings [HodgeComparison]
    (hor : ∀ {w : CechPair P (leftOpen P) V} (u : ent w) (v₀ : l → k₀),
      ReadsTarget u₁ m₁ Q₁ (pairForm j₁ 1 (onOpen P w.left) 0) v₀ →
      ∀ᶠ kit in A.smallKits Q, Controlled M₁ a₀ y₁ kit V₁ V₂ (beam u.vector) ∧
        R.OpenValues U θ M₁ a₀ y₁ kit V₁ (beam u.vector)
          ((Q₁.P ξ).val *ᵥ (σ ∘ ((2:k₀) • v₀))))

    (ver : ∀ {w : CechPair P (leftOpen P) V} (u : ent w) (χ : nodes₀ → ℂ),
      PotentialsAt D a₂ hb w χ →
      ∀ᶠ kit in A.smallKits Q, R.NodeValues U M₁ a₀ y₁ origin kit V₁ V₂ (beam u.vector) χ)
    (slow : ∀ᶠ kit in A.smallKits Q, Controlled M₁ a₀ y₁ kit V₁ V₂ beamAnchor)
    (del : ∃ β : G → nodes₀ → ℂ,
      (∀ χ : nodes₀ → ℚ, (∀ z w, (Central.glue D F.m.transverse.sr).an target z =
         F.Z.j.an target ((Central.glue E F.regular).an target w) → χ z = 0) →
         η ∘ χ ∈ Submodule.span ℂ (range β)) ∧
      ∀ i, PotentialsAt D a₂ hb (nodePair P (rg i) (leftOpen P)) (β i))
    (anc : ∃ (χ : nodes₀ → ℚ) (x₁ x₂ : nodes₁),
      (∀ z w, (Central.glue D F.m.transverse.sr).an target z =
        F.Z.j.an target ((Central.glue E F.regular).an target x₁) →
        (Central.glue D F.m.transverse.sr).an target w =
        F.Z.j.an target ((Central.glue E F.regular).an target x₂) → χ w ≠ χ z) ∧
      PotentialsAt D a₂ hb (anchorPair P rf V) (η ∘ χ)) :
    ∀ᶠ kit in A.smallKits Q, R.Readings U θ M₁ a₀ y₁ origin kit V₁ V₂ os
      (fun t => (Q₁.P ξ).val *ᵥ (W').col t) beamAnchor := by
  obtain ⟨β,gen,del⟩ := del
  obtain ⟨χ,x₁,x₂,diff,anc⟩ := anc
  refine R.finite_readings U θ M₁ a₀ y₁ origin V₁ V₂ os _ beamAnchor ?_
    Sum.inr β gen (fun i => ver (S₀.deleted i) _ (del i)) χ x₁ x₂ diff
    (slow.and (ver S₀.anchor _ anc))
  intro i
  have e : (W').col i = σ ∘ ((2:k₀) • (Sum.elim v (fun _ : G => 0) i)) := by
    cases i with
    | inl x => rfl
    | inr x => rw [Sum.elim_inr,smul_zero]; rfl
  rw [e]
  refine hor (S₀.get i) (Sum.elim v (fun _ : G => 0) i) ?_
  cases i with
  | inl t =>
    change ReadsTarget u₁ m₁ Q₁ (pairForm j₁ 1 (onOpen P (S₀.source t).left) 0) (v t)
    rw [S₀.point]
    exact readv t
  | inr t =>
    change ReadsTarget u₁ m₁ Q₁ (pairForm j₁ 1 (onOpen P (nodePair P (rg t) (leftOpen P)).left) 0) 0
    rw [node_target]
    exact reads_zero _ _ _

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.entry_readings
end
