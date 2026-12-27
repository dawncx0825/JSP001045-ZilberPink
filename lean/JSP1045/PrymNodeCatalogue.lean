import JSP1045.PrymNodeAxisDiagram
import JSP1045.PrymFilAxisTests
/-! Simultaneous comparison for all calibrated axes, using one
choice of columns in the coefficient ring. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 365000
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

open Graph OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open Jacobi OAI.NumberTheory.Transcendence.Analytic Near.Vary
variable {l : Type} [Fintype l] [DecidableEq l] {r : ℕ}
    {J : Hall} {W : SchFT J.A} {j : W ⟶ W} {H₁ : Coeff J (Fin r)}
    (M₁ : AntiMarking W j H₁.toArithmeticSystem)
    {e : Sp J.A ⟶ Sp Z.C.Y.A} (a₀ : Cart e W A.curve)
    {K₀ S : Type} [Field K₀] [CommRing S] {P : SNC K₀}
    {H : Hall} {D₁ Y₀' : SchFT H.A} {i : D₁ ⟶ Y₀'}
    {m : Sp H.A ⟶ Sp F.a.J.A}
    {t : Cart m D₁ (nodes (X := F.Z.U) E F.regular)}
    {u : Cart m Y₀' F.Z.U}
    (cc : t.Comm u i (glue E F.regular))
    (m₁ : Marking H l (Cell.pair i) 1) (Q₁ : Panel 2 H l)
    (φ : H.A →+* K₀)
    {a : Sp K₀ ⟶ Sp Z.B.A} (c₀ : Cart a P.bar Z.Z.bar)
    {W₁ W₂ : SchFT S} {b₀ : Sp S ⟶ Sp Z.C.Y.A}
    (j₂ : Cart b₀ W₁ A.curve) (p₀ : W₁ ⟶ W₂) {φ₀ : K₀ →+* S}
    (a₁ : Cart (Sp.map φ₀) W₂ P.bar)
    (t₁ : S) (c₁ : Z.W.ι → S)

    {V : Hall} (e₁ : Pass V T) (ψ : V.A →+* K₀)
    {I₀ : Type}
    (vv : I₀ → Fin r → S) (vv₀ : Fin r → S)
    (ww : I₀ → l → K₀) (tall : Set I₀)
    (r₀ : J.A →+* S)

def Catalogue : Prop :=
  ∀ (y₀ : V.Pt) (σ : K₀ →+* ℂ), σ.comp ψ = y₀.toRingHom →
  let x := e₁.pt y₀
  let target := F.targetMap q x
  ∀ (ξ : H.Mark) (hξ : m.pt (H.seat (H.loc ξ)) = target),
    (Sp.map φ).pt (Sp.pt σ) = H.seat (H.loc ξ) →
  ∀ (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB target ℚ 1),
    (∀ z, (Cell.Along.pairCart _ _ _ _ cc).pullB ℚ 1 hξ (θ z) =
       (m₁.b ξ).equivFun.symm z) →
    ∀ [PathConnectedSpace (F.Z.bar.pt target)],
    ∀ [Nonempty ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt target)],
    ∀ [DiscreteTopology ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt target)],
    ∀ [Finite ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt target)],
    ∀ [DiscreteTopology ((nodes (X := F.Z.U) E F.regular).pt target)],
    Nat.card ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt target) ≤ Fintype.card (Fin r) + 1 →

  ∀ {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    (U : R.face.Probe E₀ f₀ x) {Q : ℂ × unitInterval → (Sp Z.C.Y.A).pt ℂ},
    Motion (Near.time Z.C) Q U.full.axis.y.val →
  ∀ (origin : ∀ᶠ t in 𝓝 (0:ℂ), Q (t,0) = (U.full.axis.a.j t).val)
    (γ : ℂ → S →+* ℂ) (y₁ : ℝ → J.Mark),
    (∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), (γ ((ε:ℂ)^2)).comp r₀ = J.eval (y₁ ε)) →
    A.AxisDiagram (P := P) j₂ c₀ p₀ a₁ (Sp.pt σ) (fun t => Sp.pt (γ t))
      (fun z => Q (z,1)) →
    (∃ C₀ : Z.W.ι → ℂ → ℂ, (∀ i, AnalyticAt ℂ (C₀ i) 0) ∧
      ∀ᶠ u in 𝓝[≠] (0:ℂ), γ u t₁ = u ∧ ∀ i, γ u (c₁ i) = C₀ i u) →
    let beam := fun (v : Fin r → S) (ε : ℝ) =>
      (H₁.P (y₁ ε)).val *ᵥ (γ ((ε:ℂ)^2) ∘ v)
    R.Integrals (V := H₁) U θ M₁ a₀ y₁ origin Q₁ ξ tall
      (fun t => beam (vv t)) (beam vv₀) (Matrix.of (fun i t => σ (ww t i)))

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.Catalogue
