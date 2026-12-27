import JSP1045.PrymDivRealOpen
import JSP1045.PrymDivScreenData
/-! Fix the radii *after* fixing and measuring every column. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 340000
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
local notation "view" => (fun z => (R.movingCenter U.full.center origin (R.j.an target z)).val)
local notation "clockEq" => (fun z => congrArg (Near.time Z.C) (A.same_base z))
local notation "Y₀" => (F.openTotal E).pt target
local notation "O" => (cochain ℂ Y₀)


open Graph OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

variable {K₀ S : Type} [Field K₀] [CommRing S]
    {P : SNC K₀} {H : Hall} {D₁ Y₀' : SchFT H.A}
    {i : D₁ ⟶ Y₀'} {φ : H.A →+* K₀}
    {m : Sp H.A ⟶ Sp F.a.J.A}
    {t : Cart m D₁ (nodes (X := F.Z.U) E F.regular)}
    {u : Cart m Y₀' F.Z.U}
    (cc : t.Comm u i (Central.glue E F.regular))
    {D₂ : SchFT K₀} {j₁ : D₂ ⟶ P.U}
    {b₁ : Cart (Sp.map φ) D₂ D₁} {b₂ : Cart (Sp.map φ) P.U Y₀'}
    (bb : b₁.Comm b₂ j₁ i)
    {σ : K₀ →+* ℂ} {ξ : H.Mark} (hξ : m.pt (H.seat (H.loc ξ)) = F.targetMap q x)
    (w : (Sp.map φ).pt (Sp.pt σ) = H.seat (H.loc ξ))

    {m₁ : Marking H l (Cell.pair i) 1} {Q₁ : Panel 2 H l}
    (rev : ∀ z, (Cell.Along.pairCart _ _ _ _ cc).pullB ℚ 1 hξ (θ z) =
       (m₁.b ξ).equivFun.symm z)
    {a : Sp K₀ ⟶ Sp Z.B.A} (c₀ : Cart a P.bar Z.Z.bar)
    (p : Z.Z.bar.X ⟶ F.Z.bar.X)
    (matchBase : k.hom = B.b.hom ≫ p)
    (matchS : k.hom.rawMap F.m.s = B.b.hom.rawMap Z.m.s)
    (co : b₂.hom ≫ u.hom ≫ F.Z.j.hom = P.j.hom ≫ c₀.hom ≫ p)
    {W₁ W₂ : SchFT S} {b₀ : Sp S ⟶ Sp Z.C.Y.A}
    {j₂ : Cart b₀ W₁ A.curve} {p₀ : W₁ ⟶ W₂} {φ₀ : K₀ →+* S}
    {a₁ : Cart (Sp.map φ₀) W₂ P.bar}
    {γ : ℂ → S →+* ℂ} {ι₁ : Type} [Fintype ι₁]
    {t₁ : S} {c₁ : ι₁ → S} {y' : W₁.X.Raw}
    {V : TopologicalSpace.Opens P.bar.X} {pair₀ : CechPair P (leftOpen P) V}
    {r₀ : J.A →+* S} {j₀ : Cart (Sp.map r₀) W₁ W}
    {h' : P.bar.X.Raw} {v' : ι₁ → P.bar.X.Raw}
    (G : Entry P a₁ t₁ c₁ p₀ y' j₀ M₁ pair₀ (c₀.hom.lineMap Z.m.L) (c₀.hom.rawMap Z.m.s) h' v')
    (read : A.AppliesOver j₂ c₀ p₀ a₁ (Sp.pt σ) γ Q M₁ j₀ a₀ y₁ V₁ V₂ G)

local notation "beam" => (fun ε : ℝ => (H₁.P (y₁ ε)).val *ᵥ (γ ((ε:ℂ)^2) ∘ G.vector))

include rev w origin matchBase matchS co read in
theorem entry_open [Smooth W₁.π] [LogSch.DivisorFacts] [Geo.Comparison] [Etale D₂.π]
    [DiscreteTopology ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap q x))]
    (dim : ∀ z, P.U.π.rdim z = 1)
    {v₀ : l → K₀}
    (targetRead : ReadsTarget (Cell.Along.pairCart _ _ _ _ bb) m₁ Q₁
      (pairForm j₁ 1 (onOpen P pair₀.left) 0) v₀) :
    ∀ᶠ kit in A.smallKits Q, Controlled M₁ a₀ y₁ kit V₁ V₂ beam ∧
      R.OpenValues U θ M₁ a₀ y₁ kit V₁ beam ((Q₁.P ξ).val *ᵥ (σ ∘ ((2:K₀) • v₀))) := by
  refine read.controlled.and ?_
  obtain ⟨δ,δ',z,left,right,cl,cl',step,along⟩ := read
  exact R.retained_values U θ M₁ a₀ y₁ origin V₁ cc bb hξ w rev c₀ p matchBase matchS co
    left _ along cl dim pair₀.left targetRead

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.entry_open






