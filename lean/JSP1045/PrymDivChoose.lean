import JSP1045.PrymDivScreen
import JSP1045.PrymDivWinCross
import JSP1045.PrymDivAssemble
import JSP1045.PrymLoopRetained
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


open Jacobi OAI.NumberTheory.Transcendence.Analytic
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
    {V : TopologicalSpace.Opens P.bar.X}
    {r₀ : J.A →+* S} {j₀ : Cart (Sp.map r₀) W₁ W}
    {h' : P.bar.X.Raw} {v' : ι₁ → P.bar.X.Raw}
    {I₀ G : Type} [Fintype I₀] [Fintype G] {tall : Set I₀} {z' : I₀ → (Cell.pair j₁).HD 1}
    {g : G → P.bar.X.Raw} {rg : ∀ i, P.bar.X.𝒪.RegOn V (g i)}
    {f : P.bar.X.Raw} {rf : P.bar.X.𝒪.RegOn (leftOpen P) f}
    (S₀ : Entries P a₁ t₁ c₁ p₀ y' j₀ M₁ j₁ (c₀.hom.rawMap Z.m.s)
      h' v' (c₀.hom.lineMap Z.m.L) tall z' g rg rf)
    {m₀ : Sp K₀ ⟶ Sp T.A} {b : Cart m₀ P.bar B.Z}
    (e₁ : m₀.pt (Sp.pt σ) = T.seat x)
    (hh : c₀.hom = b.hom ≫ B.b.hom)
    {u₂ : Sp K₀ ⟶ Sp F.a.J.A} (a₂ : Cart u₂ P.bar F.Z.bar)
    (eq : a₂.hom = b.hom ≫ k.hom)
    (hb : u₂.pt (Sp.pt σ) = F.targetMap q x)
    (v : I₀ → l → K₀)
    (readv : ∀ i, ReadsTarget (Cell.Along.pairCart _ _ _ _ bb) m₁ Q₁ (z' i) (v i))

local notation "beam" => (fun (x : Fin r → S) (ε : ℝ) =>
  (H₁.P (y₁ ε)).val *ᵥ (γ ((ε:ℂ)^2) ∘ x))
local notation "W'" => Matrix.of (fun i t => σ (doubled v G t i))
local notation "os" => (fun t => beam (S₀.vectors t))
local notation "beamAnchor" => beam S₀.anchor.vector
local notation "Φ" => sheet D F.m.transverse.sr target (R.movingCenter U.full.center origin)
variable [Smooth Z.Z.bar.π]
variable [PathConnectedSpace (F.Z.bar.pt (F.targetMap q x))]
    [Nonempty ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x))]
    [DiscreteTopology ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x))]
    [Finite ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x))]



include rev w origin matchBase matchS co readv hh eq e₁ in
theorem choose_entries [Smooth W₁.π] [LogSch.DivisorFacts] [Etale D₂.π]
    [DiscreteTopology ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap q x))]
    [Extraction] [Geo.HodgeComparison] [IsProjective W₁.π]
    (dim₀ : ∀ z, P.U.π.rdim z = 1)
    (dim₁ : ∀ z, W₁.π.rdim z = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (b₃ : Cart u₂ P.U F.Z.U) (sq : b₃.Comm a₂ P.j F.Z.j)
    (unit : ∀ z ∈ (leftOpen P ⊓ V : TopologicalSpace.Opens P.bar.X),
      IsUnit (a₂.hom.rawMap F.m.s z))
    (cov : (Set.range P.j.hom)ᶜ ⊆ V)
    (along : j₂.hom = j₀.hom ≫ a₀.hom)
    (flip : a₀.Comm a₀ j A.flip)
    (diagram : A.AxisDiagram (P := P) j₂ c₀ p₀ a₁ (Sp.pt σ) (fun t => Sp.pt (γ t))
      (fun z => Q (z,1)))
    (root : j₂.hom.rawMap A.D.y = y')
    (coeffs : ∃ C₀ : ι₁ → ℂ → ℂ, (∀ i, AnalyticAt ℂ (C₀ i) 0) ∧
      ∀ᶠ u in 𝓝[≠] (0:ℂ), γ u t₁ = u ∧ ∀ i, γ u (c₁ i) = C₀ i u)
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
      PotentialsAt D a₂ hb (anchorPair P rf V) (η ∘ χ))
    (dim : ∀ z, Z.Z.bar.π.rdim z = 1)
    (motion : Motion (Near.time Z.C) Q U.full.axis.y.val)
    (restrict : ∀ᶠ ε : ℝ in 𝓕, (γ ((ε:ℂ)^2)).comp r₀ = J.eval (y₁ ε))
    (upper : ∀ i ∈ (Sum.inl '' tall : Set (I₀ ⊕ G)),
        ∀ᶠ ε in 𝓕, (os) i ε ∈ H₁.flag (y₁ ε) 1)
    (spans : Submodule.span ℂ (range (fun i => σ ∘ v i)) = ⊤ ∧
        (Q₁.fiber ξ).F 1 =
          Submodule.span ℂ ((fun i => (Q₁.P ξ).val *ᵥ (σ ∘ v i)) '' tall))
    : R.Integrals (V := H₁) U θ M₁ a₀ y₁ origin Q₁ ξ (Sum.inl '' tall)
      os beamAnchor (W') := by
  have aa : a₂.hom = c₀.hom ≫ p := by rw [eq,hh,Category.assoc,matchBase]
  have ss : a₂.hom.rawMap F.m.s = c₀.hom.rawMap Z.m.s := by
    rw [eq,hh,Scheme.Hom.comp_rawMap,Scheme.Hom.comp_rawMap,RingHom.comp_apply,
      RingHom.comp_apply,matchS]
  rw [ss] at unit
  obtain ⟨V₁,V₂,pu,pv,cover,run,window⟩ :=
    R.choose_windows pc U origin motion p matchBase a₂ hb V cov c₀ aa b₃ sq
  refine R.assemble_entries (j₂ := j₂) U θ M₁ a₀ y₁ origin V₁ V₂ cc bb hξ w rev c₀ p matchBase
    matchS co S₀ e₁ hh a₂ eq hb v readv dim₀ unit window ?_ del anc dim motion
    upper spans pu pv cover run
  intro w₀ B'
  exact A.applies_over j₂ c₀ p₀ a₁ (Sp.pt σ) γ Q M₁ j₀ a₀ y₁ V₁ V₂ B'
    (fun hτ => B'.form.patch.cocycles hτ dim₁) along flip restrict diagram root coeffs dim₀ dim₁ unit Z.m.transverse.sr
    pu.isOpen pv.isOpen (fun _ h => pu.stable _ h) (fun _ h => pv.stable _ h) window

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.choose_entries







