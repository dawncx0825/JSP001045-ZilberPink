import JSP1045.PrymDivKitOpen
import JSP1045.PrymDivPathSheet
import JSP1045.PrymDivSheet
import JSP1045.PrymNodeColumnOpen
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
local notation "view" => (fun z => (R.movingCenter U.full.center origin (R.j.an target z)).val)
local notation "clockEq" => (fun z => congrArg (Near.time Z.C) (A.same_base z))
local notation "Y₀" => (F.openTotal E).pt target
set_option quotPrecheck false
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
    {β : ℂ → (Sp S).pt ℂ} {ι₁ : Type} [Fintype ι₁]
    {t₁ : S} {c₁ : ι₁ → S} {y' : W₁.X.Raw}
    {m₂ : (omega W₁).Raw} {l₀ : (logOmega P).Raw}

    {col : LocalColumn P (c₀.hom.lineMap Z.m.L) (c₀.hom.rawMap Z.m.s)
      (leftOpen P) a₁ t₁ c₁ p₀ y' m₂ l₀}
    {δ : ∀ ε : ℝ, (cochain ℂ (W₁.π.An (β ((ε:ℂ)^2)))).E 1}
    (axis : A.ColumnAxis j₂ c₀ p₀ a₁ (Sp.pt σ) β Q col V₁ δ)
    {z₀ : ∀ ε : ℝ, cohom ℂ (W₁.π.An (β ((ε:ℂ)^2))) 1}
    (f : ℝ → r → ℂ)
    (read : ∀ (G : Near.Vary.Loop A.totalTime A.curve.π.pt Q) h,
      M₁.AlongLoop a₀ G y₁ f h →
      AntiReading (Z := fun ε : ℝ => W₁.π.An (β ((ε:ℂ)^2)))
        (fun _ x => j₂.hom.pt x.val) z₀ G A.totalFlip
        (fun z => congrArg (Near.time Z.C) (A.same_base z)) A.same_base h)
    (cls : ∀ ε : ℝ, (cochain ℂ (W₁.π.An (β ((ε:ℂ)^2)))).cl (δ ε) = z₀ ε)

include axis rev w origin matchBase matchS co read cls in
theorem retained_values [Smooth W₁.π] [LogSch.DivisorFacts] [Geo.Comparison] [Etale D₂.π]
    [DiscreteTopology ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap q x))]
    (dim : ∀ z, P.U.π.rdim z = 1)
    (reg : (logOmega P).RegOn (leftOpen P) l₀) {v₀ : l → K₀}
    (targetRead : ReadsTarget (Cell.Along.pairCart _ _ _ _ bb) m₁ Q₁
      (pairForm j₁ 1 (onOpen P reg) 0) v₀) :
    ∀ᶠ kit in A.smallKits Q, R.OpenValues U θ M₁ a₀ y₁ kit V₁ f
      ((Q₁.P ξ).val *ᵥ (σ ∘ ((2:K₀) • v₀))) := by
  obtain ⟨b,b',hb,hb',loc,sides,row⟩ :=
    representative E F.regular cc bb hξ w θ rev dim reg targetRead
  refine R.open_values U θ M₁ a₀ y₁ origin V₁ _ δ z₀ f _ read
    (axis.cycle.mono fun ε h => ⟨h,cls ε⟩) b' hb' ?_ row
  let g := (b₂.ptHomeo w).trans (u.ptHomeo hξ)
  have sh := (R.retained_sheet U.full.center origin p matchBase matchS).comp (⟨g,g.continuous⟩ : C(P.U.pt (Sp.pt σ),F.Z.U.pt target))

  have project (z : P.U.pt (Sp.pt σ)) :
      F.Z.j.hom.pt (g z).val = p.pt (c₀.hom.pt (P.j.hom.pt z.val)) := by
    change F.Z.j.hom.pt (u.hom.pt (b₂.hom.pt z.val)) = _
    rw [← pt.pt_comp,← pt.pt_comp,co,pt.pt_comp,pt.pt_comp]
  have inj : Injective view := by
    letI := R.immersion
    intro z z' he
    apply Subtype.ext
    apply R.j.hom.pt_injective
    exact congrArg Subtype.val ((R.movingCenter U.full.center origin).injective (Subtype.ext he))
  exact (axis.seen_open Z.m.transverse.sr (fun _ h => h) sh project
    sides hb loc hb' inj).eventual

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.retained_values






