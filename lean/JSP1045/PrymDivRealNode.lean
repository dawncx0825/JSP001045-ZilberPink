import JSP1045.PrymDivKitNode
import JSP1045.PrymDivJumps
import JSP1045.PrymDivViaPrime
/-! Fix the radii *after* fixing and measuring every column. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 365000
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


open Graph OAI.NumberTheory.Transcendence.Geo
open TopologicalSpace

variable {K₀ S : Type} [Field K₀] [CommRing S]
    {P : SNC K₀} {m : Sp K₀ ⟶ Sp T.A}
    {b : Cart m P.bar B.Z}
    {σ : K₀ →+* ℂ} (e : m.pt (Sp.pt σ) = T.seat x)
    {a : Sp K₀ ⟶ Sp Z.B.A} (c₀ : Cart a P.bar Z.Z.bar)
    (p : Z.Z.bar.X ⟶ F.Z.bar.X)
    (matchBase : k.hom = B.b.hom ≫ p)
    (matchS : k.hom.rawMap F.m.s = B.b.hom.rawMap Z.m.s)

    (hh : c₀.hom = b.hom ≫ B.b.hom)
    {W₁ W₂ : SchFT S} {b₀ : Sp S ⟶ Sp Z.C.Y.A}
    {j₂ : Cart b₀ W₁ A.curve} {p₀ : W₁ ⟶ W₂} {φ₀ : K₀ →+* S}
    {a₁ : Cart (Sp.map φ₀) W₂ P.bar}
    {β : ℂ → (Sp S).pt ℂ} {ι₁ : Type} [Fintype ι₁]
    {t₁ : S} {c₁ : ι₁ → S} {y' : W₁.X.Raw}

    {V : TopologicalSpace.Opens P.bar.X} {pair₀ : CechPair P (leftOpen P) V}
    {m₂ m₃ : (omega W₁).Raw}
    {col : LocalColumn P (c₀.hom.lineMap Z.m.L) (c₀.hom.rawMap Z.m.s)
      (leftOpen P) a₁ t₁ c₁ p₀ y' m₂ pair₀.l}
    {col' : LocalColumn P (c₀.hom.lineMap Z.m.L) (c₀.hom.rawMap Z.m.s)
      V a₁ t₁ c₁ p₀ y' m₃ pair₀.r}
    {δ δ₂ : ∀ ε : ℝ, (cochain ℂ (W₁.π.An (β ((ε:ℂ)^2)))).E 1}
    (axis : A.ColumnAxis j₂ c₀ p₀ a₁ (Sp.pt σ) β Q col V₁ δ)
    {z₀ : ∀ ε : ℝ, cohom ℂ (W₁.π.An (β ((ε:ℂ)^2))) 1}
    (f : ℝ → r → ℂ)
    (read : ∀ (G : Near.Vary.Loop A.totalTime A.curve.π.pt Q) h,
      M₁.AlongLoop a₀ G y₁ f h →
      AntiReading (Z := fun ε : ℝ => W₁.π.An (β ((ε:ℂ)^2)))
        (fun _ x => j₂.hom.pt x.val) z₀ G A.totalFlip
        (fun z => congrArg (Near.time Z.C) (A.same_base z)) A.same_base h)
    (cls : ∀ ε : ℝ, (cochain ℂ (W₁.π.An (β ((ε:ℂ)^2)))).cl (δ ε) = z₀ ε)


    (axis' : A.ColumnAxis j₂ c₀ p₀ a₁ (Sp.pt σ) β Q col' V₂ δ₂)
    (cls' : ∀ ε : ℝ, (cochain ℂ (W₁.π.An (β ((ε:ℂ)^2)))).cl (δ₂ ε) = z₀ ε)
    (step : Border (Z := fun ε : ℝ => W₁.π.An (β ((ε:ℂ)^2)))
      (fun _ z => j₂.hom.pt z.val) δ δ₂ V₁ V₂
        (crossingValue c₀ (A.D.p ≫ A.q) (Sp.pt σ) Z.m.s A.D.y pair₀.f))
local notation "gl" => (Central.glue D F.m.transverse.sr).an target
local notation "plus" => (Central.right D F.m.transverse.sr).an target
local notation "minus" => (Central.left D F.m.transverse.sr).an target
local notation "sh" => R.movingCenter U.full.center origin
local notation "home" => (b.ptHomeo e).trans (k.ptHomeo (q.toHom.seat x))
variable [PathConnectedSpace (F.Z.bar.pt (F.targetMap q x))]
    [Nonempty ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x))]
    [DiscreteTopology ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x))]
    [Finite ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x))]

include axis axis' matchBase matchS hh read cls cls' step in
theorem exact_values [Smooth W₁.π] [LogSch.DivisorFacts]
    (unit : ∀ z ∈ (leftOpen P ⊓ V : TopologicalSpace.Opens P.bar.X), IsUnit (c₀.hom.rawMap Z.m.s z))
    (window : ∀ z (y : P.bar.pt (Sp.pt σ)), (A.D.p ≫ A.q).pt z = c₀.hom.pt y.val →
      (z ∈ V₁ ↔ y.val.support ∈ leftOpen P) ∧ (z ∈ V₂ ↔ y.val.support ∈ V))
    {α₁ α₂ : P.bar.pt (Sp.pt σ) → ℂ} (dat : ExactData P pair₀ (Sp.pt σ) α₁ α₂)
    (χ : nodes₀ → ℂ)
    (out : ∀ i, α₁ ((home).symm (gl i)) = χ i ∧ α₂ ((home).symm (gl i)) = χ i) :
    ∀ᶠ kit in A.smallKits Q, R.NodeValues U M₁ a₀ y₁ origin kit V₁ V₂ f χ := by
  have sheet := R.moving_sheet U.full.center origin p matchBase matchS
  have proj (z : P.bar.pt (Sp.pt σ)) : ((home) z).val = p.pt (c₀.hom.pt z.val) := by
    change k.hom.pt (b.hom.pt z.val) = _
    rw [matchBase,hh,pt.pt_comp,pt.pt_comp]
  have inj : Injective view := fun _ _ h => (sh).injective (Subtype.ext h)
  obtain ⟨hr,hl⟩ := both_jumps c₀ (A.D.p ≫ A.q) (Sp.pt σ) dat unit window (home)
    (fun z => view (plus z)) (fun z => view (minus z))
    (R.moving_sides U.full.center origin b c₀ hh e)
    (R.moving_signs U.full.center origin matchS)

  refine R.node_values U M₁ a₀ y₁ origin V₁ V₂ _ δ z₀ f read
    (axis.cycle.mono fun ε h => ⟨h,cls ε⟩) _ δ₂
    (axis'.cycle.mono fun ε h => ⟨h,cls' ε⟩) step axis.stable axis'.stable χ
    (α₁ ∘ (home).symm) (α₂ ∘ (home).symm)
    (fun i => (out i).1) (fun i => (out i).2) hr hl ?_ ?_
  · exact axis.via_potential (home) p view sheet proj Z.m.transverse.sr inj dat.f α₁
      dat.left dat.dl dat.lv
  · exact axis'.via_potential (home) p view sheet proj Z.m.transverse.sr inj dat.g α₂
      dat.right dat.dr dat.rv

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.exact_values




