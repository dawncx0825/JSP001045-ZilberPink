import JSP1045.PrymNodeCatalogue
import JSP1045.PrymDivChoose
import JSP1045.PrymDivTables
import JSP1045.PrymDivSampling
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
    (cc : t.Comm u i (Central.glue E F.regular))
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

variable {D₂ : SchFT K₀} {j₁ : D₂ ⟶ P.U}
    {b₁ : Cart (Sp.map φ) D₂ D₁} {b₂ : Cart (Sp.map φ) P.U Y₀'}
    (bb : b₁.Comm b₂ j₁ i)
    (p : Z.Z.bar.X ⟶ F.Z.bar.X)
    (matchBase : k.hom = B.b.hom ≫ p)
    (matchS : k.hom.rawMap F.m.s = B.b.hom.rawMap Z.m.s)
    (j₀ : Cart (Sp.map r₀) W₁ W)
    {b : Cart (Sp.map (ψ.comp e₁.ψ)) P.bar B.Z}
    (hh : c₀.hom = b.hom ≫ B.b.hom)
    (a₂ : SnPair.Cart (Sp.map (ψ.comp (q.comp e₁).ψ)) P F.Z)
    (eq : a₂.bar.hom = b.hom ≫ k.hom)
    (A₀ : F.Anchors (q.comp e₁) a₂ D E (Fintype.card (Fin r) + 1))
    [Mixed] [Extraction] [LogFam.EvalFacts] [LogSch.DivisorFacts]
    [IsNoetherianRing S] [CharZero K₀]
    [Smooth Z.Z.bar.π] [Smooth W₁.π] [Smooth W₂.π] [IsProjective W₁.π]
    [Etale D₂.π] [IsProjective D₂.π] [IsAffine D₂.X] [IsAffine P.U.X] [IsClosedImmersion j₁.hom]

open JSP1045.BettiFrame.Family
local notation "Yroot" => j₂.hom.rawMap A.D.y

include bb matchBase matchS hh eq A₀ in
theorem catalogue_core
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (rel : ∀ z, P.U.π.rdim z = 1)
    (dim : ∀ z, Z.Z.bar.π.rdim z = 1)
    (hsec : a₂.bar.hom.rawMap F.m.s = c₀.hom.rawMap Z.m.s)
    (co : b₂.hom ≫ u.hom = a₂.U.hom)
    (τ : K₀ →+* ℂ)
    (root : RootUniversal (a₁.hom.lineMap (c₀.hom.lineMap Z.m.L))
      (movingDisc (X := W₂) (P := P) t₁ c₁ a₁.hom (c₀.hom.rawMap Z.m.s)
        (c₀.hom.rawMap Z.m.h) (fun i => c₀.hom.rawMap (Z.W.w i))) p₀.hom (Yroot))
    (along : j₂.hom = j₀.hom ≫ a₀.hom)
    (flip : a₀.Comm a₀ j A.flip)
    (upper : ∀ {z : (Cell.single W₁).HN 1} {v : Fin r → S}, Measured j₀ z v M₁ → FromGlobal z →
       ∀ (a : ℝ → J.Mark) (t : ℝ → S →+* ℂ),
          (∀ᶠ ε in 𝓝[>] (0:ℝ), (t ε).comp r₀ = J.eval (a ε)) →
          ∀ᶠ ε in 𝓝[>] (0:ℝ), (H₁.P (a ε)).val *ᵥ (t ε ∘ v) ∈ H₁.flag (a ε) 1)
    (measure : MeasuresAnti j₀ H₁ M₁)
    (compat : Compatible (Cell.pair i)) {d₀ : Basis l H.A ((Cell.pair i).HN 1)}
    (frame : m₁.DefinesPeriodFrame d₀ Q₁) :
    ∃ (idx : Type) (_ : Fintype idx) (vv : idx → Fin r → S) (vv₀ : Fin r → S)
      (ww : idx → l → K₀) (tall : Set idx),
      R.Catalogue M₁ a₀ cc m₁ Q₁ φ c₀ j₂ p₀ a₁ t₁ c₁ e₁ ψ vv vv₀ ww tall r₀ := by
  have rs := Z.m.transverse.sr.pull c₀.hom
  have rh : (c₀.hom.lineMap Z.m.L ^ 2).Reg (c₀.hom.rawMap Z.m.h) := by
    simpa only [map_pow] using Z.m.transverse.hr.pull c₀.hom
  have rv (i) : (c₀.hom.lineMap Z.m.L ^ 2).Reg (c₀.hom.rawMap (Z.W.w i)) := by
    simpa only [map_pow] using (Z.W.gen.reg i).pull c₀.hom
  have bd := A₀.boundary
  have un := A₀.unit
  rw [hsec] at bd un
  have dim₁ := cover_rdim P a₁ t₁ c₁ p₀ _ root rel rs rh rv
  obtain ⟨idx,fi,I₁,z₁,v,read,spans,⟨S₀⟩⟩ :=
    tabulate P a₁ t₁ c₁ p₀ _ j₀ M₁ root rel rs rh rv bd A₀.cover un τ measure j₁
      A₀.hu A₀.hv A₀.huv (Cell.Along.isCart_pairCart bb) compat frame A₀.g A₀.rg A₀.rf
  refine ⟨idx ⊕ A₀.G,inferInstance,S₀.vectors,S₀.anchor.vector,doubled v A₀.G,Sum.inl '' I₁,?_⟩
  intro y₀ σ hσ x target ξ hξ w θ rev pc₀ ne dc fin dc' card E₀ f₀ U Q motion
    origin γ y₁ restrict diagram coeffs
  have pt : (Sp.map (ψ.comp e₁.ψ)).pt (Sp.pt σ) = T.seat x := by
    rw [Sp.map_pt,Sp.toRingHom_pt,← RingHom.comp_assoc,hσ]
    <;> rfl
  have hb : (Sp.map (ψ.comp (q.comp e₁).ψ)).pt (Sp.pt σ) = F.targetMap q x := by
    change (Sp.map ((ψ.comp e₁.ψ).comp q.ψ)).pt (Sp.pt σ) = _
    rw [Sp.map_comp,Scheme.pt.pt_comp,pt]
    exact q.toHom.seat x
  haveI : Finite ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap (q.comp e₁) y₀)) := fin
  obtain ⟨del,anc⟩ := A₀.values σ y₀ hσ hb card
  have proj : b₂.hom ≫ u.hom ≫ F.Z.j.hom = P.j.hom ≫ c₀.hom ≫ p := by
    rw [← Category.assoc,co, ← a₂.comm.eq,eq,hh,Category.assoc,matchBase]
  refine R.choose_entries U θ M₁ a₀ y₁ origin cc bb hξ w rev c₀ p matchBase matchS proj
    S₀ pt hh a₂.bar eq hb v read rel dim₁ pc a₂.U a₂.comm A₀.unit A₀.cov along flip diagram
    rfl coeffs del anc dim motion restrict ?_ (spans ξ σ w)
  intro i hi
  refine upper (S₀.get i).read ?_ y₁ (fun ε : ℝ => γ ((ε:ℂ)^2)) restrict
  obtain ⟨a,ha,rfl⟩ := hi
  exact S₀.hol a ha

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.catalogue_core





