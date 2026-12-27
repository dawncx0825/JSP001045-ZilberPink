import JSP1045.PrymNodeCalibrate
import JSP1045.PrymFilAxisTests
import JSP1045.PrymDivMeasureAnti
import JSP1045.PrymDivNodalMonodromy
import JSP1045.PrymDivCurveGrade
import JSP1045.PrymCollapseSlide
import JSP1045.PrymDivCoeffRing
import JSP1045.PrymStrongPlan
import JSP1045.MarkRealization


noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.FreeBase
open AlgebraicGeometry Filter _root_.Topology Function
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport AG
open JSP1045.Prym.Graph.Generic

open scoped unitInterval
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {H S : Hall} {α : Type} [Fintype α] {C : FreeBase (hallChart H) α} [Fintype C.ι]
    {x : C.Y.Pt} {T : Type} [CommRing T] (w : Pass H S)
    (d : T →+* C.Y.A) (q : ℂ × I → (Sp T).pt ℂ) (y : ℝ → C.star.U.H.Mark)
local notation "i" => C.star.loc.ψ.comp (C.x.ψ.comp w.ψ)

theorem FixedCoords.axial (h : C.FixedCoords) (hx : x C.t = 0)
    (inj : Injective (x.toRingHom.comp (C.x.ψ.comp w.ψ)))
    (proj : ∀ᶠ t in 𝓝 (0:ℂ), q (t,1) = Sp.pt ((Disk.axis C.toCurveInduction x t).toRingHom.comp d))
    (wet : ∀ᶠ ε in 𝓕, C.star.loc.pt (C.star.U.H.loc (y ε)) =
      Disk.axis C.toCurveInduction x ((ε:ℂ)^2)) :
    ∃ φ β, C.Calibrated w x d q y φ β := by
  obtain ⟨φ,β,eq,r⟩ := h.calibrate (q := fun t => q (t,1)) hx w.ψ d inj proj
  refine ⟨φ,β,eq,proj,wet,r.mono (fun _ m => ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.1⟩),?_⟩
  filter_upwards [Graph.squared_time.eventually r,wet] with ε m e
  obtain ⟨hm,s⟩ := m.2.2.2.2 (y ε) e
  rw [s]
  exact RingHom.ext (fun a => evaluate_incl i _ hm a)

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.FixedCoords.axial
end






/-! The coefficient ring on a principal open and its Prym frame. -/
noncomputable section
set_option maxHeartbeats 460000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Matrix Function SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems Geo
open OAI.AlgebraicGeometry.ZilberPink Coefficients Jacobi

namespace FreeBase
variable {S J : Hall} {α : Type} [Finite α] (B : FreeBase (hallChart J) α)

theorem coefficient_injective (w : Pass J S) (pw : w.Pointed)
    (init : Injective S.a.toRingHom) :
    Injective (B.star.loc.ψ.comp (B.x.ψ.comp w.ψ)) := by
  have wi : Injective w.ψ := by
    have q : S.a.toRingHom = J.a.toRingHom.comp w.ψ :=
      congrArg (fun z : S.Pt => z.toRingHom) pw.anchored.symm
    rw [q] at init
    exact fun _ _ e => init (congrArg J.a.toRingHom e)
  obtain ⟨j,hj,_⟩ := B.reach 1 one_ne_zero
  have xi : Injective B.x.ψ := by
    have q : j.ψ.comp B.x.ψ = RingHom.id _ := congrArg (fun z : Hom J J => z.ψ) hj
    intro x y h
    have e := congrArg j.ψ h
    change j.ψ.comp B.x.ψ x = j.ψ.comp B.x.ψ y at e
    rw [q] at e
    exact e
  exact B.star.inlet.principal.injective.comp (xi.comp wi)
end FreeBase

namespace MarkedSmoothing
variable {K : Hall} {X : SNC K.A} {I : Type} {z : I → (base (Sp K.A) ⟶ X.U)} {N k : ℕ}
    {Z Y : MarkedSmoothing X z N} {V : Coeff Y.C.star.U.H (Fin k)}

theorem Source.measures [Mixed] [LogFam.EvalFacts] (h : Z.Source Y V)
    {A : Type} [CommRing A] [IsRegularRing A] {φ : Y.C.star.U.A →+* A}
    {W : SchFT A} (b : Cart (Sp.map φ) W Y.cov.curve) :
    ∃ M₁ : AntiMarking Y.cov.curve Y.cov.flip V.toArithmeticSystem,
      Graph.FlagsAnti V M₁ ∧ Graph.MeasuresAnti b V M₁ := by
  have : Smooth Z.cov.curve.π := Z.cov.smooth
  have := Z.cov.proj_curve
  have : Smooth Y.cov.curve.π := Y.cov.smooth
  have := Y.cov.proj_curve
  obtain ⟨f,a,Q,_,ha,disp,real⟩ := h
  exact Graph.measure_anti b f a ha Z.cov.flip_sq disp real

theorem log_model [Betti.StiffGeometry] (hd : ∀ x, X.U.π.rdim x = 1)
    (c : Y.C.Centered) (good : V.Good)
    (mv : MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem) :
    Nonempty (Lattice.Chart.Model Y.C.toCurveInduction V) := by
  let F := Classical.choice (whole_cover Y.W Y.u Y.C Y.m.transverse)
  exact F.model (P := Y.cov) (V := V) (Y.bar_dim hd) mv c.1 good
end MarkedSmoothing
end JSP1045.Prym

#print axioms JSP1045.Prym.FreeBase.coefficient_injective
#print axioms JSP1045.Prym.MarkedSmoothing.Source.measures
#print axioms JSP1045.Prym.MarkedSmoothing.log_model
end





/-! The geometric period calculations needed on a fixed axis. The one
marking obtained by the measure formula is used for all source columns. -/
noncomputable section
set_option maxHeartbeats 590000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients Jacobi Tangent FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence Betti
open Filter _root_.Topology
open HallTile BettiFrame BettiFrame.Family Central

open Graph.Generic

def ScalarPlan [Current] [StiffGeometry] (N : ℕ) : Prop :=
  ∀ {H K J T S V : Hall} {I : Type} [Finite I] [Nontrivial I] {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J}
    (A : Star G e) (he : e.Principal) (g : Pass T A.S) (u : Pass J F.a.J)
    (p : Pass T J) (j₀ : Pass S T) (a : Pass S H)
    {d : ℕ} (W : Panel 2 H (Fin d))
    (E : F.Split) {Y : SNC J.A} {D : SchFT J.A} {i : D ⟶ Y.U}
    {r : Cart (Sp.map u.ψ) Y.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {l : ℕ} (Q : Panel 2 J (Fin l))
    (k : Marking J (Fin l) (Cell.pair i) 1)
    (b : Basis (Fin l) J.A ((Cell.pair i).HN 1))
    (π : (Q.pull (p.comp j₀)).Map (W.pull a))

    {D₀ : F.CompleteSplit}
    {P : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    {D' : (A.smoothing he).CompactSplit}
    {Y₀ : P.Face (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ}
    {j : Cart (Sp.map (u.comp p).ψ) Y₀.Z F.Z.bar}
    {o : Common j D₀ F.m.transverse.sr Y₀.E ((A.smoothing he).m.transverse.sr.pull Y₀.b.hom)}
    (R : F.Landing D₀ E (A.smoothing he) P (A.narrow g) (u.comp p) Y₀ j o)
    (E₀ : (A.smoothing he).Split)
    (c : SFT.Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve P.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip P.flip)
    (root : c.hom.rawMap P.D.y = (A.smoothing he).cov.D.y)
    (projection : c.hom ≫ P.D.p ≫ P.q = (A.smoothing he).cov.D.p ≫ (A.smoothing he).cov.q)
    (aligned : j.hom = Y₀.b.hom ≫ (G.liftBar e).hom ≫ G.b.bar.hom)
    (line : j.hom.lineMap F.m.L = Y₀.b.hom.lineMap (A.smoothing he).m.L)
    (sectionEq : j.hom.rawMap F.m.s = Y₀.b.hom.rawMap (A.smoothing he).m.s)
    {m : ℕ} {B : ArithmeticSystem 2 A.C.star.U.H (Fin m)}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    {I' : Type} {X' : SNC S.A} {z' : I' → (base (Sp S.A) ⟶ X'.U)}
    (Z₁ Y₁ : MarkedSmoothing X' z' N) {k₁ : ℕ}
    (V₁ : Coeff Y₁.C.star.U.H (Fin k₁)),
    W.Sound → W.Integral → W.BettiIntegral → Moderate W.P → IsAffineHom X.U.π →
    (∀ x, X.U.π.rdim x = 1) → PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))) →
    M'.m = forgetMarks F.m → G.b.bar.hom.lineMap M'.m.L = G.m.L →
    (e.comp A.p).comp g = G.a.zero.comp (u.comp p) →
    u.Pointed → p.Pointed → p.Principal → j₀.Pointed →
    (∀ i, (u.comp (p.comp j₀)).ψ (F.a.coord i) = 0) →
    Function.Injective K.a.toRingHom → Function.Injective z → DenseFinite a → a.Pointed →
    Function.Injective S.a.toRingHom → π.Epi → Nontrivial (D.pt (J.seat J.a)) →
    k.Lattice → k.DefinesPeriodFrame b Q → Q.Sound → Q.Integral → Q.BettiIntegral →
    (∀ x, X'.U.π.rdim x = 1) → PathConnectedSpace (X'.U.pt (S.seat (S.loc S.zero))) →
    Y₁.StrongAt A.C ((A.narrow g).comp j₀.toHom)
      (A.smoothing he).cov.curve (A.smoothing he).cov.flip →
    Y₁.C.Centered → Y₁.C.FixedCoords → V₁.Good → V₁.w = 1 →
    MinusAction Y₁.C.star.U.H Y₁.cov.curve Y₁.cov.flip V₁.toArithmeticSystem →
    Z₁.Source Y₁ V₁ → (Y₁.coupled V₁).Good → (Y₁.coupled V₁).w = 0 →
    (∀ {U : Hall} (f : Pass U T) v, A.returned he g p f Q.toArithmeticSystem B v
       (A.open_observation he g u p R E₀ c M₀ ht (k := k) _ v)) →
    (∀ {U : Hall} (f : Pass U T) (v : A.sourceRay he g (f.lift U.zero)),
      ∀ᶠ q in 𝓝 (1 : U.Anchor), ∃ t : ℚ_[2],
        (B.tr _ _ (v.up v (f.sendLift U.zero U.zero q))).val *
          ((B.tr _ _ v.inertia)⁻¹.val - 1) =
          t • ((B.tr _ _ v.inertia)⁻¹.val - 1)) →

    ∀ (w : Pass Y₁.J S) (d : Hom Y₁.C.Y.H A.C.Y.H) (v : Pass Y₁.C.star.U.H A.C.star.U.H)
      (a : Cart (Sp.map v.ψ) Y₁.cov.curve (A.smoothing he).cov.curve),
      w.Principal → w.Pointed → a.Comm a Y₁.cov.flip (A.smoothing he).cov.flip →
      ∀ (time : d.ψ A.C.t = Y₁.C.t)
        (comm : A.C.star.loc.comp v.toHom = d.comp Y₁.C.star.loc),
      A.C.x.comp d = (A.C.x.comp ((A.narrow g).comp j₀.toHom)).comp (w.toHom.comp Y₁.C.x) →
      (∀ {L : Hall} (i : Hom L Y₁.C.Y.H), i.ψ Y₁.C.t = 0 →
        d.comp i = (((A.narrow g).comp j₀.toHom).comp w.toHom).comp (Y₁.C.x.comp i)) →

      letI := Fintype.ofFinite Y₁.C.ι
      let ι := Y₁.C.star.loc.ψ.comp (Y₁.C.x.ψ.comp w.ψ)
      Function.Injective ι →
      (∀ {W' : SchFT (Rx ι)} (b' : Cart (Sp.map (incl ι)) W' Y₁.cov.curve),
        ∃ M₁ : AntiMarking Y₁.cov.curve Y₁.cov.flip V₁.toArithmeticSystem,
          Graph.FlagsAnti V₁ M₁ ∧ Graph.MeasuresAnti b' V₁ M₁) →
      ∀ model : Lattice.Chart.Model Y₁.C.toCurveInduction V₁,
      ∃ (M₁ : AntiMarking Y₁.cov.curve Y₁.cov.flip V₁.toArithmeticSystem)
        (idx : Type) (_ : Fintype idx) (vv : idx → Fin k₁ → Rx ι) (vv₀ : Fin k₁ → Rx ι)
        (ww : idx → Fin l → FractionRing S.A) (tall : Set idx),
        ∀ (L : LogChange Y₁.C V₁ model) (o' : Hom L.J Y₁.C.Y.H), L.Focus o' →
          A.AxisTests he g u p R E₀ c ht (k := k) (o' := o') j₀ w M₁ d v a vv vv₀ ww tall Q

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.ScalarPlan
end
