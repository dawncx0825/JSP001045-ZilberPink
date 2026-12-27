import JSP1045.PrymFilSamples
import JSP1045.PrymFilAnchors
import JSP1045.PrymNearOpenMark
import JSP1045.PrymRelayAxial
import JSP1045.PrymFilBound
import JSP1045.PrymDivRayObserve
import JSP1045.PrymRelayTests











/-! A fixed de Rham column supplies the unit after a change of logarithmic
frame. Only the distinguished marking needs arithmetic control of the
second projection. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory SFT Matrix Filter Function _root_.Topology
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open MarkedSmoothing Central Near HallTile Lattice.Chart Tangent Graph

variable {K T J : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    (u : Pass J F.a.J) (p : Pass T J) (E : F.Split)
    (dim : ∀ x, X.U.π.rdim x = 1)
    {Y : SNC J.A} {D : SchFT J.A} {i : D ⟶ Y.U}
    {r : Cart (Sp.map u.ψ) Y.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {l n : Type} [Fintype l] [DecidableEq l] [Fintype n] [DecidableEq n]
    {Q : Panel 2 J l} {k : Marking J l (Cell.pair i) 1}
    {B : Module.Basis l J.A ((Cell.pair i).HN 1)} (fr : k.DefinesPeriodFrame B Q)
    {S : Hall} {α : Type} [Fintype α] {b : FreeBase (hallChart S) α}
    {V : Coeff b.star.U.H n} {R : Model b.toCurveInduction V}
    {L : LogChange b V R} {o : Hom L.J b.Y.H} (focus : L.Focus o)
    (j : Pass S T)
    (a : MarkedRay b.star.U.H (Bank.basicEdge b.toCurveInduction o focus.2.1)
      (L.J.loc L.J.zero).toRingHom)
    (P : Matrix n n ℚ) (G : (n → ℚ) → (l → ℚ) → Prop)

include dim fr in
theorem unit_samples [Current] (pr : ProjectiveAt a V P) (v : n → L.J.A)
    (point : ∃ x w, AtUnit R (Bank.basicArc (b := b.toCurveInduction) focus.1 a) v P x ∧
      x ≠ 0 ∧ x ∈ P.mulVecLin.range ∧ G x w ∧ w ≠ 0 ∧
      forgetB _ ℚ 1 (glue E F.regular)
        (openCoord u p E ht k ((j.comp L.u).lift L.J.zero) w) = 0)
    (generic : ∀ s : L.J.Mark, Injective (L.J.eval s) →
      ∀ c : MarkedRay b.star.U.H (Bank.basicEdge b.toCurveInduction o focus.2.1)
        (L.J.loc s).toRingHom, Bank.Axial (b := b.toCurveInduction) (x := L.J.loc s) c →
      ∃ N y, AtUnit R (Bank.basicArc (b := b.toCurveInduction) focus.1 c) v N y) :
    L.UnitSamples focus Q (p.comp j) a P G := by
  obtain ⟨x,w,ev,nz,im,hit,nw,h⟩ := point
  obtain ⟨et,prj,_,_⟩ := F.pull_geometry dim E u r i t ht
  have fw := (open_forget u p E ht (l := k) ((j.comp L.u).lift L.J.zero) w).mp h
  refine ⟨pr,v,x,w,ev,nz,im,hit,nw,?_,?_⟩
  · exact graph_fixed fr.toDefinesRail.toDefinesArithmeticTransport _ w fw ((p.comp j).comp L.u)
  intro s hs
  letI := Fintype.ofFinite b.ι
  obtain ⟨c,ax⟩ := Bank.axial (b := b.toCurveInduction) o focus.2.1 (L.J.loc s)
  exact ⟨c,generic s hs c ax⟩

include dim fr in
theorem unit_at_zero [Current] (v : n → L.J.A)
    (s : L.J.Mark) (b₀ : MarkedRay b.star.U.H (Bank.basicEdge b.toCurveInduction o focus.2.1)
      (L.J.loc s).toRingHom)
    (sc : ∀ a₀ : MarkedRay b.star.U.H (Bank.basicEdge b.toCurveInduction o focus.2.1)
      (L.J.loc L.J.zero).toRingHom, P * P = 0 →
      (V.tr _ _ a₀.inertia).val = 1 + P.map (algebraMap ℚ ℚ_[2]) → ProjectiveAt a₀ V P)
    (tr : (V.tr _ _ b₀.inertia).val = 1 + P.map (algebraMap ℚ ℚ_[2]))
    (point : ∃ x w, AtUnit R (Bank.basicArc (b := b.toCurveInduction) focus.1 b₀) v P x ∧
      x ≠ 0 ∧ x ∈ P.mulVecLin.range ∧ G x w ∧ w ≠ 0 ∧
      forgetB _ ℚ 1 (glue E F.regular)
        (openCoord u p E ht k ((j.comp L.u).lift s) w) = 0)
    (generic : ∀ s : L.J.Mark, Injective (L.J.eval s) →
      ∀ c : MarkedRay b.star.U.H (Bank.basicEdge b.toCurveInduction o focus.2.1)
        (L.J.loc s).toRingHom, Bank.Axial (b := b.toCurveInduction) (x := L.J.loc s) c →
      ∃ N y, AtUnit R (Bank.basicArc (b := b.toCurveInduction) focus.1 c) v N y) :
    ∀ h : s = L.J.zero, L.UnitSamples focus Q (p.comp j) (h ▸ b₀) P G := by
  intro h
  subst s
  exact unit_samples u p E dim ht fr focus j b₀ P G
    (sc b₀ point.choose_spec.choose_spec.1.1 tr) v point generic

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.unit_samples
end




/-! From a normalized de Rham column and the limiting cycle readings
to a rational graph vector in the image of the inertia logarithm. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Graph
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection Disk Disk.Coordinates
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {n : Type} [Fintype n] [DecidableEq n] [Current]
    {S T : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom T b.Y.H} {s : T.Mark} {zero : o.ψ b.t = 0}
    {V : Coeff (H b) n} (R : Model b V) (a : Bank.Arc b o zero (T.loc s))

theorem unit_column (good : V.Good) (nz : o.pt (T.loc s) R.L.a ≠ 0)
    (P : Matrix n n ℚ) (sq : P * P = 0)
    (tr : (V.tr _ _ a.inertia).val = 1 + P.map ρ)
    (ax : ∀ᶠ i in 𝓝[>] (0:I),
      wet b (a.lift i) = axis b (o.pt (T.loc s)) (Puiseux.q (a.ray.z i)))
    {u : n → b.Y.A} {d : b.Y.A} (v : n → T.A)
    (pick : ∀ i c, Tendsto (fun w => axis b (o.pt (T.loc s)) w (u i) /
        axis b (o.pt (T.loc s)) w d) (𝓝[≠] 0) (𝓝 c) → T.eval s (v i) = c)
    {j : ℝ → I} (hj : Tendsto j 𝓕 (𝓝[>] (0:I)))
    (log : ∀ᶠ ε in 𝓕, a.ray.z (j ε) = Bank.radial (ε^2))
    (f : ℝ → n → ℂ)
    (eval : ∀ᶠ ε in 𝓕, R.period (a.lift (j ε)) *ᵥ
      ratios b (o.pt (T.loc s)) u d ((ε:ℂ)^2) = f ε)
    (slow : ∀ i, Neck.Slow (fun ε => f ε i))
    {l : Type} (rel : (n → ℚ) → (l → ℚ) → Prop) (fixed : (l → ℚ) → Prop)
    (rows : ∀ y : n → ℂ,
      Tendsto (fun ε => f ε + Bank.radial (ε^2) • (P.map η *ᵥ f ε)) 𝓕 (𝓝 y) →
      (∀ i, ∃ h : ℂ → ℂ, MeromorphicAt h 0 ∧ ∀ᶠ ε : ℝ in 𝓕,
        (P.map η *ᵥ f ε) i = h ((ε:ℂ)^2)) →
      ∃ (x : n → ℚ) (w : l → ℚ), y = η ∘ x ∧ x ≠ 0 ∧ P *ᵥ x = 0 ∧
        x ∈ P.mulVecLin.range ∧ rel x w ∧ w ≠ 0 ∧ fixed w) :
    ∃ (x : n → ℚ) (w : l → ℚ), AtUnit R a v P x ∧ x ≠ 0 ∧
      x ∈ P.mulVecLin.range ∧ rel x w ∧ w ≠ 0 ∧ fixed w := by
  have t : o.pt (T.loc s) b.t = 0 := by
    change T.loc s (o.ψ b.t) = 0
    rw [zero,map_zero]
  obtain ⟨N,C,nil,lim,_⟩ := R.straight_period a.approach good t nz ax
  have wave := (observed R a good nz P sq tr lim nil (u := u) (d := d)
    (T.eval s ∘ v) pick hj log f eval slow).1
  have mer := meromorphic_axis R a (v := T.eval s ∘ v) good nz P sq tr ax hj log f eval
  obtain ⟨x,w,h,hx,k,e⟩ := rows _ wave mer
  exact ⟨x,w,⟨sq,tr,k,N,C,nil,lim,h⟩,hx,e⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.unit_column
end



/-! Reduction to period tests at a single generic marking, using the same unit column throughout. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT Function Set Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Central Near MarkedSmoothing HallTile Lattice.Chart
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable {K T V J : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (u : Pass J F.a.J) (p : Pass T J)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))

namespace Star
variable [Current] [StiffGeometry]

variable {E : F.Split} {D : F.CompleteSplit}
    {P : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    {D' : (A.smoothing he).CompactSplit}
    {Y : P.Face (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ}
    {j : Cart (Sp.map (u.comp p).ψ) Y.Z F.Z.bar}
    {o : Common j D F.m.transverse.sr Y.E ((A.smoothing he).m.transverse.sr.pull Y.b.hom)}
    (R : F.Landing D E (A.smoothing he) P (A.narrow g) (u.comp p) Y j o)
    (E₀ : (A.smoothing he).Split)
    (c : SFT.Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve P.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip P.flip)
    {m n l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] 
    {B : ArithmeticSystem 2 A.C.star.U.H m}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    {W : SNC J.A} {D₁ : SchFT J.A} {i : D₁ ⟶ W.U}
    {r : Cart (Sp.map u.ψ) W.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D₁ (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {Q : Panel 2 J l} {k : Marking J l (Cell.pair i) 1}

    {dQ : Module.Basis l J.A ((Cell.pair i).HN 1)}
    (fr : k.DefinesPeriodFrame dQ Q)
    {S : Hall} {α : Type} [Fintype α] {b : FreeBase (hallChart S) α}
    {R₁ : Coeff b.star.U.H n} {model : Model b.toCurveInduction R₁}
    {L : LogChange b R₁ model} {o' : Hom L.J b.Y.H} (focus : L.Focus o')
    (j₀ : Pass S T)
    {X' : SchFT b.star.U.A} {σ : X' ⟶ X'}
    (M₁ : AntiMarking X' σ R₁.toArithmeticSystem)
    (d : Hom b.Y.H A.C.Y.H) (v : Pass b.star.U.H A.C.star.U.H)
    (a : Cart (Sp.map v.ψ) X' (A.smoothing he).cov.curve)
    (time : d.ψ A.C.t = b.t) (comm : A.C.star.loc.comp v.toHom = d.comp b.star.loc)
    (base : d.comp o' = (A.narrow g).comp (j₀.comp L.u).toHom)
    {d₀ : Type} [Fintype d₀] (D₀ : Matrix n d₀ L.J.A) (D₁' : Matrix l d₀ L.J.A)

local notation "viewed" => A.open_observation he g u p R E₀ c M₀ ht (k := k)

def ColumnTests (Q : Panel 2 J l) (w₀ : n → L.J.A) : Prop :=
  ∀ s : L.J.Mark, Function.Injective (L.J.eval s) →
  ∀ (r' : MarkedRay b.star.U.H (Bank.basicEdge b.toCurveInduction o' focus.2.1) (L.J.loc s).toRingHom),
    Bank.Axial (b := b.toCurveInduction) (x := L.J.loc s) r' →
  let dest := Bank.directRay (b := A.C.toCurveInduction) (c := b.toCurveInduction)
    (A.narrow_zero he g) focus.2.1 (j₀.comp L.u) d v time comm base r'
  ∀ (C : Matrix m n ℚ) (P₀ : Matrix n n ℚ), Function.Bijective C.mulVec →
    (∀ x, M₀.pulledCoord v a (r'.lift 1) (C *ᵥ x) = (M₁.coord (r'.lift 1) x).val) →
    (R₁.tr _ _ r'.inertia).val = 1 + P₀.map ρ →
    C.map ρ * (1 + P₀.map ρ) = (B.tr _ _ dest.inertia).val * C.map ρ →
    OpenFace.Matched c M₀ (openCoord u p E ht k ((j₀.comp L.u).lift s)) C dest R.face E₀ (A.faceMap.comp g.pt) P₀ →
    let H := overQ (fun x w => (viewed) ((j₀.comp L.u).lift s) dest (C.map ρ *ᵥ x) w)
    (∃ x w, Graph.AtUnit model (Bank.basicArc focus.1 r') w₀ P₀ x ∧
      x ≠ 0 ∧ x ∈ P₀.mulVecLin.range ∧ H x w ∧ w ≠ 0 ∧
      forgetB _ ℚ 1 (glue E F.regular)
        (openCoord u p E ht k ((j₀.comp L.u).lift s) w) = 0) ∧
    ∀ (q : ℕ) (I : Matrix n (Fin q) ℚ) (J : Matrix l (Fin q) ℚ),
      Graph.Certified R₁ (Bank.basicArc focus.1 r') (Q.pull ((p.comp j₀).comp L.u)) P₀ I J H →
      Graph.Sketch model (Bank.basicArc focus.1 r') (Q.pull ((p.comp j₀).comp L.u)) D₀ D₁' I J

end Star
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Star.ColumnTests
end
