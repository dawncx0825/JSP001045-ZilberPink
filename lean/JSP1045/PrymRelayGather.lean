import JSP1045.PrymRelayTests
noncomputable section
set_option maxHeartbeats 110000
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

include dim pc hc fr in
theorem collect_tests
    (atAll : ∀ (s : L.J.Mark)
      (r' : MarkedRay b.star.U.H (Bank.basicEdge b.toCurveInduction o' focus.2.1) (L.J.loc s).toRingHom),
      at_mark (b := b.toCurveInduction) L.u A he g p j₀ Q.toArithmeticSystem M₀ M₁
        d v a time comm base focus.1 viewed s r')
    (tests : A.AnalyticTests he g u p R E₀ c M₀ ht (k := k) focus j₀ M₁ d v a time comm base D₀ D₁' Q) :
    L.Collection focus Q (p.comp j₀) D₀ D₁' := by
  intro s hs
  letI := Fintype.ofFinite b.ι
  obtain ⟨r',hr'⟩ := Bank.axial (b := b.toCurveInduction) o' focus.2.1 (L.J.loc s)
  let vals := A.sample (F := F) (G := G) (b := b.toCurveInduction) (R₁ := R₁)
    he g u p dim pc R E₀ c hc M₀ ht fr L.u j₀ M₁ d v a time comm base focus.1 s r' (atAll s r')
  let C := vals.choose
  let P₀ := vals.choose_spec.choose
  have dat := vals.choose_spec.choose_spec
  have certs := dat.2.2.2.2.2.2
  let q := certs.choose
  let i := certs.choose_spec.choose
  let j := certs.choose_spec.choose_spec.choose
  have cert := certs.choose_spec.choose_spec.choose_spec
  have out := tests s hs r' hr' C P₀ dat.1 dat.2.1 dat.2.2.1 dat.2.2.2.1 dat.2.2.2.2.1
    q i j cert
  let dest := Bank.directRay (b := A.C.toCurveInduction) (c := b.toCurveInduction)
    (A.narrow_zero he g) focus.2.1 (j₀.comp L.u) d v time comm base r'
  let G' := fun x w => (viewed) ((j₀.comp L.u).lift s) dest (C.map ρ *ᵥ x) w
  exact ⟨r',G',P₀,q,i,j,cert,out.1,dat.2.2.2.2.1.2.1,
    fun e => ⟨dat.2.2.2.2.2.1 e,out.2 e⟩⟩

end Star
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Star.collect_tests
