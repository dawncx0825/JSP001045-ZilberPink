import JSP1045.PrymRelayMatched
import JSP1045.PrymRelayOpposite
import JSP1045.PrymRelayWitness

/-! A single mark with the paired Betti coordinates, both weight
tests, the arithmetic action at the origin, and the analytic probe. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT Function Set Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Central Near MarkedSmoothing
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
    {S U : Hall} {b : CurveInduction S} {o' : Hom U b.Y.H}
    {z' : o'.ψ b.t = 0} (u₀ : Pass U S) (j₀ : Pass S T)
    {R₁ : Coeff b.star.U.H n}
    {X' : SchFT b.star.U.A} {σ : X' ⟶ X'}
    (M₁ : AntiMarking X' σ R₁.toArithmeticSystem)
    (d : Hom b.Y.H A.C.Y.H) (v : Pass b.star.U.H A.C.star.U.H)
    (a : Cart (Sp.map v.ψ) X' (A.smoothing he).cov.curve)
    (time : d.ψ A.C.t = b.t) (comm : A.C.star.loc.comp v.toHom = d.comp b.star.loc)
    (base : d.comp o' = (A.narrow g).comp (j₀.comp u₀).toHom)
    (proj : b.x.comp o' = u₀.toHom)
    (s : U.Mark)
    (r' : MarkedRay b.star.U.H (Bank.basicEdge b o' z') (U.loc s).toRingHom)
local notation "dest" => Bank.directRay (b := A.C.toCurveInduction) (c := b)
  (A.narrow_zero he g) z' (j₀.comp u₀) d v time comm base r'
local notation "viewed" => A.open_observation he g u p R E₀ c M₀ ht (k := k)

include dim pc hc fr in
theorem sample
    (h : at_mark u₀ A he g p j₀ Q.toArithmeticSystem M₀ M₁ d v a time comm base proj viewed s r') :
    ∃ (C : Matrix m n ℚ) (P₀ : Matrix n n ℚ), Function.Bijective C.mulVec ∧
      (∀ x, M₀.pulledCoord v a (r'.lift 1) (C *ᵥ x) = (M₁.coord (r'.lift 1) x).val) ∧
      (R₁.tr _ _ r'.inertia).val = 1 + P₀.map ρ ∧
      C.map ρ * (1 + P₀.map ρ) = (B.tr _ _ (dest).inertia).val * C.map ρ ∧
      OpenFace.Matched c M₀ (openCoord u p E ht k ((j₀.comp u₀).lift s)) C dest R.face E₀ (A.faceMap.comp g.pt) P₀ ∧
      (∀ eq : s = U.zero, Bank.Relayed u₀
        (Bank.basicArc (b := b) (g := u₀) (x := U.loc U.zero) proj (eq ▸ r'))
        R₁.toArithmeticSystem ((Q.toArithmeticSystem.pull (p.comp j₀)).pull u₀) (fun x w => (viewed) ((j₀.comp u₀).lift s) dest (C.map ρ *ᵥ x) w)) ∧
      ∃ (q : ℕ) (I : Matrix n (Fin q) ℚ) (J : Matrix l (Fin q) ℚ),
        Graph.Certified R₁ (Bank.basicArc (b := b) (g := u₀) (x := U.loc s) proj r')
          (Q.pull ((p.comp j₀).comp u₀)) P₀ I J
          (overQ (fun x w => (viewed) ((j₀.comp u₀).lift s) dest (C.map ρ *ᵥ x) w)) := by
  obtain ⟨C,P₀,bij,coord,pos,hi,act⟩ := h
  let y := (j₀.comp u₀).lift s
  let ray := Bank.basicArc (b := b) (g := u₀) (x := U.loc s) proj r'
  have d₀ := face_dim (F := G) (compact_dim F.Z (face_dim (F := F) dim))
  have pc₀ := A.face_conn (F.completed_conn pc)
  have matched := OpenFace.matched (Z := A.smoothing he) (B := B) (x := T.loc y)
    (f₀ := A.faceMap.comp g.pt) (F := P) (o := A.narrow g) (Y := F.Z.U)
    (E := E) (hs := F.regular) (f := F.targetMap (u.comp p)) c hc M₀
    (openCoord u p E ht k y) C bij d₀ dest pc₀ R.face E₀ (A.narrow_face he g) P₀ hi
  have pos' : (R₁.tr _ _ ray.inertia).val = 1 + P₀.map ρ := by
    unfold ray
    rw [Bank.basic_inertia]
    exact pos
  refine ⟨C,P₀,bij,coord,pos,hi,matched,act,?_⟩
  exact Family.Landing.certify_match (F := F) (Z := A.smoothing he) (A := P)
    (H := B) (f₀ := A.faceMap.comp g.pt) (E₀ := E₀)
    u p R y c hc M₀ C bij dim d₀ pc₀ dest ht fr P₀ hi matched
    (X₀ := b) (s := s) R₁ ray (Q.pull ((p.comp j₀).comp u₀)) rfl pos'

end Star
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Star.sample
