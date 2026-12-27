import JSP1045.PrymFilCompact
import JSP1045.PrymOpenAnchor

/-! Arithmetic scalarity for every specialization of the larger
family, in coordinates of the smaller face. -/
noncomputable section
set_option maxHeartbeats 610000
namespace JSP1045.Prym.NodeOrbit
open Filter _root_.Topology AlgebraicGeometry CategoryTheory SFT Function Set Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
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
    (s : T.Mark)
    (Q₀ : G.Split)
    {W₀ : SNC V.A} {D₀ : SchFT V.A} {u₀ : D₀ ⟶ W₀.U}
    {r₀ : Cart (Sp.map e.ψ) W₀.U G.Z.U}
    {t₀ : Cart (Sp.map e.ψ) D₀ (nodes (X := G.Z.U) Q₀ G.regular)}
    (ht₀ : t₀.Comm r₀ u₀ (glue Q₀ G.regular))
    {P₀ : ArithmeticSystem 2 V n} {l₀ : Marking V n (Cell.pair u₀) 1}
    (fr₀ : l₀.DefinesArithmeticTransport P₀)

    {W : SNC J.A} {D₁ : SchFT J.A} {i : D₁ ⟶ W.U}
    {r : Cart (Sp.map u.ψ) W.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D₁ (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {Q : ArithmeticSystem 2 J l} {k : Marking J l (Cell.pair i) 1}
    (fr : k.DefinesArithmeticTransport Q)
    (sc₀ : Scalars L₂ (sailAction P₀ (A.p.lift A.s)))
    (pu : u.Pointed) (nt : Nontrivial (D₁.pt (J.seat J.a)))
    {U : Hall} (f : Pass U T) (v : A.sourceRay he g (f.lift U.zero))

include dim pc R E₀ M₀ hc ht₀ fr₀ ht sc₀ pu nt k in
theorem outer_scalar :
    ∀ᶠ q in 𝓝 (1 : U.Anchor), ∃ t : L₂,
      (B.tr _ _ (v.up v (f.sendLift U.zero U.zero q))).val *
        ((B.tr _ _ v.inertia)⁻¹.val - 1) =
        t • ((B.tr _ _ v.inertia)⁻¹.val - 1) := by
  let s := T.zero
  have d := compact_dim F.Z (face_dim (F := F) dim)
  obtain ⟨et,pr,_,_⟩ := G.pull_geometry d Q₀ e r₀ u₀ t₀ ht₀
  obtain ⟨et',pr',_,_⟩ := F.pull_geometry dim E u r i t ht
  have nt' := F.nodes_at dim E u t pu nt ((u.comp p).pt (T.loc s))
  let θ := openCoord u p E ht k
  obtain ⟨a,l,I,d',γ,b,D₂,β,h,graph,data⟩ :=
    A.small_data he g (u.comp p) dim pc R E₀ c hc M₀ s (θ s) Q₀ ht₀ fr₀ nt'
  have sc := A.compact_scalar B g (A.pushRay he g b) sc₀ h fr₀ graph data.var f (A.pushRay he g v)
  filter_upwards [sc] with q hq
  have e := OpenFace.push_up (Z := A.smoothing he) (o₀ := A.o)
    g rfl A.zero v v (f.sendLift U.zero U.zero q)
  change (A.pushRay he g v).up (A.pushRay he g v) _ = _ at e
  unfold residue at hq
  rw [e,A.pushed_inertia] at hq
  exact hq

end Star
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Star.outer_scalar
