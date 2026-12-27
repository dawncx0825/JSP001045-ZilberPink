import JSP1045.PrymRelayExact
import JSP1045.PrymGraphRankAt
import JSP1045.PrymFilChart

/-! Exact weights and shear in the actual open comparison. -/
noncomputable section
set_option maxHeartbeats 1060000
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


variable [Current] [StiffGeometry]
    {m l r : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l] [Fintype r]
    {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    {H : ArithmeticSystem 2 Z.C.star.U.H m}
    (v : SFT.Cart (Sp.map Z.C.star.loc.ψ) Z.cov.curve A.curve)
    (hv : v.Comm v Z.cov.flip A.flip)
    (M₀ : AntiMarking Z.cov.curve Z.cov.flip H)
    (U : R.face.Probe E₀ f₀ x)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)
    (D₀ : Matrix m r ℚ) (bij : Function.Bijective D₀.mulVec)
    (dim : ∀ z, X.U.π.rdim z = 1)
    (d : ∀ z, Y.U.π.rdim z = 1) (pc : PathConnectedSpace (Y.U.pt (L.seat (L.loc L.zero))))
    {zero : o.ψ Z.C.t = 0} (b : AtRay Z.C o zero x)

local notation "ρ" => algebraMap ℚ ℚ_[2]

include U hv bij dim d pc in
theorem exact_weights [DecidableEq r] (P : Matrix r r ℚ)
    (hi : D₀.map ρ * (1 + P.map ρ) = (H.tr _ _ b.inertia).val * D₀.map ρ) :
    ∀ z w, overQ (OpenFace.coords v M₀ θ D₀ b R.face E₀ f₀) z w →
    let u := forgetB (F.targetMap q x) ℚ 1 (glue E F.regular) (θ w)

    overQ (OpenFace.coords v M₀ θ D₀ b R.face E₀ f₀) (P *ᵥ z) 0 ∧
    (z ∈ P.mulVecLin.range ↔ u = 0) ∧
    (P *ᵥ z = 0 ↔ u ∈ (pullB (F.targetMap q x) ℚ 1 (singleMap F.Z.j)).range) := by
  have := A.separated
  have := F.full_discrete D dim (F.targetMap q x)
  have nod := A.nodal U.full.axis.a (Z.bar_dim d)
  have sw := A.exchange_chart U.full.axis.a (Z.bar_dim d)
  have two := Z.two_at A U.full.axis.a d pc U.full.center
  have bounds := graph_exact D F.m.transverse.sr F.Z.j E (j := R.j) R.co (F.targetMap q x)
    (R.full U.full.center) U.g (R.opens U.full.center) (A.exchange_proj U.full.axis.a)
    (R.full_deck U.full.center) (compact_dim F.Z (Star.face_dim (F := F) dim)) nod
    (Z.invol_section A U.full.axis.a) sw two U.hv U.A θ P
    (overQ (OpenFace.coords v M₀ θ D₀ b R.face E₀ f₀))
  obtain ⟨ε,bd,log,⟨J⟩,a,ha⟩ := (bounds.and ((U.probe_log v hv M₀ θ D₀ bij d b P hi).and
    (U.gain.and (U.full.available d zero)))).exists
  obtain ⟨_,_,φ,_,lg,read⟩ := log J a ha
  have dual := A.star_dual (P := Z.cov) v U.full.axis.a (U.full.end_time ha) (Z.bar_dim d)
  exact bd dual J φ lg read

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.exact_weights
