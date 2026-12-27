import JSP1045.PrymOpenMeasure
import JSP1045.PrymOpenSurvival

/-! Simultaneous tests on the geometric landing. All inputs to the
cut comparison are supplied by the two central models. -/
noncomputable section
set_option maxHeartbeats 620000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central OpenBundle MarkedSmoothing Near Matrix
open OAI.AlgebraicGeometry.ZilberPink Tangent
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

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

namespace Landing

variable {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    (u : SFT.Cart (Sp.map Z.C.star.loc.ψ) Z.cov.curve A.curve)
    (hu : u.Comm u Z.cov.flip A.flip)
    {m l r a : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    [Fintype r] [DecidableEq r] [Fintype a]
    {P : ArithmeticSystem 2 Z.C.star.U.H m} (M₀ : AntiMarking Z.cov.curve Z.cov.flip P)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)
    (η : (r → ℚ) ≃ₗ[ℚ] Z.relAt E₀ (f₀ x))
    (γ : Matrix r a ℚ)
    (col : ∀ w, w ∈ γ.mulVecLin.range ↔ forgetB _ ℚ 1 (glue E₀ Z.reg) (η w) = 0)
    [Current] [StiffGeometry] (dim : ∀ z, X.U.π.rdim z = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (d : ∀ z, Y.U.π.rdim z = 1) (h : PathConnectedSpace (Y.U.pt (L.seat (L.loc L.zero))))
    (all : Set.range Y.j.hom = Set.univ)
    (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f₀ x)

include hu col dim pc d h all base in
theorem measured (zero : o.ψ Z.C.t = 0)
    (nt : Nontrivial ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap q x)))
    (j : AtRay Z.C o zero x → Matrix m r L₂)
    (comp : ∀ b v w, MarkedSmoothing.observed u M₀ η b v w ↔ j b *ᵥ w = v) :
    ∃ (b : AtRay Z.C o zero x), ∃ D₀ β,
      OpenData (R.face.observed u M₀ θ E₀ f₀ b) ((P.tr _ _ b.inertia)⁻¹.val - 1) (j b * γ.map ρ)
        (fun w => forgetB _ ℚ 1 (glue E F.regular) (θ w) = 0) D₀ β := by
  obtain ⟨U⟩ := scope_exists (Z := Z) d base A E₀ zero x
  obtain ⟨V,_⟩ := R.face.trim d U
  have empty := V.full.compact_cut all
  exact V.measured u hu M₀ θ η γ col d h base empty (fun J => R.survives V empty dim pc nt J) j comp

end Landing
end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.measured
