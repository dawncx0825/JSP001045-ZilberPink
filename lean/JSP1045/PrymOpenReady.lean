import JSP1045.PrymNearOpenMark
import JSP1045.PrymOpenMeasured
import JSP1045.PrymOpenStar
import JSP1045.PrymTowerGraph

/-! At the smaller parameter locus, realizing the kernel and column
conditions by the two geometric identifications of the central fiber. -/
noncomputable section
set_option maxHeartbeats 690000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT Function Set Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent
open Central Near MarkedSmoothing
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable {K T V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (q : Pass T F.a.J)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))

include pc in
theorem Family.completed_conn (F : Family (K := K) M) :
    PathConnectedSpace ((completed F.Z).U.pt (F.a.J.seat (F.a.J.loc F.a.J.zero))) := by
  let b := F.b.U.ptHomeo (F.a.proj.toHom.seat (F.a.J.loc F.a.J.zero))
  have := HallTile.snc_connected X pc (F.a.proj.pt (F.a.J.loc F.a.J.zero))
  have : PathConnectedSpace (F.Z.U.pt (F.a.J.seat (F.a.J.loc F.a.J.zero))) :=
    b.symm.surjective.pathConnectedSpace b.symm.continuous
  exact SFT.pathConnectedSpace_pt_of_snc F.Z.snc F.Z.j (fun x => (F.Z.range x).mpr) _

namespace Star
variable [Current] [StiffGeometry]

lemma pushed_inertia (s : T.Mark) (b : A.sourceRay he g s) :
    (A.pushRay he g b).inertia = b.inertia :=
  Bank.basicPush_inertia (b := A.C.toCurveInduction) (o := A.o) (o' := A.narrow g)
    A.zero g rfl b (g.loc_lift s).symm

variable {E : F.Split} {D : F.CompleteSplit}
    {P : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    {D' : (A.smoothing he).CompactSplit}
    {Y : P.Face (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ}
    {j : Cart (Sp.map q.ψ) Y.Z F.Z.bar}
    {o : Common j D F.m.transverse.sr Y.E ((A.smoothing he).m.transverse.sr.pull Y.b.hom)}
    (R : F.Landing D E (A.smoothing he) P (A.narrow g) q Y j o)
    {E₀ : (A.smoothing he).Split}
    (c : SFT.Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve P.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip P.flip)
    {m n l k : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] [Fintype k]
    {B : ArithmeticSystem 2 A.C.star.U.H m}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    (s : T.Mark)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q (T.loc s)) ℚ 1)
    (η : (n → ℚ) ≃ₗ[ℚ] (A.smoothing he).relAt E₀ ((A.faceMap.comp g.pt) (T.loc s)))
    (γ : Matrix n k ℚ)
    (col : ∀ w, w ∈ γ.mulVecLin.range ↔ forgetB _ ℚ 1 (glue E₀ (A.smoothing he).reg) (η w) = 0)

include dim pc hc col in
theorem at_small
    (nt : Nontrivial ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap q (T.loc s))))
    (i : A.sourceRay he g s → Matrix m n L₂)
    (comp : ∀ b v w, MarkedSmoothing.observed c M₀ η b v w ↔ i b *ᵥ w = v) :
    ∃ (b : A.sourceRay he g s), ∃ D₀ β,
      OpenData (R.face.observed c M₀ θ E₀ (A.faceMap.comp g.pt) b)
        (A.residue B (A.pushRay he g b)) (i b * γ.map ρ)
        (fun w => forgetB _ ℚ 1 (glue E F.regular) (θ w) = 0) D₀ β := by
  have all : Set.range (completed F.Z).j.hom = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨x,rfl⟩
  have h := R.measured (Z := A.smoothing he) (P := B) (x := T.loc s) (f₀ := A.faceMap.comp g.pt) (E₀ := E₀) c hc M₀ θ η γ col dim pc
    (face_dim (F := G) (compact_dim F.Z (face_dim (F := F) dim)))
    (A.face_conn (F.completed_conn pc)) (face_all (F := G) all)
    (A.narrow_face he g) (A.narrow_zero he g) nt i comp
  refine ⟨h.choose,?_⟩
  unfold residue
  rw [A.pushed_inertia]
  exact h.choose_spec

end Star
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Star.at_small
