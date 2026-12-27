import JSP1045.PrymNodeSystem
import JSP1045.PrymNodeProper

/-! From an actual marked smoothing to an integral panel surjecting
onto the given marked panel, on a pointed principal open of the
coefficient cover. -/
noncomputable section
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open HallTile Central

variable {H : Hall} {I : Type} [Finite I] {n : Type} [Fintype n] [DecidableEq n]
    {P : SNC H.A} {z : I → (SFT.base (Sp H.A) ⟶ P.U)} {N : ℕ}
    {m : Marking H n (P.U.markCell z) 1}
    {d : Basis n H.A ((P.U.markCell z).HN 1)} {V : Panel 2 H n}

set_option maxHeartbeats 180000 in
theorem source (F : MarkedSmoothing P z N) (D : F.Split)
    (frame : m.DefinesPeriodFrame d V)
    (inj : Injective H.a.toRingHom) (iz : Injective z) (dim : ∀ x, P.U.π.rdim x = 1) :
    NodeSystem F.Z (glue (X := F.Z.U) D F.reg) (V.pull F.g) := by
  obtain ⟨u,du,basefr⟩ := pull_marked frame F.g F.a.U F.marks
  obtain ⟨et,pr⟩ := F.projective_nodes dim D
  let j := glue (X := F.Z.U) D F.reg
  have hz (i) : (F.w i).hom.rawMap F.openSection = 0 := by
    have h := F.exact_marks i
    change ((F.w i).hom ≫ F.Z.j.hom).rawMap F.m.s = 0 at h
    rw [Scheme.Hom.comp_rawMap] at h
    exact h
  choose r hr using fun i => marked_lift (X := F.Z.U) D F.reg (F.w i) (hz i)
    (two_raw (K := F.B) _ (𝟙 _))
  have iw : Injective F.w := by
    have h := separate F.a.U F.pg F.marks inj iz
    intro i i' e
    apply (markPt F.anchor I).injective
    apply h
    change (markMap F.w).pt _ = (markMap F.w).pt _
    rw [markMap_pt,markMap_pt,e]
  have := F.discrete_nodes dim D (F.B.seat (F.B.loc F.B.zero))
  exact of_marks basefr F.inj iw j r hr

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.source
