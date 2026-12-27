import JSP1045.PrymOpenCover
import JSP1045.PrymNearBasis
import JSP1045.PrymOpenModel

/-! The split model on the big smoothing can be read with precisely
the compact pair marking supplied by the moving-node construction. -/
noncomputable section
set_option maxHeartbeats 430000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open MarkedSmoothing Central

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e) (he : e.Principal)
    (Q : F.Split) (E : (A.smoothing he).Split)

theorem lift_split :
    Nonempty (Common (A.smoothing he).a.U Q F.regular E (A.smoothing he).reg) := by
  let Z := A.smoothing he
  have le : Z.a.bar.hom.lineMap F.m.L = Z.m.L := Repoint.line F.m e
  have eq : Z.a.bar.hom.rawMap F.m.s = Z.m.s := Repoint.main F.m e
  apply common_of_eq
  · change Z.a.U.hom.lineMap (F.Z.j.hom.lineMap F.m.L) = Z.Z.j.hom.lineMap Z.m.L
    rw [← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,← Z.a.comm.eq,
      Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,le]
  · change Z.a.U.hom.rawMap (F.Z.j.hom.rawMap F.m.s) = Z.Z.j.hom.rawMap Z.m.s
    rw [← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,← Z.a.comm.eq,
      Scheme.Hom.comp_rawMap,RingHom.comp_apply,eq]

variable {Y D : SchFT V.A} {u : D ⟶ Y}
    {r : Cart (Sp.map e.ψ) Y F.Z.U}
    {t : Cart (Sp.map e.ψ) D (nodes (X := F.Z.U) Q F.regular)}
    (ht : t.Comm r u (glue Q F.regular))

include ht in
theorem pair_view :
    ∃ (l : Cart (𝟙 (Sp V.A)) (nodes (X := (A.smoothing he).Z.U) E (A.smoothing he).reg) D)
      (k : Cart (𝟙 (Sp V.A)) (A.smoothing he).Z.U Y),
      l.Comm k (glue E (A.smoothing he).reg) u := by
  obtain ⟨c⟩ := A.lift_split he Q E
  exact c.pairCart ht

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.pair_view
