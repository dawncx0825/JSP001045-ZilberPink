import JSP1045.PrymGraphCount

/-! Count columns by adding the nodes omitted on the open curve. -/
noncomputable section
set_option maxHeartbeats 280000
set_option maxHeartbeats 440000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell

variable {S : Scheme.{0}} {X Y : SFT S} {L : Y.X.Line} {a : Y.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (i : X ⟶ Y)
    (E : DoubleCover (i.hom.lineMap L) ((i.hom.rawMap a)^2))
    {j : total (X := X) E (ha.pull i.hom) ⟶ total (X := Y) D ha}
    (h : Over D ha i.hom E j.hom) (s : S.pt ℂ)


include h in
theorem nodes_enlarge [Nonempty ((nodes (X := X) E (ha.pull i.hom)).pt s)] :
    Nonempty ((nodes (X := Y) D ha).pt s) := by
  let he := ha.pull i.hom
  have eq : (node E he ≫ i.hom) ≫ bottom D ha = (node E he ≫ i.hom) ≫ top D ha := by
    erw [Category.assoc,← h.minus,← Category.assoc,(square E he).w,Category.assoc,
      h.plus,Category.assoc]
  let b := (square D ha).lift _ _ eq
  have eb : b ≫ node D ha = node E he ≫ i.hom := (square D ha).lift_fst ..
  let k : nodes (X := X) E he ⟶ nodes (X := Y) D ha :=
    ⟨b,by change b ≫ node D ha ≫ Y.π = node E he ≫ X.π
          rw [← Category.assoc,eb,Category.assoc,i.over]⟩
  exact Nonempty.map (k.an s) inferInstance

end JSP1045.Prym.Central

namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set Module
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies Central

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    (D : F.CompleteSplit) (E : F.Split)
    (dim : ∀ i, X.U.π.rdim i = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (x : F.a.J.Pt)


include dim pc in
theorem count_graph
    (j : total (X := F.Z.U) E F.regular ⟶ total (X := F.Z.bar) D F.m.transverse.sr)
    (co : Over D F.m.transverse.sr F.Z.j.hom E j.hom)
    [Nonempty ((nodes (X := F.Z.U) E F.regular).pt (F.a.J.seat x))]
    {d n : ℕ} (size : d + finrank ℚ (LinearMap.ker (forgetB (F.a.J.seat x) ℚ 1 (glue E F.regular))) =
      n + finrank ℚ (LinearMap.ker (forgetB (F.a.J.seat x) ℚ 1 (glue D F.m.transverse.sr)))) :
    d + Nat.card ((nodes (X := F.Z.U) E F.regular).pt (F.a.J.seat x)) =
      n + Nat.card ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.a.J.seat x)) := by
  have := nodes_enlarge D F.m.transverse.sr F.Z.j E (j := j) co (F.a.J.seat x)
  rw [← F.count_open E dim pc x,← F.count_full D dim pc x,← Nat.add_assoc,← Nat.add_assoc,size]

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.count_graph
