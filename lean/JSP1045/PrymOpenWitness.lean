import JSP1045.PrymOpenModel
import JSP1045.PrymOpenOmit

/-! An open comparison on the same ray and with the same ambient
smooth curve as the compact test. Only the fixed nodes at infinity
are excluded from the central comparison. -/
noncomputable section
set_option maxHeartbeats 490000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central OpenBundle MarkedSmoothing

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    (D : F.CompleteSplit) (E : F.Split)
    {L T : Hall} {Y : SNC L.A} {ι : Type} {y : ι → (base (Sp L.A) ⟶ Y.U)}
    {n : ℕ} (Z : MarkedSmoothing Y y n) (A : WholeCover Z.W Z.u Z.C)
    (o : Hom T Z.C.Y.H) (f : C(T.Pt,(Sp F.a.J.A).pt ℂ))

abbrev sourceMap : C(T.Pt,(Sp Z.C.Y.H.A).pt ℂ) := Z.C.Y.H.seat.comp o.pt

variable (h : Space A.curve (sourceMap Z o) ≃ₜ Space (F.fullTotal D) f)
    (sameBase : ∀ v, (h v).val.1 = v.val.1)
    (comm : ∀ (v w : Space A.curve (sourceMap Z o)), w.val.1 = v.val.1 → w.val.2 = A.flip.hom.pt v.val.2 →
      (h w).val.2 = (F.fullDeck D).hom.pt (h v).val.2)
    [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)

include dim sameBase comm in
theorem open_witness :
    ∃ W : Z.OpenFace (Y := F.Z.U) A o E F.regular f,
      ∃ j : F.openTotal E ⟶ F.fullTotal D, IsOpenImmersion j.hom ∧
      Over D F.m.transverse.sr F.Z.j.hom E j.hom ∧
      (∀ v, W.keep v ↔ ∃ e : A.curve.π.pt v.2 = Z.C.Y.H.seat (o.pt v.1),
        (h ⟨v,e⟩).val.2 ∈ range j.hom.pt) ∧
      (∀ v, j.hom.pt (W.home v).val.2 = (h ⟨v.val,v.prop.1⟩).val.2) := by
  obtain ⟨j,op,co⟩ := F.open_part D E
  obtain ⟨cl,dead⟩ := F.open_fixed D E dim co
  let W : Z.OpenFace (Y := F.Z.U) A o E F.regular f :=
    ⟨F.open_stable E dim f,keep h j,omitted h j,kept h j sameBase comm cl,
      OpenBundle.fix h j sameBase comm dead,read h j,read_first h j sameBase,
      read_comm (d := A.flip) (r := F.fullDeck D) (i := F.openDeck E) h j co.deck comm⟩
  exact ⟨W,j,op,co,fun _ => Iff.rfl,read_second h j⟩

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.open_witness
