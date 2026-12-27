import JSP1045.PrymOpenWitness
import JSP1045.PrymOpenCover

/-! Build the open face by identifying the full central model over the
smaller family with the pullback of the original moving compact cover. -/
noncomputable section
set_option maxHeartbeats 510000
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
    (o : Hom T Z.C.Y.H) (q : Pass T F.a.J)

abbrev targetMap : C(T.Pt,(Sp F.a.J.A).pt ℂ) := F.a.J.seat.comp q.pt

variable {D' : Z.CompactSplit} (B : A.Face Z.m.transverse.sr D' o.ψ)
    (k : Cart (Sp.map q.ψ) B.Z F.Z.bar)
    (c : Common k D F.m.transverse.sr B.E (Z.m.transverse.sr.pull B.b.hom))

def faceHome : Space A.curve (sourceMap Z o) ≃ₜ Space (F.fullTotal D) (F.targetMap q) :=
  (along B.a (a := T.seat) (b := sourceMap Z o) o.seat).symm.trans
    (along c.q (a := T.seat) (b := F.targetMap q) q.toHom.seat)

structure Landing where
  face : Z.OpenFace (Y := F.Z.U) A o E F.regular (F.targetMap q)
  j : F.openTotal E ⟶ F.fullTotal D
  immersion : IsOpenImmersion j.hom
  co : Over D F.m.transverse.sr F.Z.j.hom E j.hom
  keep (v) : face.keep v ↔ ∃ e : A.curve.π.pt v.2 = Z.C.Y.H.seat (o.pt v.1),
    (F.faceHome D Z A o q B k c ⟨v,e⟩).val.2 ∈ range j.hom.pt
  value (v) : j.hom.pt (face.home v).val.2 =
    (F.faceHome D Z A o q B k c ⟨v.val,v.prop.1⟩).val.2

variable [StiffGeometry]

theorem open_landing (dim : ∀ x, X.U.π.rdim x = 1) :
    Nonempty (F.Landing D E Z A o q B k c) := by
  have co : ∀ v w : Space A.curve (sourceMap Z o), w.val.1 = v.val.1 →
      w.val.2 = A.flip.hom.pt v.val.2 →
      (F.faceHome D Z A o q B k c w).val.2 =
        (F.fullDeck D).hom.pt (F.faceHome D Z A o q B k c v).val.2 := by
    intro v w e flip
    exact along_comm c.q (a := T.seat) (b := F.targetMap q) q.toHom.seat c.deck _ _
      (along_symm_comm B.a (a := T.seat) (b := sourceMap Z o) o.seat B.flip v w e flip)
  obtain ⟨W,j,op,a,b,f⟩ := F.open_witness D E Z A o (F.targetMap q)
    (F.faceHome D Z A o q B k c) (fun _ => rfl) co dim
  exact ⟨⟨W,j,op,a,b,f⟩⟩

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.open_landing
