import JSP1045.SliceDominated
import JSP1045.SliceGrowth

/-! Formulate the geometric input for a curve in arbitrary frames.
An adapted basis can be chosen after a further finite cover. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open BettiFrame BettiFrame.Family

variable {K : Hall} {I : Type} [Finite I]

def CurveEmbeddingOn (I : Type) [Finite I] : Prop :=
  ∀ (K : Hall) (Q : SNC K.A) (z : I → (SFT.base (Sp K.A) ⟶ Q.U)),
    Injective K.a.toRingHom → IsAffineHom Q.U.π → (∀ t, Q.U.π.rdim t = 1) → Injective z →
    PathConnectedSpace (Q.U.pt (K.seat (K.loc K.zero))) →
    ∀ (J : Hall) (e : Pass J K) (R : SNC J.A) (x : I → (SFT.base (Sp J.A) ⟶ R.U))
      (a : Cart (Sp.map e.ψ) R.U Q.U) (l : ℕ) (k : Marking J (Fin l) (R.U.markCell x) 1)
      (d' : Basis (Fin l) J.A ((R.U.markCell x).HN 1)) (M : Panel 2 J (Fin l)),
      e.Principal → e.lift J.zero = K.zero → (∀ i, (Cart.base _).Comm a (x i) (z i)) →
      k.Lattice → k.DefinesPeriodFrame d' M → M.Sound → M.Integral → M.BettiIntegral →
      Moderate M.P → InBoundary M

abbrev CurveEmbedding := CurveEmbeddingOn (Option (Fin 1))

set_option maxHeartbeats 730000 in
theorem curve_dominating (test : CurveEmbeddingOn I)
    (Q : SNC K.A) (z : I → (SFT.base (Sp K.A) ⟶ Q.U))
    (inj : Injective K.a.toRingHom) (aff : IsAffineHom Q.U.π) (dim : ∀ t, Q.U.π.rdim t = 1)
    (iz : Injective z) (pc : PathConnectedSpace (Q.U.pt (K.seat (K.loc K.zero)))) (i : I) :
    ∃ (J : Hall) (e : Pass J K) (R : SNC J.A) (x : I → (SFT.base (Sp J.A) ⟶ R.U))
      (a : Cart (Sp.map e.ψ) R.U Q.U) (l : ℕ) (k : Marking J (Fin l) (R.U.markCell x) 1)
      (d' : Basis (Fin l) J.A ((R.U.markCell x).HN 1)) (M : Panel 2 J (Fin l)),
      e.Principal ∧ e.lift J.zero = K.zero ∧ (∀ i, (Cart.base _).Comm a (x i) (z i)) ∧
      k.DefinesPeriodFrame d' M ∧ InBoundary M := by
  obtain ⟨J,e,R,x,a,l,k,d',M,pe,et,cx,lat,fr,snd,int,bet⟩ := local_panel Q z
  have E : (Sp.map e.ψ).pt (J.seat (J.loc J.zero)) = K.seat (K.loc K.zero) :=
    e.seatOfEq ((e.loc_lift J.zero).symm.trans (congrArg K.loc et))
  let w := a.ptHomeo E
  have pc' : PathConnectedSpace (R.U.pt (J.seat (J.loc J.zero))) :=
    w.symm.surjective.pathConnectedSpace w.symm.continuous
  have ra := MorphismProperty.of_isPullback (P := @IsAffineHom) a.pb aff
  have prop : FiberPropagation := fun _ A => snc_connected A
  have gr : Moderate M.P := affine_frame (H := J) (P := R) (y := x) (m := k)
    (d := d') (V := M) prop ra pc' fr snd bet i
  have hm := test K Q z inj aff dim iz pc J e R x a l k d' M pe et cx lat fr snd int bet gr
  exact ⟨J,e,R,x,a,l,k,d',M,pe,et,cx,fr,hm⟩

end JSP1045.HallTile
#print axioms JSP1045.HallTile.curve_dominating
