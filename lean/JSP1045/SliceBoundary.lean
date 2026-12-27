import JSP1045.SliceFrame
import JSP1045.SliceSource

/-! Reduce the geometric construction of the degeneration to a
question about an affine curve and two sections alone. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open BettiFrame BettiFrame.Family

variable {H J K : Hall} {I : Type} [Finite I]

def RealizedCurve (Q : SNC H.A) (z : I → (SFT.base (Sp H.A) ⟶ Q.U)) : Prop :=
  ∃ (J : Hall) (e : Pass J H) (t : J.Mark) (R : SNC J.A)
    (x : I → (SFT.base (Sp J.A) ⟶ R.U)) (a : Cart (Sp.map e.ψ) R.U Q.U)
    (l : FI) (k : Marking J l (R.U.markCell x) 1)
    (d : Basis l J.A ((R.U.markCell x).HN 1)) (M : Panel 2 J l),
    DenseFinite e ∧ e.toHom.pt (J.loc t) = H.a ∧
    (∀ i, (Cart.base _).Comm a (x i) (z i)) ∧ k.DefinesPeriodFrame d M ∧ BoundarySource M

def Degenerates (Q : SNC H.A) (z : I → (SFT.base (Sp H.A) ⟶ Q.U)) : Prop :=
  ∀ (J : Hall) (e : Pass J H) (R : SNC J.A)
    (x : I → (SFT.base (Sp J.A) ⟶ R.U)) (a : Cart (Sp.map e.ψ) R.U Q.U)
    (n : ℕ) (k : Marking J (Fin n) (R.U.markCell x) 1)
    (d : Basis (Fin n) J.A ((R.U.markCell x).HN 1)) (M : Panel 2 J (Fin n)),
    e.Principal → e.lift J.zero = H.zero → (∀ i, (Cart.base _).Comm a (x i) (z i)) →
    k.Lattice → k.DefinesPeriodFrame d M → M.Sound → M.Integral → M.BettiIntegral →
    ∃ (K : Hall) (g : Pass K J), DenseFinite g ∧ BoundarySource (l := FI.of (Fin n)) (M.pull g)

set_option maxHeartbeats 800000 in
theorem Degenerates.realized {Q : SNC H.A} {z : I → (SFT.base (Sp H.A) ⟶ Q.U)}
    (h : Degenerates Q z) (inj : Injective H.a.toRingHom) : RealizedCurve Q z := by
  let := inputMixed
  let := inputLog
  let := MarkArtin.laws
  let := @MetricVelocity.of_prerequisites MarkArtin.kit
  obtain ⟨J,e,R,x,a,n,k,d,M,p,l,c,lat,fr,snd,int,bet⟩ := local_panel Q z
  obtain ⟨K,g,dg,hg⟩ := h J e R x a n k d M p l c lat fr snd int bet
  have df := (DenseFinite.principal p).comp dg
  obtain ⟨s,eq,-⟩ := df.lift_generic inj
  obtain ⟨t,rfl⟩ := K.surjective s
  obtain ⟨A,w,b,cw,u,hu⟩ := base_sections g R x
  have cx := compatible R x
  obtain ⟨m,d',fr'⟩ := slice_base_frame cx fr g hu (Prym.base_change (K := J) (H := K) hu cx 1)
  have ec : Sp.map g.ψ ≫ Sp.map e.ψ = Sp.map (e.comp g).ψ := (Sp.map_comp ..).symm
  exact ⟨K,e.comp g,t,A,w,(b.comp a).cast ec,FI.of (Fin n),m,d',M.pull g,
    df,eq,fun i => comm_chain ec (cw i) (c i),fr',hg⟩

end JSP1045.HallTile
#print axioms JSP1045.HallTile.Degenerates.realized
