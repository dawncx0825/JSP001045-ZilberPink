import JSP1045.SliceActual
import JSP1045.DiffRoute
import JSP1045.MarkArtin

/-! Construct an integral sound period frame on a pointed principal
restriction of any marked curve, retaining its presentation over the input. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open BettiFrame BettiFrame.Family

variable {H J K : Hall} {I : Type} [Finite I]

set_option maxHeartbeats 680000 in
theorem local_panel (Q : SNC H.A) (z : I → (SFT.base (Sp H.A) ⟶ Q.U)) :
    ∃ (K : Hall) (e : Pass K H) (R : SNC K.A) (w : I → (SFT.base (Sp K.A) ⟶ R.U))
      (a : Cart (Sp.map e.ψ) R.U Q.U) (n : ℕ) (k : Marking K (Fin n) (R.U.markCell w) 1)
      (d : Basis (Fin n) K.A ((R.U.markCell w).HN 1)) (M : Panel 2 K (Fin n)),
      e.Principal ∧ e.lift K.zero = H.zero ∧ (∀ i, (Cart.base _).Comm a (w i) (z i)) ∧
      k.Lattice ∧ k.DefinesPeriodFrame d M ∧ M.Sound ∧ M.Integral ∧ M.BettiIntegral := by
  let := GeometricPeriods.Tin.of_prerequisites
  let := inputMixed
  let := inputLog
  let := MarkArtin.laws
  let := inputFrame
  let := inputComparison
  let reg : Betti.AnRegular :=
    @Betti.AnRegular.assemblyStep
      (@Geo.SATopology.assemblyStep (@Effective.DNF.assemblyStepQE (@Effective.EffQE.assemblyStep)))
  obtain ⟨J,u,l,pu,ι,fi,t,et⟩ := oriel_etched H.zero
  obtain ⟨A,v,c,hc,-⟩ := base_sections u Q z
  obtain ⟨K,g,r,R,w,a,n,k,d,M,p,l',hw,lat,frame,int,bet,-,snd⟩ :=
    marked_system A v J.zero
  have eq : Sp.map g.ψ ≫ Sp.map u.ψ = Sp.map (u.comp g).ψ := (Sp.map_comp ..).symm
  have lift : (u.comp g).lift K.zero = H.zero := (congrArg u.lift l').trans l
  exact ⟨K,u.comp g,R,w,(a.comp c).cast eq,n,k,d,M,pu.comp p.principal,lift,
    fun i => comm_chain eq (hw i) (hc i),lat,frame,
    snd.mpr (marked_fits (pass_etched et p.principal) frame),int,bet⟩

end JSP1045.HallTile
#print axioms JSP1045.HallTile.local_panel
