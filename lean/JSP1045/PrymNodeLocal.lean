import JSP1045.PrymNodeFrame

/-! The integral system on a pointed open. The source and the target
of the cell morphism both descend by Cartesian squares. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open BettiFrame BettiFrame.Family

variable {H : Hall} (P : SNC H.A) {D : SchFT H.A} [Smooth D.π] [IsProjective D.π] (j : D ⟶ P.U)

theorem base_node {J : Hall} (u : Pass J H) :
    ∃ (Q : SNC J.A) (B : SchFT J.A) (i : B ⟶ Q.U)
      (a : Cart (Sp.map u.ψ) Q.U P.U) (c : Cart (Sp.map u.ψ) B D),
      Smooth B.π ∧ IsProjective B.π ∧ c.Comm a i j := by
  let Q := P.baseChange (Sp.map u.ψ)
  let B := D.baseChange (Sp.map u.ψ)
  let a := (P.cart (Sp.map u.ψ)).U
  let c := D.cart (Sp.map u.ψ)
  have sm : Smooth B.π := MorphismProperty.of_isPullback (P := @Smooth) c.pb inferInstance
  have pr : IsProjective B.π := IsProjective.of_isPullback c.pb inferInstance
  let i : B ⟶ Q.U := c.liftMap a j
  exact ⟨Q,B,i,a,c,sm,pr,Cart.comm_liftMap ..⟩

set_option maxHeartbeats 270000 in
theorem local_node :
    ∃ (K : Hall) (e : Pass K H) (R : SNC K.A) (A : SchFT K.A) (b : A ⟶ R.U)
      (a : Cart (Sp.map e.ψ) R.U P.U) (c : Cart (Sp.map e.ψ) A D)
      (n : ℕ) (k : Marking K (Fin n) (Cell.pair b) 1)
      (d : Basis (Fin n) K.A ((Cell.pair b).HN 1)) (M : Panel 2 K (Fin n)),
      e.Principal ∧ e.Pointed ∧ c.Comm a b j ∧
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
  obtain ⟨Q,B,i,a,c,sm,pr,hc⟩ := base_node P j u
  obtain ⟨K,g,r,p,l',fr⟩ := LogModel.local_free (H := J) (node_compatible Q i) J.zero 1
  obtain ⟨R,A,b,h,k,sm',pr',hb⟩ := base_node Q i g
  have free : Module.Free K.A ((Cell.pair b).HN 1) := fr (Along.isCart_pairCart hb)
  obtain ⟨n,m,d,V,lat,df,intr,bet,snd⟩ := free_node R b (pass_etched et p.principal)
  have eq : Sp.map g.ψ ≫ Sp.map u.ψ = Sp.map (u.comp g).ψ := (Sp.map_comp ..).symm
  have lift : (u.comp g).lift K.zero = H.zero := (congrArg u.lift l').trans l
  exact ⟨K,u.comp g,R,A,b,(h.comp a).cast eq,(k.comp c).cast eq,n,m,d,V,pu.comp p.principal,
    lift,(hb.trans hc).cast eq,lat,df,snd,intr,bet⟩

end JSP1045.HallTile
#print axioms JSP1045.HallTile.local_node
