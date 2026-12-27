import JSP1045.SliceFrame
import JSP1045.PrymEpi
import JSP1045.SlicePull

/-! Integral frames for a curve relative to a smooth projective source.
The source need not split into a disjoint union of sections. -/
noncomputable section
namespace JSP1045.BettiFrame.Family
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Cell Geo SFT
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems PeriodDerivatives

variable {H : Hall} (P : SNC H.A) {D : SchFT H.A} [Smooth D.π] [IsProjective D.π]
    (j : D ⟶ P.U)
theorem node_compatible : Compatible (Cell.pair j) := by
  let a : SnPair.compact D ⟶ P := ⟨j ≫ P.j,j,(Category.id_comp _).symm⟩
  exact Compatible.pair a

variable {n : Type} [Fintype n] [DecidableEq n]
    {m : Marking H n (Cell.pair j) 1}
    {d : Basis n H.A ((Cell.pair j).HN 1)} {V : Panel 2 H n}

open WalkingParallelPair WalkingParallelPairHom
theorem node_fits [Geo.Comparison] [BettiMarkingLaws] [Betti.AnRegular]
    {ι : Type} [Fintype ι] {t : ι → H.A} (etch : Etched t)
    (frame : m.DefinesPeriodFrame d V) : ∃ ω, V.Fits ω := by
  let F := parallelPair j j
  let l : WalkingParallelPair.zero ⟶ WalkingParallelPair.one := left
  let W := Cell.pair l
  let e : Cell.pair j ≅ W.map F := (Cell.mapPairIso F l).symm
  have sm (j) : Smooth (F.obj j).π := by
    cases j
    · change Smooth D.π
      infer_instance
    · change Smooth P.U.π
      infer_instance
  have c := node_compatible P j
  obtain ⟨D,⟨g⟩⟩ := c
  have c' : Compatible (W.map F) := ⟨D, ⟨g ≪≫ e⟩⟩
  have c0 : Compatible (Cell.pair j) := ⟨D,⟨g⟩⟩
  have : Module.Finite H.A ((Cell.pair j).HN 1) := Module.Finite.of_basis d
  have fin := Module.Finite.of_surjective (pullN 1 e.inv) (pullN_onto e.symm 1)
  obtain ⟨a, ax⟩ := axes etch
  exact fits_interior e sm (BettiMarkingLaws.solid c0) (BettiMarkingLaws.solid c')
    fin ax (pullN_onto e 1) frame

set_option maxHeartbeats 640000 in
theorem free_node [Mixed] [LogFam.EvalFacts] [MumfordTate.FrameMixed] [BettiMarkingLaws]
    [Betti.AnRegular] {ι : Type} [Fintype ι] {t : ι → H.A} (etch : Etched t)
    [Module.Free H.A ((Cell.pair j).HN 1)] :
    ∃ (l : ℕ) (k : Marking H (Fin l) (Cell.pair j) 1)
      (b : Basis (Fin l) H.A ((Cell.pair j).HN 1)) (R : Panel 2 H (Fin l)),
      k.Lattice ∧ k.DefinesPeriodFrame b R ∧ R.Integral ∧ R.BettiIntegral ∧ R.Sound := by
  have c := node_compatible P j
  obtain ⟨l,k,hk⟩ := BettiMarkingLaws.lattice H (BettiMarkingLaws.solid c) 1
  obtain ⟨b⟩ := LogModel.frame c k
  obtain ⟨A,hA,-⟩ := BettiMarkingLaws.rod 2 (BettiMarkingLaws.solid c) k
  obtain ⟨ai,bi⟩ := BettiMarkingLaws.integral hA hk
  choose M hM using fun s => fits_basis (H.loc s).toRingHom (k.b s)
  let R : HodgeSystem 2 H (Fin l) := ⟨A,M,
    fun s u => relative_weight_flat P j c k s u (hM s) (hM u),
    fun s u e => fits_shift e (hM s) (hM u) ⟨hA.shift s u e⟩⟩
  have hR : k.DefinesRail R := ⟨hA,hM⟩
  choose Y hY using fun s => (period_exists
    (LogModel.period_bc_all (H := H) c 1 (H.eval s)) (k.b s) b).exists
  obtain ⟨W,hW,e,-⟩ := panel_of_periods hR hY
  refine ⟨l,k,b,W,hk,hW,?_,?_,?_⟩
  · rw [e]; exact ai
  · rw [e]; exact bi
  apply first_sound hW.toDefinesRail _ (node_fits P j etch hW) (LogModel.panel_projector c hW 1)
  rintro (a|a)
  · exact zero_le_one
  · exact le_rfl

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.free_node
