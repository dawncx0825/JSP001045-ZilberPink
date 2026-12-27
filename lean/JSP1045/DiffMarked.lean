import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Shrinking
import JSP1045.DiffPanel
import JSP1045.MarkIntegral

/-! The open pair suffices to differentiate its period frame.
Use the two parallel copies of the marking arrow to keep the index small. -/
noncomputable section
namespace JSP1045.BettiFrame.Family

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Cell Geo SFT
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open PeriodDerivatives

variable {H : Hall} {n I : Type} [Fintype n] [DecidableEq n] [Finite I]
    {p : ℕ} [Fact p.Prime] {P : SNC H.A} {z : I → (base (Sp H.A) ⟶ P.U)}
    {m : Marking H n (P.U.markCell z) 1}
    {d : Basis n H.A ((P.U.markCell z).HN 1)} {V : Panel p H n}

theorem pullN_onto {A : Type} [CommRing A] {X Y : Cell (SchFT A)}
    (e : X ≅ Y) (i : ℤ) : Function.Surjective (pullN i e.hom) := by
  intro x
  have comp (f : X ⟶ Y) (g : Y ⟶ X) :
      pullN i (f ≫ g) x = pullN i f (pullN i g x) := by simp [pullN]
  exact ⟨pullN i e.inv x, by rw [← comp, e.hom_inv_id]; simp [pullN]⟩

theorem pass_etched {K : Hall} {ι : Type} [Fintype ι] {t : ι → H.A}
    (etch : Etched t) {u : Pass K H} (pu : u.Principal) :
    Etched (u.ψ ∘ t) := by
  have hc : (algebraMap ℚ H.A).FormalChart t := by
    have : Algebra.FormallyEtale ℚ H.E := .of_isSeparable ..
    obtain ⟨b,hb⟩ := etch
    exact .of_basis (Algebra.FormallySmooth.comp ℚ H.E H.A) b hb
  have e := hc.postcomp pu.etale.formallyEtale
  rw [show u.ψ.comp (algebraMap ℚ H.A) = algebraMap ℚ K.A from Subsingleton.elim ..] at e
  exact ⟨_, e.basis_apply⟩

open WalkingParallelPairHom in
set_option maxHeartbeats 800000 in
theorem marked_fits [Geo.Comparison] [BettiMarkingLaws] [Betti.AnRegular]
    {ι : Type} [Fintype ι] {t : ι → H.A} (etch : Etched t)
    (frame : m.DefinesPeriodFrame d V) : ∃ ω, V.Fits ω := by
  let F := parallelPair (markMap z) (markMap z)
  let l : WalkingParallelPair.zero ⟶ WalkingParallelPair.one := left
  let W := Cell.pair l
  let e : P.U.markCell z ≅ W.map F := (Cell.mapPairIso F l).symm
  have sm (j) : Smooth (F.obj j).π := by
    cases j
    · change Smooth (markObj (Sp H.A) I).π
      infer_instance
    · change Smooth P.U.π
      infer_instance
  have c := compatible P z
  obtain ⟨D,⟨g⟩⟩ := c
  have c' : Compatible (W.map F) := ⟨D, ⟨g ≪≫ e⟩⟩
  have c0 : Compatible (P.U.markCell z) := ⟨D,⟨g⟩⟩
  have : Module.Finite H.A ((P.U.markCell z).HN 1) := Module.Finite.of_basis d
  have fin := Module.Finite.of_surjective (pullN 1 e.inv) (pullN_onto e.symm 1)
  obtain ⟨a, ax⟩ := axes etch
  exact fits_interior e sm (BettiMarkingLaws.solid c0) (BettiMarkingLaws.solid c')
    fin ax (pullN_onto e 1) frame

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.marked_fits
