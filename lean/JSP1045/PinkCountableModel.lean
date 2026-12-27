module
public import OAI.AlgebraicGeometry.ZilberPink.Varieties
import all OAI.NumberTheory.Transcendence.Deep.Et.FiniteProof
public import OAI.NumberTheory.Transcendence.Geo.Limit.AlgebraicallyClosedDescent

/-! Descent to a countable algebraically closed field for finite Riemann existence. -/
@[expose] public section
noncomputable section
namespace JSP1045.PinkBridge
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence

/-- A smooth separated finite type scheme over ℂ has a smooth model over a
countable algebraically closed subfield.  The cartesian arrow identifies
the analytic fibre at the specified embedding. -/
theorem countable_smooth_model (X : SchFT ℂ) (sm : Smooth X.π) :
    ∃ (k : Type) (_ : Field k) (_ : Countable k) (_ : IsAlgClosed k)
      (i : k →+* ℂ) (V : SchFT k),
      Smooth V.π ∧ Nonempty (SFT.Cart (Sp.map i) X V) := by
  let : Spread.BasicFacts.{0} := Spread.BasicFacts.assemblyStep
  obtain ⟨k, _, _, _, _, V, p, u, sq⟩ := EtFinite.small_model X.π
  let i := Sp.pre u
  have pb : IsPullback p X.π V.π (Sp.map i) := by
    rw [show Sp.map i = u from Sp.map_pre u]
    exact sq
  refine ⟨k, _, inferInstance, inferInstance, i, V, ?_, ⟨⟨p,pb⟩⟩⟩
  let := i.toAlgebra
  have : LocallyOfFinitePresentation V.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsFP V.π := .mk
  apply Geo.Limit.of_baseChange_algClosed (@Smooth) ℂ
  have h : IsPullback (pullback.fst V.π (Sp.map i))
      (pullback.snd V.π (Sp.map i)) V.π (𝟙 _ ≫ Sp.map i) := by
    rw [Category.id_comp]
    exact .of_hasPullback ..
  exact MorphismProperty.of_isPullback (h.of_right' pb) sm

theorem countable_model {X : Type} [Var X] (sm : Smooth (model X).π)
    (_qp : IsQuasiProjective (model X).π) :
    ∃ (k : Type) (_ : Field k) (_ : Countable k) (_ : IsAlgClosed k)
      (i : k →+* ℂ) (V : SchFT k),
      Smooth V.π ∧ Nonempty (V.baseChange (Sp.map i) ≅ model X) := by
  obtain ⟨k, _, _, _, i, V, hs, ⟨c⟩⟩ := countable_smooth_model _ sm
  exact ⟨k, _, inferInstance, inferInstance, i, V, hs, ⟨(V.cart _).iso c⟩⟩

end JSP1045.PinkBridge

#print axioms JSP1045.PinkBridge.countable_smooth_model
#print axioms JSP1045.PinkBridge.countable_model
