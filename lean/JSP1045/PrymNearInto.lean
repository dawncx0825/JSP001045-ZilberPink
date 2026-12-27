import JSP1045.PrymNearCommute

/-! An explicitly normalized relative-cohomology injection for the
split double cover. Evaluation at the ends of a probe recovers the
images of the transported classes. -/
noncomputable section
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell
attribute [local instance] MarkArtin.kit
  Spread.BasicFacts.assemblyStep Analytic.Connectivity.assemblyStep
  Effective.EffQE.assemblyStep Effective.DNF.assemblyStepQE Geo.SATopology.assemblyStep
  Betti.AnRegular.assemblyStep TopSite.LocalSlice.assemblyStep BettiExcision.assemblyStep

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {s : X.X.Raw}
    (D : DoubleCover L (s^2)) (hs : L.Reg s) (z : T.pt ℂ)

lemma aligned : glue D hs ≫ left D hs = glue D hs ≫ right D hs := by
  apply SFT.Hom.ext'
  exact (square D hs).w

lemma excised : Cx.IsCart (Betti.pull ℚ ((left D hs).an z)) (Betti.pull ℚ ((right D hs).an z))
    (Betti.pull ℚ ((glue D hs).an z)) (Betti.pull ℚ ((glue D hs).an z)) :=
  BettiExcision.excision z ℚ (left D hs) (right D hs) _ _ (.inl (excision D hs)) (square D hs)

def into : (pair (glue D hs)).HB z ℚ 1 →ₗ[ℚ] cohom ℚ ((total D hs).pt z) 1 :=
  (singleB z ℚ 1 (total D hs)).toLinearMap.comp (includePair (aligned D hs) (switch D hs) z
    (cross_bijective _ _ (excised D hs z)))

theorem into_spec :
    Injective (into D hs z) ∧ ∀ y, y ∈ range (into D hs z) ↔
      pullH ℚ ((switch D hs).an z) 1 y = -y := by
  apply includePair_spec (aligned D hs) (switch D hs) z (proj D hs) (excised D hs z)
  · apply SFT.Hom.ext'
    change (top D hs ≫ D.universal.deck) ≫ D.universal.deck = top D hs
    rw [Category.assoc,D.universal.deck_sq,Category.comp_id]
  · apply SFT.Hom.ext'
    rfl
  · apply SFT.Hom.ext'
    exact D.universal.deck_sq
  · apply SFT.Hom.ext'
    exact bottom_p D hs
  · apply SFT.Hom.ext'
    exact D.universal.deck_p

variable {B : Type} [TopologicalSpace B] {f : C(B,T.pt ℂ)} {u v : B}

theorem into_probe
    (a : (pair (glue D hs)).Stiff (SFT.anOver T) f)
    (b : (pair (left D hs)).Stiff (SFT.anOver T) f)
    (c : (single (total D hs)).Stiff (SFT.anOver T) f)
    (p : Path u v) (x : (pair (glue D hs)).HB (f u) ℚ 1) :
    let j := f.comp p.toContinuousMap
    ∃ z : cohom ℚ (((SFT.anOver T) ⋙ SpaceOver.probe j).obj (total D hs)) 1,
      pullH ℚ ((SpaceOver.ev j 0 (congrArg f p.source)).app ((SFT.anOver T).obj (total D hs))).hom
        1 z = into D hs (f u) x ∧
      pullH ℚ ((SpaceOver.ev j 1 (congrArg f p.target)).app ((SFT.anOver T).obj (total D hs))).hom
        1 z = into D hs (f v) (a.tr ℚ 1 (.mk p) x) :=
  includePair_probe (aligned D hs) (switch D hs) a b c p
    (cross_bijective _ _ (excised D hs _)) (cross_bijective _ _ (excised D hs _)) x

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.into_spec
#print axioms JSP1045.Prym.Central.into_probe
