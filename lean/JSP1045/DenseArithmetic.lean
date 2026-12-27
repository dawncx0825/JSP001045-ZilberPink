import JSP1045.DenseSystems
import JSP1045.PrymCriterion

/-! A concrete arithmetic input at a single marked variation. The
principal open is chosen before the generators of the coordinate ring. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo SFT
open OAI.AlgebraicGeometry.ZilberPink
open Period DegreeEstimates Jacobi.PeriodGeneration FlagGeneration FlagRealization
attribute [local instance] Tangent.Edge.current

variable {H J K : Hall} {P : SNC H.A} {y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)}
  {n : FI}

abbrev Extended (V : Panel 2 J n) : Panel 2 J (FI.of (n ⊕ Unit)) := V.sum (.tate _ _ 1)

def Measured (V : Panel 2 J n) : Prop :=
  ∃ (K : Hall) (g : Pass K J), DenseFinite g ∧
    ∀ (i : FI) (ρ : i → K.A), Algebra.adjoin K.E (range ρ) = ⊤ →
      ∃ b : Box i (V.pull g), b.coord = ρ ∧ b.X.Good ∧
        MumfordTate.WeightCondition b.X.plusTate ∧ Native RealizableData b.X.plusTate

structure Services : Prop where
  arcs : Availability.ArcCertification
  generation : Availability.GenerationImpliesAvailability

theorem Measured.equip {f : Pass J H} {V : Panel 2 J n}
    (m : Measured V) (a : Services) (hi : Complex.I ∈ H.E)
    (df : DenseFinite f) (pr : Projects P y f (Extended V)) : Equipped P y := by
  obtain ⟨K,g,dg,q⟩ := m
  refine ⟨K,f.comp g,FI.of (n ⊕ Unit),Extended (V.pull g),df.comp dg,?_,?_⟩
  · intro t G d x v h e
    exact pr (g.lift t) d x v h e
  intro i ρ gen
  obtain ⟨b,h,hg,w,r⟩ := q i ρ gen
  have good := hg.plusTate (g.le (f.le hi))
  have tat := b.X.plusTate_hasTate
  have fin := finish_from_generation a.generation good tat w (Prym.stable_builds a.arcs).2 r
  exact ⟨⟨b.coord,b.X.plusTate.weight,b.X.plusTate.grade,b.X.plusTate.ω,b.c,b.X.plusTate.bud⟩,
    h,good,tat,fin⟩

end JSP1045.HallTile
