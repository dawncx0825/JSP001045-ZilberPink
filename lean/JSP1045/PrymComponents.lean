import JSP1045.PrymExcision
import JSP1045.MarkFrobBase

/-! The relative cohomology of the entire intersection of the sheets,
with all the additional zeros retained, occurs in the singular fiber. -/
noncomputable section
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Limits Set Function
open OAI.NumberTheory.Transcendence Cx
attribute [local instance] MarkArtin.kit
  Spread.BasicFacts.assemblyStep Analytic.Connectivity.assemblyStep
  Effective.EffQE.assemblyStep Effective.DNF.assemblyStepQE Geo.SATopology.assemblyStep
  Betti.AnRegular.assemblyStep TopSite.LocalSlice.assemblyStep BettiExcision.assemblyStep

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {s : X.X.Raw}
    (D : DoubleCover L (s^2)) (hs : L.Reg s)

def total (hs : L.Reg s) : SFT T where
  X := D.Y
  π := D.p ≫ X.π
  sft := by
    have := (D.universal.finite_flat (hs.pow 2)).1
    have : IsSFT D.p := ⟨⟩
    infer_instance

def nodes (hs : L.Reg s) : SFT T where
  X := meet D hs
  π := node D hs ≫ X.π
  sft := by
    have := (excision D hs).closed
    have : IsClosedImmersion (node D hs) :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion) (square D hs) inferInstance
    have : IsSFT (node D hs) := ⟨⟩
    infer_instance

def glue (hs : L.Reg s) : nodes D hs ⟶ X := ⟨node D hs,rfl⟩
def switch (hs : L.Reg s) : total D hs ⟶ total D hs := ⟨D.universal.deck,by change (D.universal.deck) ≫ D.p ≫ X.π = _; rw [← Category.assoc,D.universal.deck_p]; rfl⟩
def left (hs : L.Reg s) : X ⟶ total D hs := ⟨bottom D hs,by change (bottom D hs) ≫ D.p ≫ X.π = _; rw [← Category.assoc,bottom_p D hs]; simp⟩
def right (hs : L.Reg s) : X ⟶ total D hs := ⟨top D hs,by change (top D hs) ≫ D.p ≫ X.π = _; rw [← Category.assoc,top_p D hs]; simp⟩
def proj (hs : L.Reg s) : total D hs ⟶ X := ⟨D.p,rfl⟩

theorem relative (z : T.pt ℂ) (i : ℤ) :
    ∃ j : (fiber (Betti.pull ℚ ((glue D hs).an z))).H i →+
      Betti.cohom ℚ ((total D hs).pt z) i, Injective j ∧
      range j = {x | (Betti.pull ℚ ((switch D hs).an z)).H i x = -x} := by
  apply anti_betti z i (left D hs) (right D hs) _ _ (proj D hs) (excision D hs) (square D hs)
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

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.relative
