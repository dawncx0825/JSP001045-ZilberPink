import JSP1045.PrymComponents
import JSP1045.PrymForget

/-! The natural restriction on the relative cell is onto from the
anti-invariant cohomology of the split double cover. -/
noncomputable section
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Limits Set Function
open OAI.NumberTheory.Transcendence SFT Cell
attribute [local instance] MarkArtin.kit
  Spread.BasicFacts.assemblyStep Analytic.Connectivity.assemblyStep
  Effective.EffQE.assemblyStep Effective.DNF.assemblyStepQE Geo.SATopology.assemblyStep
  Betti.AnRegular.assemblyStep TopSite.LocalSlice.assemblyStep BettiExcision.assemblyStep

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {s : X.X.Raw}
    (D : DoubleCover L (s^2)) (hs : L.Reg s)

lemma marked_lift (a : base T ⟶ X) (ha : a.hom.rawMap s = 0)
    (two : IsUnit (2 : T.Raw)) : ∃ b : base T ⟶ nodes D hs, b ≫ glue D hs = a := by
  have eq := (agree D a.hom hs two).mpr ha
  let f := pullback.lift _ _ eq
  have e : f ≫ node D hs = a.hom := pullback.lift_fst .. 
  exact ⟨⟨f,by change f ≫ node D hs ≫ X.π = _; rw [← Category.assoc,e,a.over]⟩,by apply SFT.Hom.ext'; exact e⟩

variable {I : Type} [Finite I] (a : I → (base T ⟶ X))

theorem subquotient (z : T.pt ℂ) (ha : ∀ i, (a i).hom.rawMap s = 0)
    (two : IsUnit (2 : T.Raw)) (inj : Injective ((markMap a).an z))
    [DiscreteTopology ((nodes D hs).pt z)] :
    ∃ (u : markObj T I ⟶ nodes D hs) (w : u ≫ glue D hs = markMap a ≫ 𝟙 X)
      (j : (Cell.pair (glue D hs)).HB z ℚ 1 →+ Betti.cohom ℚ ((total D hs).pt z) 1),
      Injective j ∧ range j = {x | (Betti.pull ℚ ((switch D hs).an z)).H 1 x = -x} ∧
      Surjective (pullB z ℚ 1 (pairMap _ _ _ _ w)) := by
  choose b hb using fun i => marked_lift D hs (a i) (ha i) two
  have e : markMap b ≫ glue D hs = markMap a := by rw [markMap_comp,funext hb]
  have ib : Injective ((markMap b).an z) := by
    intro x y h
    apply inj
    rw [← e]
    exact congrArg ((glue D hs).an z) h
  obtain ⟨j,hj,rj⟩ := relative D hs z 1
  let f := pairB z ℚ 1 (glue D hs)
  refine ⟨markMap b,e.trans (Category.comp_id _).symm,j.comp f.toLinearMap.toAddMonoidHom,
    hj.comp f.injective,?_,forget_nodes z ℚ _ _ ib⟩
  rw [← rj]
  ext y
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨f x,rfl⟩
  · rintro ⟨x,rfl⟩; obtain ⟨a,rfl⟩ := f.surjective x; exact ⟨a,rfl⟩

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.subquotient
