import JSP1045.PinkCoordinateModel

/-! Finite covering before algebraization. The coordinate map need not separate points. -/
noncomputable section
namespace JSP1045.PinkBridge.Coordinates
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
open _root_.AlgebraicGeometry
variable {D : Datum} {K : D.Level} (A : Coordinates D K)

theorem sheet_cover (nk : DefinedOver.LevelNeat K.val) (i : A.I)
    {X : Type} [Var X] (p : X → A.target) (mp : Morph p)
    (g : A.domain i → X) (eq : p ∘ g = A.f ∘ A.s i)
    (iso : ∀ u, HolIsoAt g u) (inv : ∀ u v, A.s i u = A.s i v → g u = g v) :
    ∃ r : range (A.s i) → X, IsProperMap r ∧ IsLocalHomeomorph r ∧
      r ∘ rangeFactorization (A.s i) = g := by
  let π := rangeFactorization (A.s i)
  have onto : Function.Surjective π := rangeFactorization_surjective
  have co : Continuous π := (sheet_continuous K _ _).subtype_mk _
  have op : IsOpen (range (A.s i)) := (sheet_open K _ _).isOpen_range
  have loc : IsLocalHomeomorph π := by
    have e : IsLocalHomeomorph (A.s i) :=
      (neat_charts nk _).comp (D.component_open _).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    exact IsLocalHomeomorph.of_comp (g := (Subtype.val : range (A.s i) → _)) e op.isOpenEmbedding_subtypeVal.isLocalHomeomorph co
  have ss := onto
  choose u hu using ss
  let r := g ∘ u
  have he : r ∘ π = g := funext fun z => inv _ _ (congrArg Subtype.val (hu (π z)))
  have lr : IsLocalHomeomorph r := by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ,← onto.range_eq,← image_univ (f := π)]
    have c : IsLocalHomeomorph (r ∘ π) := he.symm ▸ HolIsoAt.isLocalHomeomorph iso
    exact c.isLocalHomeomorphOn.of_comp_right loc.isLocalHomeomorphOn
  refine ⟨r,?_,lr,he⟩
  refine isProperMap_iff_isCompact_preimage.mpr ⟨lr.continuous,?_⟩
  intro C hc
  obtain ⟨L,hL,l⟩ := A.proper i _ (hc.image mp.continuous)
  apply (hL.image co).of_isClosed_subset (hc.isClosed.preimage lr.continuous)
  intro z hz
  obtain ⟨v,rfl⟩ := onto z
  have e : p (r (π v)) = A.f (A.s i v) :=
    (congrArg p (congrFun he v)).trans (congrFun eq v)
  obtain ⟨w,hw,h⟩ := l v ⟨_,hz,e⟩
  exact ⟨w,hw,Subtype.ext h⟩

end JSP1045.PinkBridge.Coordinates
#print axioms JSP1045.PinkBridge.Coordinates.sheet_cover
