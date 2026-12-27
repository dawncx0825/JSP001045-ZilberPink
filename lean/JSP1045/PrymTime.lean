import JSP1045.PrymSmoothStar
import JSP1045.PrymNodeDiff
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-! Time is a relative étale coordinate when the other variables are held fixed. -/
noncomputable section
namespace JSP1045.Prym.FreeBase
open AlgebraicGeometry CategoryTheory Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S : AffineChart E} {α : Type} [Finite α] (B : FreeBase S α)

abbrev axes := eval₂Hom (algebraMap E B.Y.A) B.ξ
abbrev forget := Sp.map B.axes

lemma time_chart (x : Sp B.Y.A) :
    B.forget.Chart x (fun _ : Unit => Sp.raw B.t x) := by
  have fp : (algebraMap E B.Y.A).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr inferInstance
  refine Sp.chart_map (fp.eval₂Hom B.ξ) (z := fun _ : Unit => B.t) ?_ x
  have h : (algebraMap E B.Y.A).FormalChart (splice B.ξ B.t) :=
    RingHom.Etale.formallyEtale B.chart
  let e : B.ι ⊕ Unit ≃ Option B.ι :=
    ⟨Sum.elim some (fun _ => none),fun o => o.elim (.inr ()) Sum.inl,
     by rintro (i|⟨⟩) <;> rfl,by rintro (_|i) <;> rfl⟩
  have k := h.reindex e
  have l : (B.axes.comp (C : E →+* MvPolynomial B.ι E)).FormalChart
      (Sum.elim (B.axes ∘ X) (fun _ : Unit => B.t)) := by
    rw [axes,eval₂Hom_comp_C]
    convert k using 1
    funext i
    cases i
    · simp [e,splice]
    · rfl
  exact l.of_comp (RingHom.formalChart_X ..).unramCoord

theorem smooth_near {Y : Scheme.{0}} (π : Y ⟶ Sp B.Y.A) {x : Y}
    {a b u : Y.Os x}
    (c : (π ≫ B.forget).Coord x (Node.cross a b)) (na : ¬ IsUnit a) (hu : IsUnit u)
    (e : π.rawMap (Sp.raw B.t) x = u*a*b) :
    ∀ᶠ y in 𝓝 x, B.t ∉ (π y).asIdeal → π.SmoothAt y := by
  have rt : Y.RegAt x (π.rawMap (Sp.raw B.t)) := Scheme.RegAt.map _ _ (Sp.regAt_raw _ _)
  filter_upwards [Node.near rt c na hu e] with y hy ht
  have v : IsUnit (π.rawMap (Sp.raw B.t) y) :=
    ((Sp.raw_unit_iff _ _).mpr ht).map (π.mapOs y)
  exact Scheme.Hom.Coord.smoothAt_of_comp (hy v) (B.time_chart _)

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.smooth_near
