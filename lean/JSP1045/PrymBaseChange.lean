import JSP1045.MarkLocalFrame

noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell Geo Function Groups Matrix
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems MumfordTate
open JSP1045.BettiFrame JSP1045.BettiFrame.Family

variable [Mixed] {H : Hall} [LogFam.EvalFacts]

section
open LogModel
variable {K : Hall} {X : Cell (SchFT K.A)} {Y : Cell (SchFT H.A)}
  {d : K.A →+* H.A} {f : Along Y X (Sp.map d)} (c : f.IsCart)

omit [Mixed] [LogFam.EvalFacts] in
private theorem cart_iso {Y' : Cell (SchFT H.A)} {f' : Along Y' X (Sp.map d)}
    (a : f.IsCart) (b : f'.IsCart) (i : ℤ) (h : IsBC d (f'.pullN i)) :
    IsBC d (f.pullN i) := by
  have t : Bijective (pullN i (a.iso b).hom) := Cx.iso_qiso (pullIso (Geo.N H.A) (a.iso b)) i
  refine (((IsBC.iff_bijective_id _).mpr t).comp h).congr rfl (fun x => ?_)
  conv_rhs => rw [← a.lcomp_iso_hom b]
  rw [Along.pullN_apply, Along.pullN_apply, Along.pull_lcomp, Cx.Hom.comp_H]
  rfl

omit [Mixed] [LogFam.EvalFacts] in
private theorem log_bc {W : Cell (SNC K.A)} (e : X ≅ inside W)
    (s : FilteredBundle W) (i : ℤ) (a : f.IsCart) : IsBC d (f.pullN i) := by
  have := IsRegularRing.of_smooth K.E K.A
  have := IsRegularRing.of_smooth H.E H.A
  obtain ⟨g,hg,eq⟩ := compose_iso i e (cart W d)
  apply cart_iso a hg i
  apply ((IsBC.iff_bijective_id _).mpr (enter_bijective e i)).of_comp
  let u := (restrict (outer W d)).HLinear (restrict_linear _) i
  have hu : Bijective u := qiso_restrict (outer W d) i
  refine (((IsBC.iff_bijective_id u).mpr hu).comp (s.bc d i)).congr rfl (fun x => ?_)
  exact (Cx.square_H_apply (square W d) x).symm.trans (eq (restrictClass W x)).symm

theorem base_change (a : f.IsCart) (h : Compatible X) (i : ℤ) : IsBC d (f.pullN i) := by
  obtain ⟨W,⟨e⟩⟩ := h
  exact log_bc e.symm (filtered W) i a


theorem period_test (h : Compatible X) (i : ℤ) :
    Module.Finite K.A (X.HN i) ∧ Projective K.A (X.HN i) ∧
    ∀ t : K.A →+* ℂ, IsBC t (X.periodN t i) := by
  obtain ⟨W,⟨e⟩⟩ := h
  have := IsRegularRing.of_smooth K.E K.A
  have z := filtered W
  let a := LinearEquiv.ofBijective _ (enter_bijective e.symm i)
  have := z.finite i
  have := z.projective i
  exact ⟨Module.Finite.of_surjective a.toLinearMap a.surjective,
    Module.Projective.of_split a.symm.toLinearMap a.toLinearMap
      (LinearMap.ext fun x => a.apply_symm_apply x),
    period_base_change e.symm i z⟩

end
end JSP1045.Prym

#print axioms JSP1045.Prym.base_change

#print axioms JSP1045.Prym.period_test
