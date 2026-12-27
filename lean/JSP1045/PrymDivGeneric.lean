import JSP1045.PrymBaseChange

/-! Base change to the generic point of the punctured parameter scheme. -/
set_option maxHeartbeats 185000

noncomputable section
namespace JSP1045.Prym.Graph

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell Geo Function Groups Matrix
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems MumfordTate
open JSP1045.BettiFrame JSP1045.BettiFrame.Family

variable [Mixed] {A : Type} [CommRing A] [LogFam.EvalFacts]

section
open LogModel
variable {K : Hall} {X : Cell (SchFT K.A)} {Y : Cell (SchFT A)}
  {d : K.A →+* A} {f : Along Y X (Sp.map d)} (c : f.IsCart)

omit [Mixed] [LogFam.EvalFacts] in
private theorem cart_iso {Y' : Cell (SchFT A)} {f' : Along Y' X (Sp.map d)}
    (a : f.IsCart) (b : f'.IsCart) (i : ℤ) (h : IsBC d (f'.pullN i)) :
    IsBC d (f.pullN i) := by
  have t : Bijective (pullN i (a.iso b).hom) := Cx.iso_qiso (pullIso (Geo.N A) (a.iso b)) i
  refine (((IsBC.iff_bijective_id _).mpr t).comp h).congr rfl (fun x => ?_)
  conv_rhs => rw [← a.lcomp_iso_hom b]
  rw [Along.pullN_apply, Along.pullN_apply, Along.pull_lcomp, Cx.Hom.comp_H]
  rfl

omit [Mixed] [LogFam.EvalFacts] in
private theorem log_bc [IsRegularRing A] {W : Cell (SNC K.A)} (e : X ≅ inside W)
    (s : FilteredBundle W) (i : ℤ) (a : f.IsCart) : IsBC d (f.pullN i) := by
  have := IsRegularRing.of_smooth K.E K.A
  obtain ⟨g,hg,eq⟩ := compose_iso i e (cart W d)
  apply cart_iso a hg i
  apply ((IsBC.iff_bijective_id _).mpr (enter_bijective e i)).of_comp
  let u := (restrict (outer W d)).HLinear (restrict_linear _) i
  letI := (d.comp (algebraMap ℚ K.A)).toAlgebra
  have hu : Bijective u := qiso_restrict (outer W d) i
  refine (((IsBC.iff_bijective_id u).mpr hu).comp (s.bc d i)).congr rfl (fun x => ?_)
  exact (Cx.square_H_apply (square W d) x).symm.trans (eq (restrictClass W x)).symm

theorem regular_change [IsRegularRing A] (a : f.IsCart) (h : Compatible X) (i : ℤ) : IsBC d (f.pullN i) := by
  obtain ⟨W,⟨e⟩⟩ := h
  exact log_bc e.symm (filtered W) i a


end

theorem generic_coordinates {K : Hall} [IsRegularRing A]
    {X : Cell (SchFT K.A)} {Y : Cell (SchFT A)} {d : K.A →+* A}
    {f : Along Y X (Sp.map d)} (a : f.IsCart) (h : Compatible X)
    {n : Type} [Fintype n] {i : ℤ} (b : Basis n K.A (X.HN i))
    (z : Y.HN i) :
    ∃ v : n → A, z = ∑ j, v j • f.pullN i (b j) := by
  have c := regular_change a h i
  let u := c.basis b
  refine ⟨fun i => u.repr z i,?_⟩
  have eq (j : n) : u j = f.pullN i (b j) := c.basis_apply b j
  simpa only [eq] using (u.sum_repr z).symm

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.generic_coordinates
