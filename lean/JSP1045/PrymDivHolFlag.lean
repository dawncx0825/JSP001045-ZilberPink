import JSP1045.PrymDivPullFlag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 95000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems Geo
open OAI.AlgebraicGeometry.ZilberPink Coefficients

attribute [local irreducible] CxSh.god CxSh.sectionCx Cx.H Cx.Hom.H
  CxSh.Arrow.onSection CxSh.Arrow.rg CxSh.intoRsections
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  Cell.periodN Cell.F Cell.coh
variable {J : Hall} {k : ℕ}
    {Y : SchFT J.A} {l : Y ⟶ Y} {V : Coeff J (Fin k)}
    {A : Type} [CommRing A] {σ : J.A →+* A} {W : SchFT A}
    (b : Cart (Sp.map σ) W Y) {N : AntiMarking Y l V.toArithmeticSystem}

private theorem use_flag [Extraction] [Geo.Comparison] [IsProjective W.π]
    (h : FlagsAnti V N) {z : (single W).HN 1} (hz : FromGlobal z)
    (s : J.Mark) (t : A →+* ℂ)
    (hh : (Sp.map σ).pt (Sp.pt t) = J.seat (J.loc s))
    (δ : W ⟶ W) (x : Fin k → ℂ)
    (eq : (Cell.Along.singleCart b).pullB ℂ 1 hh (N.readC s x) =
      (single W).periodN t 1 z -
        pullB (Sp.pt t) ℂ 1 (singleMap δ) ((single W).periodN t 1 z))
    {K : Type} [Field K] (r : A →+* K) (s₀ : K →+* ℂ)
    (h₀ : s₀.comp r = t) {Z : SchFT K} (a : Cart (Sp.map r) Z W) :
    x ∈ V.flag s 1 := by
  let w := hol_pt_comp h₀
  let e := (Sp.map_comp r σ).symm
  let f := Cell.Along.singleCart a
  let g := Cell.Along.singleCart b
  have ca := Cell.Along.isCart_singleCart a
  have cb := Cell.Along.isCart_singleCart b
  refine h s₀ (Z := Z) (φ := r.comp σ) (f.comp' g _ e)
    (ca.comp' cb _ e) s (Cell.Along.pt_comp' w hh e) x ?_
  rw [Cell.Along.pullB_comp' ℂ 1 w hh _ e f g]
  unfold g
  rw [eq]
  exact pull_flag hz t δ r s₀ h₀ Z a (a.liftMap a δ) (a.comm_liftMap a δ)

theorem FlagsAnti.holomorphic [Extraction] [Geo.Comparison] [IsProjective W.π]
    (h : FlagsAnti V N) {z : (single W).HN 1} (hz : FromGlobal z)
    (s : J.Mark) (t : A →+* ℂ) (ht : t.comp σ = J.eval s)
    (δ : W ⟶ W) (x : Fin k → ℂ)
    (eq : (Cell.Along.singleCart b).pullB ℂ 1 (hol_pt_comp ht) (N.readC s x) =
      (single W).periodN t 1 z -
        pullB (Sp.pt t) ℂ 1 (singleMap δ) ((single W).periodN t 1 z)) :
    x ∈ V.flag s 1 := by
  have hh : (Sp.map σ).pt (Sp.pt t) = J.seat (J.loc s) := hol_pt_comp ht
  have ex : ∃ (K : Type) (_ : Field K) (r : A →+* K) (s₀ : K →+* ℂ),
      s₀.comp r = t := ⟨ℂ, inferInstance, t, RingHom.id ℂ, RingHom.id_comp t⟩
  obtain ⟨K,_,r,s₀,h₀⟩ := ex
  exact use_flag b h hz s t hh δ x eq r s₀ h₀ (W.cart (Sp.map r))

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.FlagsAnti.holomorphic
end

