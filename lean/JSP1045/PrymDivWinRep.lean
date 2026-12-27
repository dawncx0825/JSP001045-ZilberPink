import JSP1045.PrymDivWinPeriod
/-! Singular representatives of a patched de Rham class on the
actual family, with the specified local primitive on each window. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 650000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Function Filter Topology
open OAI.NumberTheory.Transcendence Geo Cx Cell LogFam Betti Analytic

section Complex
variable {R K : Type} [CommRing R] [Field K] {Z : SchFT R} (σ : R →+* K)
    {τ : K →+* ℂ} {σ₀ : R →+* ℂ} (eps : τ.comp σ = σ₀)
    {U U₁ V : Opens Z.X} {u u₁ w : (omega Z).Raw} {g : Z.X.Raw}
    (a : Patched (od Z) U₁ V u₁ w g)
    {W : SchFT K}
variable (j : W ⟶ Z.baseChange (Sp.map σ))
    (k : Sh.Piece (chartArrow σ j).base (part U) (Sh.const (TopSite W.X) Unit))

private theorem readOne_germ_over (h : (omega Z).RegOn U u) (x : W.X) :
    let β := (du (Z.cart (Sp.map σ)).over).rawMap u
    let e : j.hom ≫ (Z.baseChange (Sp.map σ)).π = W.π ≫ 𝟙 _ := j.over.trans (Category.comp_id _).symm
    algFormGerm (readOne σ j k h) x =
      (algDiffStalk x).ι ((du e).rawMap β x) := by
  let e : j.hom ≫ (Z.baseChange (Sp.map σ)).π = W.π ≫ 𝟙 _ := j.over.trans (Category.comp_id _).symm
  let d := LogFam.Map.allows (ordinaryMap (Z.cart (Sp.map σ)).over) (j.hom x)
  let t := LogFam.Map.allows (ordinaryMap e) x
  let r := (Z.cart (Sp.map σ)).hom (j.hom x)
  change t.map.f (d.map.f (((od Z).stalk r).ι (u r))) = _
  exact (congrArg t.map.f (d.map_ι (u r))).trans (t.map_ι _)

variable [Smooth W.π] [IsOpenImmersion j.hom] [Geo.Comparison]

include k in
theorem window_rep (l : LocalLift (od Z) U u a.z)
    (low : ∀ x, Subsingleton (((od Z).stalk x).cdga.Piece 2)) :
    ∃ c, (cochain ℂ (Z.pt (Sp.pt σ₀))).Cycle c ∧
      (cochain ℂ (Z.pt (Sp.pt σ₀))).cl c = rawN Z σ₀ 1 a.realizedN ∧
      (restrictSmooth ℂ _).f 1 ((Betti.pull ℂ ((((Z.cart (Sp.map σ)).an (hol_pt_comp eps)).comp (j.an (Sp.pt τ))))).f 1 c) =
        Form.integralCochain 1 (asForm τ (readOne σ j k l.regular)) ∧
      ∀ x : W.pt (Sp.pt τ), LocalPrimitive Z (Sp.pt σ₀) c u ((((Z.cart (Sp.map σ)).an (hol_pt_comp eps)).comp (j.an (Sp.pt τ))) x) := by
  let F := (((Z.cart (Sp.map σ)).an (hol_pt_comp eps)).comp (j.an (Sp.pt τ)))
  have hi : Injective F := ((Z.cart (Sp.map σ)).ptHomeo (hol_pt_comp eps)).injective.comp
    (j.hom.isOpenEmbedding_an j.over).injective
  have ha := readOne_closed σ j k l.regular low
  have eq := window_period σ eps a j k l low
  obtain ⟨b,hb,hc,ee⟩ := Betti.exists_integral_rep (asForm_closed τ ha) eq
  obtain ⟨c,hc₀,hc₁,hc₂⟩ := fit_window F hi (rawN Z σ₀ 1 a.realizedN) hb hc
  refine ⟨c,hc₀,hc₁,by rw [hc₂,ee],?_⟩
  intro x
  have e : j.hom ≫ (Z.baseChange (Sp.map σ)).π = W.π ≫ 𝟙 _ := j.over.trans (Category.comp_id _).symm
  have L := local_calculus (X := W) τ (a := readOne σ j k l.regular)
    (m := (du e).rawMap ((du (Z.cart (Sp.map σ)).over).rawMap u)) (c := b)
    (readOne_germ_over σ j k l.regular) ha hb ee x
  rw [← hc₂] at L
  refine LocalPrimitive.through (m := u) (Z.cart (Sp.map σ)).over ((Z.cart (Sp.map σ)).an (hol_pt_comp eps)) (fun _ => rfl)
    c (cart_hol (Z.cart (Sp.map σ)) (hol_pt_comp eps) (j.an (Sp.pt τ) x)) ?_
  exact LocalPrimitive.through (m := (du (Z.cart (Sp.map σ)).over).rawMap u) e (j.an (Sp.pt τ)) (fun _ => rfl)
    ((Betti.pull ℂ ((Z.cart (Sp.map σ)).an (hol_pt_comp eps))).f 1 c) (j.hom.holIsoAt_an j.over x) L

end Complex
end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.window_rep
end

