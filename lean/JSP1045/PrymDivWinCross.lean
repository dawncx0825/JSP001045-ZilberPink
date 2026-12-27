import JSP1045.PrymDivWinRep
set_option linter.unusedSectionVars false
/-! Realize the transition on the common analytic patch, then use
path connectedness of its trace in each component of the fibre. -/
noncomputable section
set_option maxHeartbeats 620000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Function Filter Topology
open OAI.NumberTheory.Transcendence Geo Cx Cell LogFam Betti Analytic
variable {R : Type} [CommRing R] {Z : SchFT R} (σ : R →+* ℂ)
    {U V : Opens Z.X} {u w : (omega Z).Raw} {g : Z.X.Raw}
    (a : Patched (od Z) U V u w g)
variable [Smooth Z.π] [Geo.Comparison]

theorem Patched.cocycles (dim : ∀ x, Z.π.rdim x = 1) :
    ∃ c d, (cochain ℂ (Z.pt (Sp.pt σ))).Cycle c ∧
      (cochain ℂ (Z.pt (Sp.pt σ))).Cycle d ∧
      (cochain ℂ (Z.pt (Sp.pt σ))).cl c = rawN Z σ 1 a.realizedN ∧
      (cochain ℂ (Z.pt (Sp.pt σ))).cl d = rawN Z σ 1 a.realizedN ∧
      (∀ x : Z.pt (Sp.pt σ), x.val.support ∈ U → LocalPrimitive Z (Sp.pt σ) c u x) ∧
      (∀ x : Z.pt (Sp.pt σ), x.val.support ∈ V → LocalPrimitive Z (Sp.pt σ) d w x) ∧
      ∀ {x y : Z.pt (Sp.pt σ)} (p : Path x y), x.val.support ∈ (U ⊓ V : Opens Z.X) →
        y.val.support ∈ (U ⊓ V : Opens Z.X) →
        pathEval p c - pathEval p d = y.val.eval g - x.val.eval g := by
  let I := U ⊓ V
  have hu := patch_smooth (Z := Z) σ U
  have hv := patch_smooth (Z := Z) σ V
  have := patch_smooth (Z := Z) σ I
  let t := patchInc (Z := Z) σ I
  let j := patchInc (Z := Z) σ U
  let r := patchInc (Z := Z) σ V
  let k := patchPiece (Z := Z) σ U
  let l := patchPiece (Z := Z) σ V
  let s := patchPiece (Z := Z) σ I
  obtain ⟨c,hc,rc,ec,lc⟩ := window_rep (U := U) (u := u) σ (RingHom.id_comp σ) a j k a.l (low_curve dim)
  obtain ⟨d,hd,rd,ed,ld⟩ := window_rep (U := V) (u := w) σ (RingHom.id_comp σ) a r l a.r (low_curve dim)
  refine ⟨c,d,hc,hd,rc,rd,?_,?_,?_⟩
  · intro x hx
    obtain ⟨z,rfl⟩ := Set.ext_iff.mp (patch_range (Z := Z) σ U) x |>.mpr hx
    exact lc z
  · intro x hx
    obtain ⟨z,rfl⟩ := Set.ext_iff.mp (patch_range (Z := Z) σ V) x |>.mpr hx
    exact ld z
  intro x y p hx hy
  let i := (Z.baseChange (Sp.map σ)).openIncl (show patchOpen (Z := Z) σ I ≤ patchOpen (Z := Z) σ U from fun _ h => h.1)
  let v := (Z.baseChange (Sp.map σ)).openIncl (show patchOpen (Z := Z) σ I ≤ patchOpen (Z := Z) σ V from fun _ h => h.2)
  have ei : i ≫ j = t := (Z.baseChange (Sp.map σ)).openIncl_imm _
  have ev : v ≫ r = t := (Z.baseChange (Sp.map σ)).openIncl_imm _
  let f := localArrow σ t
  have hf : IsOpenEmbedding f :=
    ((Z.cart (Sp.map σ)).ptHomeo (hol_pt_comp (RingHom.id_comp σ))).isOpenEmbedding.comp (t.hom.isOpenEmbedding_an t.over)
  have hI := patch_range (Z := Z) σ I
  obtain ⟨x',rfl⟩ := (Set.ext_iff.mp hI x).mpr hx
  obtain ⟨y',rfl⟩ := (Set.ext_iff.mp hI y).mpr hy
  apply compare_increment hc hd (rc.trans rd.symm) f
    (fun z => z.val.eval g) (fun q => crossing σ a k l s i v ei ev hc hd ec ed q) p
  exact connect_chart f hf (fun z => z.val) (fun _ => regAt_subtype_val) I.isOpen hI p

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Patched.cocycles
end
