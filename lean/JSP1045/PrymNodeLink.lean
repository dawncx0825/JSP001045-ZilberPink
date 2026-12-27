import JSP1045.PrymNodeExtension

/-! Two cartesian squares: one lifts the punctured smoothing, the
other extends its projection over the constant coefficient field.
Both lifts are characterized pointwise on their common domain. -/
noncomputable section
set_option maxHeartbeats 280000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence Analytic
local notation "D" => ℂ × ℂ
variable {S T U V : Scheme.{0}} {Y : SFT S} {Z : SFT T} {P : SFT U} {A : SFT V}
    {ρ : S ⟶ T} {σ : U ⟶ V} {φ : S ⟶ U}
    {b : ℂ → S.pt ℂ} {w : U.pt ℂ} {q : ℂ → T.pt ℂ}
    {F : D → Z.X.pt ℂ} {τ : D → ℂ}
    (j : SFT.Cart ρ Y Z) (a : SFT.Cart σ P A)
    (h : Y.X ⟶ P.X) (d : Z.X ⟶ A.X)

theorem chart_link (over : h ≫ P.π = Y.π ≫ φ) (sq : j.hom ≫ d = h ≫ a.hom)
    (hf : HolAt F 0) (ht : HolAt τ 0) (zero : τ 0 = 0)
    (hn : ∃ᶠ z in 𝓝 0, τ z ≠ 0)
    (proj : ∀ᶠ z in 𝓝 0, Z.π.pt (F z) = q (τ z))
    (anchor : ∀ᶠ z in 𝓝 0, A.π.pt (d.pt (F z)) = σ.pt w)
    (axis : ∀ᶠ t in 𝓝[≠] (0:ℂ), HolAt b t ∧ ρ.pt (b t) = q t ∧ φ.pt (b t) = w) :
    ∃ (G : D → P.X.pt ℂ) (g : D → Y.X.pt ℂ),
      HolAt G 0 ∧ (∀ z t, d.pt (F z) = d.pt (F t) → G z = G t) ∧
      ∀ᶠ z in 𝓝 0, a.hom.pt (G z) = d.pt (F z) ∧ P.π.pt (G z) = w ∧
        (τ z ≠ 0 → HolAt g z ∧ j.hom.pt (g z) = F z ∧
          Y.π.pt (g z) = b (τ z) ∧ h.pt (g z) = G z) := by
  have t := ht.continuousAt.tendsto
  rw [zero] at t
  have ev := t.eventually (eventually_nhdsWithin_iff.mp axis)
  obtain ⟨z,nz,hz,ez⟩ := (hn.and_eventually (proj.and ev)).exists
  let u : Y.X.pt ℂ := ((j.ptHomeo (s := b (τ z)) rfl).symm
    ⟨F z,hz.trans (ez nz).2.1.symm⟩).val
  let l := liftChart j u F (b ∘ τ)
  let r := d.pt ∘ F
  let v : P.X.pt ℂ := h.pt u
  have hr : HolAt r 0 := (d.regAt_pt (F 0)).comp hf
  obtain ⟨hg,he⟩ := anchored_hol (g := r) a v hr anchor
  refine ⟨anchored a v r w,l,hg,fun _ _ eq => anchored_eq (g := r) a v eq,?_⟩
  have hl := liftChart_hol j u hf ht zero proj (axis.mono fun _ k => ⟨k.1,k.2.1⟩)
  filter_upwards [he,hl,ev] with x ex hx ax
  refine ⟨ex.1,ex.2,fun nx => ?_⟩
  obtain ⟨hol,et,base⟩ := hx nx
  change j.hom.pt (l x) = F x at et
  change Y.π.pt (l x) = b (τ x) at base
  refine ⟨hol,et,base,anchored_match (g := r) a v _ ?_ ?_⟩
  · rw [← pt.pt_comp,← sq,pt.pt_comp,et]
    rfl
  · rw [← pt.pt_comp,over,pt.pt_comp,base,(ax nx).2.2]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.chart_link
