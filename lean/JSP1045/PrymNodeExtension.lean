import JSP1045.PrymNodeCartLift

/-! Extend the projection of a punctured chart to a constant field.
No extension of the entire punctured family is used. -/
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence Analytic
variable {S T : Scheme.{0}} {X : SFT S} {Y : SFT T} {v : S ⟶ T}
    {D : Type} [TopologicalSpace D] [Plots D]
    {g : D → Y.X.pt ℂ} {x : D} {b : S.pt ℂ}

def anchored (a : SFT.Cart v X Y) (x₀ : X.X.pt ℂ) (g : D → Y.X.pt ℂ)
    (b : S.pt ℂ) := liftChart a x₀ g (fun _ => b)

lemma anchored_hol (a : SFT.Cart v X Y) (x₀ : X.X.pt ℂ)
    (hg : HolAt g x) (h : ∀ᶠ z in 𝓝 x, Y.π.pt (g z) = v.pt b) :
    HolAt (anchored a x₀ g b) x ∧
      ∀ᶠ z in 𝓝 x, a.hom.pt (anchored a x₀ g b z) = g z ∧
        X.π.pt (anchored a x₀ g b z) = b := by
  have e := h.mono fun z hz => liftChart_eq (g := g) (u := fun _ => b) a x₀ hz
  refine ⟨a.pb.regAt_pt_iff.mpr ⟨hg.congr (e.mono fun _ h' => h'.1.symm),?_⟩,e⟩
  exact (show HolAt (fun _ : D => b) x from regAt_const).congr (e.mono fun _ h' => h'.2.symm)

lemma anchored_match (a : SFT.Cart v X Y) (x₀ : X.X.pt ℂ)
    (u : X.X.pt ℂ) (eq : a.hom.pt u = g x) (base : X.π.pt u = b) :
    u = anchored a x₀ g b x := by
  have e : Y.π.pt (g x) = v.pt b := by rw [← eq,← base,← pt.pt_comp,a.over,pt.pt_comp]
  have h := liftChart_eq (g := g) (u := fun _ => b) a x₀ e
  exact a.pb.pt_ext (eq.trans h.1.symm) (base.trans h.2.symm)

lemma anchored_eq (a : SFT.Cart v X Y) (x₀ : X.X.pt ℂ) {z w : D}
    (h : g z = g w) : anchored a x₀ g b z = anchored a x₀ g b w := by
  exact congrArg (fun u => anchored a x₀ (fun _ : D => u) b z) h

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.anchored_hol
#print axioms JSP1045.Prym.Graph.anchored_match
