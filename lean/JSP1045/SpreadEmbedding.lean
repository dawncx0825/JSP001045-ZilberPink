import JSP1045.WordChart
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison

/-! A single semialgebraic realization of all smooth affine fibers,
immersive also after changing the base to the complex point. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Module Opposite SFT Set Filter _root_.Topology
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic Effective
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData

variable {H : Hall} (X : SchFT H.A)

local notation "bc" t:arg => Sp.map (Sol.toRingHom t)

lemma fiber_lift_embedding (t : H.Pt) :
    HolEmbedding (X.cart (bc t) |>.an (hol_pt_comp (RingHom.id_comp t.toRingHom))) := by
  let p := (X.cart (bc t)).pb
  let e := hol_pt_comp (RingHom.id_comp t.toRingHom)
  exact HolEmbedding.ofHomeomorph (p.anHomeomorph e)
    (p.regAt_anHomeomorph e) (p.regAt_anHomeomorph_symm e)

set_option maxHeartbeats 450000 in
lemma spread_embedding [IsAffine X.X] [Smooth X.π] :
    ∃ (J : Type) (_ : Fintype J) (F : TotalSpace H X → J → ℂ),
      Continuous F ∧ SA univ F ∧ ∀ t, HolImmersion (F ∘ fiberPt t X) := by
  obtain ⟨J,_,i,w,hi⟩ := exists_isClosedImmersion_affineSpace X.π
  let := Fintype.ofFinite J
  let F := fun z : TotalSpace H X => AffineSpace.ptCoord (i.pt z.val)
  refine ⟨J,inferInstance,F,?_,?_,?_⟩
  · exact (AffineSpace.ptHomeomorph J (Sp H.A)).continuous.snd.comp
      (i.continuous_pt.comp continuous_subtype_val)
  · refine SA.pi fun j => ?_
    simp only [← AffineSpace.eval_raw]
    exact ((SA.pt i).comp SA.self.val).eval_reg fun _ => AffineSpace.regAt_raw _ _
  · intro t
    let e := AffineSpace.anChart J (H.seat t)
    have he : HolImmersion e := fun z => (e.holIsoAt (x := z) (by simp [e])).holImmersionAt
    have u := i.holEmbedding_an (s := H.seat t) w
    have v := fiber_lift_embedding X t
    have k := he.comp (u.comp v).holImmersion
    convert k using 1
    funext z; rfl

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.spread_embedding
