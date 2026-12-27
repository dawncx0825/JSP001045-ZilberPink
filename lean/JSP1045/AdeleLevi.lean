import OAI.AlgebraicGeometry.ZilberPink.Pink.Levi
import OAI.AlgebraicGeometry.ZilberPink.Pink.AdelicMaps

/-! The unipotent factor of a Levi decomposition over a rational
algebra is detected by the defining relations over the complex numbers.
The reduction to separating points uses the group cover from
`OAI.NumberTheory.Transcendence.Groups.Group.Model`. -/

noncomputable section
namespace JSP1045.Adelic

open Set Matrix OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Modularity
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem factor_mem {G : QGrp} (U : G.QSub) (r : G.Hom G)
    (h : ∀ x : G, (x * (r x)⁻¹).val ∈ U.sub)
    {R : Type} [CommRing R] [Algebra ℚ R] (x : G.ptsOn R) :
    (x * (r.onPts R x)⁻¹).val ∈ modelPoints ℚ (U.sub : Set (GL G.n ℂ)) R := by
  obtain ⟨P,_,_,p,_,a,b,rfl,-,hp,-,he⟩ := G.rational.exists_group_pair_cover x x
  change (G.post a p * (r.onPts R (G.post a p))⁻¹).val ∈ _
  rw [r.onPts_post, ← map_inv, ← map_mul]
  apply modelPoints.map_mem a
  refine modelPoints.mem_of_forall he fun z => subset_modelPoints ℚ ?_
  change (G.post (b z) (p * (r.onPts P p)⁻¹)).val ∈ U.sub
  have t : G.post (b z) p = _ := hp z
  rw [map_mul, map_inv, ← r.onPts_post, t, r.onPts_complex, ← map_inv, ← map_mul]
  exact h z.1

theorem adelic_levi {G : QGrp} {L : G.QSub} (l : L.Levi) (x : G.af) :
    ∃ (u : G.unipRad.group.af) (y : L.group.af),
      G.unipRad.inc.af u * L.inc.af y = x := by
  obtain ⟨p,b,hp⟩ := QGrp.QSub.Levi.projection l
  have h (z : G) : (z * ((L.inc.comp p) z)⁻¹).val ∈ G.unipRad.sub := by
    apply (hp.2 _).mp
    change p (z * (L.inc (p z))⁻¹) = 1
    rw [map_mul, map_inv, b (p z), mul_inv_cancel]
  have hm := factor_mem G.unipRad (L.inc.comp p) h (R := Af) x
  rw [L.inc.onPts_comp] at hm
  let u : G.unipRad.group.af := ⟨_, hm⟩
  have e : G.unipRad.inc.af u = x * (L.inc.af (p.af x))⁻¹ :=
    Subtype.ext (G.unipRad.inc_onPts u)
  exact ⟨u, p.af x, by rw [e, inv_mul_cancel_right]⟩

end JSP1045.Adelic
#print axioms JSP1045.Adelic.adelic_levi
