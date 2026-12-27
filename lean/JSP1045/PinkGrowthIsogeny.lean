import JSP1045.PinkGrowthMahler
import OAI.AlgebraicGeometry.ZilberPink.Boundary.FixedPoints
import OAI.NumberTheory.Transcendence.Arith.Geometry.HermiteProof
import OAI.NumberTheory.Transcendence.Groups.Arith.Isogeny

/-! Lifting compact reduction from the adjoint quotient to the derived group.
The integral image has finite index up to commensurability by Hermite's
theorem. A finite kernel then controls the inverse image of a compact set. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups Set
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Arith.Hermite.assemblyStep

variable {G H R : QGrp} {X : Type}

lemma through_isogeny (f : H.Hom R) (i : H.Hom G) (sur : Function.Surjective f)
    (fin : Finite f.hom.ker) {Γ : Subgroup G} (l : VLe (G.pts ℤ) Γ)
    (v : X → H) {K : Set R} (ck : IsCompact K)
    (c : ∀ x, ∃ g ∈ R.pts ℤ, g * f (v x) ∈ K) :
    ∃ C : Set H, IsCompact C ∧ ∀ x, ∃ u : H, i u ∈ Γ ∧ u * v x ∈ C := by
  have vi : VLe (H.pts ℤ) (Γ.comap i.hom) :=
    (VLe.map_iff _).mp ((vle_map_integral H.rational i.regular i.rationalOn_rep).trans l)
  have vf : VLe (R.pts ℤ) ((H.pts ℤ).map f.hom) :=
    vle_integral_map H.rational R.rational H.closed R.closed f.regular f.rationalOn_rep sur fin
  obtain ⟨U,k,t⟩ := finite_cover_vle (vf.trans (vi.map f.hom)) (fun x => f (v x)) ck c
  refine ⟨_,(Boundary.proper f fin).isCompact_preimage k,fun x => ?_⟩
  obtain ⟨_,⟨u,hu,rfl⟩,e⟩ := t x
  exact ⟨u,hu,show f (u * v x) ∈ U from by rw [map_mul]; exact e⟩

theorem adjoint_cover {m : PointedDomain} (red : m.P.Red) {a : m.P.Hom R}
    (ha : a.Adjoint) (N : m.Level) (v : X → m.P) (der : ∀ x, v x ∈ commutator m.P)
    {K : Set R} (ck : IsCompact K)
    (c : ∀ x, ∃ g ∈ R.pts ℤ, g * a (v x) ∈ K) :
    ∃ C : Set m.P, IsCompact C ∧ ∀ x,
      ∃ u ∈ m.Gamma N, u ∈ commutator m.P ∧ u * v x ∈ C := by
  let D := m.P.der m.D.conn
  have d (x) : v x ∈ D.inside := by rw [← m.P.inside_der m.D.conn] at der; exact der x
  let w (x) : D.group := ⟨_,d x⟩
  obtain ⟨U,k,t⟩ := through_isogeny (a.comp D.inc) D.inc
    (ha.surj_der m.D.conn red) (ha.finite_der m.D.conn red)
    (m.peak_arithmetic N).commensurable.vle' w ck c
  refine ⟨_,k.image D.inc.continuous,fun x => ?_⟩
  obtain ⟨u,hu,e⟩ := t x
  refine ⟨D.inc u,hu,?_,_,e,map_mul D.inc.hom u (w x)⟩
  rw [← m.P.inside_der m.D.conn]
  exact D.inc_mem _

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.adjoint_cover
