import JSP1045.PinkGrowthMetric
import OAI.AlgebraicGeometry.ZilberPink.Pink.DerivedGroup

/-! The derived Lie algebra gives a bounded real section of the adjoint
map. Central directions have type (0,0), so the section preserves the
condition needed by the complex half-plane. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups Set Matrix DirectSum
open QGrp Hodge
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

variable {G H : QGrp} {a : G.Hom H}

lemma day_of_adjoint (ha : a.Adjoint) (h : Hodge G) {v : G.lie}
    (hv : a.d v ∈ (h.map a).day) : v ∈ h.day := by
  have eq : h.day.map a.d.toLinearMap = (h.map a).day :=
    map_adj_full (h := h) (k := h.map a) a (fun _ => rfl) ha.1 (fun i => 0 ≤ i.1)
  rw [← eq] at hv
  obtain ⟨w,hw,e⟩ := hv
  have u : a.d (v-w) = 0 := by rw [map_sub,show a.d w = a.d v from e,sub_self]
  have b : v-w ∈ h.adj.piece (0,0) := h.adj_mem_piece.mpr fun t => by
    rw [(ha.d_eq_zero _).mp u]
    simp [char]
  have k := h.day.add_mem (h.still_day b) hw
  rwa [sub_add_cancel] at k

structure AdjointSection (a : G.Hom H) where
  lift : H.lie →ₗ[ℂ] G.lie
  section_d : ∀ v, a.d (lift v) = v
  bracket : ∀ v w, lift ⁅v,w⁆ = ⁅lift v,lift w⁆
  real : ∀ v ∈ H.clear, lift v ∈ G.clear
  derived : ∀ v, G.ex (lift v) ∈ commutator G

theorem section_exists (ha : a.Adjoint) (c : G.Conn) (r : G.Red) :
    Nonempty (AdjointSection a) := by
  let i := (G.der c).inc
  let f := a.comp i
  have inj : Function.Injective f.d := f.inj_d_iff.mpr (ha.finite_der c r)
  let l := LinearEquiv.ofBijective f.d.toLinearMap ⟨inj,f.surj_d (ha.surj_der c r)⟩
  have eq (v) : f.d (l.symm v) = v := l.apply_symm_apply v
  refine ⟨⟨i.d.toLinearMap.comp l.symm.toLinearMap,fun v => ?_,?_,?_,?_⟩⟩
  · exact (i.d_comp a _).symm.trans (eq v)
  · intro v w
    have b : l.symm ⁅v,w⁆ = ⁅l.symm v,l.symm w⁆ := inj (by
      rw [eq,LieHom.map_lie,eq,eq])
    change i.d (l.symm ⁅v,w⁆) = ⁅i.d (l.symm v),i.d (l.symm w)⁆
    rw [b,LieHom.map_lie]
  · intro v hv
    have e : (G.der c).group.lieCc (l.symm v) = l.symm v := inj (by
      rw [f.d_cc,eq]
      exact hv)
    change G.lieCc (i.d (l.symm v)) = i.d (l.symm v)
    rw [← i.d_cc,e]
  · intro v
    rw [← G.inside_der c]
    change G.ex (i.d (l.symm v)) ∈ (G.der c).inside
    rw [← i.map_ex]
    exact (G.der c).inc_mem _

lemma AdjointSection.bound (s : AdjointSection a) :
    ∃ B : ℝ, 0 < B ∧ ∀ v, ‖(s.lift v).val‖ ≤ B * ‖v.val‖ := by
  obtain ⟨q,hq⟩ := H.inLie.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ e => Subtype.ext e))
  let T := ((G.inLie.comp s.lift).comp q).toContinuousLinearMap
  obtain ⟨B,h,b⟩ := T.bound
  refine ⟨B,h,fun v => ?_⟩
  have k := b (H.inLie v)
  change ‖G.inLie (s.lift (q (H.inLie v)))‖ ≤ _ at k
  rw [show q (H.inLie v) = v from DFunLike.congr_fun hq v] at k
  exact k

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.section_exists
#print axioms JSP1045.PinkGrowth.day_of_adjoint
