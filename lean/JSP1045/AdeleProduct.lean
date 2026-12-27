import JSP1045.AdeleDense
import JSP1045.AdeleReductive
import JSP1045.AdeleUnipChart
import JSP1045.AdeleLevi

/-! Lift compactness from a reductive factor across a dense rational
subgroup. Approximation takes place after conjugating the chosen open
neighbourhood, so no uniform control of Levi representatives is needed. -/
noncomputable section
namespace JSP1045.Adelic
open Set Matrix Topology OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Modularity

theorem product_reps {G N L : QGrp} (i : N.Hom G) (j : L.Hom G)
    (sur : ∀ x : G.af, ∃ (u : N.af) (y : L.af), i.af u * j.af y = x)
    (dn : DenseRange N.diag) (hr : CompactReps L) : CompactReps G := by
  obtain ⟨T,ct,rep⟩ := hr
  let K : G.Level := ⟨_, G.rational.isLevel_standard⟩
  let m (z : G.af × L.af) := z.1 * j.af z.2
  have cm : Continuous m := continuous_fst.mul (j.continuous_af.comp continuous_snd)
  refine ⟨_,(K.property.1.prod ct).image cm,?_⟩
  intro x
  obtain ⟨u,y,rfl⟩ := sur x
  obtain ⟨l,hl⟩ := rep y
  let d := G.diag (j.pts ℚ l)
  let f (z : N.af) := d * i.af (z * u) * d⁻¹
  have cf : Continuous f :=
    (continuous_const.mul (i.continuous_af.comp (continuous_id.mul continuous_const))).mul
      continuous_const
  have mem : u⁻¹ ∈ f ⁻¹' (K.val : Set G.af) := by
    change f u⁻¹ ∈ K.val
    simp [f,i.af_one]
  obtain ⟨w,hw⟩ := dn.exists_mem_open (K.property.2.preimage cf) ⟨_,mem⟩
  refine ⟨j.pts ℚ l * i.pts ℚ w,(f (N.diag w),L.diag l * y),⟨hw,hl⟩,?_⟩
  change (d * i.af (N.diag w * u) * d⁻¹) * j.af (L.diag l * y) = _
  rw [j.af_mul,j.af_diag,i.af_mul,i.af_diag,map_mul]
  change d * _ * d⁻¹ * (d * _) = d * _ * _
  simp only [mul_assoc,inv_mul_cancel_left]

theorem unipotent_dense (G : QGrp) (hu : Unipotent G.sub) : DenseRange G.diag := by
  obtain ⟨ι,_,p,r,h,k⟩ := unip_chart G hu
  exact dense_of_chart p r h k

theorem compact_reps (G : QGrp) : CompactReps G := by
  obtain ⟨L,l⟩ := G.levi
  exact product_reps G.unipRad.inc L.inc (adelic_levi l)
    (unipotent_dense _ G.rind_drop.unip) (reductive_reps _ l.reductive)

theorem finite_cosets (G : QGrp) (K : G.Level) :
    ∃ s : Set G.af, s.Finite ∧ ∀ a : G.af, ∃ b ∈ s,
      ∃ g : G.pts ℚ, b⁻¹ * G.diag g * a ∈ K.val := by
  obtain ⟨C,hc,h⟩ := compact_reps G
  let U (b : G.af) := {z : G.af | b⁻¹ * z ∈ K.val}
  have op (b) : IsOpen (U b) := K.property.2.preimage (continuous_const.mul continuous_id)
  obtain ⟨T,hT⟩ := hc.elim_finite_subcover U op (by
    intro z _
    exact mem_iUnion.mpr ⟨z,by simp [U]⟩)
  refine ⟨T,T.finite_toSet,fun a => ?_⟩
  obtain ⟨g,hg⟩ := h a
  obtain ⟨b,hb,e⟩ := mem_iUnion₂.mp (hT hg)
  exact ⟨b,hb,g,by rw [mul_assoc]; exact e⟩

end JSP1045.Adelic
#print axioms JSP1045.Adelic.product_reps
#print axioms JSP1045.Adelic.unipotent_dense
#print axioms JSP1045.Adelic.compact_reps
#print axioms JSP1045.Adelic.finite_cosets
