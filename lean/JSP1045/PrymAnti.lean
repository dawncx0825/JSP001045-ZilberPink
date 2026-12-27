import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-! Cohomology of a symmetric excision square. The map from relative
cohomology to the anti-invariant space is given by extension from one
component followed by subtraction of its translate. -/
noncomputable section
namespace JSP1045.Prym.Anti
open Function Set OAI.NumberTheory.Transcendence Cx
variable {A B D : Cx} {t l : A ⟶ₖ B} {r : B ⟶ₖ D}
  (m : IsCart t l r r) (d : A ⟶ₖ A) (p : B ⟶ₖ A)
  (td : t.comp d = l) (ld : l.comp d = t) (dd : d.comp d = Hom.id A)
  (tp : t.comp p = Hom.id B) (dp : d.comp p = p)

include td ld m in
lemma killed {i : ℤ} (x : A.H i) (a : t.H i x = 0) (b : l.H i x = 0) : d.H i x = -x := by
  obtain ⟨z,rfl⟩ := (m.left_exact (show i-1+1=i by omega) x).mp ⟨a,b⟩
  have e := m.naturality m.flip d (Hom.id _) (Hom.id _) (Hom.id _)
    (by simpa using ld.symm) (by simpa using td.symm) (by simp) (by simp)
    (show i-1+1=i by omega) z
  simpa only [Hom.id_H,AddMonoidHom.id_apply, m.flip_δ] using e.symm

lemma no_two {G : Type*} [AddCommGroup G] [Module ℚ G] (x : G) (e : x = -x) : x = 0 := by
  have h : (2 : ℚ) • x = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact e
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

include tp in
lemma pi_inj (i : ℤ) : Injective ((fiber.π t).H i) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  have j := show i-1+1=i by omega
  obtain ⟨y,rfl⟩ := ((fiber.les t).left j x).mp hx
  apply ((fiber.les t).right j y).mpr
  exact ⟨p.H _ y,by rw [← AddMonoidHom.comp_apply,← Hom.comp_H,tp]; simp⟩

def antiMap (t : A ⟶ₖ B) (d : A ⟶ₖ A) (i : ℤ) : (fiber t).H i →+ A.H i :=
  (fiber.π t).H i - (d.H i).comp ((fiber.π t).H i)

include m td ld tp in
lemma anti_inj (i : ℤ) [Module ℚ (A.H i)] : Injective (antiMap t d i) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  let y := (fiber.π t).H i x
  have e : y = d.H i y := sub_eq_zero.mp hx
  have a : t.H i y = 0 := ((fiber.les t).mid i y).mpr ⟨x,rfl⟩
  have b : l.H i y = 0 := by
    rw [← td, Hom.comp_H, AddMonoidHom.comp_apply,← e,a]
  have z := no_two y (e.trans (killed m d td ld y a b))
  exact pi_inj p tp i (z.trans (map_zero _).symm)

include dd dp tp in
lemma anti_range (i : ℤ) [Module ℚ (A.H i)] :
    range (antiMap t d i) = {x | d.H i x = -x} := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    let y := (fiber.π t).H i w
    change d.H i (y - d.H i y) = -(y - d.H i y)
    rw [map_sub,← AddMonoidHom.comp_apply (d.H i) (d.H i),← Hom.comp_H,dd]
    simp
  · intro he
    change d.H i x = -x at he
    let y := (2:ℚ)⁻¹ • x
    have half : y+y = x := by
      rw [← two_smul ℚ]
      exact smul_inv_smul₀ two_ne_zero _
    have a : d.H i y = -y := by
      have z : d.H i y + d.H i y = -(y+y) := by rw [← map_add,half,he]
      apply eq_neg_of_add_eq_zero_left
      apply no_two
      rw [eq_neg_iff_add_eq_zero, add_add_add_comm,z,neg_add_cancel]
    have ker : t.H i (y - p.H i (t.H i y)) = 0 := by
      rw [map_sub,← AddMonoidHom.comp_apply,← Hom.comp_H,tp]
      simp
    obtain ⟨w,hw⟩ := ((fiber.les t).mid i _).mp ker
    refine ⟨w,?_⟩
    unfold antiMap
    simp only [AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,hw,map_sub,a]
    rw [← AddMonoidHom.comp_apply (d.H i),← Hom.comp_H,dp]
    rw [← half]
    abel

end JSP1045.Prym.Anti
#print axioms JSP1045.Prym.Anti.anti_inj
#print axioms JSP1045.Prym.Anti.anti_range
