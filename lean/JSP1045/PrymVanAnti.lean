import JSP1045.PrymVanReturn

/-! Identification of the quotient by ambient classes with the minus
eigenspace of the deck involution, compatible with transport. -/
noncomputable section
namespace JSP1045.Prym.Vanishing.Deck.Ambient
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Curves VanPacket

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {a b : F.good} {D : Deck F} (hd : D.Ambient)
include hd

lemma exists_lift (a : F.good) :
    ∃ j : kernel F a →ₗ[ℚ] cohom ℚ (F.Y a) 1, ∀ x,
      toKernel F a (j x) = x ∧ D.star a (j x) = -j x := by
  obtain ⟨u,h⟩ := (toKernel F a).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (toKernel_surj F a))
  refine ⟨(2:ℚ)⁻¹ • (u - (D.star a).comp u),fun x => ?_⟩
  have e : toKernel F a (u x) = x := DFunLike.congr_fun h x
  simp only [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,map_smul,map_sub]
  rw [hd.neg,e,D.star_sq,sub_neg_eq_add,← two_smul ℚ x,inv_smul_smul₀ (by norm_num),
    ← neg_sub (u x),smul_neg]
  exact ⟨rfl,rfl⟩

def lift (a : F.good) : kernel F a →ₗ[ℚ] cohom ℚ (F.Y a) 1 := (hd.exists_lift a).choose

lemma lift_toKernel (x : kernel F a) : toKernel F a (hd.lift a x) = x :=
  ((hd.exists_lift a).choose_spec x).1

lemma lift_anti (x : kernel F a) : D.star a (hd.lift a x) = -hd.lift a x :=
  ((hd.exists_lift a).choose_spec x).2

lemma toKernel_lift (x : cohom ℚ (F.Y a) 1) (h : D.star a x = -x) :
    hd.lift a (toKernel F a x) = x := by
  let y := hd.lift a (toKernel F a x)
  have e : D.star a (y-x) = y-x := (hd _ _).mpr (by
    rw [map_sub,show toKernel F a y = _ from hd.lift_toKernel _,sub_self])
  rw [map_sub,show D.star a y = -y from hd.lift_anti _,h,← neg_sub'] at e
  have z : (2:ℚ) • (y-x) = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact e
  exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_left (by norm_num))

lemma lift_action (q : Path a b) (x : kernel F a) :
    hd.lift b (action (.mk q) x) = pullH ℚ (F.route q) 1 (hd.lift a x) := by
  have h := action_toKernel q (hd.lift a x)
  rw [hd.lift_toKernel] at h
  rw [h,hd.toKernel_lift]
  rw [D.commute,hd.lift_anti,map_neg]

end JSP1045.Prym.Vanishing.Deck.Ambient
#print axioms JSP1045.Prym.Vanishing.Deck.Ambient.lift_action
