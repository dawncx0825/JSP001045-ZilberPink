import JSP1045.PrymVanEquation

/-! Sections near the exceptional points of a quadratic pencil, and
surjectivity onto H¹ of its total space. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence Analytic Betti MumfordTate.M
open Set Function Filter _root_.Topology

variable {M Y X B : Type} [TopologicalSpace M] [TopologicalSpace Y]
    [TopologicalSpace X] [TopologicalSpace B]

lemma root_near {d : M → ℂ} {x : M} (h : ∀ᶠ z in 𝓝 x, ContinuousAt d z)
    (hne : d x ≠ 0) :
    ∃ w : M → ℂ, ∀ᶠ z in 𝓝 x, ContinuousAt w z ∧ w z ^ 2 = d z := by
  let a := fun z => d z / d x
  have one : a x = 1 := div_self hne
  have ca : ContinuousAt a x := h.self_of_nhds.div_const _
  have ha : ∀ᶠ z in 𝓝 x, a z ∈ Complex.slitPlane :=
    ca (Complex.isOpen_slitPlane.mem_nhds (one.symm ▸ Complex.one_mem_slitPlane))
  refine ⟨fun z => Complex.exp ((Complex.log (a z) + Complex.log (d x)) / 2),?_⟩
  filter_upwards [h,ha] with z hz he
  · refine ⟨((((hz.div_const (d x)).clog he).add_const _).div_const _).cexp,?_⟩
    rw [sq,← Complex.exp_add,add_halves,Complex.exp_add,Complex.exp_log
      (Complex.slitPlane_ne_zero he),Complex.exp_log hne]
    exact div_mul_cancel₀ _ hne

namespace Equation
variable {q : C(Y,M)} (E : Equation q)

lemma local_section (x : M) (hx : E.A x ≠ 0) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ ∃ σ : C(W,Y), ∀ w, q (σ w) = w.val := by
  obtain ⟨c,hc,ca,-,cu⟩ := E.frame x
  obtain ⟨w,hw⟩ := root_near ca (mul_ne_zero (pow_ne_zero 2 (hc x)) hx)
  obtain ⟨W,hW,ow,xw⟩ := mem_nhds_iff.mp (hw.and cu)
  have sol (z : W) : (w z / c z)^2 = E.A z + 0 * E.B z := by
    rw [div_pow,(hW z.prop).1.2,zero_mul,add_zero,mul_div_cancel_left₀ _ (pow_ne_zero 2 (hc z))]
  choose f fq ft fu using fun z : W => E.full z 0 _ (sol z)
  have cfq : Continuous (q ∘ f) := continuous_subtype_val.congr fun z => (fq z).symm
  have cft : Continuous (E.t ∘ f) := continuous_const.congr fun z => (ft z).symm
  suffices Continuous f from ⟨W,ow,xw,⟨f,this⟩,fq⟩
  rw [continuous_iff_continuousAt]
  intro z
  let u := fun b => c (q b) * E.u b
  refine lift_continuousAt E.proper (cfq.prodMk cft).continuousAt (u := u) ?_ ?_ ?_
  · intro y h k
    obtain ⟨a,b⟩ := Prod.mk.inj h
    apply E.ext _ _ a b
    unfold u at k
    rw [a] at k
    exact mul_left_cancel₀ (hc _) k
  · exact fun y h => (hW z.prop).2 y ((Prod.mk.inj h).1.trans (fq z))
  · refine ((hW z.prop).1.1.comp continuous_subtype_val.continuousAt).congr_of_eventuallyEq
      (Eventually.of_forall fun a => ?_)
    change c (q (f a)) * E.u (f a) = w a
    rw [fq,fu,mul_div_cancel₀ _ (hc _)]

theorem total [T2Space M] [Plots Y] [CManifold Y]
    (F : VanPacket X (B × ℂ)) (s : B) (i : C(Y,X)) (hi : IsEmbedding i)
    (hr : range i = F.Z s univ) (r : C(X,M)) (comm : r.comp i = q)
    (fin : E.Uᶜ.Finite) (big : HolLarge (q ⁻¹' E.U))
    (coprime : ∀ x, E.B x = 0 → E.A x ≠ 0) :
    Surjective (pullH ℚ (subVal (F.Z s univ)) 1) :=
  total_of_model F s i hi hr r q comm fin big (E.generate 1)
    (fun x hx => E.local_section x (coprime x (not_not.mp hx)))

end Equation
end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.Equation.total
