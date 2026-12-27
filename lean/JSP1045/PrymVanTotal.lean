import JSP1045.PrymVanSheet
import JSP1045.PrymVanFamily

/-! H¹-surjectivity onto a pencil in a full linear system of square
roots over a smooth curve. No structure on the total space of the
pencil is assumed beyond its realization as the double cover. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Analytic Betti MumfordTate.M
open Set Function Filter Topology

namespace Vanishing.Equation
variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {q : C(Y,M)} (E : Equation q)

abbrev proj : C(Y,M × ℂ) := ⟨_,q.continuous.prodMk E.t.continuous⟩

def Frames : Prop :=
  ∀ x : M, ∃ c : M → ℂ, (∀ a, c a ≠ 0) ∧
    ∀ᶠ z in 𝓝 x, ContinuousAt (fun a => c a ^ 2 * E.A a) z ∧
      ContinuousAt (fun a => c a ^ 2 * E.B a) z ∧
      ∀ y, q y = z → ContinuousAt (fun b => c (q b) * E.u b) y

lemma on_boundary (h : E.Frames) (y : Y) (hy : q y ∉ E.U) (a : E.A (q y) ≠ 0) :
    ∃ W : Set (M × ℂ), W ∈ 𝓝 (E.proj y) ∧
      ∃ σ : C(W,Y), (∀ z, E.proj (σ z) = z.val) ∧ range σ ∈ 𝓝 y := by
  obtain ⟨c,hc,loc⟩ := h (q y)
  let d := fun x : M × ℂ => c x.1 ^ 2 * (E.A x.1 + x.2 * E.B x.1)
  let w := fun z => c (q z) * E.u z
  refine root_sheet (g := E.proj) E.proper (d := d) (u := w) ?_ ?_ ?_ y ?_ ?_
  · intro z
    unfold w
    rw [mul_pow,E.eq]
    rfl
  · intro z z' e h
    obtain ⟨eq,et⟩ := Prod.mk.inj e
    apply E.ext _ _ eq et
    unfold w at h
    rw [eq] at h
    exact mul_left_cancel₀ (hc _) h
  · rintro ⟨x,t⟩ u hu
    obtain ⟨z,hz,ht,hv⟩ := E.full x t (u / c x) (by
      rw [div_pow,hu];exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (hc x)))
    refine ⟨z,Prod.ext hz ht,?_⟩
    unfold w
    rw [hz,hv,mul_div_cancel₀ _ (hc _)]
  · have b : E.B (q y) = 0 := not_not.mp hy
    change c (q y)^2 * (E.A (q y) + E.t y * E.B (q y)) ≠ 0
    rw [b,mul_zero,add_zero]
    exact mul_ne_zero (pow_ne_zero 2 (hc _)) a
  · filter_upwards [(continuous_fst.tendsto (E.proj y)).eventually loc] with x hx
    refine ⟨?_,fun z e => hx.2.2 z (congrArg Prod.fst e)⟩
    have ca := hx.1.comp (continuous_fst.continuousAt (x := x))
    have cb := hx.2.1.comp (continuous_fst.continuousAt (x := x))
    refine (ca.add (continuous_snd.continuousAt.mul cb)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    dsimp [d]
    ring

theorem onto [T2Space M] [Plots M] [CManifold M] (h : E.Frames)
    (dim : ∀ x : M, 0 < cdim x) (fin : E.Uᶜ.Finite)
    (coprime : ∀ x, E.B x = 0 → E.A x ≠ 0) :
    Surjective (pullH ℚ q 1) := by
  have loc (x) (hx : x ∉ E.U) := E.local_section x (coprime x (not_not.mp hx))
  obtain ⟨V,ov,cov,σ,hσ⟩ := finite_sections q fin loc
  have ou := isClosed_compl_iff.mp fin.isClosed
  have rem : Removable (q ⁻¹' E.U) :=
    removable_of_sections E.proj fin.countable (fun x _ => dim x)
      (fun y n => E.on_boundary h y n (coprime _ (not_not.mp n)))
  exact descend q ou ov cov σ hσ (E.generate 1) (rem.injective (ou.preimage q.continuous))

end Vanishing.Equation

namespace DoubleCover
open AlgebraicGeometry CategoryTheory LineBundle Vanishing

variable {X S : Scheme.{0}} {L : X.Line} {ι : Type} [Fintype ι]
    (w : ι → X.Raw) (π : X ⟶ S) (s : S.pt ℂ)
    (D : DoubleCover ((𝔸(ι;X) ↘ X).lineMap L) (delta w))
    {B : Type} [TopologicalSpace B] (e : (ι → ℂ) ≃ₜ B × ℂ)
    (F : VanPacket (Space π s D) (B × ℂ))
    (b : B) (u v : ι → ℂ) (hw : ∀ i, (L^2).Reg (w i))
    (he : ∀ z, F.f z = e (params π s D z)) (lin : ∀ t : ℂ, e.symm (b,t) = u + t • v)

include hw he lin

theorem pencil_total [T2Space (π.An s)] [CManifold (π.An s)]
    (dim : ∀ x : π.An s, 0 < cdim x)
    (fin : {x | coef w π s v x = 0}.Finite)
    (coprime : ∀ x, coef w π s v x = 0 → coef w π s u x ≠ 0) :
    Surjective (pullH ℚ (subVal (F.Z b univ)) 1) := by
  let E := pencilEquation w π s D e F b u v hw he lin
  have f : E.Uᶜ.Finite := fin.subset fun _ h => not_not.mp h
  have h : E.Frames := by
    intro x
    obtain ⟨a,h⟩ := local_frames (L := L) π s x
    refine ⟨mult π s a,mult_ne π s a,?_⟩
    filter_upwards [h] with z hz
    refine ⟨cont_coeff w π s hw u a z hz,cont_coeff w π s hw v a z hz,?_⟩
    intro y hy
    subst z
    exact (cont_root π s D a y.val hz).comp continuous_subtype_val.continuousAt
  intro α
  obtain ⟨β,hβ⟩ := E.onto h dim f coprime α
  exact ⟨pullH ℚ (curve π s D) 1 β,(pullH_comp_apply ..).symm.trans hβ⟩

end DoubleCover
end JSP1045.Prym
#print axioms JSP1045.Prym.DoubleCover.pencil_total
