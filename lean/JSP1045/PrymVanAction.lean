import JSP1045.PrymVanTotal
import JSP1045.PrymVanScale

/-! The quadratic scaling action on the entire universal family (including
the degenerate fiber at the origin). Its value at -1 is the deck map. -/
noncomputable section
namespace JSP1045.Prym.DoubleCover
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle MumfordTate.M
open Set Filter Topology Vanishing AffineSpace

variable {X S : Scheme.{0}} {L : X.Line} {ι : Type} [Fintype ι]
    (w : ι → X.Raw) (π : X ⟶ S) (s : S.pt ℂ)
    (D : DoubleCover ((𝔸(ι;X) ↘ X).lineMap L) (delta w))

lemma scale_exists (a : ℂ) (y : Space π s D) :
    ∃ z, curve π s D z = curve π s D y ∧
      params π s D z = a ^ 2 • params π s D y ∧
      root π s D z = a * root π s D y := by
  apply realize
  rw [mul_pow,equation,eval_delta,eval_delta]
  simp only [coef,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

def scale (a : ℂ) (y : Space π s D) := (scale_exists w π s D a y).choose

lemma scale_curve (a y) : curve π s D (scale w π s D a y) = curve π s D y :=
  (scale_exists w π s D a y).choose_spec.1

lemma scale_param (a y) : params π s D (scale w π s D a y) = a ^ 2 • params π s D y :=
  (scale_exists w π s D a y).choose_spec.2.1

lemma scale_root (a y) : root π s D (scale w π s D a y) = a * root π s D y :=
  (scale_exists w π s D a y).choose_spec.2.2

lemma scale_sign (a y) :
    scale w π s D (-a) y = involution π s D (scale w π s D a y) := by
  apply determine
  · rw [involution_base]
    apply (parameters π s (ι := ι)).injective
    change (curve π s D _,params π s D _) = (curve π s D _,params π s D _)
    rw [scale_curve,scale_curve,scale_param,scale_param,neg_sq]
  · rw [involution_root,scale_root,scale_root,neg_mul]

lemma scale_inv {a : ℂ} (h : a ≠ 0) (y) :
    scale w π s D a⁻¹ (scale w π s D a y) = y := by
  apply recognize
  · rw [scale_curve,scale_curve]
  · rw [scale_param,scale_param,inv_pow,inv_smul_smul₀ (pow_ne_zero 2 h)]
  · rw [scale_root,scale_root,inv_mul_cancel_left₀ h]

lemma scale_continuous : Continuous (Function.uncurry (scale w π s D)) := by
  let g := Function.uncurry (scale w π s D)
  have eq (x : ℂ × Space π s D) : curve π s D (g x) = curve π s D x.2 :=
    scale_curve .. 
  have cf : Continuous (curve π s D ∘ g) :=
    ((curve π s D).continuous.comp continuous_snd).congr fun z => (eq z).symm
  have cp : Continuous (params π s D ∘ g) :=
    ((continuous_fst.pow 2).smul ((params π s D).continuous.comp continuous_snd)).congr
      fun z => (scale_param w π s D z.1 z.2).symm
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨e,he⟩ := L.exists_frame' (curve π s D x.2).val.support
  let t := fun y => mult π s e (curve π s D y) * root π s D y
  refine lift_continuousAt (f := g) (proper_curve_params π s D)
    (cf.prodMk cp).continuousAt (u := t) ?_ ?_ ?_
  · intro y h k
    obtain ⟨a,b⟩ := Prod.mk.inj h
    apply recognize π s D _ _ a b
    unfold t at k
    rw [a] at k
    exact mul_left_cancel₀ (mult_ne π s _ _) k
  · intro y h
    apply cont_root
    rw [(Prod.mk.inj h).1,eq]
    exact he
  · refine (continuous_fst.continuousAt.mul
      ((cont_root π s D e x.2 he).comp continuous_snd.continuousAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    change mult π s e (curve π s D (g z)) * root π s D (g z) =
      z.1 * (mult π s e (curve π s D z.2) * root π s D z.2)
    rw [eq,show root π s D (g z) = _ from scale_root w π s D z.1 z.2,mul_left_comm]

variable {B : Type} [TopologicalSpace B]
    (e : (ι → ℂ) ≃ₜ B × ℂ) (F : VanPacket (Space π s D) (B × ℂ))
    (b : B) (u v : ι → ℂ)

def rotation (he : ∀ z, F.f z = e (params π s D z))
    (lin : ∀ t : ℂ, e.symm (b,t) = u + t • v) (ok : F.good ∈ 𝓝 (e v)) :
    Rescale (deck w π s D e F he) F b where
  α := ⟨fun z => e (v + z • u),by fun_prop⟩
  good := by
    have c : Continuous (fun z : ℂ => e (v + z • u)) := by fun_prop
    exact (c.tendsto 0) (by simpa using ok)
  scale := scale w π s D
  cont := (scale_continuous ..).continuousOn
  sign a _ z _ := scale_sign w π s D a z
  bij a ha := by
    have ha' := pow_ne_zero 2 ha
    have aux : a ^ 2 • (v + (a ^ 2)⁻¹ • u) = u + a ^ 2 • v := by
      rw [smul_add,smul_inv_smul₀ ha',add_comm]
    refine ⟨?_,(show Function.LeftInverse (scale w π s D a⁻¹) (scale w π s D a)
      from scale_inv w π s D ha).injective.injOn,?_⟩
    · intro z hz
      change F.f z = e (v + (a ^ 2)⁻¹ • u) at hz
      rw [he] at hz
      change F.f _ = (b,a^2)
      apply e.symm.injective
      rw [he,e.symm_apply_apply,scale_param,e.injective hz,aux,lin]
    · intro z hz
      change F.f z = (b,a^2) at hz
      refine ⟨scale w π s D a⁻¹ z,?_,?_⟩
      · have hz' : params π s D z = u + a^2 • v := by
          rw [← lin,← hz,he,e.symm_apply_apply]
        change F.f _ = e (v + (a ^ 2)⁻¹ • u)
        rw [he,scale_param,hz',← aux,inv_pow,inv_smul_smul₀ ha']
      · simpa only [inv_inv] using scale_inv w π s D (inv_ne_zero ha) z

open Betti
open scoped unitInterval

lemma involution_trivial (n : ℤ) : pullH ℚ (involution π s D) n = LinearMap.id := by
  have one (y) : scale w π s D 1 y = y := by
    refine recognize π s D _ _ (scale_curve ..) ?_ ?_
    · rw [scale_param,one_pow,one_smul]
    · rw [scale_root,one_mul]
  have h : (involution π s D).Homotopic (.id _) := by
    let l := fun x : I × Space π s D => ((2 : ℂ) * x.1.val - 1,x.2)
    have cl : Continuous l := by unfold l;fun_prop
    refine ⟨⟨⟨_,(scale_continuous w π s D).comp cl⟩,?_,?_⟩⟩
    · intro y
      change scale w π s D (2 * ((0 : I).val : ℂ) - 1) y = involution π s D y
      rw [show (2 : ℂ) * ((0 : I).val : ℂ) - 1 = -1 by simp,scale_sign,one]
    · intro y
      change scale w π s D (2 * ((1 : I).val : ℂ) - 1) y = y
      rw [show (2 : ℂ) * ((1 : I).val : ℂ) - 1 = 1 by norm_num,one]
  rw [pullH_eq_of_homotopic ℚ h,pullH_id]

end JSP1045.Prym.DoubleCover
#print axioms JSP1045.Prym.DoubleCover.rotation
#print axioms JSP1045.Prym.DoubleCover.involution_trivial
