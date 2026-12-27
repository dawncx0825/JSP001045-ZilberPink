import JSP1045.PrymVanBundle
import JSP1045.PrymVanBase
import JSP1045.PrymVanDeck

/-! The system of all linear combinations of given sections of L².
The equation of a pencil is read in arbitrary complex affine coordinates. -/
noncomputable section
namespace JSP1045.Prym.DoubleCover
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle MumfordTate.M
open Set Filter Topology Vanishing AffineSpace

variable {X S : Scheme.{0}} {L : X.Line} {ι : Type} [Fintype ι]
    (w : ι → X.Raw) (π : X ⟶ S) (s : S.pt ℂ)

def delta : 𝔸(ι;X).Raw := ∑ i, raw X i * (𝔸(ι;X) ↘ X).rawMap (w i)

lemma delta_regular (hw : ∀ i, (L^2).Reg (w i)) :
    (((𝔸(ι;X) ↘ X).lineMap L)^2).Reg (delta w) := by
  rw [← map_pow]
  exact reg_sum fun i _ => ((hw i).pull _).left_mul' (fun z => regAt_raw i z)

def coef (v : ι → ℂ) (x : π.An s) : ℂ := ∑ i, v i * x.val.eval (w i)

lemma eval_delta (v : ι → ℂ) (x : π.An s) : (pt x.val v).eval (delta w) = coef w π s v x := by
  simp only [delta,map_sum,map_mul,eval_raw,ptCoord_pt,← Scheme.pt.eval_pt,pt_over,coef]

lemma cont_coeff (hw : ∀ i, (L^2).Reg (w i)) (v : ι → ℂ)
    (e : X.Rawˣ) (x : π.An s) (he : L.RegAt x.val.support e.val) :
    ContinuousAt (fun b => mult π s e b ^ 2 * coef w π s v b) x := by
  simp only [coef,Finset.mul_sum]
  refine tendsto_finsetSum _ fun i _ => ?_
  simp_rw [mul_left_comm _ (v i)]
  exact continuousAt_const.mul (cont_coef π s e x he (hw i))

lemma coef_linear (u v : ι → ℂ) (z : ℂ) (x : π.An s) :
    coef w π s (u + z • v) x = coef w π s u x + z * coef w π s v x := by
  simp only [coef,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
    Finset.mul_sum,mul_assoc]

variable (D : DoubleCover ((𝔸(ι;X) ↘ X).lineMap L) (delta w))
    {B : Type} [TopologicalSpace B]
    (e : (ι → ℂ) ≃ₜ B × ℂ) (F : VanPacket (Space π s D) (B × ℂ))
    (he : ∀ z, F.f z = e (params π s D z))

include he in
def deck : Deck F where
  map := involution π s D
  base z := by
    rw [he,he]
    change e (ptCoord (base π s D (involution π s D z)).val) = e (ptCoord (base π s D z).val)
    rw [involution_base]
  sq := involution_sq π s D

variable (b : B)

abbrev pencilCurve : C(F.Z b univ,π.An s) := (curve π s D).comp (Betti.subVal _)

abbrev pencilTime : C(F.Z b univ,ℂ) :=
  ⟨fun z => (F.f z.val).2,by fun_prop⟩

include he

lemma pencil_params (z : F.Z b univ) :
    params π s D z.val = e.symm (b,(F.f z.val).2) := by
  apply e.injective
  rw [e.apply_symm_apply,← he]
  exact Prod.ext z.prop.1 rfl

lemma pencil_proper :
    IsProperMap (fun z : F.Z b univ => (curve π s D z.val,(F.f z.val).2)) := by
  have : T2Space (B × ℂ) := F.sep_base
  have : T2Space B := (isEmbedding_prodMkLeft (0 : ℂ)).t2Space
  have hc : IsClosed (F.Z b univ) := by
    have eq : F.Z b univ = {x | (F.f x).1 = b} :=
      Set.ext fun x => ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩
    rw [eq]
    exact isClosed_eq F.f.continuous.fst continuous_const
  let g : π.An s × ℂ → π.An s × (ι → ℂ) := fun z => (z.1,e.symm (b,z.2))
  refine isProperMap_of_comp_of_inj (g := g) (by fun_prop) (by unfold g;fun_prop) ?_ ?_
  · convert (proper_curve_params π s D).comp hc.isProperMap_subtypeVal using 1
    exact funext fun z => Prod.ext rfl (pencil_params w π s D e F he b z).symm
  · intro x y h
    obtain ⟨k,l⟩ := Prod.mk.inj h
    exact Prod.ext k (Prod.mk.inj (e.symm.injective l)).2

variable (u v : ι → ℂ) (lin : ∀ t : ℂ, e.symm (b,t) = u + t • v)
include lin

lemma pencil_square (z : F.Z b univ) :
    root π s D z.val ^ 2 = coef w π s u (curve π s D z.val) +
      (F.f z.val).2 * coef w π s v (curve π s D z.val) := by
  rw [equation,pencil_params w π s D e F he b z,lin,eval_delta,coef_linear]

lemma pencil_full (x : π.An s) (t r : ℂ)
    (h : r ^ 2 = coef w π s u x + t * coef w π s v x) :
    ∃ z : F.Z b univ, curve π s D z.val = x ∧ (F.f z.val).2 = t ∧ root π s D z.val = r := by
  obtain ⟨z,hz,ez,rz⟩ := realize π s D x (e.symm (b,t)) r
    (by rw [lin,eval_delta,coef_linear];exact h)
  have g : F.f z = (b,t) := by rw [he,ez,e.apply_symm_apply]
  exact ⟨⟨z,by change (F.f z).1 = b ∧ _;rw [g];exact ⟨rfl,trivial⟩⟩,
    hz,congrArg Prod.snd g,rz⟩

def pencilEquation (hw : ∀ i, (L^2).Reg (w i))
    (he : ∀ z, F.f z = e (params π s D z)) (lin : ∀ t : ℂ, e.symm (b,t) = u + t • v) :
    Equation (pencilCurve w π s D F b) where
  t := pencilTime w π s D F b
  proper := pencil_proper w π s D e F he b
  A := coef w π s u
  B := coef w π s v
  u z := root π s D z.val
  eq := pencil_square w π s D e F he b u v lin
  full := pencil_full w π s D e F he b u v lin
  ext x y h t r := by
    refine Subtype.ext (recognize π s D _ _ h ?_ r)
    rw [pencil_params w π s D e F he b x,pencil_params w π s D e F he b y]
    change (F.f x.val).2 = (F.f y.val).2 at t
    rw [t]
  frame x := by
    obtain ⟨a,h⟩ := local_frames (L := L) π s x
    refine ⟨mult π s a,mult_ne π s a,
      h.mono fun z hz => cont_coeff w π s hw u a z hz,
      cont_coeff w π s hw v a x h.self_of_nhds,?_⟩
    filter_upwards [h] with z hz y hy
    subst z
    exact (cont_root π s D a y.val hz).comp continuous_subtype_val.continuousAt

end JSP1045.Prym.DoubleCover
#print axioms JSP1045.Prym.DoubleCover.pencilEquation
