import JSP1045.PrymNodeFamily
import JSP1045.PrymNodeSlice

/-! The complex parameter plane survives every further principal
localization through the central anchor. -/
noncomputable section
set_option maxHeartbeats 210000
namespace JSP1045.Prym.NodeOrbit
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic

variable (K : Hall)

def coords (p : ℂ × ℂ) : Bool → ℂ
  | false => p.1
  | true => p.2

def axisPoint (p : ℂ × ℂ) : Sol (algebraMap K.E ℂ) (MvPolynomial Bool K.A) :=
  ⟨MvPolynomial.eval₂Hom K.a.toRingHom (coords p),fun r => by
    rw [MvPolynomial.algebraMap_apply,MvPolynomial.eval₂Hom_C]
    exact K.a.commutes r⟩

lemma axisPoint_origin : axisPoint K 0 = (planeHall K).a := by
  apply Sol.ext
  intro q
  change (MvPolynomial.eval₂Hom K.a.toRingHom (coords 0)) q =
    (K.a.toRingHom.comp (origin K)) q
  induction q using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.eval₂Hom_C,RingHom.comp_apply,origin,MvPolynomial.eval_C]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb]
  | mul_X _ i ha =>
    rw [map_mul,map_mul,ha,MvPolynomial.eval₂Hom_X',RingHom.comp_apply _ _ (MvPolynomial.X i),
      origin,MvPolynomial.eval_X]
    cases i <;> exact congrArg (_ * ·) (map_zero K.a.toRingHom).symm

lemma axisPoint_hol (q : MvPolynomial Bool K.A) (z : ℂ × ℂ) :
    HolAt (fun p => axisPoint K p q) z := by
  change HolAt (fun p => MvPolynomial.eval₂Hom K.a.toRingHom (coords p) q) z
  induction q using MvPolynomial.induction_on with
  | C r => simp only [MvPolynomial.eval₂Hom_C]; exact regAt_const
  | add _ _ ha hb => simp only [map_add]; exact ha.add hb
  | mul_X _ i ha =>
    simp only [map_mul,MvPolynomial.eval₂Hom_X']
    apply ha.mul
    cases i
    · exact regAt_fst
    · exact regAt_snd

lemma axisPoint_cont (q : MvPolynomial Bool K.A) : Continuous (fun p => axisPoint K p q) :=
  continuous_iff_continuousAt.mpr fun z => (axisPoint_hol K q z).continuousAt

variable {K} {V : Hall}

structure Parameters (p : Pass V (planeHall K)) where
  good : ℂ × ℂ → ℂ
  hg (z) : HolAt good z
  base : good 0 ≠ 0
  param : C({x | good x ≠ 0},V.Pt)
  center : param ⟨0,base⟩ = V.a
  value (x) : p.pt (param x) = axisPoint K x.val

theorem parameters (p : Pass V (planeHall K)) (hp : p.Principal) (ep : p.Pointed) :
    Nonempty (Parameters p) := by
  obtain ⟨w,h⟩ := hp
  let U := {x | axisPoint K x w ≠ 0}
  have start : axisPoint K 0 w ≠ 0 := by
    rw [axisPoint_origin,← ep.anchored]
    exact (h.unit.map V.a).ne_zero
  choose t et using fun x : U =>
    (show axisPoint K x.val ∈ Set.range p.pt by rw [h.range_pt];exact x.property)
  refine ⟨⟨fun x => axisPoint K x w,axisPoint_hol K w,start,⟨t,?_⟩,?_,et⟩⟩
  · apply (Sol.continuous_iff t).mpr
    intro v
    let := p.ψ.toAlgebra
    have := h.away
    obtain ⟨n,b,e⟩ := IsLocalization.Away.surj w v
    refine ((((axisPoint_cont K b).comp continuous_subtype_val).div
      (((axisPoint_cont K w).comp continuous_subtype_val).pow n)
      (fun x : U => pow_ne_zero n x.property))).congr ?_
    intro x
    have ev (q) : t x (p.ψ q) = axisPoint K x.val q := DFunLike.congr_fun (et x) q
    apply Eq.symm
    apply (eq_div_iff (pow_ne_zero n x.property)).mpr
    have a := congrArg (t x) e
    change t x (v * p.ψ w ^ n) = t x (p.ψ b) at a
    rwa [map_mul,map_pow,ev,ev] at a
  · apply h.principal.pt_injective
    change p.pt (t ⟨0,start⟩) = p.pt V.a
    rw [et,ep.anchored]
    exact axisPoint_origin K

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.parameters
