import JSP1045.PinkPolarFlag

/-! Separation and equivariance of the holomorphic mixed coordinates. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel Filter Set Topology
open scoped Plot
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PolarOrigin
variable {m : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    {i} (b : DarbouxChart (A.form i))

theorem w_real (x : m.dom) : ∃ v : Idx b.g → ℝ, O.w b x = Complex.ofReal ∘ v := by
  have h : IsRationalPoint ℝ (O.w b x) := by
    intro σ hc
    rw [w,twist_matrix_mulVec,b.gal_right,O.middle_real p x σ hc]
  simp only [isRationalPoint_pi_iff,isRationalPoint_iff,Set.mem_range] at h
  choose v hv using h
  exact ⟨v,funext fun j => (hv j).symm⟩

theorem w_of_z {x y} (e : b.tau x = b.tau y) (h : O.z b x = O.z b y) :
    O.w b x = O.w b y := by
  obtain ⟨u,hu⟩ := O.w_real b x
  obtain ⟨v,hv⟩ := O.w_real b y
  rw [z,z,e,hu,hv] at h
  have eq : u = v := (b.siegel (A.pos i y)).WReal_bijective.1 h
  rw [hu,hv,eq]

theorem middle_of_z {x y} (e : b.tau x = b.tau y) (h : O.z b x = O.z b y) :
    O.middle p x = O.middle p y := by
  have he := congrArg b.left.mulVec (O.w_of_z b e h)
  simpa only [w,mulVec_mulVec,b.left_right,one_mulVec] using he

theorem w_action {g} (hg : g ∈ m.moves) {P : Exponential.Siegel.Gamma b.g}
    (e : P.mx ℂ = b.linear (p.rep.rep g).val) (x : m.dom) :
    O.w b (m.act g x) = b.right *ᵥ O.translation p g + P.mx ℂ *ᵥ O.w b x := by
  rw [w,w,O.move_middle p hg,mulVec_add,e,DarbouxChart.linear,mulVec_mulVec,
    mulVec_mulVec,Matrix.mul_assoc _ b.left b.right,b.left_right,Matrix.mul_one]

theorem z_action {g} (hg : g ∈ m.moves) {P : Exponential.Siegel.Gamma b.g}
    (e : P.mx ℂ = b.linear (p.rep.rep g).val) (x : m.dom) :
    O.z b (m.act g x) = W (b.tau (m.act g x)) *ᵥ (b.right *ᵥ O.translation p g)
      + P.denom (b.tau (m.act g x)) *ᵥ O.z b x := by
  have he : b.tau (m.act g x) = P⁻¹.act (b.tau x) := by
    apply b.period_act (A.pos i x) (A.pos i _) _ e
    change (p.rep.rep (m.h (m.act g x) iDel)).val * _ = _ * (p.rep.rep (m.h x iDel)).val
    rw [h_act hg,← Units.val_mul,← map_mul,inv_mul_cancel_right,map_mul,Units.val_mul]
  have eq : P.act (b.tau (m.act g x)) = b.tau x := by
    rw [he,← Gamma.mul_act _ _ (b.siegel (A.pos i x)),inv_mul_cancel,Gamma.one_act]
  rw [z,O.w_action b hg e,mulVec_add,mulVec_mulVec _ _ (P.mx ℂ),
    P.W_act (b.siegel (A.pos i (m.act g x))),eq,← mulVec_mulVec]
  rfl

variable (D : ∀ i, DarbouxChart (A.form i))

theorem recover_center {x y}
    (e : ∀ i, (D i).tau x = (D i).tau y)
    (h : ∀ i, O.z (D i) x = O.z (D i) y)
    (c : ∀ j k, O.corrected D j k x = O.corrected D j k y) :
    O.center x = O.center y := by
  ext j k
  have z := c j k
  simp only [corrected,e,O.w_of_z (D (some (j,k))) (e _) (h _),
    O.w_of_z (D none) (e _) (h _), sub_left_inj, add_left_inj] at z
  exact z

theorem move_minus_J {g} (hg : g ∈ polarMoves m) (x : m.dom) (j k : m.P.n) :
    let f := fun s => (D s).right *ᵥ O.translation p g
    let r := fun s => (D s).right *ᵥ ((p.rep.rep g).val *ᵥ O.middle p x)
    let pair := fun s => -(f s ⬝ᵥ J (Fin (D s).g) ℂ *ᵥ r s)
    O.center (m.act g x) j k = O.centralShift g j k + O.center x j k +
      (pair (some (j,k)) - pair none) := by
  rw [O.move_cell A hg,(D (some (j,k))).riff_eq,(D none).riff_eq]

end PolarOrigin
#print axioms PolarOrigin.recover_center
#print axioms PolarOrigin.middle_of_z
#print axioms PolarOrigin.move_minus_J
#print axioms PolarOrigin.z_action
end JSP1045.PinkBridge
