import JSP1045.PinkThetaDetect
import JSP1045.PinkPolarFactor
import JSP1045.PinkPolarRepresentatives
import JSP1045.PinkJacobiLift

/-! The real locus for the central coordinates, and every bounded
thickening of this locus, is relatively compact modulo the arithmetic
action over any compact core of the pure quotient. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets ComplexConjugate

local instance : BasisBounds.{0} := Jacobi.reductionBases

namespace PolarOrigin
variable {m n : PointedDomain} (O : PolarOrigin m) {q : m.Hom n}

lemma center_invariant (K : m.Level) (nk : DefinedOver.LevelNeat K.val)
    {g : m.P} (hg : g ∈ m.Gamma K) (x : m.dom) (i j : m.P.n) :
    (O.center (m.act g x) i j).im = (O.center x i j).im := by
  obtain ⟨p⟩ := plate_exists m.P.rind_drop.normal m.D.drop.normal m.D.drop.le
  obtain ⟨A⟩ := polar_family (m := m) p
  obtain ⟨h,a,-⟩ := (mem_Gamma g).mp hg
  have rat := (O.rational p a).2 cc (.rat _)
  have e : conj (O.centralShift g i j) = O.centralShift g i j :=
    congrArg (fun M : m.P.Mat => M i j) rat
  have d := congrArg Complex.im e
  rw [Complex.conj_im] at d
  have im : (O.centralShift g i j).im = 0 := by linarith
  rw [O.move_cell A (neat_polar m K nk hg),Complex.add_im,Complex.add_im,
    Complex.sub_im,im,zero_add]
  change _ + ((O.turn (A := A) (some (i,j)) g x).im - (O.turn (A := A) none g x).im) = _
  rw [O.turn_im h a,O.turn_im h a,sub_zero,add_zero]

theorem tube_compact (hq : q.φ.RQ) (K : m.Level) (nk : DefinedOver.LevelNeat K.val)
    (J : n.Level) {T : Set n.dom} (ht : IsCompact T) (R : ℝ) :
    ∃ L : Set m.dom, IsCompact L ∧ ∀ x : m.dom,
      (∃ k ∈ n.Gamma J, n.act k (q.onDom x) ∈ T) →
      (∀ i j, |(O.center x i j).im| ≤ R) → ∃ g ∈ m.Gamma K, m.act g x ∈ L := by
  obtain ⟨P,l⟩ := m.P.levi
  obtain ⟨k,-,e⟩ := (q.φ.comp P.inc).inverse (QGrp.QSub.Levi.iso l hq)
  let σ := P.inc.comp k
  have right (a : n.P) : q.φ (σ a) = a := e a
  let H := n.Gamma J
  let I := H ⧸ ((m.Gamma K).comap σ.hom).subgroupOf H
  have : Finite I := (virtual_lift σ J K).finite
  let S := ⋃ i : I, n.act i.out.val⁻¹ '' T
  have hs : IsCompact S := isCompact_iUnion fun i =>
    ht.image (continuous_iff_continuousAt.mpr fun y => (n.hol_act _ y).continuousAt)
  let B := {y : m.dom | q.onDom y ∈ S ∧ ∀ i j, |(O.center y i j).im| ≤ R}
  have inv : ∀ g ∈ m.Gamma K, ∀ x ∈ B, q.onDom (m.act g x) = q.onDom x → m.act g x ∈ B := by
    intro g hg x hx eq
    exact ⟨eq.symm ▸ hx.1, fun i j => by rw [O.center_invariant K nk hg]; exact hx.2 i j⟩
  obtain ⟨p⟩ := plate_exists m.P.rind_drop.normal m.D.drop.normal m.D.drop.le
  obtain ⟨L,kL,b⟩ := O.vertical_representatives p hq K hs B (fun _ hy => hy.1) inv
    (fun _ _ => ⟨R,fun _ hy _ => hy.2⟩)
  refine ⟨L,kL,?_⟩
  rintro x ⟨a,ha,h⟩ bd
  let i : I := (⟨a,ha⟩ : H)
  have hg : σ (i.out.val⁻¹ * a) ∈ m.Gamma K :=
    show i.out⁻¹ * (⟨a,ha⟩ : H) ∈ ((m.Gamma K).comap σ.hom).subgroupOf H from
      QuotientGroup.eq.mp i.out_eq
  have hx : m.act (σ (i.out.val⁻¹ * a)) x ∈ B := by
    refine ⟨mem_iUnion.mpr ⟨i,_,h,?_⟩,fun u v => ?_⟩
    · rw [q.act (m.Gamma_moves K hg),right,
        act_mul (inv_mem (n.Gamma_moves J i.out.property)) (n.Gamma_moves J ha)]
    · rw [O.center_invariant K nk hg]; exact bd _ _
  obtain ⟨u,hu,_,z⟩ := b _ hx
  exact ⟨_,mul_mem hu hg,by rwa [act_mul (m.Gamma_moves K hu) (m.Gamma_moves K hg)]⟩

end PolarOrigin
#print axioms PolarOrigin.tube_compact
end JSP1045.PinkBridge
