import JSP1045.PinkPureRead
import JSP1045.PinkPureWall

noncomputable section
namespace JSP1045.PinkBridge.Disk
open OAI.AlgebraicGeometry.ZilberPink PurePeriod
open Filter Topology Set
variable {κ : Type} [Fintype κ] [DecidableEq κ] (b : Finset κ)

lemma strip_inj : InjOn (q b) (strip b) := by
  intro z hz y hy e
  obtain ⟨a,t⟩ := shift_fibres b z y e
  funext i
  have w := congrFun t i
  by_cases h : i ∈ b
  · have r := congrArg Complex.re w
    simp only [hz.2 i h,Pi.add_apply,Complex.add_re,hy.2 i h,zero_add,
      shift,ite_eq_left h,Complex.ofReal_re] at r
    simpa only [Pi.add_apply,shift,ite_eq_left h,← r,Complex.ofReal_zero,add_zero] using w
  simpa [shift,h] using w

lemma scale_strip {d : ℝ} (h : 0 < d) {z : κ → ℂ} (u : z ∈ strip b) :
    scale b d z ∈ strip b :=
  ⟨scale_core b h u.1,fun i hi => by simp [Disk.scale,hi,u.2 i hi]⟩

lemma reset {d : ℝ} (h : 0 < d) (z : κ → ℂ) :
    scale b d (scale b d⁻¹ z) = z := by
  rw [scale_scale,mul_inv_cancel₀ h.ne']
  funext i
  simp [scale]

end JSP1045.PinkBridge.Disk

namespace JSP1045.PinkBridge.CuspPlane
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower Disk

variable {m : PointedDomain} {l : m.PureDomainData} {L : FlagLine l.directStage}
    {K J : m.Level} (P : CuspPlane L K) {d : ℝ}

lemma q_side (z : P.κ → ℂ) (w : P.α → ℂ) :
    q P.b (z + P.R w) = q P.b z + P.R w := by
  funext i
  by_cases h : i ∈ P.b
  · simp [q,h,P.ro w i h]
  simp [q,h]

lemma scale_side (d : ℝ) (z : P.κ → ℂ) (w : P.α → ℂ) :
    scale P.b d (z + P.R w) = scale P.b d z + P.R w := by
  funext i
  by_cases h : i ∈ P.b
  · simp [Disk.scale,h,P.ro w i h]
  simp [Disk.scale,h]

lemma side_zone {z} {ε : ℝ} (e : 0 < ε) (h : z ∈ core P.b) :
    ∀ᶠ w in 𝓝 (0 : P.α → ℂ), z + P.R w ∈ zone P.b ε := by
  have c : Tendsto (fun w => q P.b z + P.R w) (𝓝 0) (𝓝 (q P.b z)) := by
    simpa using! (continuous_const.add P.R.continuous :
      Continuous (fun w => q P.b z + P.R w)).tendsto 0
  filter_upwards [c.eventually ((box_open P.b).eventually_mem
    (box_mem P.b e _ (q_mem P.b z h).1))] with w hw
  apply (q_box P.b _).mp
  rwa [P.q_side]

def asTube (hd : 0 < d) (F : P.Expansion J 1 d) : Tube L (m.deck J) where
  κ := P.κ
  α := P.α
  R := P.R
  C := Metric.closedBall 0 1
  U := q P.b '' strip P.b
  k := isCompact_closedBall _ _
  sub := by rintro _ ⟨z,h,rfl⟩; exact (q_mem P.b z h.1).1
  lift y w := P.p (scale P.b d (Function.invFunOn (q P.b) (strip P.b) y) + P.R w)
  iso := by
    rintro _ ⟨z,h,rfl⟩
    rw [(strip_inj P.b).leftInvOn_invFunOn h]
    exact P.iso _ (scale_core P.b hd h.1)
  ext := F.f
  an := F.an
  frame := by
    rintro _ ⟨z,h,rfl⟩ n
    rw [(strip_inj P.b).leftInvOn_invFunOn h]
    filter_upwards [P.side_zone (width_pos hd P.pos) h.1] with w hw
    refine ⟨_,P.nz n _ (scale_zone P.b hd hw),fun u => ?_⟩
    rw [← P.q_side,F.read hw, P.scale_side]

theorem to_tube (J : m.Level) :
    ∃ T : Tube L (m.deck J), ∀ z ∈ strip P.b, ∃ y ∈ T.U, P.p z = T.atPt y := by
  obtain ⟨D,h,w⟩ := P.unit_period J
  obtain ⟨F⟩ := P.expansion h w
  refine ⟨P.asTube h F,fun z hz => ?_⟩
  let t := scale P.b (D:ℝ)⁻¹ z
  have ht : t ∈ strip P.b := scale_strip P.b (inv_pos.mpr h) hz
  refine ⟨(q P.b t : P.κ → ℂ),⟨t,ht,rfl⟩,?_⟩
  change P.p z = P.p (scale P.b (D:ℝ) (Function.invFunOn (q P.b) (strip P.b) (q P.b t)) + P.R 0)
  rw [(strip_inj P.b).leftInvOn_invFunOn ht,map_zero,add_zero,reset P.b h]

end JSP1045.PinkBridge.CuspPlane

namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower Disk

def PrimePlanes : Prop :=
  ∀ (m : PointedDomain) (_ : m.Prime) (l : m.PureDomainData) (L : FlagLine l.directStage)
    (_ : Peak L) (K : m.Level), m.IntegralNeat K →
      ∃ (I : Type) (_ : Finite I) (P : I → CuspPlane L K),
        ∀ y : m.dom, ∃ i, ∃ g ∈ m.deck K, g • y ∈ (P i).p '' strip (P i).b

theorem PrimePlanes.tubes (h : PrimePlanes) : PrimeTubes := by
  intro m p l L q K w
  obtain ⟨I,fi,P,c⟩ := h m p l L q K w
  choose T e using fun i => (P i).to_tube K
  refine ⟨I,fi,T,fun x => ?_⟩
  obtain ⟨i,g,hg,z,hz,u⟩ := c x
  obtain ⟨y,hy,r⟩ := e i z hz
  exact ⟨i,y,hy,g,hg,u.symm.trans r⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.PrimePlanes.tubes
