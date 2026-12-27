import JSP1045.PinkPureBendAverage
import JSP1045.PinkCuspLocal
import JSP1045.PinkPolarSurface

/-! Exact coverage by the positive coordinates of a fan, including points
on its faces. The auxiliary horizontal slice covers the translated foot. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Set Module Filter Topology
open Hodge JSP1045.PinkBridge.PolarPlane JSP1045.PinkBridge
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

variable {m : PointedDomain} {ι I α : Type} [Fintype ι] [Fintype I] [Fintype α]
    {b : LieFrame m.P ι} {K : m.Level}
    {W : I → Plane m.P}

namespace Fan
variable (F : Fan b K W) (A : AtHodge (m.h m.pt)) (p : m.Prime)
    (S : Side m α)


def positive : AddSubmonoid (RealLie m.P) where
  carrier := {z | ∃ a : F.Idx → ℝ, (∀ j, 0 ≤ a j) ∧ ∑ j, a j • F.n j = z}
  zero_mem' := ⟨fun _ => 0,fun _ => le_rfl,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨fun j => a j+b j,fun j => add_nonneg (ha j) (hb j),?_⟩
    simp [add_smul,Finset.sum_add_distrib]

lemma scale_mem (r : ℝ) (hr : 0 ≤ r) (z : RealLie m.P) (hz : z ∈ F.positive) :
    r • z ∈ F.positive := by
  obtain ⟨a,ha,rfl⟩ := hz
  refine ⟨fun j => r*a j,fun j => mul_nonneg hr (ha j),?_⟩
  simp only [Finset.smul_sum,mul_smul]

lemma n_positive (j : F.Idx) : F.n j ∈ F.positive := by
  classical
  refine ⟨fun k => if j = k then 1 else 0,fun k => by dsimp only; split <;> simp,?_⟩
  simp [ite_smul]


lemma axis_positive {g : m.moves} {δ : ℝ}
    (hf : ∀ i, Fits A p (F.inner i) (F.block i) δ g)
    (i : I) (e : RealLie m.P) (ax : Axis (place A (PrimeReal p g)) e (W i)) :
    e ∈ F.positive := by
  rw [(direction_axis A (PrimeReal p g) (F.inner i)).unique ax]
  obtain ⟨u,hu,t⟩ := (hf i).2
  rw [← t]
  exact F.positive.sum_mem fun j _ => F.scale_mem _ (hu j) _ (F.n_positive ⟨i,j⟩)

def coords (a : F.Idx → ℝ) (w : α → ℂ) : F.Input α :=
  Sum.elim (fun i => Complex.I * (a i : ℂ)) w

lemma coords_zero (a : F.Idx → ℝ) (w : α → ℂ) (i : F.Idx) :
    (F.coords a w (.inl i)).re = 0 ∧ (F.coords a w (.inl i)).im = a i := by
  simp [coords]

lemma coords_side (a : F.Idx → ℝ) (w : α → ℂ) :
    F.coords a w ∘ Sum.inr = w := rfl

lemma coords_val (a : F.Idx → ℝ) (w : α → ℂ) :
    τ F.n (F.coords a w ∘ Sum.inl) =
      m.P.ex (Complex.I • (∑ i, a i • F.n i).val) := by
  have e : (∑ i, a i • F.n i).val = ∑ i, a i • (F.n i).val :=
    map_sum (RealLie m.P).toSubmodule.subtype (fun i => a i • F.n i) _
  rw [τ,e,Finset.smul_sum]
  exact congrArg m.P.ex (Finset.sum_congr rfl fun i _ => by
    rw [← Complex.coe_smul,smul_smul]; rfl)


set_option maxHeartbeats 440000 in
lemma Travel_align {g y : m.moves} {z : RealLie m.P}
    (t : Travel (m.h m.pt) (PrimeReal p y) (PrimeReal p g) z) :
    Align (m.P.ex (Complex.I • z.val)) (m.h (g • m.pt)) (m.h (y • m.pt)) := by
  obtain ⟨_,k,hk,e⟩ := t
  change y.val = m.P.ex (Complex.I • z.val) * g.val * k at e
  have cy : Align y.val (m.h m.pt) (m.h (y • m.pt)) := align_act _ y.property
  have cg : Align g.val (m.h m.pt) (m.h (g • m.pt)) := align_act _ g.property
  have c := cy.mul (((m.h m.pt).mem_dawn _).mp hk).inv
  rw [e,mul_inv_cancel_right] at c
  have d := c.mul cg.inv
  rw [mul_inv_cancel_right] at d
  exact d

set_option maxHeartbeats 480000 in
theorem hit (l : m.PureDomainData) (L : FlagLine l.directStage)
    {ε : ℝ} {G : F.Input α → m.moves} (ep : 0 < ε)
    (h : RealLift F.n S.s G ε) (P : CuspPlane L K)
    (cover : ∀ u : F.Input α, (∀ i, (u (.inl i)).re = 0 ∧ 0 ≤ (u (.inl i)).im) →
      ‖u ∘ Sum.inr‖ ≤ 1 → ∃ z ∈ Disk.strip P.b, P.p z = point G u)
    {g y : m.moves} {z : RealLie m.P} (w : α → ℂ)
    (hw : ‖w‖ ≤ 1) (he : S.s w • m.pt = g • m.pt)
    (t : Travel (m.h m.pt) (PrimeReal p y) (PrimeReal p g) z)
    (hz : z ∈ F.positive) :
    y • m.pt ∈ P.p '' Disk.strip P.b := by
  obtain ⟨a,ha,rfl⟩ := hz

  have a₀ (i) : (F.coords a w (.inl i)).re = 0 ∧ 0 ≤ (F.coords a w (.inl i)).im :=
    ⟨(F.coords_zero a w i).1, (ha i).trans_eq (F.coords_zero a w i).2.symm⟩
  obtain ⟨s,hs,r⟩ := cover (F.coords a w) a₀ hw
  refine ⟨s,hs,r.trans ?_⟩
  have u : F.coords a w ∈ area F.Idx α ε :=
    ⟨fun i => (neg_lt_zero.mpr ep).trans_le (a₀ i).2,hw.trans_lt (by norm_num)⟩
  have c := h.horiz u
  rw [F.coords_side,he,F.coords_val] at c
  apply l.inj
  have d := c.mul (Travel_align p t).inv
  rw [mul_inv_cancel,align_one_iff] at d
  exact d.symm

end Fan
end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Fan.axis_positive
#print axioms JSP1045.PinkGrowth.Fan.hit

