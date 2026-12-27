import JSP1045.PinkPolarOpen
import JSP1045.PinkPolarSide
import JSP1045.PinkPolarTorus

/-! An analytic lift of a real plane, with horizontal slices locally
biholomorphic. Translation preserves the chosen horizontal frame. -/
noncomputable section
namespace JSP1045.PinkBridge.PolarPlane
open OAI.AlgebraicGeometry.ZilberPink Pink Hodge PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix Analytic Set Filter Topology
open scoped PointedDomain Matrix.Norms.Operator Plot
open JSP1045.PinkGrowth
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : PointedDomain} {ι α : Type} [Fintype ι] [Fintype α]
  {ε : ℝ} {G : (ι ⊕ α → ℂ) → m.moves}
  {n : ι → RealLie m.P} {S : Side m α}

lemma area_open : IsOpen (area ι α ε) := by
  have t : Continuous (fun u : ι ⊕ α → ℂ => u ∘ Sum.inr) :=
    continuous_pi fun j => continuous_apply (Sum.inr j : ι ⊕ α)
  have l : IsOpen {u : ι ⊕ α → ℂ | ∀ i, -ε < (u (Sum.inl i : ι ⊕ α)).im} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (Complex.continuous_im.comp (continuous_apply _))
  exact l.inter (isOpen_lt t.norm continuous_const)

def flagLift (n : ι → RealLie m.P) (S : Side m α) (u : ι ⊕ α → ℂ) : m.P :=
  τ n (u ∘ Sum.inl) * S.r (u ∘ Sum.inr)

lemma flagLift_hol (n : ι → RealLie m.P) (S : Side m α)
    {u : ι ⊕ α → ℂ} (hu : u ∈ area ι α ε) :
    HolAt (flagLift n S) u := by
  have a : HolAt (fun v : ι ⊕ α → ℂ => v ∘ Sum.inl) u :=
    regAt_pi.mpr fun i => regAt_apply (Sum.inl i : ι ⊕ α)
  have b : HolAt (fun v : ι ⊕ α → ℂ => v ∘ Sum.inr) u :=
    regAt_pi.mpr fun j => regAt_apply (Sum.inr j : ι ⊕ α)
  exact QGrp.regAt_mul ((τ_hol n _).comp a) ((S.hol _ hu.2.le).comp (f := fun v : ι ⊕ α → ℂ => v ∘ Sum.inr) b)

namespace RealLift
variable (h : RealLift n S.s G ε)
include h

lemma horiz {u} (hu : u ∈ area ι α ε) :
    Align (τ n (u ∘ Sum.inl)) (m.h (S.s (u ∘ Sum.inr) • m.pt)) (m.h (point G u)) := by
  obtain ⟨k,hk,e⟩ := h.align u hu
  have a : Align (G u).val (m.h m.pt) (m.h (point G u)) :=
    align_act _ (G u).property
  have b := a.mul (((m.h m.pt).mem_dawn _).mp hk).inv
  rw [e,mul_inv_cancel_right] at b
  have j := b.mul (align_act m.pt (S.s (u ∘ Sum.inr)).property).inv
  rw [mul_inv_cancel_right] at j
  exact j

lemma align_flag {u} (hu : u ∈ area ι α ε) :
    Align (flagLift n S u) (m.h m.pt) (m.h (point G u)) :=
  (h.horiz hu).mul (S.align _ hu.2.le)

lemma hol {u} (hu : u ∈ area ι α ε) : HolAt (point G) u := by
  have := m.continuous_act
  refine hol_in ?_ (flagLift_hol n S hu) m.pt
    ((area_open.eventually_mem hu).mono fun _ => h.align_flag)
  filter_upwards [area_open.eventually_mem hu] with v hv
  exact (h.cont.continuousAt (area_open.mem_nhds hv)).smul continuousAt_const

lemma slice_iso (l : m.PureDomainData) {u} (hu : u ∈ area ι α ε) :
    HolIsoAt (fun w : α → ℂ => point G (u + Sum.elim (0 : ι → ℂ) w)) 0 := by
  let a (w : α → ℂ) := u + Sum.elim (0 : ι → ℂ) w
  have e : a 0 = u := by ext (i|j) <;> simp [a]
  have b : HolAt a 0 := by
    apply regAt_const.add
    exact regAt_pi.mpr (fun i => by cases i; exact regAt_const; exact regAt_apply _)
  have c : HolAt (point G) (a 0) := by rw [e]; exact h.hol hu
  let f (w : α → ℂ) := u ∘ Sum.inr + w
  have k : HolIsoAt f 0 := translate_iso _ _
  have v := (S.iso (f 0) (by simpa [f] using hu.2.le)).comp k
  refine iso_align l (c := τ n (u ∘ Sum.inl)) v (c.comp b) ?_
  have p : Tendsto a (𝓝 0) (𝓝 u) := by rw [← e]; exact b.continuousAt
  filter_upwards [p.eventually (area_open.eventually_mem hu)] with w hw
  have t := h.horiz hw
  rw [show a w ∘ Sum.inl = u ∘ Sum.inl by ext i; simp [a]] at t
  exact t

end RealLift

lemma flagLift_shift (S : Side m α) (pair : ∀ i j, ⁅n i,n j⁆ = 0)
    (u : ι ⊕ α → ℂ) (a : ι → ℝ) :
    flagLift n S (u + slide α a) = τ n (Complex.ofReal ∘ a) * flagLift n S u := by
  unfold flagLift
  rw [show (u + slide α a) ∘ Sum.inr = u ∘ Sum.inr by ext j; simp [slide],
    show (u + slide α a) ∘ Sum.inl = Complex.ofReal ∘ a + u ∘ Sum.inl by
      ext i; simp [slide,add_comm],τ_add pair,mul_assoc]

end JSP1045.PinkBridge.PolarPlane
#print axioms JSP1045.PinkBridge.PolarPlane.RealLift.slice_iso
#print axioms JSP1045.PinkBridge.PolarPlane.flagLift_shift
