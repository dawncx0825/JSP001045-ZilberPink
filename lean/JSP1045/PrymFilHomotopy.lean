import JSP1045.PrymLoopVaryParts
import JSP1045.PrymFilStrip
import JSP1045.PrymNearEndAxis
import JSP1045.PrymFilSlow
import JSP1045.PrymLoopCenter




/-! The frozen end of a varying strip lives on the proper test disk. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter _root_.Topology Metric
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Near.Vary
open scoped unitInterval

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι} (F : WholeCover W u C)
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b} (a : SectionAt (W := W) y)
    {p : C(F.curve.X.pt ℂ,ℂ)} {q : ℂ × I → (Sp C.Y.A).pt ℂ}
    (L₀ : Vary.Loop p F.curve.π.pt q)
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), q (t,0) = (a.j t).val)

include origin in
theorem frozen :
    ∃ l : LiftedLoop (F.proj a), ∃ h : l.r ≤ L₀.r, ∀ u t,
      F.above a (l.f (u,t)) = L₀.f ((⟨u.val,u.prop.1,lt_of_lt_of_le u.prop.2 h⟩,0),t) := by
  have t : Tendsto (fun u : ℝ => (u:ℂ)^2) (𝓝 0) (𝓝 0) :=
    (Complex.continuous_ofReal.pow 2).tendsto' _ _ (by simp)
  obtain ⟨δ,pos,hδ⟩ := Metric.eventually_nhds_iff.mp (t.eventually origin)
  let r := min L₀.r δ
  have hr : 0 < r := lt_min L₀.pos pos
  have le : r ≤ L₀.r := min_le_left ..
  let k (u : Ico 0 r) : Ico 0 L₀.r := ⟨u.val,u.prop.1,u.prop.2.trans_le le⟩
  let f (z : Ico 0 r × I) := L₀.f ((k z.1,0),z.2)
  let v (z : Ico 0 r × I) := (z.1.val:ℂ)^2
  have cf : Continuous f := by unfold f k;fun_prop
  have cv : Continuous v := by unfold v;fun_prop
  have eq (z) : F.curve.π.pt (f z) = (a.j (v z)).val := by
    refine (L₀.project (k z.1,0) z.2).trans (hδ ?_)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg z.1.prop.1]
    exact z.1.prop.2.trans_le (min_le_right ..)
  let g (z) : F.disk a := F.axisFiber a (v z) ⟨f z,eq z⟩ |>.val
  have cg : Continuous g := by
    apply Continuous.subtype_mk
    exact (cf.subtype_mk _).prodMk cv
  refine ⟨⟨r,hr,⟨g,cg⟩,fun i => ?_,fun _ _ => rfl⟩,le,fun _ _ => rfl⟩
  exact Subtype.ext (Prod.ext (Subtype.ext (L₀.edge (k i,0))) rfl)


def frozenView (origin : ∀ᶠ t in 𝓝 (0:ℂ), q (t,0) = (a.j t).val)
    (clock : ∀ z, p z = Near.time C (F.curve.π.pt z)) :
    fiber (F.proj a) 0 ≃ₜ {z // p z = 0 ∧ F.curve.π.pt z = q (0,0)} :=
  (F.axisFiber a 0).symm.trans {
    toFun := fun z => ⟨z.val,by rw [clock,z.prop];exact a.right.self_of_nhds,
      z.prop.trans origin.self_of_nhds.symm⟩
    invFun := fun z => ⟨z.val,z.prop.2.trans origin.self_of_nhds⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop
  }

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.frozen
#print axioms JSP1045.Prym.WholeCover.frozenView
end




/-! A homotopy on the full central curve identifies the loop
in the proper test disk, independently of its starting point. -/
noncomputable section
set_option maxHeartbeats 280000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter _root_.Topology Metric
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Near.Vary
open scoped unitInterval

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι} (F : WholeCover W u C)
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b} (a : SectionAt (W := W) y)
    {p : C(F.curve.X.pt ℂ,ℂ)} {q : ℂ × I → (Sp C.Y.A).pt ℂ}
    (L₀ : Vary.Loop p F.curve.π.pt q)
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), q (t,0) = (a.j t).val)
    (clock : ∀ z, p z = Near.time C (F.curve.π.pt z))

theorem frozen_test {Y : Type} [TopologicalSpace Y] {x : Y}
    (g : Y ≃ₜ fiber (F.proj a) 0) (γ : Path x x)
    (f : C(I × I,Center p F.curve.π.pt q))
    (left : ∀ t, f (0,t) = L₀.central t)
    (right : ∀ t, f (1,t) = F.frozenView a origin clock (g (γ t)))
    (edge : ∀ t, f (t,0) = f (t,1)) :
    ∃ l : LiftedLoop (F.proj a), l.Represents g γ ∧ ∃ h : l.r ≤ L₀.r, ∀ u t,
      F.above a (l.f (u,t)) = L₀.f ((⟨u.val,u.prop.1,lt_of_lt_of_le u.prop.2 h⟩,0),t) := by
  obtain ⟨l,h,eq⟩ := F.frozen a L₀ origin
  let e := F.frozenView a origin clock
  refine ⟨l,fun z => loop_strip l.central (γ.map g.continuous)
    (⟨e.symm ∘ f,e.symm.continuous.comp f.continuous⟩) (fun i => ?_) (fun i => ?_)
    (fun i => congrArg e.symm (edge i)) z,h,eq⟩
  · change e.symm (f (0,i)) = _
    rw [left]
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (eq l.zero i).symm
  · change e.symm (f (1,i)) = _
    rw [right]
    exact e.symm_apply_apply _

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.frozen_test
end
