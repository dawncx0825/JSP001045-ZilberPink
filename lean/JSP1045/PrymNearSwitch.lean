import JSP1045.PrymNearJoin
import JSP1045.PrymNearRechart

/-! A change of time section at a single parameter is a motion that
is constant at every sufficiently small time, including time zero. -/
noncomputable section
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology Metric
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near
open scoped unitInterval

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι}
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b}
    (a l : SectionAt (W := W) y)

lemma SectionAt.agree : ∀ᶠ z in 𝓝 (0 : ℂ), a.j z = l.j z := by
  have n : Tendsto l.j (𝓝 0) (𝓝 y) := by simpa only [l.center] using l.j.continuous.tendsto 0
  filter_upwards [n.eventually a.left,l.right] with z e h
  rwa [h] at e

theorem SectionAt.join :
    ∃ R : Ribbon C.forget.pt (Near.time C),
      (∀ i, R.j (i,0) = y.val) ∧ (∀ z, R.j (0,z) = (a.j z).val) ∧
      (∀ z, R.j (1,z) = (l.j z).val) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, R.j (i,z) = (a.j z).val := by
  obtain ⟨j,s,t,q⟩ := join_time a.j l.j (a.agree l)
  obtain ⟨r,pos,e⟩ := Metric.mem_nhds_iff.mp (inter_mem q a.right)
  have ctr (i) : j (i,0) = y := (q.self_of_nhds i).trans a.center
  let d : C(I × ℂ,(Sp C.Y.A).pt ℂ) :=
    ⟨fun z => (j z).val,continuous_subtype_val.comp j.continuous⟩
  have hf : Tendsto (Near.time C) (𝓝 y.val) (𝓝 0) := by
    have h : Near.time C y.val = 0 := (congrArg (axisTime C) a.center).symm.trans a.right.self_of_nhds
    rw [← h]
    exact (axis_time C y.val).holAt.snd.continuousAt
  have k : ∀ᶠ z in 𝓝 y.val, ∀ i : I, C.forget.pt z = b → d (i,Near.time C z) = z := by
    obtain ⟨U,hU,sub⟩ := (mem_nhds_subtype ..).mp a.left
    filter_upwards [hU,hf.eventually q] with z hz eq
    intro i h
    let v : C.forget.An b := ⟨z,h⟩
    have l : a.j (axisTime C v) = v := @sub v hz
    have e : j (i,Near.time C z) = a.j (axisTime C v) := eq i
    exact congrArg Subtype.val (e.trans l)
  refine ⟨⟨d,ContinuousMap.const I b,r,pos,fun w => (j w).prop,?_,?_⟩,
    fun i => congrArg Subtype.val (ctr i),fun z => congrArg Subtype.val (s z),
    fun z => congrArg Subtype.val (t z),q.mono fun z h i => congrArg Subtype.val (h i)⟩
  · rintro ⟨i,z⟩ m
    have mk : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr m
    have v : ∀ i, j (i,z) = a.j z := (e mk).1
    have w : axisTime C (a.j z) = z := (e mk).2
    exact (congrArg (axisTime C) (v i)).trans w
  · intro i
    rw [show d (i,0) = y.val from congrArg Subtype.val (ctr i)]
    exact k

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.SectionAt.join
