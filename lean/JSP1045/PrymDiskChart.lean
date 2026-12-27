import JSP1045.PrymDiskLimit
import JSP1045.PrymDivChartLog

/-! Local coordinates for an arbitrary induction chart at any point of
the time divisor where the remaining determinant is nonzero. -/
noncomputable section
set_option maxHeartbeats 210000
namespace JSP1045.Prym.Disk
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open Filter _root_.Topology Metric

variable {S : Hall} (b : CurveInduction S)
abbrev Plane := b.ι → ℂ
def other (v : b.Y.Pt) : Plane b := v ∘ b.ξ

lemma continuous_other : Continuous (other b) :=
  continuous_pi fun _ => Sol.continuous_apply _

structure Coordinates (y : b.Y.Pt) (c : b.Y.A) [Fintype b.ι] where
  F : Plane b × ℂ → b.Y.Pt
  δ : ℝ
  pos : 0 < δ
  left : ∀ᶠ v in 𝓝 y, F (other b v,v b.t) = v
  hol : ∀ w ∈ ball (other b y) δ, ∀ z ∈ ball (0 : ℂ) δ, HolAt F (w,z)
  base : ∀ w ∈ ball (other b y) δ, ∀ z ∈ ball (0 : ℂ) δ, other b (F (w,z)) = w
  time : ∀ w ∈ ball (other b y) δ, ∀ z ∈ ball (0 : ℂ) δ, F (w,z) b.t = z
  unit : ∀ w ∈ ball (other b y) δ, ∀ z ∈ ball (0 : ℂ) δ, F (w,z) c ≠ 0

theorem coordinates [Fintype b.ι] {y : b.Y.Pt} (h : y b.t = 0)
    {c : b.Y.A} (nz : y c ≠ 0) : Nonempty (Coordinates b y c) := by
  let k : Plane b × ℂ → (Option b.ι → ℂ) := fun u => splice u.1 u.2
  let a := (other b y,(0 : ℂ))
  have hk : HolAt k a := by
    apply RegAt.pi
    intro i
    cases i with
    | none => exact regAt_snd
    | some i => exact regAt_fst.apply i
  obtain ⟨f,hf,l,r⟩ := (b.chart.iso y).exists_inverse
  have e (v : b.Y.Pt) : v ∘ splice b.ξ b.t = k (other b v,v b.t) := by
    funext i; cases i <;> rfl
  have eq : y ∘ splice b.ξ b.t = k a := (e y).trans (by rw [h])
  rw [eq] at hf r
  have g := hf.comp hk
  have n : (f ∘ k) a c ≠ 0 := by
    change f (k a) c ≠ 0
    rw [← eq,show f (y ∘ splice b.ξ b.t) = y from l.self_of_nhds]; exact nz
  have ne := ((Sol.continuous_apply c).continuousAt.comp g.continuousAt).eventually_ne n
  obtain ⟨δ,p,t⟩ := Metric.eventually_nhds_iff.mp
    (g.eventually.and ((hk.continuousAt.eventually r).and ne))
  refine ⟨⟨f ∘ k,δ,p,l.mono (fun v hv => by change f (v ∘ splice b.ξ b.t) = v at hv; rw [e] at hv;exact hv),?_,?_,?_,?_⟩⟩
  all_goals
    intro w hw z hz
    have m := t (y := (w,z)) (by rw [Prod.dist_eq];exact max_lt hw hz)
  · exact m.1
  · exact funext fun i => congrFun m.2.1 (some i)
  · exact congrFun m.2.1 none
  · exact m.2.2

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.coordinates
