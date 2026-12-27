import JSP1045.PrymNodeVelocity
import JSP1045.PrymNeckFlow

/-! Restrict a chart on the total family to the holomorphic flow
in the fibre through a given point. All comparisons are local. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Function
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic
open Neck
local notation "D" => ℂ × ℂ
variable {S : Scheme.{0}} {Y : SFT S} {b : S.pt ℂ} {t : ℂ}
    {g : D → Y.X.pt ℂ} {z : D}

def Vertical (Y : SFT S) (g : D → Y.X.pt ℂ) (t : ℂ) (b : S.pt ℂ) (z : D) :=
  z ∈ level t ∧ HolAt g z ∧ ∀ᶠ u in 𝓝[level t] z, Y.π.pt (g u) = b

theorem Vertical.nearby (a : Vertical Y g t b z) :
    ∀ᶠ u in 𝓝[level t] z, Vertical Y g t b u := by
  filter_upwards [self_mem_nhdsWithin,a.2.1.eventually.filter_mono nhdsWithin_le_nhds,
    eventually_eventually_nhdsWithin.mpr a.2.2] with u hu hgu he
  exact ⟨hu,hgu,he⟩

theorem Vertical.equal (a : Vertical Y g t b z) : Y.π.pt (g z) = b :=
  (eventually_nhdsWithin_iff.mp a.2.2).self_of_nhds a.1

def Vertical.path (a : Vertical Y g t b z) (w : ℂ) : Y.π.An b := by
  classical
  exact if h : Y.π.pt (g (flow z w)) = b then ⟨_,h⟩ else ⟨_,a.equal⟩

lemma Vertical.on_flow (a : Vertical Y g t b z) :
    (fun w => (a.path w).val) =ᶠ[𝓝 0] g ∘ flow z := by
  have h : Tendsto (flow z) (𝓝 0) (𝓝[level t] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [flow_zero] using (flow_analytic z).continuousAt.tendsto
    · exact .of_forall fun w => (flow_level z w).trans a.1
  filter_upwards [h.eventually a.2.2] with w hw
  simp only [path,dite_eq_left hw,Function.comp_apply]

lemma Vertical.origin (a : Vertical Y g t b z) : (a.path 0).val = g z :=
  a.on_flow.self_of_nhds.trans (congrArg g (flow_zero z))

lemma Vertical.hol (a : Vertical Y g t b z) : HolAt a.path 0 := by
  apply regAt_subtype.mpr
  have h : HolAt g (flow z 0) := by rw [flow_zero];exact a.2.1
  exact (h.comp (holAt_of_analyticAt (flow_analytic z))).congr a.on_flow.symm

def Vertical.read (a : Vertical Y g t b z) (m : (omega Y).Raw) : ℂ :=
  analyticValue (X := Y) (holVelocity a.path 0) m

def measureFlow (Y : SFT S) (g : D → Y.X.pt ℂ) (t : ℂ) (b : S.pt ℂ)
    (m : (omega Y).Raw) (z : D) : ℂ := by
  classical
  exact if a : Vertical Y g t b z then a.read m else 0

theorem Vertical.value (a : Vertical Y g t b z) {m : (omega Y).Raw} {y r s : Y.X.Raw}
    (hs : Y.X.RegAt (g z).support s)
    (eq : y (g z).support • m (g z).support =
      r (g z).support • ((od Y).stalk (g z).support).dx (s (g z).support)) :
    (g z).eval y * measureFlow Y g t b m z =
      (g z).eval r * deriv ((fun u => (g u).eval s) ∘ flow z) 0 := by
  classical
  rw [measureFlow,dite_eq_left a,Vertical.read]
  have h := root_velocity (Y := Y) (y := y) (m := m) (r := r) (s := s)
    a.hol (by rw [a.origin];exact hs) (by rw [a.origin];exact eq)
  have er : (fun w => (a.path w).val.eval s) =ᶠ[𝓝 0] (fun u => (g u).eval s) ∘ flow z :=
    a.on_flow.mono fun _ h => congrArg (fun x => x.eval s) h
  rw [er.deriv_eq] at h
  exact (congrArg (· * _) (congrArg (fun x => x.eval y) a.origin.symm)).trans
    (h.trans (congrArg (· * _) (congrArg (fun x => x.eval r) a.origin)))

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Vertical.value
