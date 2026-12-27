import JSP1045.PrymNodeFlow
import JSP1045.PrymNodeFTC
import JSP1045.PrymDivPrimitive
import JSP1045.PrymNeckPrimitive

/-! Local de Rham comparisons give the derivatives required by
the integration theorem on either kind of arc. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Function
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
open Neck
local notation "D" => ℂ × ℂ
variable {S : Scheme.{0}} {Y : SFT S} {b : S.pt ℂ} {t : ℂ}
    {g : D → Y.X.pt ℂ} {z : D} {m : (omega Y).Raw}
    {c : (cochain ℂ (Y.π.An b)).E 1} (x : Y.π.An b)

def returnTo (x : Y.π.An b) (p : Y.X.pt ℂ) : Y.π.An b := by
  classical
  exact if h : Y.π.pt p = b then ⟨p,h⟩ else x

lemma returnTo_val {p : Y.X.pt ℂ} (hp : Y.π.pt p = b) :
    (returnTo (Y := Y) x p).val = p := by simp [returnTo,hp]

lemma Vertical.return_flow (a : Vertical Y g t b z) :
    (returnTo (Y := Y) x ∘ g) ∘ flow z =ᶠ[𝓝 0] a.path := by
  filter_upwards [a.on_flow] with u hu
  apply Subtype.ext
  change (returnTo (Y := Y) x (g (flow z u))).val = _
  rw [← show (a.path u).val = g (flow z u) from hu]
  exact returnTo_val (Y := Y) x (a.path u).prop

lemma Vertical.return_cont (a : Vertical Y g t b z) {l : ℝ → D} {u : ℝ}
    (hl : ContinuousAt l u) (e : l u = z) (hm : ∀ᶠ w in 𝓝 u, l w ∈ level t) :
    ContinuousAt ((returnTo (Y := Y) x ∘ g) ∘ l) u := by
  subst z
  have hl' : Tendsto l (𝓝 u) (𝓝[level t] (l u)) := tendsto_nhdsWithin_iff.mpr ⟨hl,hm⟩
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  refine (a.2.1.continuousAt.comp hl).congr ?_
  filter_upwards [hl'.eventually a.2.2] with w hw
  exact (returnTo_val (Y := Y) x hw).symm

lemma Vertical.local_change (a : Vertical Y g t b z) {l : ℝ → D} {u : ℝ} {d : ℝ → ℂ}
    (e : l u = z)
    (P : LocalPrimitive Y b c m (returnTo (Y := Y) x (g z)))
    (compute : ∀ f : D → ℂ, HasDerivAt (f ∘ flow z) (measureFlow Y g t b m z) 0 →
      HasDerivAt (f ∘ l) (d u) u) :
    LocalChange c ((returnTo (Y := Y) x ∘ g) ∘ l) d u := by
  classical
  obtain ⟨U,hU,f,inc,der⟩ := P
  refine ⟨U,by simpa only [Function.comp_apply,e] using hU,f,inc,?_⟩
  have j : returnTo (Y := Y) x (g z) = a.path 0 := Subtype.ext
    ((returnTo_val (Y := Y) x a.equal).trans a.origin.symm)
  obtain ⟨hf,v⟩ := der a.path a.hol (j ▸ mem_of_mem_nhds hU)
  have hv := hf.analyticAt.differentiableAt.hasDerivAt
  rw [v] at hv
  apply compute (f ∘ returnTo (Y := Y) x ∘ g)
  rw [measureFlow,dite_eq_left a]
  exact hv.congr_of_eventuallyEq ((a.return_flow x).mono fun _ h => congrArg f h)

lemma Vertical.half_change {ε u : ℝ} {w : D → ℂ} (a : Vertical Y g t b (Neck.pt ε u))
    (hu : 0 < u) (P : LocalPrimitive Y b c m (returnTo (Y := Y) x (g (Neck.pt ε u))))
    (eq : measureFlow Y g t b m (Neck.pt ε u) = w (Neck.pt ε u)) :
    LocalChange c ((returnTo (Y := Y) x ∘ g) ∘ Neck.pt ε) (radial w ε) u := by
  apply a.local_change x rfl P
  intro f h
  rw [eq] at h
  exact primitive_radial hu h

lemma Vertical.circle_change {ε u : ℝ} {w : D → ℂ} (a : Vertical Y g t b (mid ε u))
    (P : LocalPrimitive Y b c m (returnTo (Y := Y) x (g (mid ε u))))
    (eq : measureFlow Y g t b m (mid ε u) = w (mid ε u)) :
    LocalChange c ((returnTo (Y := Y) x ∘ g) ∘ mid ε)
      (fun s => w (mid ε s) * Complex.I) u := by
  apply a.local_change x rfl P
  intro f h
  rw [eq] at h
  exact primitive_circle h

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Vertical.half_change
#print axioms JSP1045.Prym.Graph.Vertical.circle_change
