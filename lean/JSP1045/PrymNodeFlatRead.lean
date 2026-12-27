import JSP1045.PrymNodeOrdinary

/-! Exact integration of ordinary segments on a smooth strip. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Metric Set
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
open Neck
local notation "D" => ℂ × ℂ
variable {S : Scheme.{0}} {Y : SFT S} {b : S.pt ℂ} {g : D → Y.X.pt ℂ}
    {m : (omega Y).Raw} {c : (cochain ℂ (Y.π.An b)).E 1}
    {t : ℂ} {x y : Y.π.An b}

def FlatAt (Y : SFT S) (g : D → Y.X.pt ℂ) (b : S.pt ℂ) (m : (omega Y).Raw)
    (w : D → ℂ) (z : D) :=
  HolAt g z ∧ (∀ᶠ u in 𝓝 z, u.2 = z.2 → Y.π.pt (g u) = b) ∧
    ∀ x : Y.π.An b, let p := (returnTo (Y := Y) x ∘ g) ∘ horizontalFlow z
    HolAt p 0 ∧ analyticValue (X := Y) (holVelocity p 0) m = w z

variable {w : D → ℂ} {u v : ℂ}

lemma FlatAt.local_change (x : Y.π.An b) {r : ℝ} (h : FlatAt Y g b m w (chord u v t r))
    (P : LocalPrimitive Y b c m (returnTo (Y := Y) x (g (chord u v t r)))) :
    LocalChange c ((returnTo (Y := Y) x ∘ g) ∘ chord u v t)
      (fun a => w (chord u v t a) * (v-u)) r := by
  obtain ⟨U,hU,f,inc,der⟩ := P
  let z := chord u v t r
  let p := (returnTo (Y := Y) x ∘ g) ∘ horizontalFlow z
  have op : p 0 ∈ U := by
    change returnTo (Y := Y) x (g (horizontalFlow z 0)) ∈ U
    rw [flat_origin]
    exact mem_of_mem_nhds hU
  refine ⟨U,hU,f,inc,?_⟩
  obtain ⟨hp,k⟩ := h.2.2 x
  obtain ⟨hf,v'⟩ := der p hp op
  have d := hf.analyticAt.differentiableAt.hasDerivAt
  rw [v',k] at d
  exact primitive_line (a := u) (b := v) (t := t) (x := r)
    (f := f ∘ returnTo (Y := Y) x ∘ g) d

theorem FlatAt.integrate {R : ℝ} (hw : ContinuousOn w (ball 0 R))
    (hu : ‖u‖ < R) (hv : ‖v‖ < R) (ht : ‖t‖ < R)
    (h : ∀ z ∈ ball (0:D) R, z.2 = t → FlatAt Y g b m w z)
    (hc : (cochain ℂ (Y.π.An b)).Cycle c)
    (p : Path x y) (hp : ∀ i, (p i).val = g (chord u v t i.val))
    (germ : ∀ i, LocalPrimitive Y b c m (p i)) :
    pathEval p c = lineValue w u v t := by
  let L := (returnTo (Y := Y) x ∘ g) ∘ chord u v t
  have H (i : ℝ) (hi : i ∈ Icc (0:ℝ) 1) := h _ (chord_in hu hv ht hi) rfl
  have eq (i : unitInterval) : L i = p i := by
    apply Subtype.ext
    rw [hp]
    exact returnTo_val (Y := Y) x ((H i i.prop).2.1.self_of_nhds rfl)
  refine integrate_path hc L ?_ _ ?_ (line_integrable hw hu hv ht) p ?_
  · rw [uIcc_of_le zero_le_one]
    intro i hi
    have a := H i hi
    apply ContinuousAt.continuousWithinAt
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    have ci := (chord_cont u v t).continuousAt (x := i)
    refine (a.1.continuousAt.comp ci).congr ?_
    filter_upwards [ci.eventually a.2.1] with z hz
    exact (returnTo_val (Y := Y) x (hz rfl)).symm
  · rw [uIcc_of_le zero_le_one]
    intro i hi
    apply (H i hi).local_change x
    change LocalPrimitive Y b c m (L i)
    exact (eq ⟨i,hi⟩).symm ▸ germ ⟨i,hi⟩
  · intro i
    simpa [Path.segment_apply,AffineMap.lineMap_apply_module] using eq i

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.FlatAt.integrate
