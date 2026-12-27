import JSP1045.PrymNodeNormalized

/-! Construct the actual path on the normalization and evaluate
its Betti representative without choosing a primitive globally. -/
noncomputable section
set_option maxHeartbeats 225000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Metric
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
open Neck
open scoped unitInterval
local notation "D" => ℂ × ℂ
variable {K : Type} [Field K] {P : SNC K} {G : D → P.bar.X.pt ℂ} {b : (Sp K).pt ℂ}
    {g : D → P.U.X.pt ℂ} {l : (logOmega P).Raw} {w : D → ℂ} {R : ℝ}
    {c : (cochain ℂ (P.U.π.An b)).E 1} {u v : ℂ}

theorem central_chord (hw : ContinuousOn w (ball 0 R))
    (h : ∀ z ∈ ball (0:D) R, P.j.hom.pt (g z) = G z ∧
        FlatAt P.U g b (restrictForm P l) w z)
    (hc : (cochain ℂ (P.U.π.An b)).Cycle c)
    (pr : ∀ x : P.U.π.An b, LocalPrimitive P.U b c (restrictForm P l) x)
    (hu : ‖u‖ < R) (hv : ‖v‖ < R) :
    ∃ (x y : P.U.π.An b) (γ : Path x y),
      (∀ i, P.j.hom.pt (γ i).val = G (chord u v 0 i)) ∧
      pathEval γ c = lineValue w u v 0 := by
  have hz : ‖(0:ℂ)‖ < R := by rw [norm_zero];exact (norm_nonneg _).trans_lt hu
  have m (i : I) := h _ (chord_in hu hv hz i.prop)
  let p (i : I) : P.U.π.An b := ⟨g (chord u v 0 i),(m i).2.2.1.self_of_nhds rfl⟩
  have hp : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro i
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    have t : ContinuousAt (fun j : I => chord u v 0 j) i :=
      ((chord_cont u v 0).comp continuous_subtype_val).continuousAt
    exact (m i).2.1.continuousAt.comp (f := fun j : I => chord u v 0 j) t
  let γ : Path (p 0) (p 1) := ⟨⟨p,hp⟩,rfl,rfl⟩
  exact ⟨_,_,γ,fun i => (m i).1,
    FlatAt.integrate hw hu hv hz (fun z hz _ => (h z hz).2) hc γ (fun _ => rfl)
      (fun i => pr (γ i))⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.central_chord
