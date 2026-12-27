import JSP1045.PrymNodeRingTrack
import JSP1045.PrymNodeCartLift

/-! Transfer local primitives from an algebraic open set to a uniform
disk, using uniqueness in the cartesian square. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Metric
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
local notation "D" => ℂ × ℂ
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {S T : Scheme.{0}} {Y : SFT S} {Z : SFT T} {ρ : S ⟶ T}
    {b : ℂ → S.pt ℂ} {g : D → Y.X.pt ℂ} {m : (omega Y).Raw}
    {c : ∀ ε : ℝ, (cochain ℂ (Y.π.An (b ((ε:ℂ)^2)))).E 1}
    {F : D → Z.X.pt ℂ} {τ : D → ℂ} {U : Set Y.X}

theorem OnDisk.of_projection (j : SFT.Cart ρ Y Z)
    (hc : ∀ᶠ ε : ℝ in 𝓕, (cochain ℂ (Y.π.An (b ((ε:ℂ)^2)))).Cycle (c ε) ∧
      ∀ x : Y.π.An (b ((ε:ℂ)^2)), x.val.support ∈ U →
        LocalPrimitive Y (b ((ε:ℂ)^2)) (c ε) m x)
    (hg : ∀ᶠ z in 𝓝 (0:D), τ z ≠ 0 → j.hom.pt (g z) = F z ∧
      Y.π.pt (g z) = b (τ z) ∧ (g z).support ∈ U) :
    ∀ᶠ R in 𝓕, OnDisk Y (fun ε : ℝ => b ((ε:ℂ)^2))
      (fun _ x => j.hom.pt x.val) c m g F R τ := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hg
  filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with R hR
  filter_upwards [hc,self_mem_nhdsWithin] with ε hε pos
  refine ⟨hε.1,fun z hz t x e => ?_⟩
  have n : τ z ≠ 0 := t.trans_ne (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (show 0 < ε from pos).ne'))
  obtain ⟨eq,base,inside⟩ := sub (closedBall_subset_closedBall hR.le hz) n
  have he : x.val = g z := j.pb.pt_ext (e.trans eq.symm)
    (x.prop.trans ((congrArg b t.symm).trans base.symm))
  exact ⟨he,hε.2 x (by rw [he];exact inside)⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.OnDisk.of_projection
