import JSP1045.PrymNodeCartLift
import JSP1045.PrymNeckNumerator

/-! Equality on the punctured axis also fixes the coefficient
projection at its centre, before lifting any of the disks. -/
noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence Analytic
local notation "D" => ℂ × ℂ
variable {S T U V : Scheme.{0}} {Z : SFT T} {A : SFT V}
    {ρ : S ⟶ T} {σ : U ⟶ V} {φ : S ⟶ U} {μ : T ⟶ V}
    {b : ℂ → S.pt ℂ} {w : U.pt ℂ} {q : ℂ → T.pt ℂ}
    {F : D → Z.X.pt ℂ} {τ : D → ℂ}

lemma anchor_at_zero [T2Space (V.pt ℂ)] (e : ρ ≫ μ = φ ≫ σ)
    (hq : ContinuousAt q 0)
    (axis : ∀ᶠ t in 𝓝[≠] (0:ℂ), HolAt b t ∧ ρ.pt (b t) = q t ∧ φ.pt (b t) = w) :
    ∀ᶠ t in 𝓝 (0:ℂ), μ.pt (q t) = σ.pt w := by
  have eq : ∀ᶠ t in 𝓝[≠] (0:ℂ), μ.pt (q t) = σ.pt w := by
    filter_upwards [axis] with t ht
    rw [← ht.2.1,← pt.pt_comp,e,pt.pt_comp,ht.2.2]
  have c : Tendsto (fun t => μ.pt (q t)) (𝓝[≠] (0:ℂ)) (𝓝 (μ.pt (q 0))) :=
    ((μ.continuous_pt.tendsto _).comp hq.tendsto).mono_left nhdsWithin_le_nhds
  have z : μ.pt (q 0) = σ.pt w := tendsto_nhds_unique c ((tendsto_const_nhds (x := σ.pt w)).congr' (eq.mono fun _ u => u.symm))
  filter_upwards [eventually_nhdsWithin_iff.mp eq] with t ht
  exact if h : t = 0 then h.symm ▸ z else ht h

theorem anchor_disk [T2Space (V.pt ℂ)] (d : Z.X ⟶ A.X)
    (over : d ≫ A.π = Z.π ≫ μ) (e : ρ ≫ μ = φ ≫ σ)
    (hq : ContinuousAt q 0) (ht : ContinuousAt τ 0) (zero : τ 0 = 0)
    (proj : ∀ᶠ z in 𝓝 0, Z.π.pt (F z) = q (τ z))
    (axis : ∀ᶠ t in 𝓝[≠] (0:ℂ), HolAt b t ∧ ρ.pt (b t) = q t ∧ φ.pt (b t) = w) :
    ∀ᶠ z in 𝓝 0, A.π.pt (d.pt (F z)) = σ.pt w := by
  have c := ht.tendsto
  rw [zero] at c
  filter_upwards [proj,c.eventually (anchor_at_zero e hq axis)] with z hz he
  rw [← pt.pt_comp,over,pt.pt_comp,hz,he]

lemma diagonal_nonzero (τ : D → ℂ) (h : ∀ z : ℂ, z ≠ 0 → τ (z,z) ≠ 0) :
    ∃ᶠ z in 𝓝 0, τ z ≠ 0 := by
  have t : Tendsto (fun z : ℂ => (z,z)) (𝓝[≠] 0) (𝓝 (0:D)) :=
    (tendsto_id.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
  intro hn
  obtain ⟨u,hu,nu⟩ := ((t.eventually hn).and self_mem_nhdsWithin).exists
  exact hu (h u nu)

lemma neck_nonzero : ∃ᶠ z in 𝓝 0, Neck.time z ≠ 0 :=
  diagonal_nonzero _ fun _ h => mul_ne_zero h h

lemma strip_nonzero : ∃ᶠ z in 𝓝 (0:D), z.2 ≠ 0 :=
  diagonal_nonzero Prod.snd fun _ h => h

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.anchor_disk
#print axioms JSP1045.Prym.Graph.neck_nonzero
