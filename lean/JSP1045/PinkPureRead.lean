import JSP1045.PinkPureWord
import JSP1045.PinkPureFill

/-! All weights and all sections extend on a common neighbourhood. -/
noncomputable section
namespace JSP1045.PinkBridge.CuspPlane
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower Disk

variable {m : PointedDomain} {l : m.PureDomainData} {L : FlagLine l.directStage}
    {K J : m.Level} (P : CuspPlane L K) {δ : m.moves} {d : ℝ}

structure Expansion (J : m.Level) (δ : m.moves) (d : ℝ) where
  f : ∀ n, (high L n).formSpace (m.deck J) → (P.κ → ℂ) → ℂ
  an : ∀ x ∈ Metric.closedBall 0 1, ∀ᶠ y in 𝓝 x, ∀ n u, AnalyticAt ℂ (f n u) y
  value : ∀ z ∈ zone P.b (width d P.ε), ∀ n u, f n u (q P.b z) • P.v n (scale P.b d z) =
    slash (high L n) δ u.val (P.p (scale P.b d z))

theorem expansion (hd : 0 < d) (h : P.Period J δ d) : Nonempty (P.Expansion J δ d) := by
  let I := Σ n, (high L n).formSpace (m.deck J)
  choose f e v r using fun i : I => P.slash_function hd h i.1 i.2
  obtain ⟨F,b,c⟩ := Disk.extend P.b (width_pos hd P.pos) f (fun z hz i => (e i z hz).1)
    (fun z hz a i => v i z hz a) r
  refine ⟨⟨fun n u => F ⟨n,u⟩,fun x hx => ?_,fun z hz n u => ?_⟩⟩
  · exact (b _ hx).mono fun y hy n u => hy ⟨n,u⟩
  rw [c z hz]
  exact (e ⟨n,u⟩ z hz).2

lemma unit_period (J : m.Level) :
    ∃ D : ℕ, 0 < (D:ℝ) ∧ P.Period J 1 (D : ℝ) := by
  obtain ⟨D,hD,e⟩ := P.period J
  exact ⟨D,by exact_mod_cast hD,fun a => by simpa using e a⟩

lemma Expansion.read {P : CuspPlane L K} (F : P.Expansion J 1 d)
    {z} (hz : z ∈ zone P.b (width d P.ε)) (n) (u : (high L n).formSpace (m.deck J)) :
    F.f n u (q P.b z) • P.v n (scale P.b d z) = u.val (P.p (scale P.b d z)) := by
  rw [F.value z hz,slash,one_smul,inv_one,travel_one]

end JSP1045.PinkBridge.CuspPlane
#print axioms JSP1045.PinkBridge.CuspPlane.expansion
