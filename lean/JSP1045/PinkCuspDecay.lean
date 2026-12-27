import JSP1045.PinkPureOffset
import JSP1045.PinkPureWall

noncomputable section
namespace JSP1045.PinkBridge.CuspPlane
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower Disk

variable {m : PointedDomain} {l : m.PureDomainData} {L : FlagLine l.directStage}
    {K J : m.Level} {P : CuspPlane L K} {d : ℝ} {n : ℕ}

lemma magnify (hd : 0 < d) (w : P.Period J 1 d) (k : ℕ) :
    ∃ (δ : m.moves) (r : ℝ), δ ∈ m.rats ∧ 1 ≤ r ∧
      (P.b.card:ℝ) * (k + 1) ≤ r ∧ (∀ a, δ * P.d a * δ⁻¹ = P.d (r • a)) ∧
      Nonempty (P.Expansion J δ (d/r)) := by
  obtain ⟨δ,r,hg,hr,e⟩ := P.enlarge (max 1 ((P.b.card:ℝ) * (k + 1)))
  have t := (le_max_left _ _).trans hr.le
  have u : 0 < r := zero_lt_one.trans_le t
  refine ⟨δ,r,hg,t,(le_max_right _ _).trans hr.le,e,P.expansion (div_pos hd u) ?_⟩
  intro a
  rw [e,smul_smul,mul_div_cancel₀ _ u.ne']
  simpa using w a

lemma decay (hd : 0 < d) {δ : m.moves} {r : ℝ} (hr : 1 ≤ r)
    (k : ℕ) (ht : (P.b.card:ℝ) * (k + 1) ≤ r)
    (e : ∀ a, δ * P.d a * δ⁻¹ = P.d (r • a)) (E : P.Expansion J δ (d/r))
    (i : P.κ) (hi : i ∈ P.b) (a : (high L n).formSpace (m.deck J)) :
    ∃ A : ℝ, 0 < A ∧ ∀ z ∈ wall P.b i, ∃ u : ℂ,
      u • P.v n (scale P.b d z) =
        slash (high L n) δ a.val (P.p (scale P.b d z)) -
        slash (high L n) (P.d (Pi.single i 1) * δ) a.val (P.p (scale P.b d z)) ∧
      ‖u‖ ≤ A * Rotation.radius P.b (q P.b z) ^ (k + 1) := by
  have h : 0 < r := zero_lt_one.trans_le hr
  have v := div_pos hd h
  obtain ⟨A,p,b⟩ := wall_estimate P.b i hi (F := E.f n a)
    (fun x hx => (E.an x hx).self_of_nhds n a) k hr ht
  refine ⟨A,p,fun z hz => ⟨_,?_,b z hz d⁻¹⟩⟩
  have y := scale_core P.b h hz.1.1
  have t := E.value _ (core_zone P.b (width_pos v P.pos) y) n a
  have s := E.offset v y (Pi.single i d⁻¹) a
  have eq : δ * P.d ((d/r) • Pi.single i d⁻¹) = P.d (Pi.single i 1) * δ := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [e,smul_smul,mul_div_cancel₀ _ h.ne']
    congr 1
    funext j
    by_cases w : j = i <;> simp [Pi.single_apply,w,hd.ne']
  rw [scale_scale,div_mul_cancel₀ _ h.ne'] at t s
  rw [eq] at s
  rw [sub_smul,t,s]

end JSP1045.PinkBridge.CuspPlane
#print axioms JSP1045.PinkBridge.CuspPlane.decay
