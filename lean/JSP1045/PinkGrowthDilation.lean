import JSP1045.PinkGrowthMeasure
import JSP1045.PinkGrowthThick

/-! Uniform escape from every thin point by a holomorphic half-plane. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Matrix OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator InnerProductSpace

variable {G : QGrp} {h : Hodge G} {ι : Type} [Fintype ι]
  (b : LieFrame G ι) (A : AtHodge h)

def Retreat (size : G.pts ℝ → ℝ) (h : Hodge G) (C : ℝ) (g : G.pts ℝ) : Prop :=
  ∃ H E : RealLie G, ⁅H,E⁆ = E ∧
    H.val - Complex.I • E.val ∈ h.day ∧ ‖matR G H‖ ≤ C ∧ ‖matR G E‖ ≤ C ∧
    ∀ (t : ℝ) (y : G.pts ℝ), y.val = g.val *
      (G.ex (t • E.val) * G.ex (-Real.log 2 • H.val)) → 2 * size g ≤ size y

lemma move_transport (g : G.pts ℝ) (e : RealLie G) (t : ℝ) (y : G.pts ℝ)
    (ey : y.val = g.val * (G.ex (t • e.val) * G.ex (-Real.log 2 • (⁅e,A.x⁆).val)))
    (v : RealLie G) :
    move y v = (adjointFlow A.J).transport A.x e (-t) (move g v) := by
  apply Subtype.ext
  change G.ad y.val⁻¹ v.val =
    G.ad (G.ex (Real.log 2 • (⁅e,A.x⁆).val)) (G.ad (G.ex (-t • e.val)) (G.ad g.val⁻¹ v.val))
  rw [ey,_root_.mul_inv_rev,_root_.mul_inv_rev,neg_smul,neg_smul,G.ex_neg,G.ex_neg,
    inv_inv,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply]

lemma LieFrame.moved_condition (g : LieFrame.Move G) (v : RealLie G) :
    A.J v ∈ b.moved A g ↔ v ∈ g '' (b.grid : Set (RealLie G)) := by
  obtain ⟨v,rfl⟩ := g.surjective v
  refine (b.mem_moved A g v).trans ⟨fun hv => ⟨v,hv,rfl⟩,?_⟩
  rintro ⟨w,hw,h⟩
  exact (show w = v from g.injective h) ▸ hw

lemma LieFrame.moved_bracket (g : LieFrame.Move G) :
    ∀ v ∈ g '' (b.grid : Set (RealLie G)), ∀ w ∈ g '' (b.grid : Set (RealLie G)),
      ⁅v,w⁆ ∈ g '' (b.grid : Set (RealLie G)) := by
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
  exact ⟨_,b.bracket_grid hv hw,LieEquiv.map_lie ..⟩

theorem recession_of_shortest (nc : ¬ G.CompactType) {size : G.pts ℝ → ℝ} (u : Shortest b A size) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ M : ℝ, ∀ g : G.pts ℝ, size g < τ → Retreat size h M g := by
  have := b.index_nonempty nc
  have n : 0 < finrank ℝ (Eucl (RealLie G)) := by
    rw [← A.J.finrank_eq,finrank_eq_card_basis b.e]
    exact Fintype.card_pos
  obtain ⟨B,hb,br,mb⟩ := A.bound
  obtain ⟨D,hd,dual⟩ := b.uniformDual A
  let K := ‖A.J A.x‖
  let C := max (max 2 B) (max (6 * D * (finrank ℝ (Eucl (RealLie G)) : ℝ)^2)
    (Real.exp ((B * (B * (2*K) * K)) * Real.log 2) * 2))
  have hc : 2 ≤ C := le_max_of_le_left (le_max_left ..)
  have cp : 0 < C := by linarith
  have t : 0 < threshold C (finrank ℝ (RealLie G)) :=
    cp.trans_le (threshold_mono (by linarith : 1 ≤ C) (Nat.zero_le _))
  refine ⟨1 / (C * threshold C (finrank ℝ (RealLie G)) ^ 2),by positivity,
    max (B * (2 * K)) (B * (B * (2*K) * K)),fun g thin => ?_⟩
  have mn : ∀ v ∈ move g '' (b.grid : Set (RealLie G)), v ≠ 0 → size g ≤ ‖A.J v‖ := by
    rintro _ ⟨v,hv,rfl⟩ ne
    exact (u.2.2 g).2 v hv (fun e => ne (by rw [e,map_zero]))
  have d := (lt_div_iff₀' (by positivity)).mp thin
  obtain ⟨e,es,he,hx⟩ := (adjointFlow A.J).thicken A.metric A.square (le_refl K) hb hd hc
    (le_max_of_le_left (le_max_right ..)) (le_max_of_le_right (le_max_left ..))
    (le_max_of_le_right (le_max_right ..)) (b.moved_bracket (move g)) br
    (b.moved A (move g)) (b.moved_condition A _) n (dual _) (u.2.1 g) mn d
  refine ⟨⁅e,A.x⁆,e,he,A.day e.val,
    le_max_of_le_right ((mb _).trans (mul_le_mul_of_nonneg_left ((br _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left es hb) (norm_nonneg _))) hb)),
    le_max_of_le_left ((mb _).trans (mul_le_mul_of_nonneg_left es hb)),fun r y ey => ?_⟩
  obtain ⟨v,hv,nv,eq⟩ := (u.2.2 y).1
  rw [← eq,move_transport A g e r y ey]
  apply hx _ _ (Set.mem_image_of_mem _ hv)
  · simpa using nv
  rintro _ ⟨w,hw,rfl⟩ nw
  rw [← move_transport A g e r y ey,← move_transport A g e r y ey,eq]
  exact (u.2.2 y).2 w hw (fun e => nw (by rw [e,map_zero]))

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.recession_of_shortest
