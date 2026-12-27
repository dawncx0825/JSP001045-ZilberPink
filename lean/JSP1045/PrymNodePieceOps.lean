import JSP1045.PrymNodePieces
import JSP1045.PrymNodeSplit

/-! Adding and reversing integrals on the surviving parts of a strip. -/
noncomputable section
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval
variable {X : Type} {Z : ℝ → Type} [∀ ε, TopologicalSpace (Z ε)]
    {j : ∀ ε, Z ε → X} {c : ∀ ε, (cochain ℂ (Z ε)).E 1} {f g : Strip X}
    {u v : ℝ → ℂ} {r s : ℂ}
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε))
include hc

theorem Tracks.join (h : Tracks Z j c f v) (k : Tracks Z j c g u)
    (e : Meets f g) : Tracks Z j c (splice f g) (fun ε => v ε + u ε) := by
  have a : ∀ᶠ ε in 𝓕, ∀ i, f (ε,i) 1 = g (ε,i) 0 :=
    Filter.Eventually.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self) e
  filter_upwards [hc,h,k,a] with ε cy hv hu he x y p hp
  obtain ⟨z,l,r,eq,hl,hr⟩ := split_path (j := j ε) p (he 1) hp
  rw [eq,pathEval_trans cy,hv l hl,hu r hr]

theorem HasSlow.join (h : HasSlow Z j c f) (k : HasSlow Z j c g) (e : Meets f g) :
    HasSlow Z j c (splice f g) := by
  obtain ⟨v,d,h⟩ := h
  obtain ⟨u,b,k⟩ := k
  exact ⟨_,d.add b,h.join hc k e⟩

theorem HasLimit.join (h : HasLimit Z j c f r) (k : HasLimit Z j c g s) (e : Meets f g) :
    HasLimit Z j c (splice f g) (r+s) := by
  obtain ⟨v,d,h⟩ := h
  obtain ⟨u,b,k⟩ := k
  exact ⟨_,d.add b,h.join hc k e⟩

theorem HasSlow.reverse (h : HasSlow Z j c f) : HasSlow Z j c (backwards f) := by
  obtain ⟨v,d,h⟩ := h
  refine ⟨_,?_,h.reverse hc⟩
  intro k
  simpa only [mul_neg,neg_zero] using (d k).neg

theorem HasLimit.reverse (h : HasLimit Z j c f r) : HasLimit Z j c (backwards f) (-r) := by
  obtain ⟨v,d,h⟩ := h
  exact ⟨_,d.neg,h.reverse hc⟩

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.HasSlow.join
#print axioms JSP1045.Prym.Near.Vary.HasLimit.reverse
