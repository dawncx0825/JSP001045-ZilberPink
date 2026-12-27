import JSP1045.PrymGraphDisplay

/-! A rational graph with an injective first projection is recovered
from its scalar extension. In particular the small test chosen to
compute the graph does not affect its rational points. -/
noncomputable section
namespace JSP1045.Prym.Near
open Matrix Function Module
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L
variable {m n : Type} [Fintype m] [Fintype n]

def overQ (G : (m → L) → (n → L) → Prop) (v : m → ℚ) (w : n → ℚ) : Prop :=
  G (ρ ∘ v) (ρ ∘ w)

theorem PairGraph.descend {g : (m → ℚ) → (n → ℚ) → Prop} (pg : PairGraph g)
    {G : (m → L) → (n → L) → Prop} (eq : ∀ v w, G v w ↔ (v,w) ∈ spanGraph g) :
    overQ G = g := by
  obtain ⟨k,i,b,mono,_,col⟩ := pg
  obtain ⟨a,ha⟩ := minj_iff_leftInverse.mp mono
  funext v w
  apply propext
  rw [overQ,eq]
  refine ⟨fun h => ?_,fun h => Submodule.subset_span ⟨_,_,h,rfl⟩⟩
  obtain ⟨x,hx,hy⟩ := (spanGraph.columns col _ _).mp h
  have h₀ : ρ ∘ (a *ᵥ v) = x := by
    rw [show ρ ∘ (a *ᵥ v) = a.map ρ *ᵥ (ρ ∘ v) from funext ((ρ).map_mulVec a v),
      ← hx,mulVec_mulVec,← Matrix.map_mul,ha,Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),
      one_mulVec]
  apply (col _ _).mpr
  refine ⟨a *ᵥ v,?_,?_⟩
  · funext t
    apply (ρ).injective
    exact ((ρ).map_mulVec i (a *ᵥ v) t).trans (by rw [h₀,hx] <;> rfl)
  funext t
  apply (ρ).injective
  exact ((ρ).map_mulVec b (a *ᵥ v) t).trans (by rw [h₀,hy] <;> rfl)

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.PairGraph.descend
