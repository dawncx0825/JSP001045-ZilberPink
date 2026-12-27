import JSP1045.PinkPolarModel
import JSP1045.PinkPolarTests

/-! Compactness modulo the arithmetic subgroup in an individual prime
factor passes from the evaluation space to the actual group. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Set
open scoped Pointwise Matrix.Norms.Operator PointedDomain
variable {m : PointedDomain}

lemma compact_fixers (s : PureDomain) (y : s.D) :
    ∃ C : Set s.G, IsCompact C ∧ ∀ g : s.G, g • y = y → g ∈ C := by
  obtain ⟨c,h⟩ := s.bound_size_smul
  let R := s.radius y * (c * s.radius y)
  refine ⟨_,s.compact R,fun g hy => ?_⟩
  have l : s.size g ≤ R := by simpa only [hy,R] using h g y
  exact ⟨(s.norm_le_size _).trans l,(s.norm_le_size _).trans (by rw [s.size_inv]; exact l)⟩

lemma compact_movers (s : m.PureDomainData) (y : m.dom)
    {K : Set m.dom} (k : IsCompact K) :
    ∃ C : Set m.P, IsCompact C ∧ ∀ g : m.moves, g • y ∈ K → g.val ∈ C := by
  obtain ⟨L,l,h⟩ := m.spring_lift y k
  obtain ⟨B,c,b⟩ := compact_fixers s.directStage y
  have cb : IsCompact ((Subtype.val : m.moves → m.P) '' B) := c.image continuous_subtype_val
  refine ⟨_,l.mul cb,fun g hg => ?_⟩
  obtain ⟨u,hu,ul,e⟩ := h _ hg
  let t : m.moves := ⟨_,m.spring_moves hu⟩
  have ueq : t • y = g • y := e
  have v : t⁻¹ * g ∈ B := b _ (show (t⁻¹ * g) • y = y by rw [mul_smul,← ueq,inv_smul_smul])
  exact ⟨_,ul,_,⟨_,v,rfl⟩,congrArg Subtype.val (mul_inv_cancel_left t g)⟩

theorem PrimeForms.integral (r : PrimeForms m) {n : ℕ} {F : FormSystem (r.lamp n) r.group}
    (p : ProperSystem F) {X : Type} (v : X → m.P) (hv : ∀ x, v x ∈ m.moves)
    {K : Set ↥F.good} (k : IsCompact K) (h : ∀ x, p.eval (r.atPt (m.act (v x) m.pt)) ∈ K) :
    IntegralRange (r.a.f.φ ∘ v) := by
  obtain ⟨L,l,cover⟩ := p.eval_compact K k
  obtain ⟨C,c,test⟩ := compact_movers r.data (r.atPt m.pt) l
  refine ⟨C,c,fun x => ?_⟩
  obtain ⟨g,hg,e⟩ := cover _ (h x)
  let u : r.a.target.moves := ⟨_,r.a.f.moves (hv x)⟩
  have w : u • r.atPt m.pt = r.atPt (m.act (v x) m.pt) := (r.a.f.act (hv x) _).symm
  refine ⟨g.val,r.neat.integral hg,test (g * u) ?_⟩
  rw [mul_smul,w]
  exact e

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.PrimeForms.integral
