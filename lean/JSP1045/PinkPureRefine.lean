import JSP1045.PinkPureSlash
import JSP1045.PinkNormal

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain
open OAI.NumberTheory.Transcendence Groups Set Filter Topology

theorem slash_normal (m : PointedDomain) (K : m.Level) {I : Type} [Finite I]
    (g : I → m.moves) (q : ∀ i, (g i).val ∈ m.P.pts ℚ) :
    ∃ J : m.Level, J.val ≤ K.val ∧ DefinedOver.LevelNeat J.val ∧
      (∀ i, ∀ k ∈ m.deck J, g i * k * (g i)⁻¹ ∈ m.deck K) ∧
      ∀ a ∈ m.deck K, ∀ b ∈ m.deck J, a*b*a⁻¹ ∈ m.deck J := by
  obtain ⟨C,-,-,u⟩ := slash_level m K g q
  obtain ⟨J,hj,jk,jc,s⟩ := shrink_normal (D := m.D) K C
  refine ⟨J,jk,hj,fun i k hk => u i k (Gamma_mono (m := m) jc hk),fun a ha b hb => ?_⟩
  obtain ⟨_,x,y⟩ := (mem_Gamma a.val).mp ha
  obtain ⟨_,v,w⟩ := (mem_Gamma b.val).mp hb
  let t : m.P.pts ℚ := ⟨a.val,x⟩
  let z : m.P.pts ℚ := ⟨b.val,v⟩
  refine (mem_Gamma _).mpr ⟨(a*b*a⁻¹).property,(t*z*t⁻¹).property,?_⟩
  have r := s (⟨m.P.diag t,y⟩⁻¹) (m.P.diag z) w
  change m.P.diag (t*z*t⁻¹) ∈ J.val
  rw [map_mul,map_mul,map_inv]
  simpa only [Subgroup.coe_inv,inv_inv] using r

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.slash_normal
