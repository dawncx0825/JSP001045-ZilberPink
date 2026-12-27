import JSP1045.PinkCoordinates
import OAI.AlgebraicGeometry.ZilberPink.Pink.Projection

/-! The adelic class number condition is forced by any model, independently
of the choice of a uniformization method. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups
variable {D : Datum} {K : D.Level}

def AdelicFinite (K : D.Level) : Prop :=
  ∃ s : Set D.P.af, s.Finite ∧ ∀ a : D.P.af, ∃ b ∈ s,
    ∃ g : D.P.pts ℚ, b⁻¹ * D.P.diag g * a ∈ K.val

theorem adelic_of_model (P : Pink.Space D K) : AdelicFinite K := by
  let I := range (connectedComponent : P → Set P)
  have : Finite I := finite_components P
  have aux (i : I) : ∃ b x, connectedComponent (P.proj b x) = i.val := by
    obtain ⟨y,hy⟩ := i.property
    obtain ⟨⟨b,x⟩,rfl⟩ := P.quotient.surjective y
    exact ⟨b,x,hy⟩
  choose b x h using aux
  obtain ⟨u,_⟩ := D.good
  refine ⟨range b,finite_range b,fun a => ?_⟩
  let i : I := ⟨_,mem_range_self (f := (connectedComponent : P → Set P)) (P.proj a u)⟩
  have hz : P.proj a u ∈ connectedComponent (P.proj (b i) (x i)) := by
    rw [h]
    exact mem_connectedComponent
  rw [P.component] at hz
  obtain ⟨v,_,e⟩ := hz
  obtain ⟨g,_,hg⟩ := (P.proj_eq u v a (b i)).mp e.symm
  exact ⟨_,mem_range_self i,g,hg⟩

theorem adelic_of_coordinates (C : Coordinates D K) : AdelicFinite K := by
  obtain ⟨u,_⟩ := D.good
  refine ⟨range C.a,finite_range _,fun a => ?_⟩
  obtain ⟨i,v,e⟩ := C.cover (proj D K a u)
  obtain ⟨g,_,hg⟩ := (proj_eq K u v.val a (C.a i)).mp e.symm
  exact ⟨_,mem_range_self i,g,hg⟩

theorem adelic_of_system (s : Pink.System) (D : Datum) (K : D.Level) : AdelicFinite K :=
  adelic_of_model (s.S D K)

end JSP1045.PinkBridge
open JSP1045.PinkBridge
#print AdelicFinite
#print axioms adelic_of_model
#print axioms adelic_of_coordinates
#print axioms adelic_of_system
