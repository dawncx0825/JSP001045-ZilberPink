import JSP1045.PinkFiniteSheets
import JSP1045.PinkRealFinite
import JSP1045.PinkReference

/-! Disjoint sheets, compact representatives and individual dimension
bounds from proper maps on the topological quotients. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
open _root_.AlgebraicGeometry

def ClassNumbers : Prop := ∀ D : Datum, ∃ K : D.Level, AdelicFinite K

theorem class_iff_components (D : Datum) (K : D.Level) :
    AdelicFinite K ↔ (range (connectedComponent : Double D K → Set (Double D K))).Finite :=
  (finite_double_iff (domain_finite D)).symm

theorem representatives {D : Datum} (K : D.Level) (h : AdelicFinite K) :
    ∃ (I : Type) (_ : Finite I) (a : I → D.P.af) (x : I → D.X),
      (∀ z, ∃ i u, sheet K (a i) (x i) u = z) ∧
      ∀ i j u v, sheet K (a i) (x i) u = sheet K (a j) (x j) v → i = j := by
  let S := range (connectedComponent : Double D K → Set (Double D K))
  have eq (a : D.P.af) (x : D.X) : connectedComponent (proj D K a x) = range (sheet K a x) := by
    have : ConnectedSpace ↥(connectedComponent x) := (PointedDomain.mk D x).connected
    have cl : IsClopen (range (sheet K a x)) :=
      ⟨sheet_closed K a x,(sheet_open K a x).isOpen_range⟩
    have hz : proj D K a x ∈ range (sheet K a x) := ⟨⟨x,mem_connectedComponent⟩,rfl⟩
    exact Set.Subset.antisymm (cl.connectedComponent_subset hz)
      ((isConnected_range (sheet_continuous K a x)).2.subset_connectedComponent hz)
  have : Finite S := (class_iff_components D K).mp h
  have reps (i : S) : ∃ a x, range (sheet K a x) = i.val := by
    obtain ⟨z,hz⟩ := i.property
    obtain ⟨⟨a,x⟩,rfl⟩ := (quotient D K).surjective z
    exact ⟨a,x,(eq a x).symm.trans hz⟩
  choose a x e using reps
  have comp (i : S) (u) : i.val = connectedComponent (sheet K (a i) (x i) u) := by
    obtain ⟨z,hz⟩ := i.property
    rw [← hz]
    apply connectedComponent_eq
    rw [hz,← e]
    exact mem_range_self _
  refine ⟨S,inferInstance,a,x,?_,?_⟩
  · intro z
    let i : S := ⟨connectedComponent z,mem_range_self z⟩
    refine ⟨i,?_⟩
    change z ∈ range (sheet K (a i) (x i))
    rw [e]
    exact mem_connectedComponent
  · intro i j u v r
    apply Subtype.ext
    rw [comp i u,r,← comp j v]

structure Seed where
  level (D : Datum) : D.Level
  target (D : Datum) : Type
  [varInst (D : Datum) : Var (target D)]
  smooth (D : Datum) : Smooth (model (target D)).π
  qp (D : Datum) : IsQuasiProjective (model (target D)).π
  f (D : Datum) : Double D (level D) → target D
  proper (D : Datum) : IsProperMap (f D)
  immersion (D : Datum) (a : D.P.af) (x : D.X) (u : ↥(connectedComponent x)) :
    HolImmersionAt (f D ∘ sheet (level D) a x) u

attribute [instance] Seed.varInst

namespace Seed
variable (A : Seed)
def Bound : Prop :=
  ∀ {D E : Datum} (f : D.Hom E) (r : E.P.af) (a : D.P.af) (x : D.X) (d : ℕ),
    HasDim x d → dimZ (range fun u : ↥(connectedComponent x) =>
      (A.f D (proj D (A.level D) a u.val),
       A.f E (proj E (A.level E) (f.φ.af a * r) (f.map u.val)))) ≤ d

theorem dimension (h : A.Bound) (D : Datum) (a : D.P.af) (x : D.X) :
    ∃ d, (∀ u : ↥(connectedComponent x), HasDim u d) ∧
      dimZ (range (A.f D ∘ sheet (A.level D) a x)) ≤ d := by
  let m := PointedDomain.mk D x
  have : ConnectedSpace ↥(connectedComponent x) := m.connected
  have : CManifold ↥(connectedComponent x) := m.manifold
  let u₀ : ↥(connectedComponent x) := ⟨x,mem_connectedComponent⟩
  have dm (u : ↥(connectedComponent x)) : HasDim u (cdim u₀) := hasDim_iff.mpr
    (((IsLocallyConstant.iff_eventually_eq _).mpr cdim_eventually).apply_eq_of_preconnectedSpace u u₀)
  have dx : HasDim x (cdim u₀) :=
    (hasDim_subtype ((D.component_open x).mem_nhds mem_connectedComponent)).mp (dm u₀)
  have b := h (Datum.Hom.id D) 1 a x _ dx
  refine ⟨_,dm,?_⟩
  refine le_trans (dimZ_mono ?_) (le_trans (dimZ_image_le morph_fst _) b)
  rintro _ ⟨u,rfl⟩
  exact ⟨_,mem_range_self u,rfl⟩

theorem reference (h : A.Bound) (c : ClassNumbers) : ∃ B : Reference, B.Bound := by
  have fin (D) : AdelicFinite (A.level D) := by
    obtain ⟨_,k⟩ := c D
    exact k.changeLevel _
  choose I fi a x cov dis using fun D => representatives (A.level D) (fin D)
  let C (D : Datum) : Coordinates D (A.level D) :=
    { target := A.target D, varInst := A.varInst D, smooth := A.smooth D, qp := A.qp D
      f := A.f D, I := I D, finite := fi D, a := a D, x := x D
      cover := cov D, disjoint := dis D
      immersion := fun i => A.immersion D (a D i) (x D i)
      proper := fun i _ hc => compact_lift _ (a D i) (x D i) _ ((A.proper D).isCompact_preimage hc)
      dimension := fun i => A.dimension h D (a D i) (x D i) }
  exact ⟨⟨A.level,C⟩,h⟩

end Seed
end JSP1045.PinkBridge
open JSP1045.PinkBridge
#print axioms class_iff_components
#print axioms representatives
#print axioms Seed.dimension
#print axioms Seed.reference
