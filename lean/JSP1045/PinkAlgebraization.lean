import JSP1045.PinkCoordinateModel
import JSP1045.PinkImage

/-! Algebraize a coordinate presentation by normalization of its images. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
open _root_.AlgebraicGeometry

namespace Coordinates
variable {D : Datum} {K : D.Level} (A : Coordinates D K)

theorem component_model (i : A.I) :
    ∃ (X : Type) (_ : Var X) (p : X → A.target) (g : A.domain i → X),
      Smooth (model X).π ∧ IsQuasiProjective (model X).π ∧ Morph p ∧
      (∀ y, (p ⁻¹' {y}).Finite) ∧ p ∘ g = A.f ∘ A.s i ∧ Function.Surjective g ∧
      (∀ u, HolIsoAt g u) ∧ ∀ u v, A.s i u = A.s i v → g u = g v := by
  let m := PointedDomain.mk D (A.x i)
  have : ConnectedSpace (A.domain i) := m.connected
  have : CManifold (A.domain i) := m.manifold
  obtain ⟨d,dm,dim⟩ := A.dimension i
  let u₀ : A.domain i := m.pt
  have hd : dimZ (range (A.f ∘ A.s i)) ≤ cdim u₀ := by
    rw [hasDim_iff.mp (dm u₀)]
    exact dim
  have hp (C : Set A.target) (c : IsCompact C) :
      ∃ L : Set (A.domain i), IsCompact L ∧ ∀ u, (A.f ∘ A.s i) u ∈ C →
        ∃ α : A.domain i → A.domain i, Continuous α ∧
          (A.f ∘ A.s i) ∘ α = A.f ∘ A.s i ∧ α u ∈ L := by
    obtain ⟨L,hL,l⟩ := A.proper i C c
    refine ⟨L,hL,?_⟩
    intro u hu
    obtain ⟨v,hv,e⟩ := l u hu
    obtain ⟨α,hα,eq,h⟩ := sheet_trans K (A.a i) (A.x i) u v e.symm
    exact ⟨α,hα,congrArg (fun r => A.f ∘ r) eq,h.symm ▸ hv⟩
  obtain ⟨X,w,p,g,h,k,t,l,e,sg,hg,iv⟩ :=
    normalize_chart (A.f ∘ A.s i) A.smooth A.qp (A.immersion i) hp u₀ hd
  refine ⟨X,w,p,g,h,k,t,l,e,sg,hg,?_⟩
  intro u v he
  obtain ⟨α,hα,eq,rfl⟩ := sheet_trans K (A.a i) (A.x i) u v he
  exact (congrFun (iv α hα (congrArg (fun r => A.f ∘ r) eq)) u).symm

theorem model_exists (sep : Function.Injective A.f) : ∃ P : Pink.Space D K, Represents A P := by
  choose X w p g sm qp mp fp eq sur iso inv using A.component_model
  exact A.assemble_model X sm qp p mp fp g sur iso eq (fun i u v => ⟨inv i u v,fun h =>
    sep (by change (A.f ∘ A.s i) u = (A.f ∘ A.s i) v; rw [← eq i]; exact congrArg (p i) h)⟩)

end Coordinates

theorem algebraize_separated {A : Data} (H : Compatible A)
    (sep : ∀ D K nk, Function.Injective (A D K nk).f) :
    ∃ (N : NeatModels) (R : Family),
      (∀ D K nk, Represents (A D K nk) (N D K nk)) ∧
      NeatMaps N ∧ Covers N (spaces R) ∧ Graphs (spaces R) := by
  choose N r using fun D K nk => (A D K nk).model_exists (sep D K nk)
  have m : NeatMaps N := maps_from_coordinates H r
  obtain ⟨R,c,g⟩ := full_tower_of_neat m
  exact ⟨N,R,r,m,c,g⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.Coordinates.model_exists
#print axioms JSP1045.PinkBridge.algebraize_separated
