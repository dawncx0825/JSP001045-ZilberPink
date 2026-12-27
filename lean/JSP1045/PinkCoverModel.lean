import JSP1045.PinkAlgebraization
import JSP1045.PinkSheetCover
import JSP1045.PinkHausdorff
import JSP1045.PinkCountableModel
import JSP1045.PinkRET

/-! Algebraization of coordinate charts up to arbitrary finite covers. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
open _root_.AlgebraicGeometry

theorem finite_analytic_cover {X E : Type} [Var X] [TopologicalSpace E] [T2Space E]
    [ConnectedSpace E] (f : E → X) (sm : Smooth (model X).π)
    (qp : IsQuasiProjective (model X).π) (hp : IsProperMap f) (hl : IsLocalHomeomorph f) :
    ∃ (Y : Type) (_ : Var Y) (p : Y → X) (h : E ≃ₜ Y),
      Smooth (model Y).π ∧ IsQuasiProjective (model Y).π ∧ Morph p ∧
      (∀ y, (p ⁻¹' {y}).Finite) ∧ (∀ y, HolIsoAt p y) ∧ p ∘ h = f := by
  obtain ⟨k,_,_,_,i,V,sv,⟨e⟩⟩ := countable_model (X := X) sm qp
  exact algebraize_cover f sm qp hp hl k i V sv e

namespace Coordinates
variable {D : Datum} {K : D.Level} (A : Coordinates D K)

theorem component_cover (nk : DefinedOver.LevelNeat K.val) (i : A.I) :
    ∃ (X : Type) (_ : Var X) (p : X → A.target) (g : A.domain i → X),
      Smooth (model X).π ∧ IsQuasiProjective (model X).π ∧ Morph p ∧
      (∀ y, (p ⁻¹' {y}).Finite) ∧ p ∘ g = A.f ∘ A.s i ∧ Function.Surjective g ∧
      (∀ u, HolIsoAt g u) ∧ ∀ u v, A.s i u = A.s i v ↔ g u = g v := by
  obtain ⟨X,w,p,g,sm,qp,mp,fp,eq,sur,iso,inv⟩ := A.component_model i
  obtain ⟨r,hp,hl,he⟩ := A.sheet_cover nk i p mp g eq iso inv
  have := double_t2 K
  have : ConnectedSpace (A.domain i) := (PointedDomain.mk D (A.x i)).connected
  have co : Continuous (A.s i) := sheet_continuous K _ _
  have : ConnectedSpace (range (A.s i)) := isConnected_iff_connectedSpace.mp (isConnected_range co)
  obtain ⟨Y,v,t,h,s,q,m,b,a,f⟩ := finite_analytic_cover r sm qp hp hl
  let l := h ∘ rangeFactorization (A.s i)
  have e : t ∘ l = g := by rw [show t ∘ l = (t ∘ h) ∘ rangeFactorization (A.s i) from rfl,f,he]
  refine ⟨Y,v,p ∘ t,l,s,q,mp.comp m,?_,?_,h.surjective.comp rangeFactorization_surjective,?_,?_⟩
  · intro y
    exact (fp y).preimage' fun z _ => b z
  · rw [Function.comp_assoc,e,eq]
  · intro u
    have c : Continuous l := h.continuous.comp (co.subtype_mk _)
    apply ((a _).postcomp_iff c.continuousAt).mp
    rw [e]
    exact iso _
  · intro u v
    exact ⟨fun e => congrArg h (Subtype.ext e),fun e => congrArg Subtype.val (h.injective e)⟩

theorem model_at_neat (nk : DefinedOver.LevelNeat K.val) : ∃ P : Pink.Space D K, Represents A P := by
  choose X w p g sm qp mp fp eq sur iso inv using A.component_cover nk
  exact A.assemble_model X sm qp p mp fp g sur iso eq inv

end Coordinates

theorem algebraize {A : Data} (H : Compatible A) :
    ∃ (N : NeatModels) (R : Family),
      (∀ D K nk, Represents (A D K nk) (N D K nk)) ∧
      NeatMaps N ∧ Covers N (spaces R) ∧ Graphs (spaces R) := by
  choose N r using fun D K nk => (A D K nk).model_at_neat nk
  have m : NeatMaps N := maps_from_coordinates H r
  obtain ⟨R,c,g⟩ := full_tower_of_neat m
  exact ⟨N,R,r,m,c,g⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.finite_analytic_cover
#print axioms JSP1045.PinkBridge.Coordinates.model_at_neat
#print axioms JSP1045.PinkBridge.algebraize
