import JSP1045.PrymNearRho
import JSP1045.PrymQuotient

/-! The subspace selected by the cut in minus cohomology is stable under
variation. Its map to the anti-invariant part of the open fiber kills variation. -/
noncomputable section
namespace JSP1045.Prym.Near.Corners.Comparison
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] [T2Space X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} {ε : ℝ} {V : Set ℂ} {C : Corners p d D N}
    (L : C.Comparison V ε) (hd : Involutive d) (e : ∀ x, p (d x) = p x)

abbrev minusSpace (d : C(X,X)) (e : ∀ x, p (d x) = p x) (ε : ℝ) :=
  LinearMap.ker (along d e (ε : ℂ) + LinearMap.id)

lemma in_minus (x : H p ε) : x ∈ minusSpace d e ε ↔ along d e ε x = -x :=
  eq_neg_iff_add_eq_zero.symm

def logMinus : Module.End ℚ (minusSpace d e ε) :=
  L.delta.restrict (p := minusSpace d e ε) (by
    intro x hx
    rw [in_minus] at hx ⊢
    change along d e ε (L.T x - x) = -(L.T x - x)
    rw [map_sub,← L.tr.commute,hx,map_neg,neg_sub_neg,neg_sub])

lemma log_sq (x) : L.logMinus e (L.logMinus e x) = 0 :=
  Subtype.ext (L.nil x.val)

abbrev portion := L.Q.comap (minusSpace d e ε).subtype

def variation : Module.End ℚ (L.portion e) :=
  (L.logMinus e).restrict (p := L.portion e) (fun x _ => L.delta_mem x.val)

def toCut : L.portion e →ₗ[ℚ] L.Q :=
  ((minusSpace d e ε).subtype.comp (L.portion e).subtype).codRestrict _ (fun x => x.prop)

def readCut : L.portion e →ₗ[ℚ] partH p D := (L.rho hd e).comp (L.toCut e)

lemma read_anti (x) : C.tau hd e (L.readCut hd e x) = -L.readCut hd e x :=
  L.rho_anti hd e (L.toCut e x) ((in_minus e _).mp x.val.prop)

lemma read_kills (x) : L.readCut hd e (L.variation e x) = 0 :=
  L.rho_kills hd e (L.toCut e x)

lemma read_onto (z) (hz : C.tau hd e z = -z) : ∃ x, L.readCut hd e x = z := by
  obtain ⟨x,m,h⟩ := L.rho_surj hd e z hz
  exact ⟨⟨⟨x.val,(in_minus e _).mpr m⟩,x.prop⟩,h⟩

def includeBoundary : Boundary (L.variation e) →ₗ[ℚ] Boundary (L.logMinus e) :=
  boundaryMap (L.portion e).subtype (fun _ => rfl)

lemma includeBoundary_inj : Injective (L.includeBoundary e) :=
  boundaryMap_injective (L.portion e).subtype (fun _ => rfl)
    (L.portion e).subtype_injective (L.log_sq e)

end JSP1045.Prym.Near.Corners.Comparison
#print axioms JSP1045.Prym.Near.Corners.Comparison.includeBoundary_inj
#print axioms JSP1045.Prym.Near.Corners.Comparison.read_onto
