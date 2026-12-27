import JSP1045.PrymNearRetain

/-! Pullback to the cut and the anti-invariant lift in the coordinates
of the actual fibers. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} {t : ℂ}

abbrev partH (p : C(X,ℂ)) (D : Set X) := cohom ℚ (punct p D) 1

def puncture (p : C(X,ℂ)) (D : Set X) : H p 0 →ₗ[ℚ] partH p D :=
  pullH ℚ (Support.inc (show punct p D ⊆ fiber p 0 from diff_subset)) 1

namespace Corners
variable (C : Corners p d D N) (hd : Involutive d) (e : ∀ x, p (d x) = p x)

def cut (t : ℂ) : H p t →ₗ[ℚ] H C.clock t :=
  along (p := C.clock) (q := p) (subVal C.A) (fun _ => rfl) t

lemma cut_zero (x : H p 0) : C.centralCut (puncture p D x) = C.cut 0 x := by
  unfold centralCut puncture
  rw [← pullH_comp_apply]
  rfl

def overB (t : ℂ) : C(C.B t,fiber C.clock t) :=
  ⟨fun z => ⟨⟨z.val.val,z.prop⟩,z.val.prop⟩,
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩

def intoB (t : ℂ) : C(fiber C.clock t,C.B t) :=
  ⟨fun z => ⟨⟨z.val.val,z.prop⟩,z.val.prop⟩,
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩

def deckMap (hd : Involutive d) (e : ∀ x, p (d x) = p x) (t : ℂ) :=
  along (p := C.clock) (q := C.clock) (C.deck hd) (C.deck_over hd e) t

abbrev tau (hd : Involutive d) (e : ∀ x, p (d x) = p x) :=
  pullH ℚ (C.switch hd e) 1

include hd e

lemma comm_central (x : partH p D) :
    C.centralCut (C.tau hd e x) = C.deckMap hd e 0 (C.centralCut x) := by
  unfold centralCut tau deckMap along
  rw [← pullH_comp_apply,← pullH_comp_apply]
  rfl

lemma comm_cut (x : H p t) :
    C.cut t (along d e t x) = C.deckMap hd e t (C.cut t x) := by
  unfold cut deckMap along
  rw [← pullH_comp_apply,← pullH_comp_apply]
  rfl

lemma involution (x : H p t) : along d e t (along d e t x) = x := by
  have a : (act d e t).comp (act d e t) = .id _ :=
    ContinuousMap.ext fun y => Subtype.ext (hd y.val)
  change pullH ℚ (act d e t) 1 (pullH ℚ (act d e t) 1 x) = x
  rw [← pullH_comp_apply,a,pullH_id]
  rfl

variable [T2Space X]
lemma onto (ne : t ≠ 0) (small : ∀ i, ‖t‖ < (C.c i).a^2)
    (x : H C.clock t) (hx : C.deckMap hd e t x = -x) :
    ∃ y : H p t, along d e t y = -y ∧ C.cut t y = x := by
  have hw : pullH ℚ (C.cutAct hd e t) 1 (pullH ℚ (C.overB t) 1 x) =
      -pullH ℚ (C.overB t) 1 x := by
    rw [← map_neg,← hx]
    unfold deckMap along
    rw [← pullH_comp_apply,← pullH_comp_apply]
    rfl
  obtain ⟨y,hy⟩ := C.lift_anti hd e ne small _ hw
  have eq : C.cut t y = x := by
    have m := congrArg (pullH ℚ (C.intoB t) 1) hy
    rw [← pullH_comp_apply,← pullH_comp_apply,show (C.overB t).comp (C.intoB t) = .id _
      from rfl,pullH_id] at m
    exact m
  refine ⟨(2:ℚ)⁻¹ • (y - along d e t y),?_,?_⟩
  · rw [map_smul,map_sub,involution hd e,← neg_sub,smul_neg]
  · rw [map_smul,map_sub,C.comm_cut hd e,eq,hx,sub_neg_eq_add,← two_smul ℚ x,
      inv_smul_smul₀ (by norm_num)]

end Corners
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.onto
