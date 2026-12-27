import JSP1045.PrymNearAxes
import JSP1045.PrymNearCenterPair

/-! The two closed components of the central disk fiber are copies
of the compact original curve. Their intersection is exactly the set
of ordinary nodes. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme Function Set
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Central

namespace Central
variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {s : X.X.Raw}
    (D : DoubleCover L (s^2)) (hs : L.Reg s) {o : T.pt ℂ}

lemma on_right (z : (total (X := X) D hs).pt o) :
    z ∈ range ((right D hs).an o) ↔ z.val.eval D.y = (D.p.pt z.val).eval s := by
  constructor
  · rintro ⟨w,rfl⟩
    change ((top D hs).pt w.val).eval D.y = (D.p.pt ((top D hs).pt w.val)).eval s
    rw [← pt.pt_comp,top_p,pt.pt_id,pt.eval_pt,top_y]
  · intro h
    refine ⟨(Central.proj D hs).an o z,Subtype.ext ?_⟩
    change (top D hs).pt (D.p.pt z.val) = z.val
    apply D.universal.pt_ext
    · rw [← pt.pt_comp,top_p,pt.pt_id]
    · rw [pt.eval_pt,top_y];exact h.symm

lemma on_left (z : (total (X := X) D hs).pt o) :
    z ∈ range ((left D hs).an o) ↔ z.val.eval D.y = -(D.p.pt z.val).eval s := by
  constructor
  · rintro ⟨w,rfl⟩
    change ((bottom D hs).pt w.val).eval D.y = -(D.p.pt ((bottom D hs).pt w.val)).eval s
    rw [← pt.pt_comp,bottom_p,pt.pt_id,pt.eval_pt,bottom_y,map_neg]
  · intro h
    refine ⟨(Central.proj D hs).an o z,Subtype.ext ?_⟩
    change (bottom D hs).pt (D.p.pt z.val) = z.val
    apply D.universal.pt_ext
    · rw [← pt.pt_comp,bottom_p,pt.pt_id]
    · rw [pt.eval_pt,bottom_y,map_neg];exact h.symm

lemma sheet_at (z : (total (X := X) D hs).pt o) :
    z ∈ range ((right D hs).an o) ∨ z ∈ range ((left D hs).an o) := by
  rw [on_right,on_left,← sq_eq_sq_iff_eq_or_eq_neg]
  exact (D.universal.pt_eq z.val).trans (map_pow _ _ _)

end Central

namespace WholeCover
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ}
    {y : C.forget.An b} (a : SectionAt (W := W) y)

def upperSheet := {z : F.disk a | F.proj a z = 0 ∧ z.val.1 ∈ F.firstSheet b}
def lowerSheet := {z : F.disk a | F.proj a z = 0 ∧ z.val.1 ∈ F.secondSheet b}

lemma intersection : F.upperSheet a ∩ F.lowerSheet a = F.singular a := by
  ext z
  let r := z.val.1.val
  have e : r.eval (F.D.p.rawMap (F.q.rawMap s)) = 0 ↔
      ¬ IsUnit (F.q.rawMap s (F.D.p r.support)) := by
    erw [← pt.eval_pt F.D.p r, (F.D.p.pt r).eval_eq_zero_iff]
    <;> rfl
  constructor
  · rintro ⟨⟨hz,_,k⟩,_,_,l⟩
    exact ⟨hz,e.mp (Anti.no_two _ (k.symm.trans l))⟩
  · intro n
    have hz := F.clock_zero a n.1
    have ht := F.mem_zero hz
    have hy : r.eval F.D.y = 0 :=
      (r.eval_eq_zero_iff F.D.y).mpr (mt (F.D.universal.toRoot.unit_iff r.support).mp
        (Quad.quad_sing (v := F.param _) (h := F.q.rawMap h _) (F.time_zero ht) n.2))
    have hs := e.mpr n.2
    exact ⟨⟨n.1,hz,hy.trans hs.symm⟩,n.1,hz,
      hy.trans ((neg_zero : -(0:ℂ) = 0).symm.trans (congrArg Neg.neg hs.symm))⟩

private lemma sheets_aux {A M B : Type} [TopologicalSpace A] [TopologicalSpace M]
    [TopologicalSpace B] [CompactSpace A] [ConnectedSpace A] (c : Set B)
    (S : Set B) (sub : S ⊆ c) (g : M ≃ₜ c) (f : C(A,M))
    (h : ∀ z, (g z).val ∈ S ↔ z ∈ range f) : IsCompact S ∧ IsConnected S := by
  have eq : S = range (Subtype.val ∘ g ∘ f) := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,hz⟩ := g.surjective ⟨x,sub hx⟩
      obtain ⟨w,rfl⟩ := (h z).mp (by rw [hz];exact hx)
      exact ⟨w,congrArg Subtype.val hz⟩
    · rintro ⟨w,rfl⟩
      exact (h _).mpr (mem_range_self w)
  have c' := continuous_subtype_val.comp (g.continuous.comp f.continuous)
  rw [eq]
  exact ⟨isCompact_range c',isConnected_range c'⟩

private lemma twice {P Q R : Scheme.{0}} (f : P ⟶ Q) (g : Q ⟶ R)
    (r : R.Raw) (x : P.pt ℂ) (y : R.pt ℂ) (h : (f ≫ g).pt x = y) :
    x.eval (f.rawMap (g.rawMap r)) = y.eval r := by
  subst y
  rw [pt.pt_comp,pt.eval_pt g,pt.eval_pt f]

theorem closed_sheets [IsProper X.π] (hs : L.Reg s) (D : DoubleCover L (s^2))
    (hc : ConnectedSpace (X.pt (facePt (W := W) (u := u) (C := C) y.val))) :
    (IsCompact (F.upperSheet a) ∧ IsConnected (F.upperSheet a)) ∧
    (IsCompact (F.lowerSheet a) ∧ IsConnected (F.lowerSheet a)) ∧
    ∀ z, F.proj a z = 0 → z ∈ F.upperSheet a ∨ z ∈ F.lowerSheet a := by
  obtain ⟨g,hg⟩ := F.center_pair a hs D
  let o := facePt (W := W) (u := u) (C := C) y.val
  have val (z) : (g z).val.val.1.val.eval (F.D.p.rawMap (F.q.rawMap s)) = (D.p.pt z.val).eval s := by
    exact twice F.D.p F.q s _ _ (hg z).2.1
  have ueq (z) : (g z).val ∈ F.upperSheet a ↔ z ∈ range ((right D hs).an o) := by
    rw [on_right]
    exact ⟨fun m => (hg z).2.2.symm.trans (m.2.2.trans (val z)),
      fun m => ⟨(g z).prop,F.clock_zero a (g z).prop,(hg z).2.2.trans (m.trans (val z).symm)⟩⟩
  have leq (z) : (g z).val ∈ F.lowerSheet a ↔ z ∈ range ((left D hs).an o) := by
    rw [on_left]
    exact ⟨fun m => (hg z).2.2.symm.trans (m.2.2.trans (congrArg Neg.neg (val z))),
      fun m => ⟨(g z).prop,F.clock_zero a (g z).prop,
        (hg z).2.2.trans (m.trans (congrArg Neg.neg (val z).symm))⟩⟩
  refine ⟨sheets_aux _ (F.upperSheet a) (fun _ h => h.1) g ((right D hs).an o) ueq,
    sheets_aux _ (F.lowerSheet a) (fun _ h => h.1) g ((left D hs).an o) leq,?_⟩
  intro z hz
  obtain ⟨v,hv⟩ := g.surjective ⟨z,hz⟩
  have e := (sheet_at D hs v).imp (ueq v).mpr (leq v).mpr
  rw [hv] at e
  exact e

end WholeCover
end JSP1045.Prym
#print axioms JSP1045.Prym.WholeCover.closed_sheets
#print axioms JSP1045.Prym.WholeCover.intersection
