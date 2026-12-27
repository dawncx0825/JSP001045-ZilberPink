import JSP1045.PrymDivNearTransport

/-! The specialization map along the moving radius is computed by
restriction of a single class on the tube. This works on the full
curve and on any fixed cut, including cuts that retain some nodes. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M Milnor
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] (p : C(X,ℂ)) (q : C(I,ℂ))

abbrev ladder := {z : X × I | p z.1 = q z.2}

def rung (i : I) {t : ℂ} (e : q i = t) : C(fiber p t,ladder p q) :=
  ⟨fun x => ⟨(x.val,i),(show p x.val = t from x.prop).trans e.symm⟩,by fun_prop⟩

variable {p q} [T2Space X] {D V : Set ℂ} {ε δ : ℝ}
    {s : H p 0 →ₗ[ℚ] H p ε} {b : H p 0 →ₗ[ℚ] H p δ}

lemma rung_bijective (hp : IsProperMap p) (move : ∀ x, p x ∈ D → CanMove p ∅ x)
    (mem : ∀ i, q i ∈ D) (i : I) {t : ℂ} (e : q i = t) :
    Bijective (pullH ℚ (rung p q i e) 1) := by
  let F : VanPacket X ℂ := ⟨p,D,∅,hp,inferInstance,inferInstance,move⟩
  let a : F.good := ⟨t,e ▸ mem i⟩
  let g : C(I,F.good) := ⟨fun j => ⟨_,mem j⟩,q.continuous.subtype_mk _⟩
  have eq : g i = a := Subtype.ext e
  exact F.bijective_atFiber ℚ 1 g i (.interval _) eq

theorem Specializes.vertical (hs : Specializes p V ε s) (hb : Specializes p V δ b)
    (hp : IsProperMap p) (move : ∀ x, p x ∈ D → CanMove p ∅ x)
    (mem : ∀ i, q i ∈ D) (v : ∀ i, q i ∈ V) (e : q 0 = ε) (f : q 1 = δ)
    (x : H p 0) (y : cohom ℚ (ladder p q) 1) :
    s x = pullH ℚ (rung p q 0 e) 1 y ↔ b x = pullH ℚ (rung p q 1 f) 1 y := by
  obtain ⟨w,rfl⟩ := hs.all x
  let a : C(ladder p q,tube p V) := ⟨fun z => ⟨z.val.1,show p z.val.1 ∈ V by
    rw [show p z.val.1 = q z.val.2 from z.prop];exact v _⟩,by fun_prop⟩
  have l : s (restrict p V hs.zero w) = pullH ℚ (rung p q 0 e) 1 (pullH ℚ a 1 w) := by
    rw [hs.factor,← pullH_comp_apply];rfl
  have r : b (restrict p V hs.zero w) = pullH ℚ (rung p q 1 f) 1 (pullH ℚ a 1 w) := by
    rw [hb.factor,← pullH_comp_apply];rfl
  rw [l,r,(rung_bijective hp move mem 0 e).1.eq_iff,(rung_bijective hp move mem 1 f).1.eq_iff]

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Specializes.vertical
