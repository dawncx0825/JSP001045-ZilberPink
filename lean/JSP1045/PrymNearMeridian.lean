/-
SPDX-License-Identifier: Apache-2.0
Adapts the slit construction by OpenAI and contributors,
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MumfordTate/M/MonoSlit.lean
Changes for JSP1045: one invariant vector is sufficient. No global
pencil or uniqueness of the node over the critical time is required.
-/
import JSP1045.PrymNearTube

noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M Milnor Plane Slit
open scoped unitInterval

namespace Tube
variable {X : Type} [TopologicalSpace X] [T2Space X]
    {p : C(X,ℂ)} {ε : ℝ} {U D : Set ℂ}

def evaluate (p : C(X,ℂ)) (ε : ℝ) (i : I) {a : ℂ} (e : spin ε i = a) :
    C(fiber p a,probe p ε) :=
  ⟨fun x => ⟨(x.1,i), (show p x.1 = a from x.2).trans e.symm⟩,by fun_prop⟩

lemma arc (hp : IsProperMap p) (m : ∀ x, p x ∈ U → CanMove p ∅ x)
    (w : cohom ℚ (probe p ε) 1) (l : C(I,I))
    (hl : ∀ i, spin ε (l i) ∈ U) (i : I)
    (hc : Support.ExhaustiblyCollapses (⟨_,hl i⟩ : U)) :
    ∃ y : cohom ℚ (tube p U) 1,
      ∀ t ∈ range l, ∀ a, ∀ h : spin ε t = a, ∀ ha : a ∈ U,
        restrict p U ha y = pullH ℚ (evaluate p ε t h) 1 w := by
  let F : VanPacket X ℂ :=
    ⟨p,U,∅,hp,inferInstance,inferInstance,m⟩
  let q : C(I,F.good) := ⟨fun i => ⟨_,hl i⟩,by fun_prop⟩
  let k : C(F.probe q,probe p ε) :=
    ⟨fun z => ⟨(z.1.1,l z.1.2),z.2⟩, by fun_prop⟩
  let f : C(F.probe q,tube p U) :=
    ⟨fun z => ⟨z.1.1,show p z.1.1 ∈ U by
      rw [show p z.1.1 = spin ε (l z.1.2) from z.2]; exact hl _⟩, by fun_prop⟩
  obtain ⟨y,hy⟩ := (clean p hp m (hl i) hc).2 (pullH ℚ (evaluate p ε (l i) rfl) 1 w)
  have e : pullH ℚ f 1 y = pullH ℚ k 1 w := by
    apply (F.bijective_atFiber ℚ 1 q i (.interval i) rfl).1
    rw [← pullH_comp_apply,← pullH_comp_apply]
    exact hy
  refine ⟨y,?_⟩
  rintro _ ⟨j,rfl⟩ _ rfl _
  have hh := congrArg (pullH ℚ (F.atFiber q j rfl) 1) e
  rw [← pullH_comp_apply,← pullH_comp_apply] at hh
  exact hh

lemma meridian (hp : IsProperMap p) (r : Region D)
    (m : ∀ x, p x ∈ D \ {0} → CanMove p ∅ x)
    (pos : 0 < ε) (hm : ∀ i, spin ε i ∈ D)
    (ha : (ε:ℂ) ∈ D \ {0}) {c : H p ε} (tr : Track p ε c c) :
    ∃ w, restrict p (D \ {0}) ha w = c := by
  have h (i) : spin ε i ∈ D \ {0} :=
    ⟨hm _,norm_pos_iff.mp (by rw [norm_spin pos];exact pos)⟩
  have hn (i) : spin ε (top i) ∈ north 0 D := by
    refine north_mem (h _) ?_
    simpa [spin_top] using mul_nonneg (phase_im i) pos.le
  have hs (i) : spin ε (bot i) ∈ south 0 D := by
    refine south_mem (h _) ?_
    simpa [spin_bot] using mul_nonneg (phase_im i) pos.le
  have ae : (ε:ℂ) ∈ east 0 D :=
    ⟨ha.1,show (0:ℂ).re < (ε:ℂ).re by simpa using pos⟩
  have aw : spin ε mid ∈ west 0 D :=
    ⟨hm _,show (spin ε mid).re < (0:ℂ).re by simpa [spin_mid] using pos⟩
  obtain ⟨v,v0,v1⟩ := tr
  obtain ⟨x,hx⟩ := arc hp (fun x hx => m x (north_sub _ _ hx)) v top hn mid
    (collapses 0 D r (reg_upper 0).convex _ (by simp [spin_top,phase_mid]))
  obtain ⟨y,hy⟩ := arc hp (fun x hx => m x (south_sub _ _ hx)) v bot hs mid
    (collapses 0 D r (reg_lower 0).convex _ (by simp [spin_bot,phase_mid]))
  have an := (east_sub 0 D ae).1
  have en : restrict p (north 0 D) an x = c := (hx 0 zero_top _ spin_zero an).trans v0
  have es : restrict p (south 0 D) (east_sub 0 D ae).2 y = c :=
    (hy 1 one_bot _ spin_one _).trans v1
  have compat : res p (show both 0 D ⊆ _ from inter_subset_left) x =
      res p inter_subset_right y := by
    have re := reg_east 0 D r
    have rw' := reg_west 0 D r
    apply joint p re.isOpen rw'.isOpen (east_sub 0 D) (west_sub 0 D)
      (both_cover 0 D) (both_dis 0 D)
    · apply (clean p hp (fun x hx => m x (north_sub 0 D (east_sub 0 D hx).1))
        ae (.convex re.convex _)).1
      simp only [eval_res,en,es]
    · apply (clean p hp (fun x hx => m x (north_sub 0 D (west_sub 0 D hx).1))
        aw (.convex rw'.convex _)).1
      simp only [eval_res,hx mid mid_top _ rfl,hy mid mid_bot _ rfl]
  obtain ⟨w,hw⟩ := glue p (open_wedge 0 D r (reg_upper 0).isOpen)
    (open_wedge 0 D r (reg_lower 0).isOpen)
    (north_sub 0 D) (south_sub 0 D) cover compat
  exact ⟨w,by rw [← eval_res p an (north_sub 0 D),hw,en]⟩

end Tube

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Tube.meridian
