import JSP1045.PrymVanDisk
import JSP1045.PrymVanBase

/-! A local sheet of a double cover outside the branch locus. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence Analytic Betti
open Set Function Filter Topology

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M]

lemma based_root {d : M → ℂ} {x : M} (h : ∀ᶠ z in 𝓝 x, ContinuousAt d z)
    (hne : d x ≠ 0) {r : ℂ} (hr : r ^ 2 = d x) :
    ∃ w : M → ℂ, w x = r ∧ ∀ᶠ z in 𝓝 x, ContinuousAt w z ∧ w z ^ 2 = d z := by
  obtain ⟨w,hw⟩ := root_near h hne
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans hw.self_of_nhds.2.symm) with e|e
  · exact ⟨w,e.symm,hw⟩
  · exact ⟨fun z => -w z,e.symm,hw.mono fun z hz => ⟨hz.1.neg,by rw [neg_sq,hz.2]⟩⟩

theorem root_sheet {g : C(Y,M)} (p : IsProperMap g) {d : M → ℂ} {u : Y → ℂ}
    (sq : ∀ y, u y ^ 2 = d (g y))
    (sep : ∀ a b, g a = g b → u a = u b → a = b)
    (full : ∀ a w, w ^ 2 = d a → ∃ z, g z = a ∧ u z = w)
    (y : Y) (ne : d (g y) ≠ 0)
    (loc : ∀ᶠ a in 𝓝 (g y), ContinuousAt d a ∧ ∀ z, g z = a → ContinuousAt u z) :
    ∃ W : Set M, W ∈ 𝓝 (g y) ∧ ∃ σ : C(W,Y), (∀ z, g (σ z) = z.val) ∧
      range σ ∈ 𝓝 y := by
  obtain ⟨w,wy,hw⟩ := based_root (loc.mono fun _ ha => ha.1) ne (sq y)
  let W := {a | (ContinuousAt w a ∧ w a ^ 2 = d a) ∧
    ContinuousAt d a ∧ ∀ z, g z = a → ContinuousAt u z}
  have hW : W ∈ 𝓝 (g y) := hw.and loc
  choose σ hs hu using fun z : W => full z.val (w z.val) z.prop.1.2
  have cσ : Continuous σ := by
    rw [continuous_iff_continuousAt]
    intro z
    have c : Continuous (g ∘ σ) := continuous_subtype_val.congr fun a => (hs a).symm
    refine lift_continuousAt p c.continuousAt (u := u) (fun a => sep a _)
      (fun a e => z.prop.2.2 a (e.trans (hs _))) ?_
    exact (z.prop.1.1.comp continuous_subtype_val.continuousAt).congr_of_eventuallyEq
      (Eventually.of_forall hu)
  refine ⟨W,hW,⟨σ,cσ⟩,hs,?_⟩
  have hne : u y + w (g y) ≠ 0 := by
    rw [wy,← two_mul]
    refine mul_ne_zero two_ne_zero fun h => ne ?_
    rw [← sq,h];norm_num
  have hn : ∀ᶠ z in 𝓝 y, u z + w (g z) ≠ 0 :=
    ((loc.self_of_nhds.2 y rfl).add (hw.self_of_nhds.1.comp g.continuous.continuousAt)).eventually_ne hne
  filter_upwards [hn,g.continuous.continuousAt hW] with z nz mz
  let a : W := ⟨g z,mz⟩
  refine ⟨a,sep _ _ (hs a) ?_⟩
  change u (σ a) = u z
  rw [hu]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp ((sq z).trans a.prop.1.2.symm)).resolve_right
    (fun e => nz (eq_neg_iff_add_eq_zero.mp e)) |>.symm

end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.root_sheet
