import JSP1045.PinkPureSystems
import JSP1045.PinkPureFinite

/-! A complete finite linear system simultaneously realizes all local
first-jet tests at its weight. A prescribed subsystem of denominators
can be retained as actual coordinates by choosing finitely many of them. -/

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open _root_.AlgebraicGeometry.PSpace (InChart normVec)
open FormList

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}

namespace FormSystem
variable (F : FormSystem L Γ)

/-- Every section is a linear combination of the chosen coordinates. -/
def Complete : Prop := Submodule.span ℂ (range F.f) = ⊤

private lemma detects {S : Set (L.formSpace Γ)} {x : s.D} {v : L.formSpace Γ}
    (h : v ∈ Submodule.span ℂ S) (ne : v.val x ≠ 0) : ∃ u ∈ S, u.val x ≠ 0 := by
  by_contra! e
  apply ne
  clear ne
  induction h using Submodule.span_induction with
  | mem y hy => exact e y hy
  | zero => rfl
  | add y z _ _ hy hz =>
    change y.val x + z.val x = 0
    rw [hy,hz,zero_add]
  | smul c y _ hy =>
    change c • y.val x = 0
    rw [hy,smul_zero]

theorem choose_complete [FiniteDimensional ℂ (L.formSpace Γ)] (P : L.formSpace Γ → Prop) :
    ∃ F : FormSystem L Γ, F.Complete ∧ ∀ x : s.D, (∃ b, P b ∧ b.val x ≠ 0) →
      ∃ j, P (F.f j) ∧ (F.f j).val x ≠ 0 := by
  classical
  let S := {b | P b}
  obtain ⟨t,ht,et⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ) S).mp
    (isNoetherian_def.mp (inferInstance : IsNoetherian ℂ (L.formSpace Γ)) _)
  obtain ⟨r,hr⟩ := (Module.Finite.fg_top (R := ℂ) (M := L.formSpace Γ))
  let d := insert 0 (r ∪ t)
  have : Nonempty ↥d := ⟨⟨0,Finset.mem_insert_self _ _⟩⟩
  refine ⟨⟨↥d,Subtype.val⟩,?_,?_⟩
  · refine top_unique ?_
    rw [← hr]
    apply Submodule.span_mono
    intro b h
    exact ⟨⟨b,Finset.mem_insert_of_mem (Finset.mem_union_left _ h)⟩,rfl⟩
  · rintro x ⟨b,p,ne⟩
    have e : b ∈ Submodule.span ℂ S := Submodule.subset_span p
    rw [et] at e
    obtain ⟨u,hu,n⟩ := detects e ne
    exact ⟨⟨u,Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)⟩,ht hu,n⟩

variable {F} (h : F.Complete)
include h

theorem Complete.nz {x : s.D} {v : L.formSpace Γ} (ne : v.val x ≠ 0) :
    ∃ j, (F.f j).val x ≠ 0 := by
  obtain ⟨_,⟨i,rfl⟩,n⟩ := detects (show v ∈ Submodule.span ℂ (range F.f) by rw [h]; trivial) ne
  exact ⟨i,n⟩

theorem Complete.chart (v : L.formSpace Γ) (j : F.J) :
    ∃ a : CP F.J → ℂ, (∀ z, InChart z j → HolAt a z) ∧
      ∀ x, (F.f j).val x ≠ 0 → a (F.map x) • (F.f j).val x = v.val x := by
  let : Fintype F.J := Fintype.ofFinite _
  obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (show v ∈ Submodule.span ℂ (range F.f) by rw [h]; trivial)
  refine ⟨fun z => ∑ i, c i * normVec j z i,
    fun z hz => RegAt.sum fun i _ => regAt_const.mul ((CP.regAt_normVec hz).apply i),?_⟩
  intro x n
  rw [Finset.sum_smul,(norm_project F.f n).2,← e]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_smul,affine,ratio_smul (L.form (F.f i)) (L.form (F.f j)) n]

theorem Complete.immersion {I : Type} [Finite I] {x : s.D} {u : Family L Γ I}
    (jet : u.Jet x) : HolImmersionAt F.map x := by
  obtain ⟨j,n⟩ := h.nz jet.1
  have hz := (norm_project F.f n).1
  obtain ⟨b,bh,be⟩ := h.chart u.g j
  have bn : b (F.map x) ≠ 0 := fun t => jet.1 ((be x n).symm.trans (by rw [t,zero_smul]))
  choose a ah ae using fun i => h.chart (u.f i) j
  let r := fun z => fun i => a i z / b z
  have hr : HolAt r (F.map x) := regAt_pi.mpr fun i => (ah i _ hz).div (bh _ hz) bn
  refine HolImmersionAt.of_comp (f := F.map) hr (hol_project F.f n) (jet.2.congr ?_)
  filter_upwards [((L.form (F.f j)).hol x).continuousAt.eventually_ne n,
    ((L.form u.g).hol x).continuousAt.eventually_ne jet.1] with y hny hgy
  funext i
  have nb : b (F.map y) ≠ 0 := fun t => hgy ((be y hny).symm.trans (by rw [t,zero_smul]))
  change ratio _ (u.g.val y) = a i (F.map y) / b (F.map y)
  apply ratio_eq hgy
  rw [← be y hny,smul_smul,div_mul_cancel₀ _ nb,ae i y hny]

end FormSystem
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.FormSystem.choose_complete
#print axioms JSP1045.PinkBridge.FormSystem.Complete.immersion
