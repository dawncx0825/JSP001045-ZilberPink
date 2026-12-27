import JSP1045.PrymVanAmbient

/-! An affine pencil of double covers. The root and coefficients use
pointwise frames, with continuity imposed only after choosing local
trivializations. No global continuous frame is assumed. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence Analytic Betti MumfordTate.M
open Set Function Filter _root_.Topology
open scoped unitInterval

variable {M Y T : Type} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace T]

/-- Recover continuity of a map from continuity of a proper projection
and a local function separating points of the limit fiber. -/
lemma lift_continuousAt {q : Y → M} (proper : IsProperMap q)
    {f : T → Y} {x : T} (hq : ContinuousAt (q ∘ f) x) {u : Y → ℂ}
    (sep : ∀ y, q y = q (f x) → u y = u (f x) → y = f x)
    (cu : ∀ y, q y = q (f x) → ContinuousAt u y)
    (hu : ContinuousAt (u ∘ f) x) : ContinuousAt f x := by
  refine (tendsto_iff_ultrafilter f _ _).mpr fun l hl => ?_
  have h : Tendsto q (l.map f) (𝓝 (q (f x))) :=
    tendsto_map'_iff.mpr (hq.tendsto.mono_left hl)
  obtain ⟨y,e,hy⟩ := proper.ultrafilter_le_nhds_of_tendsto h
  have hy' : Tendsto f l (𝓝 y) := hy
  rwa [← sep y e (tendsto_nhds_unique ((cu y e).tendsto.comp hy') (hu.tendsto.mono_left hl))]

structure Equation (q : C(Y,M)) where
  t : C(Y,ℂ)
  proper : IsProperMap (fun y => (q y,t y))
  A : M → ℂ
  B : M → ℂ
  u : Y → ℂ
  eq (y) : u y ^ 2 = A (q y) + t y * B (q y)
  full (x : M) (z w : ℂ) : w ^ 2 = A x + z * B x →
    ∃ y, q y = x ∧ t y = z ∧ u y = w
  ext (y y' : Y) : q y = q y' → t y = t y' → u y = u y' → y = y'
  frame (x : M) : ∃ c : M → ℂ, (∀ a, c a ≠ 0) ∧
    (∀ᶠ z in 𝓝 x, ContinuousAt (fun a => c a ^ 2 * A a) z) ∧
    ContinuousAt (fun a => c a ^ 2 * B a) x ∧
    ∀ᶠ z in 𝓝 x, ∀ y, q y = z → ContinuousAt (fun b => c (q b) * u b) y

namespace Equation

variable {q : C(Y,M)} (E : Equation q)

def U := {x | E.B x ≠ 0}

def center (x : E.U) := -E.A x / E.B x

lemma center_eq (x : E.U) : E.A x + E.center x * E.B x = 0 := by
  rw [center, div_mul_cancel₀ _ (show E.B x ≠ 0 from x.prop),add_neg_cancel]

lemma continuous_center : Continuous E.center := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨c,hc,ca,cb,-⟩ := E.frame x
  have h := (((ca.self_of_nhds).neg.div cb
    (mul_ne_zero (pow_ne_zero 2 (hc x)) (show E.B x ≠ 0 from x.prop))).comp
    (continuous_subtype_val (p := fun a => a ∈ E.U)).continuousAt (x := x))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  dsimp [center]
  rw [← mul_neg,mul_div_mul_left _ _ (pow_ne_zero 2 (hc z))]

abbrev P := ↥(q ⁻¹' E.U)

def retract (l : ℂ) (y : E.P) : E.P := by
  let x := over q E.U y
  let z := E.center x + l^2 * (E.t y - E.center x)
  have sq : (l * E.u y)^2 = E.A x + z * E.B x := by
    rw [mul_pow,E.eq]
    change l^2 * (E.A x + E.t y * E.B x) = _
    unfold z
    linear_combination (l ^ 2 - 1) * E.center_eq x
  let h := E.full x z _ sq
  exact ⟨h.choose,show q h.choose ∈ E.U from h.choose_spec.1.symm ▸ x.prop⟩

lemma retract_eq (l : ℂ) (y : E.P) :
    q (E.retract l y) = q y ∧
    E.t (E.retract l y) = E.center (over q E.U y) + l ^ 2 *
      (E.t y - E.center (over q E.U y)) ∧
    E.u (E.retract l y) = l * E.u y := by
  unfold retract
  dsimp only
  generalize_proofs h
  exact h.choose_spec

lemma continuous_retract : Continuous (Function.uncurry E.retract) := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  let f : ℂ × E.P → Y := fun z => E.retract z.1 z.2
  let g : ℂ × E.P → Y := fun z => z.2.val
  have cg : Continuous g := continuous_subtype_val.comp continuous_snd
  have fq (z) : q (f z) = q (g z) := (E.retract_eq ..).1
  have ft : Continuous (E.t ∘ f) := by
    have h := E.continuous_center.comp ((over q E.U).continuous.comp
      (continuous_snd (X := ℂ)))
    exact (h.add ((continuous_fst.pow 2).mul
      ((E.t.continuous.comp cg).sub h))).congr (fun z => (E.retract_eq ..).2.1.symm)
  have cfq : Continuous (q ∘ f) := (q.continuous.comp cg).congr (fun z => (fq z).symm)
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨c,hc,-,-,cu⟩ := E.frame (q (g x))
  let u := fun b => c (q b) * E.u b
  refine lift_continuousAt (f := f) E.proper
    (cfq.prodMk ft).continuousAt (u := u) ?_ ?_ ?_
  · rintro y h k
    obtain ⟨a,b⟩ := Prod.mk.inj h
    apply E.ext _ _ a b
    unfold u at k
    rw [a] at k
    exact mul_left_cancel₀ (hc _) k
  · exact fun y h => cu.self_of_nhds y ((Prod.mk.inj h).1.trans (fq x))
  · refine (continuous_fst.continuousAt.mul ((cu.self_of_nhds _ rfl).comp cg.continuousAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    symm
    change z.1 * (c (q (g z)) * E.u (g z)) = c (q (f z)) * E.u (f z)
    rw [fq,show E.u (f z) = z.1 * E.u (g z) from (E.retract_eq ..).2.2,mul_left_comm]

def branch (x : E.U) : E.P := by
  let h := E.full x (E.center x) 0 (by rw [E.center_eq];norm_num)
  exact ⟨h.choose,show q h.choose ∈ E.U from h.choose_spec.1.symm ▸ x.prop⟩

lemma branch_eq (x : E.U) :
    q (E.branch x) = x.val ∧ E.t (E.branch x) = E.center x ∧ E.u (E.branch x) = 0 := by
  unfold branch
  dsimp only
  generalize_proofs h
  exact h.choose_spec

lemma continuous_branch : Continuous E.branch := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  let f : E.U → Y := fun x => E.branch x
  have fq : Continuous (q ∘ f) := continuous_subtype_val.congr (fun x => (E.branch_eq x).1.symm)
  have ft : Continuous (E.t ∘ f) := E.continuous_center.congr (fun x => (E.branch_eq x).2.1.symm)
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨c,hc,-,-,cu⟩ := E.frame (q (f x))
  let u := fun b => c (q b) * E.u b
  refine lift_continuousAt (f := f) E.proper
    (fq.prodMk ft).continuousAt (u := u) ?_ (fun y h => cu.self_of_nhds y (Prod.mk.inj h).1) ?_
  · rintro y h k
    obtain ⟨a,b⟩ := Prod.mk.inj h
    apply E.ext _ _ a b
    unfold u at k
    rw [a] at k
    exact mul_left_cancel₀ (hc _) k
  · refine (continuous_const (y := (0 : ℂ))).continuousAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    symm
    change 0 = c (q (f z)) * E.u (E.branch z)
    rw [(E.branch_eq z).2.2,mul_zero]

theorem generate (n : ℤ) : Surjective (pullH ℚ (over q E.U) n) := by
  let b : C(E.U,E.P) := ⟨E.branch,E.continuous_branch⟩
  have h : (b.comp (over q E.U)).Homotopic (.id E.P) := by
    have c : Continuous (fun z : I × E.P => ((z.1.val : ℂ),z.2)) := by fun_prop
    refine ⟨⟨⟨_,E.continuous_retract.comp c⟩,?_,?_⟩⟩
    · intro y
      change E.retract ((0 : I).val : ℂ) y = E.branch (over q E.U y)
      refine Subtype.ext (E.ext _ _ ?_ ?_ ?_)
      · exact (E.retract_eq ..).1.trans (E.branch_eq (over q E.U y)).1.symm
      · simp only [(E.retract_eq ..).2.1,(E.branch_eq _).2.1]
        simp
      · simp only [(E.retract_eq ..).2.2,(E.branch_eq _).2.2]
        simp
    · intro y
      change E.retract ((1 : I).val : ℂ) y = y
      refine Subtype.ext (E.ext _ _ (E.retract_eq ..).1 ?_ ?_)
      · rw [(E.retract_eq ..).2.1];simp
      · rw [(E.retract_eq ..).2.2];simp
  intro a
  refine ⟨pullH ℚ b n a,?_⟩
  rw [← pullH_comp_apply,pullH_eq_of_homotopic ℚ h,pullH_id,LinearMap.id_apply]

end Equation
end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.Equation.generate
