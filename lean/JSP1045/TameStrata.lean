module
public import JSP1045.MetricTame
import Mathlib.RingTheory.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Eff.QE

/-! Semialgebraic distance comparisons imply continuity on finitely
many semialgebraic pieces, by induction on vanishing ideals. -/
@[expose] public noncomputable section
namespace JSP1045.PanelGrowth

open Set Topology Filter Metric
open OAI.NumberTheory.Transcendence Geo

variable {D : Type} [Fintype D] {Y : Type} [PseudoMetricSpace Y]

local notation "X" => D → ℝ
local notation "M" => MvPolynomial D ℝ

variable {F : (D → ℝ) → Y}

private lemma TameDist.locus (hf : TameDist F) {S : Set (X)} (hs : SA univ (· ∈ S)) :
    SA univ (fun x => ContinuousWithinAt F S x) := by
  have h : SA univ (fun z : (X) × (X) × ℝ => dist (F z.1) (F z.2.1) < z.2.2) := hf
  simp only [Metric.continuousWithinAt_iff]
  sadef

omit [Fintype D] in
private lemma ceval (p : M) : Continuous (fun x => MvPolynomial.eval x p) := by
  change Continuous (fun x => p.eval₂ (RingHom.id ℝ) x)
  simp only [MvPolynomial.eval₂_eq]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (continuous_finsetProd _ (fun j _ => (continuous_apply j).pow _))

omit [Fintype D] in
private lemma sign_stable {S : Set (X)} (p : M) (x : S)
    (hyp : (∃ y : S, MvPolynomial.eval y.val p ≠ 0) → MvPolynomial.eval x.val p ≠ 0) :
    ∀ᶠ y : S in 𝓝 x, 0 < MvPolynomial.eval y.val p ↔ 0 < MvPolynomial.eval x.val p := by
  by_cases h : ∃ y : S, MvPolynomial.eval y.val p ≠ 0
  · have c := ((ceval p).comp (continuous_subtype_val (p := (· ∈ S)))).continuousAt (x := x)
    rcases lt_or_gt_of_ne (hyp h) with e|e
    · filter_upwards [c (gt_mem_nhds e)] with y hy
      exact iff_of_false (not_lt.mpr (le_of_lt hy)) (not_lt.mpr e.le)
    · filter_upwards [c (lt_mem_nhds e)] with y hy
      exact iff_of_true hy e
  · push Not at h
    exact .of_forall fun y => by rw [h x,h y]

omit [Fintype D] in
private def ideal (S : Set (X)) : Ideal M := ⨅ x : S, RingHom.ker (MvPolynomial.eval x.val)

omit [Fintype D] in
private lemma ideal_lt {S : Set (X)} {p : M} (h : ∃ x : S, MvPolynomial.eval x.val p ≠ 0) :
    ideal S < ideal (S ∩ {x | MvPolynomial.eval x p = 0}) := by
  obtain ⟨x,hx⟩ := h
  refine lt_of_le_of_ne ?_ ?_
  · exact le_iInf fun y => iInf_le _ (⟨y.val,y.prop.1⟩ : S)
  · intro e
    have hp : p ∈ ideal S := by
      rw [e]
      exact Ideal.mem_iInf.mpr fun y => y.prop.2
    exact hx (Ideal.mem_iInf.mp hp x)

def OnPieces {T : Type} [SACoord T] [TopologicalSpace T] (F : T → Y) (S : Set T) : Prop :=
  ∃ (A : Type) (_ : Finite A) (P : A → Set T), (∀ i, SA univ (· ∈ P i)) ∧
    (∀ i, ContinuousOn F (P i)) ∧ ∀ t ∈ S, ∃ i, t ∈ P i

set_option maxHeartbeats 700000 in
theorem TameDist.pieces [SecondCountableTopology Y] (hf : TameDist F)
    (S : Set (X)) (hc : IsClosed S) (hs : SA univ (· ∈ S)) : OnPieces F S := by
  classical
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  induction S using (InvImage.wf ideal (wellFounded_gt (α := Ideal M))).induction with
  | h S ih =>
    have := hc.completeSpace_coe
    have hg := hf.locus hs
    obtain ⟨L,hL⟩ := (hg.qf_of_mem (e := RingHom.id ℝ) (fun x _ => ⟨x,rfl⟩)).tests
    let B := {p : L // ∃ x : S, MvPolynomial.eval x.val p.val ≠ 0}
    let Z (p : B) := S ∩ {x | MvPolynomial.eval x p.1.1 = 0}
    have smaller (p : B) : OnPieces F (Z p) := by
      apply ih _ (ideal_lt p.prop) (hc.inter (isClosed_eq (ceval _) continuous_const))
      exact hs.and ((SA.mv_eval _ SA.self (fun _ => SA.const_univ)).eq SA.real_zero)
    choose A hA P sa cp cover using smaller
    let U := S ∩ {x | ContinuousWithinAt F S x}
    refine ⟨Option (Σ p : B, A p),inferInstance,fun i => i.elim U (fun j => P j.1 j.2),?_,?_,?_⟩
    · rintro (_|⟨p,j⟩)
      · exact hs.and hg
      · exact sa p j
    · rintro (_|⟨p,j⟩)
      · exact fun x hx => hx.2.mono inter_subset_left
      · exact cp p j
    intro x hx
    by_cases hz : ∃ p : B, x ∈ Z p
    · obtain ⟨p,hp⟩ := hz
      obtain ⟨j,hj⟩ := cover p x hp
      exact ⟨some ⟨p,j⟩,hj⟩
    let a : S := ⟨x,hx⟩
    have stable (p : L) : ∀ᶠ y : S in 𝓝 a, 0 < MvPolynomial.eval y.val p.val ↔
        0 < MvPolynomial.eval a.val p.val :=
      sign_stable _ _ fun h h0 => hz ⟨⟨p,h⟩,hx,h0⟩
    have d := dense_of_mem_residual (hf.generic S)
    obtain ⟨y,hy,ey⟩ := (mem_closure_iff_nhds.mp (d a) _ (eventually_all.mpr stable))
    refine ⟨none,hx,(hL y.val x (fun q hq => hy ⟨q,hq⟩)).mp ?_⟩
    exact (continuousWithinAt_iff_continuousAt_domRestrict F y.prop).mpr ey

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.TameDist.pieces
