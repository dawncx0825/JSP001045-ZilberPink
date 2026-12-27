import JSP1045.PrymDivLogLow
import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug
import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison
import OAI.NumberTheory.Transcendence.MixedTate.Cell.QisoLE

/-! The first Hodge step of degree-one relative cohomology is read
directly on global logarithmic differentials. No affineness is needed. -/
noncomputable section
set_option maxHeartbeats 370000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Opposite Function
open OAI.NumberTheory.Transcendence Geo Cell DiffSpace
attribute [local irreducible] Cx.Hom.H Cell.coh Geo.naive LogFam.space
  LogFam.Map.space LogFam.spaceScalar
variable {K : Type} [Field K]

attribute [local irreducible] derived sections into
  derivedF sectionsF incF leF intoF incΓF leΓF

theorem low_compat (A : Cell (SNC K)) (p : ℤ) :
    (A.cohNat (Loginc K p)).comp (A.cohNat (logsMap (intoF p) K)) =
    (A.cohNat (Loginto K)).comp (A.cohNat (logsMap (incΓF p) K)) := by
  rw [← cohNat_comp,← cohNat_comp]
  exact congrArg (fun f => A.cohNat (logsMap f K)) (incF_intoF p)

theorem log_forms [HodgeComparison] (s : K →+* ℂ) (A : Cell (SNC K))
    (hd : ∀ i, 0 ≤ A.deg i) (x : A.snCell.HD 1) :
    x ∈ A.snCell.FD 1 1 ↔
      ∃ u : (A.coh (logs (sectionsF 1) K)).E 1,
        (A.coh (logs (sectionsF 1) K)).Cycle u ∧
        A.fromLog 1 ((A.cohNat (Loginto K)).H 1
          ((A.cohNat (logsMap (incΓF 1) K)).H 1 ((A.coh (logs (sectionsF 1) K)).cl u))) = x := by
  have h := A.qisoLE_cohNat (f := logsMap (intoF 1) K) hd
    (fun i => sections_low (A.X i) 1) 1 le_rfl
  rw [A.sn_mem_FD s]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := h.2 y
    obtain ⟨u,hu,rfl⟩ := Cx.cl_surj z
    exact ⟨u,hu,congrArg (A.fromLog 1) (Cx.square_H_apply (low_compat A 1).symm _)⟩
  · rintro ⟨u,_,rfl⟩
    exact ⟨_,congrArg (A.fromLog 1)
      (Cx.square_H_apply (low_compat A 1) ((A.coh (logs (sectionsF 1) K)).cl u))⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.log_forms
