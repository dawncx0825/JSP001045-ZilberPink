import JSP1045.PrymDivLogPairRep
noncomputable section
set_option maxHeartbeats 115000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Opposite Function
open OAI.NumberTheory.Transcendence Geo Cell DiffSpace Cx
attribute [local irreducible] Cx.Hom.H Cell.coh Geo.naive LogFam.space
  LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local irreducible] derived sections into
  derivedF sectionsF incF leF intoF incΓF leΓF
attribute [local implicit_reducible] SnPair.openF

variable {K : Type} [Field K]
local notation "oF" => SnPair.openF (Sp K)
local notation "L₁" => logs (sectionsF 1) K
local notation "ι₁" => logsMap (incΓF 1) K

variable {X Y : SNC K} (f : Y ⟶ X)

attribute [local irreducible] Cell.mapPairIso
theorem pair_log_target [HodgeComparison] (s : K →+* ℂ)
    (x : (pair ((SnPair.openF (Sp K)).map f)).HD 1)
    (hx : x ∈ (pair ((oF).map f)).FD 1 1) :
    ∃ a : ((LogΓ K).obj (op X)).E 1, ((LogΓ K).obj (op X)).Cycle a ∧
      let b := ((logsOpen sections K).app (op X)).f 1 a
      PairFormCycle ((oF).map f) b 0 ∧ pairForm ((oF).map f) 1 b 0 = x := by
  let e := mapPairIso oF f
  have hd : ∀ i, 0 ≤ (pair f).deg i := by
    rintro (i|i)
    · exact (zero_le_one : (0:ℤ) ≤ 1)
    · exact le_rfl
  obtain ⟨u,hu,he⟩ := (log_forms s (pair f) hd _).mp (pullD_mem_FD e.hom hx)
  obtain ⟨a,ha,hb,eq⟩ := log_pair_rep f u hu
  refine ⟨a,ha,hb,eq.trans ?_⟩
  change pullD 1 e.inv _ = x
  rw [he,← pullD_comp_apply,e.inv_hom_id,pullD_id,LinearMap.id_apply]
end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.pair_log_target
