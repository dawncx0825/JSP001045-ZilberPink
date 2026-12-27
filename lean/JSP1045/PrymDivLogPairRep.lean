import JSP1045.PrymDivPairTransport
import JSP1045.PrymDivLogCompare
noncomputable section
set_option maxHeartbeats 78000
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

attribute [local irreducible] Cell.cohPairIso Cell.mapPairIso
theorem log_pair_rep (u : ((pair f).coh L₁).E 1) (hu : ((pair f).coh L₁).Cycle u) :
    ∃ a : ((LogΓ K).obj (op X)).E 1, ((LogΓ K).obj (op X)).Cycle a ∧
      let b := ((logsOpen sections K).app (op X)).f 1 a
      PairFormCycle ((oF).map f) b 0 ∧ pairForm ((oF).map f) 1 b 0 =
        pullD 1 (mapPairIso oF f).inv ((pair f).fromLog 1
          (((pair f).cohNat (Loginto K)).H 1
          (((pair f).cohNat ι₁).H 1 (((pair f).coh L₁).cl u)))) := by
  have bs : Subsingleton (((L₁).obj (op Y)).E (1-1)) :=
    sectionsF_isGE Y.family.space 1 (1-1) (by decide)
  rw [log_open_form]
  exact pair_D_push f oF ι₁ (logsOpen sections K) bs u hu
end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.log_pair_rep
