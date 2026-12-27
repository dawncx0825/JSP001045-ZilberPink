import JSP1045.PrymDivLogCompare
noncomputable section
set_option maxHeartbeats 130000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Opposite Function
open OAI.NumberTheory.Transcendence Geo Cell DiffSpace Cx
attribute [local irreducible] Cx.Hom.H Cell.coh Geo.naive LogFam.space
  LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local irreducible] derived sections into
  derivedF sectionsF incF leF intoF incΓF leΓF
attribute [local implicit_reducible] SnPair.openF

variable {K : Type} [Field K]
variable {C : Type*} [Category* C] {X Y : C} (f : Y ⟶ X)
    {P Q : Cᵒᵖ ⥤ Cx} (F : C ⥤ SchFT K)

attribute [local irreducible] Cell.cohPairIso Cell.mapPairIso
theorem pair_D_push (α : NatX P Q) (β : NatX Q (F.op ⋙ NΓ K))
    (bs : Subsingleton ((P.obj (op Y)).E (1-1)))
    (u : ((pair f).coh P).E 1) (hu : ((pair f).coh P).Cycle u) :
    ∃ a : (Q.obj (op X)).E 1, (Q.obj (op X)).Cycle a ∧
      let b := (β.app (op X)).f 1 a
      PairFormCycle (F.map f) b 0 ∧ pairForm (F.map f) 1 b 0 =
        pullD 1 (mapPairIso F f).inv (((pair f).map F).fromForms 1
          (((pair f).cohAlong F β).H 1
          (((pair f).cohNat α).H 1 (((pair f).coh P).cl u)))) := by
  obtain ⟨a,ha,ep,cy⟩ := pair_display f α bs u hu
  obtain ⟨cb,eq⟩ := pair_push (Q := Q) (S := NΓ K) f F β
    (((pair f).cohNat α).H 1 (((pair f).coh P).cl u)) a ep cy
  refine ⟨a,ha,(fiber.cycle_mk ..).mp cb,?_⟩
  rw [pullD_fromForms]
  exact congrArg ((pair (F.map f)).fromForms 1) eq
end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.pair_D_push
