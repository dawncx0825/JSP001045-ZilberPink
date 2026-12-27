import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps

/-! A pair filtered above degree zero has no endpoint term in degree one.
Here this observation is transported through a change of diagram. -/
noncomputable section
set_option maxHeartbeats 110000
namespace JSP1045.Prym.Graph
open CategoryTheory Opposite Function
open OAI.NumberTheory.Transcendence Cell Cx
attribute [local irreducible] Cx.Hom.H Cell.cohPairIso
variable {C D : Type*} [Category* C] [Category* D]
    {X Y : C} (f : Y ⟶ X)
    {P Q : Cᵒᵖ ⥤ Cx} {S : Dᵒᵖ ⥤ Cx}

theorem pair_display (α : NatX P Q) (bs : Subsingleton ((P.obj (op Y)).E (1-1)))
    (u : ((pair f).coh P).E 1) (hu : ((pair f).coh P).Cycle u) :
    ∃ a : (Q.obj (op X)).E 1, (Q.obj (op X)).Cycle a ∧
      (cohPairIso Q f).hom.H 1
        (((pair f).cohNat α).H 1 (((pair f).coh P).cl u)) =
      (fiber (Q.map f.op)).cl (fiber.mk a 0) ∧
      (fiber (Q.map f.op)).Cycle (fiber.mk a 0) := by
  let b := (cohPairIso P f).hom.f 1 u
  have eb : b = fiber.mk (fiber.fst b) 0 := by
    exact (fiber.mk_eta b).symm.trans (congrArg (fiber.mk (f := P.map f.op) (fiber.fst b))
      (bs.elim (fiber.snd b) 0))
  let q := fiber.map (α.app (op X)) (α.app (op Y)) (α.naturality f.op)
  have hb : (fiber (P.map f.op)).Cycle b := hu.map (cohPairIso P f).hom
  let a := (α.app (op X)).f 1 (fiber.fst b)
  have eq : q.f 1 b = fiber.mk a 0 := by
    conv_lhs => rw [eb]
    exact congrArg (fun z => fiber.mk (f := Q.map f.op) a z)
      (map_zero ((α.app (op Y)).f _))
  have ha := hb.map q
  rw [eq] at ha
  refine ⟨a,((fiber.cycle_mk ..).mp ha).1,?_,ha⟩
  rw [square_H_apply (cohPairIso_nat P f α),Cx.Hom.H_cl _ hu]
  change q.H 1 ((fiber (P.map f.op)).cl b) = _
  rw [Cx.Hom.H_cl _ hb,eq]

theorem pair_push (F : C ⥤ D) (α : NatX Q (F.op ⋙ S)) (x : ((pair f).coh Q).H 1)
    (a : (Q.obj (op X)).E 1)
    (ep : (cohPairIso Q f).hom.H 1 x = (fiber (Q.map f.op)).cl (fiber.mk a 0))
    (cy : (fiber (Q.map f.op)).Cycle (fiber.mk a 0)) :
    let b := (α.app (op X)).f 1 a
    (fiber (S.map (F.map f).op)).Cycle (fiber.mk b 0) ∧
    (cohPairIso S (F.map f)).inv.H 1 ((fiber (S.map (F.map f).op)).cl (fiber.mk b 0)) =
      (pull S (mapPairIso F f).inv).H 1 (((pair f).cohAlong F α).H 1 x) := by
  let r := fiber.map (α.app (op X)) (α.app (op Y)) (α.naturality f.op)
  let b := (α.app (op X)).f 1 a
  have rb : r.f 1 (fiber.mk a 0) = fiber.mk b 0 :=
    congrArg (fun z => fiber.mk (f := S.map (F.map f).op) b z)
      (map_zero ((α.app (op Y)).f _))
  have cb := cy.map r
  rw [rb] at cb
  refine ⟨cb,?_⟩
  apply (iso_qiso (cohPairIso S (F.map f)) 1).1
  rw [iso_inv_hom_H_apply]
  have ah := square_H_apply (cohPairIso_along Q F f α) x
  rw [Cx.Hom.comp_H,AddMonoidHom.comp_apply,ep,Cx.Hom.H_cl _ cy] at ah
  exact (congrArg ((fiber (S.map (F.map f).op)).cl) rb.symm).trans ah.symm

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.pair_display
#print axioms JSP1045.Prym.Graph.pair_push

