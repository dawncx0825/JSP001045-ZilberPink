import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-! The primitive in a two-open cocycle can be retained pointwise,
before passing to cohomology. This permits relative pairing with paths
whose endpoints are marked in the overlap. -/
noncomputable section
set_option maxHeartbeats 140000
namespace JSP1045.Prym.Graph
open OAI.NumberTheory.Transcendence Cx
attribute [local irreducible] Cx.Hom.H

theorem glue {A B C D : Cx} {t : A ⟶ₖ B} {l : A ⟶ₖ C} {r : B ⟶ₖ D} {b : C ⟶ₖ D}
    (sq : IsCart t l r b) (low : D.IsGE 0)
    (u : B.E 1) (v : C.E 1) (f : D.E 0)
    (hu : B.Cycle u) (hv : C.Cycle v) (hf : r.f 1 u - b.f 1 v = D.d rfl f) :
    ∃ (z : A.E 1) (p : B.E 0) (q : C.E 0), A.Cycle z ∧
      B.d rfl p = u - t.f 1 z ∧ C.d rfl q = v - l.f 1 z ∧ r.f 0 p - b.f 0 q = f := by
  let F := Cx.fiber (Cx.MV.diff r b)
  let x : F.E 1 := fiber.mk (Cx.prod.mk u v) f
  have hx : F.Cycle x := (fiber.cycle_mk ..).mpr ⟨(Cx.prod.cycle_mk ..).mpr ⟨hu,hv⟩,hf⟩
  obtain ⟨y,hy⟩ := ((Cx.MV.isCart_iff sq.comm).mp sq 1).2 (F.cl x)
  obtain ⟨z,hz,rfl⟩ := Cx.cl_surj y
  rw [Cx.Hom.H_cl _ hz] at hy
  obtain ⟨a,ha⟩ := ((Cx.cl_eq_cl hx (hz.map _)).mp hy.symm).exists_d_eq
    (show (0 : ℤ) + 1 = 1 from rfl)
  refine ⟨z,Cx.prod.fst (fiber.fst a),Cx.prod.snd (fiber.fst a),hz,
    congrArg Cx.prod.fst (congrArg fiber.fst ha),congrArg Cx.prod.snd (congrArg fiber.fst ha),?_⟩
  have e := congrArg fiber.snd ha
  rw [fiber.snd_d, (low (0-1) (by decide)).elim (fiber.snd a) 0,map_zero,sub_zero,
    map_sub,Cx.MV.map_f,fiber.snd_mk,fiber.snd_mk,sub_zero] at e
  exact e

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.glue
