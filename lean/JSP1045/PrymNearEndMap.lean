import JSP1045.PrymNearEndChart

/-! Identify the endpoint cut with the entire corresponding fiber
of the family of cuts over the path. -/
noncomputable section
namespace JSP1045.Prym.Near.Endpoint
open Set Filter Topology Metric Function
open scoped unitInterval

variable {X Y S B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] [TopologicalSpace B] {a : S → B} {t : S → ℂ}
    {p : X → S} {d : X → X} {J : Ribbon a t} {i : I}
    {m : C(Y,ℂ)} {u : C(Y,Y)} {f : C(Y,X)}
    (H : Endpoint p d J i m u f) {W : Windows p d J} {D N : Set Y}
include H

theorem at_end (P : Corners m u D N) (eq : ∀ z, z ∈ P.A ↔ (f z,m z) ∈ W.A) :
    ∃ g : C(P.A,W.Z), AtEnd P.clock W.r W.b i g ∧
      (∀ z, W.loc (g z) = f z.val) ∧ ∀ z, W.b (g z) = i := by
  let g : C(P.A,W.Z) := ⟨fun z =>
    ⟨(f z.val,i,m z.val),H.axis _,(eq _).mp z.prop⟩,
    ((f.continuous.comp continuous_subtype_val).prodMk
      (continuous_const.prodMk (m.continuous.comp continuous_subtype_val))).subtype_mk _⟩
  refine ⟨g,⟨fun _ => rfl,?_,?_⟩,fun _ => rfl,fun _ => rfl⟩
  · apply IsEmbedding.of_comp g.continuous (W.loc.continuous.prodMk W.r.continuous)
    exact H.emb.comp IsEmbedding.subtypeVal
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    rfl
  · intro hz
    change W.b z = i at hz
    have a : p (W.loc z) = J.j (i,W.r z) := by rw [← hz]; exact z.prop.1
    obtain ⟨y,h,k⟩ := H.full _ _ a
    have b : y ∈ P.A := (eq _).mpr (by rw [h,k];exact z.prop.2)
    exact ⟨⟨y,b⟩,Subtype.ext (Prod.ext h (Prod.ext hz.symm k))⟩

end JSP1045.Prym.Near.Endpoint
#print axioms JSP1045.Prym.Near.Endpoint.at_end
