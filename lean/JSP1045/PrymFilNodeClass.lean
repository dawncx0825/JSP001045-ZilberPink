import JSP1045.PrymFilAcross

/-! A graph vector specified by its values at all nodes.
Doubled node-to-node paths detect the entire minus part. -/
noncomputable section
set_option maxHeartbeats 370000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell
variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
    {x y : (nodes (X := X) D ha).pt s}

lemma across_ext [PathConnectedSpace (X.pt s)] [Nonempty ((nodes (X := X) D ha).pt s)]
    {v w : cohom ℚ ((total D ha).pt s) 1}
    (hv : pullH ℚ ((switch D ha).an s) 1 v = -v)
    (hw : pullH ℚ ((switch D ha).an s) 1 w = -w)
    (paths : ∀ x y (p : Path ((glue D ha).an s x) ((glue D ha).an s y)),
      loopValue (across D ha s p) v = loopValue (across D ha s p) w) : v = w := by
  obtain ⟨u,rfl⟩ := ((into_spec D ha s).2 _).mpr hv
  obtain ⟨t,rfl⟩ := ((into_spec D ha s).2 _).mpr hw
  congr 1
  apply (pairB s ℚ 1 (glue D ha)).injective
  apply relValue_ext_meets _ (fun z => ⟨Classical.ofNonempty,⟨PathConnectedSpace.somePath _ z⟩⟩)
  intro x y p
  have h := paths x y p
  rw [across_value,across_value] at h
  exact mul_left_cancel₀ (by norm_num : (2:ℚ) ≠ 0) h

variable [DiscreteTopology ((nodes (X := X) D ha).pt s)]
    (w : (nodes (X := X) D ha).pt s → ℚ)

def nodeClass : (pair (glue D ha)).HB s ℚ 1 :=
  (pairB s ℚ 1 (glue D ha)).symm (PathShear.boundary ℚ ((glue D ha).an s) w).val

lemma node_forget : forgetB s ℚ 1 (glue D ha) (nodeClass D ha s w) = 0 := by
  apply (singleB s ℚ 1 X).injective
  rw [forgetB,← πH_pairB,nodeClass,LinearEquiv.apply_symm_apply,map_zero]
  exact (PathShear.boundary ℚ ((glue D ha).an s) w).property

lemma node_value (p : Path ((glue D ha).an s x) ((glue D ha).an s y)) :
    loopValue (across D ha s p) (into D ha s (nodeClass D ha s w)) = 2 * (w y - w x) := by
  rw [across_value,nodeClass,LinearEquiv.apply_symm_apply,PathShear.boundary_value]

lemma node_ne [PathConnectedSpace (X.pt s)] (hne : w y ≠ w x) :
    nodeClass D ha s w ≠ 0 := by
  intro h
  have e := node_value D ha s w
    (PathConnectedSpace.somePath ((glue D ha).an s x) ((glue D ha).an s y))
  rw [h,map_zero,map_zero] at e
  exact (mul_ne_zero (by norm_num : (2:ℚ) ≠ 0) (sub_ne_zero.mpr hne)) e.symm

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.across_ext
#print axioms JSP1045.Prym.Central.node_ne
#print axioms JSP1045.Prym.Central.node_forget
