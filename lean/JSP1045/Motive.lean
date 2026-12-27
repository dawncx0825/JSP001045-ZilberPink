import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive

/-! The marked one-motive of a point of a torus extension. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {G : AGp (Sp k)} (d : G.SemiData)

/-- The mark sends the generator of the integral lattice to x. -/
def marked (x : G.ratPt) : OneMotive k where
  G := G
  semi := d
  r := 1
  u := {
    toFun := fun y => y 0 • x
    map_zero' := by simp
    map_add' := by intro y z; exact add_zsmul x (y 0) (z 0)
  }

@[simp] theorem marked_generator (x : G.ratPt) :
    (marked d x).u (fun _ => 1) = x := by
  change (1 : ℤ) • x = x
  exact one_zsmul _

theorem marked_ext (x y : G.ratPt) :
    (marked d x).u = (marked d y).u ↔ x = y := by
  constructor
  · intro h
    have he := DFunLike.congr_fun h (fun _ => 1)
    exact (marked_generator d x).symm.trans (he.trans (marked_generator d y))
  · rintro rfl
    rfl

end JSP1045
