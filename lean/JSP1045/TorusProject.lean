import JSP1045.LieImage
import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtExp

noncomputable section
namespace JSP1045
open CategoryTheory AlgebraicGeometry Set Module OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
attribute [local instance] expTheory
variable {G J : AGp (Sp ℂ)}

def onGroup (d : G.SemiData) (b : J.SemiData) (f : G ⟶ J) : Points d →+ Points b :=
  f.pt (Sp.pt (.id ℂ))

theorem onGroup_morph (d : G.SemiData) (b : J.SemiData) (f : G ⟶ J) :
    Morph (onGroup d b f) := Morph.mk f.alg (fun x => AGp.alg_pt f (G.rawEquiv _ x))

theorem onGroup_ker (d : G.SemiData) (b : J.SemiData) (f : G ⟶ J) :
    ZC ((onGroup d b f).ker : Set (Points d)) :=
  (show ZC ({0} : Set (Points b)) from zc_singleton).preimage (onGroup_morph d b f)

namespace Torus
variable {ι : Type} (c : G.TorusCoords ι) (r : ι → ι)

def coordMap : G ⟶ G where
  pt s := AddMonoidHom.mk' (fun g => (c.pt s).symm (fun i => c.pt s g (r i))) (by
    intro x y
    apply (c.pt s).injective
    simp [funext_iff])
  naturality := by
    intro R R' _ _ s s' φ e g
    apply c.ext_pt
    intro i
    rw [c.val_map]
    simp [AGp.TorusCoords.val, c.naturality]

theorem coord_val {R : Type} [CommRing R] {s : (Sp ℂ).pt R} (x : G.pt s) (i : ι) :
    c.val ((coordMap c r).pt s x) i = c.val x (r i) := by
  simp [coordMap, AGp.TorusCoords.val]

theorem coord_d {s : (Sp ℂ).pt ℂ} (v : G.Lie s) (i : ι) :
    c.lie s ((coordMap c r).d s v) i = c.lie s v (r i) :=
  c.lie_eq_of_val_eq c _ _ _ _ (by rw [AGp.dualPt_d, coord_val])

end Torus
end JSP1045
