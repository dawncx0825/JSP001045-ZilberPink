import JSP1045.RelSquare
import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB

/-! Detecting paths along a probe evaluate a flat relative Betti
class independently of the parameter. -/
noncomputable section
namespace JSP1045.PanelGrowth

open scoped unitInterval
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence Cell Betti

variable {S : Scheme.{0}} {X D : SFT S} (f : D ⟶ X) (e : C(I,S.pt ℂ))
  (x y : (t : I) → D.pt (e t))
  (p : ∀ t, Path (f.an (e t) (x t)) (f.an (e t) (y t)))
  {A : Type} [Ring A]

def intoProbe (Y : SFT S) (t : I) :
    C(Y.pt (e t),(SFT.anProbe e).obj Y) :=
  ((SpaceOver.ev e t rfl).app ((SFT.anOver S).obj Y)).hom

def probePath (t : I) :
    Path (((SFT.anProbe e).map f).hom (intoProbe e D t (x t)))
      (((SFT.anProbe e).map f).hom (intoProbe e D t (y t))) :=
  (p t).map (intoProbe e X t).continuous

theorem probe_value (v : (pair f).probeB e A 1) (t : I) :
    relValue (f.an (e t)) (p t)
      (pairB (e t) A 1 f ((pair f).evB A 1 e t rfl v)) =
    relValue ((SFT.anProbe e).map f).hom (probePath f e x y p t)
      (pairS (SFT.anProbe e) A 1 f v) := by
  let τ := Functor.whiskerLeft (SFT.anOver S) (SpaceOver.ev e t rfl)
  have h := pairS_natS (SFT.anFunctor (e t)) A f τ v
  refine (congrArg (relValue (f.an (e t)) (p t)) h).trans ?_
  exact relValue_pull (f.an (e t)) ((SFT.anProbe e).map f).hom
    (intoProbe e X t) (intoProbe e D t) (congrArg TopCat.Hom.hom (τ.naturality f))
    (p t) (probePath f e x y p t) (fun _ => rfl) _

theorem probe_square (cx : Continuous (fun t => (x t).val)) (cy : Continuous (fun t => (y t).val))
    (cp : Continuous (fun z : I × I => (p z.1 z.2).val))
    (v : (pair f).probeB e A 1) :
    let w (t : I) := relValue (f.an (e t)) (p t)
      (pairB (e t) A 1 f ((pair f).evB A 1 e t rfl v))
    w 0 = w 1 := by
  dsimp only
  rw [probe_value f e x y p,probe_value f e x y p]
  exact rel_square ((SFT.anProbe e).map f).hom
    (fun t => intoProbe e D t (x t)) (fun t => intoProbe e D t (y t))
    ((cx.prodMk continuous_id).subtype_mk _) ((cy.prodMk continuous_id).subtype_mk _)
    (probePath f e x y p) ((cp.prodMk continuous_fst).subtype_mk _) _

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.probe_square
